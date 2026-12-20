import LeanGeom.Liner.Foundations
import LeanGeom.Liner.Axioms
import LeanGeom.Liner.Modularity
import LeanGeom.Liner.Parallelity

/-!
# Desargues' Theorem for Affine Liners (Chapter 10, §10.1)

This file defines concurrent, parallel, and paraconcurrent families of lines and proves
Desargues' Theorem for affine regular liners of rank at least 4 (Theorem 10.1.1).

## Main definitions
* `Liner.AreConcurrent`: a family of lines whose intersection is a singleton.
* `Liner.AreParallel`: a family of pairwise parallel lines.
* `Liner.AreParaconcurrent`: a family of lines that is either parallel or concurrent.

## Main results
* `Liner.claim_10_1_2`: existence of a fourth paraconcurrent line meeting `flatHull (A ∪ C)`
  in `A ∩ B ∩ C`.
* `Liner.claim_10_1_3`: lifting the middle line `B` out of `flatHull (A ∪ C)`.
* `Liner.desargues_affine`: Desargues' Theorem for affine regular liners of rank ≥ 4
  (Theorem 10.1.1).
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- A family of lines is *concurrent* if every member is a line and their common intersection
is a singleton (§10.1). -/
def AreConcurrent (ℱ : Set (Set X)) : Prop :=
  (∀ L ∈ ℱ, IsLine L) ∧ ∃! o : X, ∀ L ∈ ℱ, o ∈ L

/-- A family of lines is *parallel* if every member is a line and any two members are parallel
(§10.1). -/
def AreParallel (ℱ : Set (Set X)) : Prop :=
  (∀ L ∈ ℱ, IsLine L) ∧ ∀ L ∈ ℱ, ∀ M ∈ ℱ, IsParallel L M

/-- A family of lines is *paraconcurrent* if it is either parallel or concurrent (§10.1). -/
def AreParaconcurrent (ℱ : Set (Set X)) : Prop :=
  AreParallel ℱ ∨ AreConcurrent ℱ

lemma AreParaconcurrent.isLine {ℱ : Set (Set X)} (h : AreParaconcurrent ℱ)
    {L : Set X} (hL : L ∈ ℱ) : IsLine L :=
  h.elim (fun hp => hp.1 L hL) (fun hc => hc.1 L hL)

lemma AreParallel.inter_eq_empty_of_ne {ℱ : Set (Set X)} (h : AreParallel ℱ)
    {L M : Set X} (hL : L ∈ ℱ) (hM : M ∈ ℱ) (hne : L ≠ M) : L ∩ M = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
    hne ((isParallel_iff_eq_of_inter_nonempty
      (isFlat_of_isLine (h.1 L hL)) (isFlat_of_isLine (h.1 M hM)) ⟨x, hx⟩).mp
      (h.2 L hL M hM))

lemma AreParaconcurrent.rank_union_le_three {ℱ : Set (Set X)} (h3rk : IsKRanked X 3)
    (h : AreParaconcurrent ℱ) {L M : Set X} (hL : L ∈ ℱ) (hM : M ∈ ℱ) :
    rank (L ∪ M) ≤ 3 := by
  rcases h with hpar | hconc
  · exact ((isParallel_lines_iff h3rk (hpar.1 L hL) (hpar.1 M hM)).mp
      (hpar.2 L hL M hM)).1
  · by_cases hLM : L = M
    · subst hLM
      rw [Set.union_self, ((isLine_iff_isFlat_and_rank_eq_two L).mp (hconc.1 L hL)).2]
      norm_num
    · obtain ⟨o, ho, _⟩ := hconc.2
      have hc : Concurrent L M :=
        Concurrent.of_inter_nonempty_ne (hconc.1 L hL) (hconc.1 M hM) hLM
          ⟨o, ho L hL, ho M hM⟩
      have hpl : IsPlane (flatHull (L ∪ M)) := hc.isPlane_flatHull_union
      rw [← rank_flatHull, hpl.2]

lemma AreParaconcurrent.rank_union_eq_three {ℱ : Set (Set X)} (h3rk : IsKRanked X 3)
    (h : AreParaconcurrent ℱ) {L M : Set X} (hL : L ∈ ℱ) (hM : M ∈ ℱ) (hne : L ≠ M) :
    rank (L ∪ M) = 3 := by
  have hle : rank (L ∪ M) ≤ 3 := h.rank_union_le_three h3rk hL hM
  have hL_line : IsLine L := h.isLine hL
  have hM_line : IsLine M := h.isLine hM
  obtain ⟨x, hxM, hxL⟩ := hM_line.exists_mem_not_mem_of_ne hL_line hne.symm
  have hpl : IsPlane (flatHull (insert x L)) := isPlane_flatHull_insert hL_line hxL
  have hsub : insert x L ⊆ L ∪ M := Set.insert_subset (Or.inr hxM) Set.subset_union_left
  have hge : (3 : Cardinal.{u}) ≤ rank (L ∪ M) := by
    calc (3 : Cardinal.{u}) = rank (flatHull (insert x L)) := hpl.2.symm
      _ = rank (insert x L) := rank_flatHull _
      _ ≤ rank (L ∪ M) := rank_mono hsub
  exact le_antisymm hle hge

/-- Reusable plane-section step from Claim 10.1.3 and Theorem 10.1.1: if `u, w, u', w' ∈ P`
and `v, v' ∉ P` for a flat `P`, with `u ≠ w`, `u' ≠ w'`, `line u v ∥ line u' v'`, and
`line v w ∥ line v' w'`, then `line u w ∥ line u' w'`. -/
private lemma isParallel_line_of_parallel_sides
    (hPA : IsProaffine X) (hReg : IsRegular X) {P : Set X} (hP : IsFlat P)
    {u v w u' v' w' : X}
    (huP : u ∈ P) (hwP : w ∈ P) (hvP : v ∉ P) (huw : u ≠ w)
    (hu'P : u' ∈ P) (hw'P : w' ∈ P) (hv'P : v' ∉ P) (hu'w' : u' ≠ w')
    (huv : IsParallel (line u v) (line u' v'))
    (hvw : IsParallel (line v w) (line v' w')) :
    IsParallel (line u w) (line u' w') := by
  have ⟨hPro, hW⟩ := isProregular_and_isWeaklyRegular_of_isRegular hReg
  have ⟨hRank, _⟩ := isRanked_and_hasExchange_of_isProregular hPro
  have hWM : IsWeaklyModular X :=
    ((weaklyModular_char_tfae (X := X)).out 3 1).mp (And.intro hRank hW)
  have hsub_gen : ∀ {a b c a' b' c' : X},
      IsSubparallel (line a b) (line a' b') →
      IsSubparallel (line b c) (line b' c') →
      IsSubparallel (flatHull ({a, b, c} : Set X)) (flatHull ({a', b', c'} : Set X)) := by
    intro a b c a' b' c' hab hbc
    rw [isSubparallel_iff_exists_generating_lines hPA hReg
      (isFlat_flatHull _) (isFlat_flatHull _) ⟨b, subset_flatHull _ (by simp)⟩]
    refine ⟨b, subset_flatHull _ (by simp), {a, b, c}, subset_flatHull _, rfl, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · rw [line_comm]
      have hinc : line a' b' ⊆ flatHull ({a', b', c'} : Set X) :=
        isFlat_flatHull _ a' (subset_flatHull _ (by simp)) b' (subset_flatHull _ (by simp))
      exact isSubparallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line x b) (isFlat_line a' b') (isFlat_flatHull _)
        hab (isSubparallel_of_subset hinc)
    · rw [line_self]
      intro y hy
      simp only [Set.mem_singleton_iff] at hy
      subst hy
      exact Set.singleton_subset_iff.mpr (subset_flatHull _ (Set.mem_insert _ _))
    · have hinc : line b' c' ⊆ flatHull ({a', b', c'} : Set X) :=
        isFlat_flatHull _ b' (subset_flatHull _ (by simp)) c' (subset_flatHull _ (by simp))
      exact isSubparallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line b x) (isFlat_line b' c') (isFlat_flatHull _)
        hbc (isSubparallel_of_subset hinc)
  have hparF : IsParallel (flatHull ({u, v, w} : Set X)) (flatHull ({u', v', w'} : Set X)) :=
    ⟨hsub_gen huv.1 hvw.1, hsub_gen huv.2 hvw.2⟩
  have hinter_eq : ∀ {a b c : X}, a ∈ P → c ∈ P → b ∉ P → a ≠ c →
      flatHull ({a, b, c} : Set X) ∩ P = line a c := by
    intro a b c haP hcP hbP hac
    have hLine : IsLine (line a c) := ⟨a, c, hac, rfl⟩
    have hb_not : b ∉ line a c := fun hb => hbP (hP a haP c hcP hb)
    have hPl : IsPlane (flatHull (insert b (line a c))) := isPlane_flatHull_insert hLine hb_not
    have hF_eq : flatHull (insert b (line a c)) = flatHull ({a, b, c} : Set X) := by
      rw [← flatHull_pair a c, flatHull_insert_flatHull]
      congr 1
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hF_rk : rank (flatHull ({a, b, c} : Set X)) = 3 := hF_eq ▸ hPl.2
    let I : Set X := flatHull ({a, b, c} : Set X) ∩ P
    have hI_flat : IsFlat I := fun x hx y hy z hz =>
      ⟨isFlat_flatHull _ x hx.1 y hy.1 hz, hP x hx.2 y hy.2 hz⟩
    have hLI : line a c ⊆ I := fun z hz =>
      ⟨isFlat_flatHull _ a (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp)) hz,
        hP a haP c hcP hz⟩
    have hI_ne : I ≠ flatHull ({a, b, c} : Set X) := fun h =>
      hbP ((h.symm ▸ subset_flatHull _ (by simp : b ∈ ({a, b, c} : Set X)) : b ∈ I).2)
    have hI_lt : rank I < (3 : Cardinal.{u}) :=
      lt_of_le_of_ne (hF_rk ▸ rank_mono Set.inter_subset_left) fun h =>
        hI_ne (hRank I _ hI_flat (isFlat_flatHull _) Set.inter_subset_left
          (h.trans hF_rk.symm) (by rw [h]; exact Cardinal.ofNat_lt_aleph0))
    have hL_rk : rank (line a c) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hLine).2
    have hI_rk : rank I = 2 := by
      have h1 : ((2 : ℕ) : Cardinal.{u}) ≤ rank I := by
        rw [Nat.cast_ofNat, ← hL_rk]; exact rank_mono hLI
      have h2 : rank I < ((2 + 1 : ℕ) : Cardinal.{u}) := by
        simpa only [Nat.reduceAdd, Nat.cast_ofNat] using hI_lt
      simpa only [Nat.cast_ofNat] using cardinal_eq_nat_of_le_of_lt h1 h2
    exact (hRank (line a c) I (isFlat_line a c) hI_flat hLI (hL_rk.trans hI_rk.symm)
      (by rw [hL_rk]; exact Cardinal.ofNat_lt_aleph0)).symm
  have h1 := hinter_eq huP hwP hvP huw
  have h2 := hinter_eq hu'P hw'P hv'P hu'w'
  have hres := isParallel_inter_of_isWeaklyModular hWM
    (isFlat_flatHull _) (isFlat_flatHull _) hP
    ⟨u, subset_flatHull _ (by simp), huP⟩
    ⟨u', subset_flatHull _ (by simp), hu'P⟩ hparF
  rwa [h1, h2] at hres

/-- **Claim 10.1.2.** In a 3-long affine regular liner of rank ≥ 4, for any three pairwise
distinct paraconcurrent lines `A, B, C`, there exists a line `D` such that `A, B, C, D` are
paraconcurrent and `D ∩ flatHull (A ∪ C) = A ∩ B ∩ C`. -/
theorem claim_10_1_2 (h3long : IsLong X 3) (hAff : IsAffine X) (hReg : IsRegular X)
    (hrk4 : (4 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A B C : Set X} (hpara : AreParaconcurrent ({A, B, C} : Set (Set X)))
    (hAB : A ≠ B) :
    ∃ D : Set X, AreParaconcurrent ({A, B, C, D} : Set (Set X)) ∧
      D ∩ flatHull (A ∪ C) = A ∩ B ∩ C := by
  have ⟨hPro, _⟩ := isProregular_and_isWeaklyRegular_of_isRegular hReg
  have ⟨hRank, _⟩ := isRanked_and_hasExchange_of_isProregular hPro
  have h3rk : IsKRanked X 3 := hRank.isKRanked 3
  have hPA : IsProaffine X := isProaffine_of_isAffine hAff
  have h2X : (2 : Cardinal.{u}) < #X := by
    calc (2 : Cardinal.{u}) < 4 := by norm_num
      _ ≤ rank (Set.univ : Set X) := hrk4
      _ ≤ #(Set.univ : Set X) := rank_le_mk _
      _ = #X := Cardinal.mk_univ
  have hPlay : IsPlayfair X :=
    ((playfair_tfae h2X).out 2 1).mp
      (And.intro hAff (And.intro ((isRegular_iff_forall_isKRegular.mp hReg) 3) h3long))
  have hAC_rk : rank (flatHull (A ∪ C)) ≤ 3 := by
    rw [rank_flatHull]
    exact hpara.rank_union_le_three h3rk (by simp) (by simp)
  have hAC_ne : flatHull (A ∪ C) ≠ Set.univ := fun h => by
    have h4le3 : (4 : Cardinal.{u}) ≤ 3 := hrk4.trans (h ▸ hAC_rk)
    exact not_lt_of_ge h4le3 (by norm_num)
  have hd_ex : ∃ d : X, d ∉ flatHull (A ∪ C) := by
    by_contra hall
    push Not at hall
    exact hAC_ne (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨d, hd⟩ := hd_ex
  rcases hpara with hpar | hconc
  · have hA : IsLine A := hpar.1 A (by simp)
    have hB : IsLine B := hpar.1 B (by simp)
    have hC : IsLine C := hpar.1 C (by simp)
    have hdA : d ∉ A := fun h => hd (subset_flatHull _ (Set.mem_union_left _ h))
    obtain ⟨D, ⟨hD, hdD, hDA⟩, _⟩ := existsUnique_parallel_line_of_isPlayfair hPlay hA hdA
    have hDB : IsParallel D B :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hD hA hB hDA
        (hpar.2 A (by simp) B (by simp))
    have hDC : IsParallel D C :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hD hA hC hDA
        (hpar.2 A (by simp) C (by simp))
    refine ⟨D, Or.inl ⟨?_, ?_⟩, ?_⟩
    · intro L hL
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
      rcases hL with rfl | rfl | rfl | rfl <;> assumption
    · intro L hL M hM
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL hM
      rcases hL with rfl | rfl | rfl | rfl <;> rcases hM with rfl | rfl | rfl | rfl
      all_goals first
        | exact isParallel_refl _
        | exact hDA | exact hDA.symm
        | exact hDB | exact hDB.symm
        | exact hDC | exact hDC.symm
        | exact hpar.2 _ (by simp) _ (by simp)
    · have hAB_emp : A ∩ B = ∅ := hpar.inter_eq_empty_of_ne (by simp) (by simp) hAB
      have hD_emp : D ∩ flatHull (A ∪ C) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
          have hsub : D ⊆ flatHull (insert x A) := hDA.1 x hx.1
          have hsub2 : flatHull (insert x A) ⊆ flatHull (A ∪ C) :=
            flatHull_minimal (isFlat_flatHull _)
              (Set.insert_subset hx.2 (Set.Subset.trans Set.subset_union_left (subset_flatHull _)))
          exact hd (hsub2 (hsub hdD))
      rw [hD_emp, hAB_emp, Set.empty_inter]
  · obtain ⟨o, ho, ho_uniq⟩ := hconc.2
    have hoA : o ∈ A := ho A (by simp)
    have hoB : o ∈ B := ho B (by simp)
    have hoC : o ∈ C := ho C (by simp)
    have hod : o ≠ d := fun h => hd (h ▸ subset_flatHull _ (Set.mem_union_left _ hoA))
    refine ⟨line o d, Or.inr ⟨?_, o, ?_, ?_⟩, ?_⟩
    · intro L hL
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
      rcases hL with rfl | rfl | rfl | rfl
      · exact hconc.1 L (by simp)
      · exact hconc.1 L (by simp)
      · exact hconc.1 L (by simp)
      · exact ⟨o, d, hod, rfl⟩
    · intro L hL
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
      rcases hL with rfl | rfl | rfl | rfl
      · exact hoA
      · exact hoB
      · exact hoC
      · exact pair_subset_line o d (by simp)
    · intro x hx
      exact ho_uniq x fun L hL => hx L (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL ⊢
        tauto)
    · ext x
      constructor
      · rintro ⟨hxD, hxAC⟩
        by_cases hxo : x = o
        · subst hxo; exact ⟨⟨hoA, hoB⟩, hoC⟩
        · exfalso
          have hline : line o x = line o d :=
            line_eq_of_mem (pair_subset_line o d (by simp)) hxD (Ne.symm hxo)
          have hd_mem : d ∈ line o x := hline ▸ pair_subset_line o d (by simp)
          exact hd (isFlat_flatHull _ o (subset_flatHull _ (Set.mem_union_left _ hoA)) x hxAC
            hd_mem)
      · rintro ⟨⟨hxA, hxB⟩, hxC⟩
        have hxo : x = o := ho_uniq x fun L hL => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
          rcases hL with rfl | rfl | rfl <;> assumption
        subst hxo
        exact ⟨pair_subset_line x d (by simp), subset_flatHull _ (Set.mem_union_left _ hoA)⟩

/-- **Claim 10.1.3.** Under the hypotheses of Theorem 10.1.1 (with `X` 3-long), there exist a
line `D` and points `d, d' ∈ D \ flatHull (A ∪ C)` such that `line a d ∥ line a' d'`,
`line c d ∥ line c' d'`, and `A, B, C, D` are paraconcurrent. -/
theorem claim_10_1_3 (h3long : IsLong X 3) (hAff : IsAffine X) (hReg : IsRegular X)
    (hrk4 : (4 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A B C : Set X} (hpara : AreParaconcurrent ({A, B, C} : Set (Set X)))
    {a a' b b' c c' : X}
    (ha : a ∈ A \ (B ∪ C)) (ha' : a' ∈ A \ (B ∪ C))
    (hb : b ∈ B \ (A ∪ C)) (hb' : b' ∈ B \ (A ∪ C))
    (hc : c ∈ C \ (A ∪ B)) (hc' : c' ∈ C \ (A ∪ B))
    (hab : IsParallel (line a b) (line a' b'))
    (hbc : IsParallel (line b c) (line b' c')) :
    ∃ D : Set X, ∃ d ∈ D \ flatHull (A ∪ C), ∃ d' ∈ D \ flatHull (A ∪ C),
      IsParallel (line a d) (line a' d') ∧ IsParallel (line c d) (line c' d') ∧
      AreParaconcurrent ({A, B, C, D} : Set (Set X)) := by
  have hA : IsLine A := hpara.isLine (by simp)
  have hB : IsLine B := hpara.isLine (by simp)
  have hC : IsLine C := hpara.isLine (by simp)
  have hAB : A ≠ B := fun h => ha.2 (Or.inl (h ▸ ha.1))
  have hAC : A ≠ C := fun h => ha.2 (Or.inr (h ▸ ha.1))
  have hBC : B ≠ C := fun h => hb.2 (Or.inr (h ▸ hb.1))
  by_cases hBsub : B ⊆ flatHull (A ∪ C)
  · -- Case 2: B ⊆ flatHull (A ∪ C)
    have ⟨hPro, _⟩ := isProregular_and_isWeaklyRegular_of_isRegular hReg
    have ⟨hRank, _⟩ := isRanked_and_hasExchange_of_isProregular hPro
    have h3rk : IsKRanked X 3 := hRank.isKRanked 3
    have hPA : IsProaffine X := isProaffine_of_isAffine hAff
    have h2X : (2 : Cardinal.{u}) < #X := by
      calc (2 : Cardinal.{u}) < 4 := by norm_num
        _ ≤ rank (Set.univ : Set X) := hrk4
        _ ≤ #(Set.univ : Set X) := rank_le_mk _
        _ = #X := Cardinal.mk_univ
    have hPlay : IsPlayfair X :=
      ((playfair_tfae h2X).out 2 1).mp
        (And.intro hAff (And.intro ((isRegular_iff_forall_isKRegular.mp hReg) 3) h3long))
    obtain ⟨D, hparaD, hDinter⟩ := claim_10_1_2 h3long hAff hReg hrk4 hpara hAB
    have hD : IsLine D := hparaD.isLine (by simp)
    -- Pick a point d ∈ D \ flatHull (A ∪ C)
    have hd_ex : ∃ d ∈ D, d ∉ flatHull (A ∪ C) := by
      obtain ⟨d₁, hd₁, d₂, hd₂, hdne⟩ := hD.exists_two_ne
      by_contra hall
      push Not at hall
      have h1 : d₁ ∈ A ∩ B ∩ C := hDinter ▸ ⟨hd₁, hall d₁ hd₁⟩
      have h2 : d₂ ∈ A ∩ B ∩ C := hDinter ▸ ⟨hd₂, hall d₂ hd₂⟩
      exact hAB (hA.eq_of_mem_two hB h1.1.1 h2.1.1 h1.1.2 h2.1.2 hdne)
    obtain ⟨d, hdD, hdAC⟩ := hd_ex
    by_cases hbb' : b = b'
    · subst hbb'
      have hab_eq : line a b = line a' b :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line a' b)
          ⟨b, pair_subset_line a b (by simp), pair_subset_line a' b (by simp)⟩).mp hab
      have hbc_eq : line b c = line b c' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line b c')
          ⟨b, pair_subset_line b c (by simp), pair_subset_line b c' (by simp)⟩).mp hbc
      have haa' : a = a' := by
        by_contra hne
        have hEq : A = line a b :=
          hA.eq_of_mem_two ⟨a, b, fun h => ha.2 (Or.inl (h ▸ hb.1)), rfl⟩
            ha.1 ha'.1 (pair_subset_line a b (by simp))
            (hab_eq ▸ pair_subset_line a' b (by simp)) hne
        exact hb.2 (Or.inl (hEq ▸ pair_subset_line a b (by simp)))
      have hcc' : c = c' := by
        by_contra hne
        have hEq : C = line b c :=
          hC.eq_of_mem_two ⟨b, c, fun h => hb.2 (Or.inr (h ▸ hc.1)), rfl⟩
            hc.1 hc'.1 (pair_subset_line b c (by simp))
            (hbc_eq ▸ pair_subset_line b c' (by simp)) hne
        exact hb.2 (Or.inr (hEq ▸ pair_subset_line b c (by simp)))
      subst haa' hcc'
      exact ⟨D, d, ⟨hdD, hdAC⟩, d, ⟨hdD, hdAC⟩, isParallel_refl _, isParallel_refl _, hparaD⟩
    · -- Non-degenerate subcase b ≠ b'
      have hdB : d ∉ B := fun h => hdAC (hBsub h)
      have hbd : b ≠ d := fun h => hdB (h ▸ hb.1)
      have hb'_not_bd : b' ∉ line b d := fun h => by
        have hEq : B = line b d :=
          hB.eq_of_mem_two ⟨b, d, hbd, rfl⟩ hb.1 hb'.1
            (pair_subset_line b d (by simp)) h hbb'
        exact hdB (hEq ▸ pair_subset_line b d (by simp))
      obtain ⟨L, ⟨hL, hb'L, hL_par⟩, _⟩ :=
        existsUnique_parallel_line_of_isPlayfair hPlay ⟨b, d, hbd, rfl⟩ hb'_not_bd
      have hL_sub : L ⊆ flatHull (insert d B) := by
        have h1 : L ⊆ flatHull (insert b' (line b d)) := hL_par.1 b' hb'L
        have h2 : flatHull (insert b' (line b d)) ⊆ flatHull (insert d B) :=
          flatHull_minimal (isFlat_flatHull _) (Set.insert_subset
            (subset_flatHull _ (Set.mem_insert_of_mem _ hb'.1))
            (isFlat_flatHull _ b (subset_flatHull _ (Set.mem_insert_of_mem _ hb.1))
              d (subset_flatHull _ (Set.mem_insert _ _))))
        exact h1.trans h2
      have hD_sub : D ⊆ flatHull (insert d B) := by
        rcases hparaD with hparD | hconcD
        · exact (hparD.2 D (by simp) B (by simp)).1 d hdD
        · obtain ⟨o, ho, _⟩ := hconcD.2
          have hoB : o ∈ B := ho B (by simp)
          have hoD : o ∈ D := ho D (by simp)
          have hod : o ≠ d := fun h => hdB (h ▸ hoB)
          rw [← hD.line_eq hoD hdD hod]
          exact isFlat_flatHull _ o (subset_flatHull _ (Set.mem_insert_of_mem _ hoB))
            d (subset_flatHull _ (Set.mem_insert _ _))
      have hLD_ne : (L ∩ D).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hpl : IsPlane (flatHull (insert d B)) := isPlane_flatHull_insert hB hdB
        have hrkLD : rank (L ∪ D) ≤ 3 := by
          calc rank (L ∪ D) ≤ rank (flatHull (insert d B)) :=
                rank_mono (Set.union_subset hL_sub hD_sub)
            _ = 3 := hpl.2
        have hLD_par : IsParallel L D :=
          (isParallel_lines_iff h3rk hL hD).mpr ⟨hrkLD, Or.inr hemp⟩
        have hbd_D : IsParallel (line b d) D :=
          isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
            ⟨b, d, hbd, rfl⟩ hL hD hL_par.symm hLD_par
        have hbd_eq_D : line b d = D :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line b d) (isFlat_of_isLine hD)
            ⟨d, pair_subset_line b d (by simp), hdD⟩).mp hbd_D
        have hbD : b ∈ D := hbd_eq_D ▸ pair_subset_line b d (by simp)
        have hbInt : b ∈ A ∩ B ∩ C := hDinter ▸ ⟨hbD, hBsub hb.1⟩
        exact hb.2 (Or.inl hbInt.1.1)
      obtain ⟨d', hd'L, hd'D⟩ := hLD_ne
      have hd'AC : d' ∉ flatHull (A ∪ C) := fun h => by
        have hd'Int : d' ∈ A ∩ B ∩ C := hDinter ▸ ⟨hd'D, h⟩
        have hb'd' : b' ≠ d' := fun heq => hb'.2 (Or.inl (heq ▸ hd'Int.1.1))
        have hLB : L = B := hL.eq_of_mem_two hB hb'L hd'L hb'.1 hd'Int.1.2 hb'd'
        have hB_par : IsParallel B (line b d) := hLB ▸ hL_par
        have hB_eq : B = line b d :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hB) (isFlat_line b d)
            ⟨b, hb.1, pair_subset_line b d (by simp)⟩).mp hB_par
        exact hdB (hB_eq ▸ pair_subset_line b d (by simp))
      have hb'd' : b' ≠ d' := fun h => hd'AC (h ▸ hBsub hb'.1)
      have hL_eq : L = line b' d' := (hL.line_eq hb'L hd'L hb'd').symm
      have hbd_par : IsParallel (line b d) (line b' d') := (hL_eq ▸ hL_par).symm
      -- Show b, b' ∉ flatHull (E ∪ D) for E ∈ {A, C}
      have hb_not_ED : ∀ {E : Set X}, E ∈ ({A, C} : Set (Set X)) →
          ∀ x ∈ B, x ∉ E → x ∉ flatHull (E ∪ D) := by
        intro E hE x hxB hxE hxED
        have hE_mem : E ∈ ({A, B, C, D} : Set (Set X)) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hE ⊢
          tauto
        have hE_line : IsLine E := hparaD.isLine hE_mem
        have hE_sub : E ⊆ flatHull (A ∪ C) := by
          rcases hE with rfl | rfl
          · exact Set.Subset.trans Set.subset_union_left (subset_flatHull _)
          · exact Set.Subset.trans Set.subset_union_right (subset_flatHull _)
        have hED_ne : E ≠ D := fun h => hdAC (hE_sub (h ▸ hdD))
        have hED_rk : rank (flatHull (E ∪ D)) = 3 := by
          rw [rank_flatHull]
          exact hparaD.rank_union_eq_three h3rk hE_mem (by simp) hED_ne
        let I : Set X := flatHull (E ∪ D) ∩ flatHull (A ∪ C)
        have hI_flat : IsFlat I := fun u hu v hv z hz =>
          ⟨isFlat_flatHull _ u hu.1 v hv.1 hz, isFlat_flatHull _ u hu.2 v hv.2 hz⟩
        have hEI : E ⊆ I := fun z hz =>
          ⟨subset_flatHull _ (Set.mem_union_left _ hz), hE_sub hz⟩
        have hEI_ne : E ≠ I := fun h => hxE (h ▸ ⟨hxED, hBsub hxB⟩)
        have hE_rk : rank E = 2 := ((isLine_iff_isFlat_and_rank_eq_two E).mp hE_line).2
        have h2_lt : (2 : Cardinal.{u}) < rank I :=
          lt_of_le_of_ne (hE_rk ▸ rank_mono hEI) fun h =>
            hEI_ne (hRank E I (isFlat_of_isLine hE_line) hI_flat hEI
              (hE_rk.trans h) (by rw [hE_rk]; exact Cardinal.ofNat_lt_aleph0))
        have hI_le : rank I ≤ 3 := hED_rk ▸ rank_mono Set.inter_subset_left
        have hI_rk : rank I = 3 := by
          have h1 : ((2 : ℕ) : Cardinal.{u}) < rank I := by
            simpa only [Nat.cast_ofNat] using h2_lt
          have h2 : rank I ≤ ((2 + 1 : ℕ) : Cardinal.{u}) := by
            simpa only [Nat.reduceAdd, Nat.cast_ofNat] using hI_le
          simpa only [Nat.reduceAdd, Nat.cast_ofNat] using
            cardinal_eq_succ_of_lt_of_le h1 h2
        have hI_eq : I = flatHull (E ∪ D) :=
          hRank I _ hI_flat (isFlat_flatHull _) Set.inter_subset_left
            (hI_rk.trans hED_rk.symm) (by rw [hI_rk]; exact Cardinal.ofNat_lt_aleph0)
        have hd_mem : d ∈ I := hI_eq ▸ subset_flatHull _ (Set.mem_union_right _ hdD)
        exact hdAC hd_mem.2
      have had_par : IsParallel (line a d) (line a' d') :=
        isParallel_line_of_parallel_sides hPA hReg (isFlat_flatHull (A ∪ D))
          (subset_flatHull _ (Set.mem_union_left _ ha.1))
          (subset_flatHull _ (Set.mem_union_right _ hdD))
          (hb_not_ED (by simp) b hb.1 (fun h => hb.2 (Or.inl h)))
          (fun h => hdAC (h ▸ subset_flatHull _ (Set.mem_union_left _ ha.1)))
          (subset_flatHull _ (Set.mem_union_left _ ha'.1))
          (subset_flatHull _ (Set.mem_union_right _ hd'D))
          (hb_not_ED (by simp) b' hb'.1 (fun h => hb'.2 (Or.inl h)))
          (fun h => hd'AC (h ▸ subset_flatHull _ (Set.mem_union_left _ ha'.1)))
          hab hbd_par
      have hcd_par : IsParallel (line c d) (line c' d') :=
        isParallel_line_of_parallel_sides hPA hReg (isFlat_flatHull (C ∪ D))
          (subset_flatHull _ (Set.mem_union_left _ hc.1))
          (subset_flatHull _ (Set.mem_union_right _ hdD))
          (hb_not_ED (by simp) b hb.1 (fun h => hb.2 (Or.inr h)))
          (fun h => hdAC (h ▸ subset_flatHull _ (Set.mem_union_right _ hc.1)))
          (subset_flatHull _ (Set.mem_union_left _ hc'.1))
          (subset_flatHull _ (Set.mem_union_right _ hd'D))
          (hb_not_ED (by simp) b' hb'.1 (fun h => hb'.2 (Or.inr h)))
          (fun h => hd'AC (h ▸ subset_flatHull _ (Set.mem_union_right _ hc'.1)))
          (by rw [line_comm c b, line_comm c' b']; exact hbc) hbd_par
      exact ⟨D, d, ⟨hdD, hdAC⟩, d', ⟨hd'D, hd'AC⟩, had_par, hcd_par, hparaD⟩
  · -- Case 1: ¬ B ⊆ flatHull (A ∪ C)
    have hnot : ∀ x ∈ B \ (A ∪ C), x ∉ flatHull (A ∪ C) := by
      intro x hx hxAC
      rcases hpara with hpar | hconc
      · have h1 : B ⊆ flatHull (insert x A) := (hpar.2 B (by simp) A (by simp)).1 x hx.1
        have h2 : flatHull (insert x A) ⊆ flatHull (A ∪ C) :=
          flatHull_minimal (isFlat_flatHull _)
            (Set.insert_subset hxAC (Set.Subset.trans Set.subset_union_left (subset_flatHull _)))
        exact hBsub (h1.trans h2)
      · obtain ⟨o, ho, _⟩ := hconc.2
        have hoA : o ∈ A := ho A (by simp)
        have hoB : o ∈ B := ho B (by simp)
        have hox : o ≠ x := fun h => hx.2 (Or.inl (h ▸ hoA))
        have hBeq : B = line o x := (hB.line_eq hoB hx.1 hox).symm
        exact hBsub (hBeq ▸ isFlat_flatHull _ o
          (subset_flatHull _ (Set.mem_union_left _ hoA)) x hxAC)
    have hset : ({A, B, C, B} : Set (Set X)) = {A, B, C} := by
      ext L
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    refine ⟨B, b, ⟨hb.1, hnot b hb⟩, b', ⟨hb'.1, hnot b' hb'⟩, hab, ?_, hset ▸ hpara⟩
    rw [line_comm c b, line_comm c' b']
    exact hbc

/-- **Theorem 10.1.1 (Desargues' Theorem for affine liners).** Let `A, B, C` be paraconcurrent
lines in an affine regular liner `X` of rank `≥ 4`, and let `a, a' ∈ A \ (B ∪ C)`,
`b, b' ∈ B \ (A ∪ C)`, `c, c' ∈ C \ (A ∪ B)`. If `line a b ∥ line a' b'` and
`line b c ∥ line b' c'`, then `line a c ∥ line a' c'`. -/
theorem desargues_affine (hAff : IsAffine X) (hReg : IsRegular X)
    (hrk4 : (4 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A B C : Set X} (hpara : AreParaconcurrent ({A, B, C} : Set (Set X)))
    {a a' b b' c c' : X}
    (ha : a ∈ A \ (B ∪ C)) (ha' : a' ∈ A \ (B ∪ C))
    (hb : b ∈ B \ (A ∪ C)) (hb' : b' ∈ B \ (A ∪ C))
    (hc : c ∈ C \ (A ∪ B)) (hc' : c' ∈ C \ (A ∪ B))
    (hab : IsParallel (line a b) (line a' b'))
    (hbc : IsParallel (line b c) (line b' c')) :
    IsParallel (line a c) (line a' c') := by
  have hA : IsLine A := hpara.isLine (by simp)
  have hB : IsLine B := hpara.isLine (by simp)
  have hC : IsLine C := hpara.isLine (by simp)
  have hAB : A ≠ B := fun h => ha.2 (Or.inl (h ▸ ha.1))
  by_cases h3long : IsLong X 3
  · have hPA : IsProaffine X := isProaffine_of_isAffine hAff
    obtain ⟨D, d, hd, d', hd', had, hcd, _⟩ :=
      claim_10_1_3 h3long hAff hReg hrk4 hpara ha ha' hb hb' hc hc' hab hbc
    exact isParallel_line_of_parallel_sides hPA hReg (isFlat_flatHull (A ∪ C))
      (subset_flatHull _ (Set.mem_union_left _ ha.1))
      (subset_flatHull _ (Set.mem_union_right _ hc.1))
      hd.2
      (fun h => ha.2 (Or.inr (h ▸ hc.1)))
      (subset_flatHull _ (Set.mem_union_left _ ha'.1))
      (subset_flatHull _ (Set.mem_union_right _ hc'.1))
      hd'.2
      (fun h => ha'.2 (Or.inr (h ▸ hc'.1)))
      had (by rw [line_comm d c, line_comm d' c']; exact hcd)
  · -- X is not 3-long: every line has exactly 2 points
    have hBal2 : IsKBalanced X 2 := isKBalanced_two_of_isAffine hAff
    have hpair : ∀ u v : X, line u v = {u, v} :=
      line_eq_pair_of_isKBalanced_two_of_not_isLong_three hBal2 h3long
    rcases hpara with hpar | hconc
    · exfalso
      have hdisj : A ∩ B = ∅ := hpar.inter_eq_empty_of_ne (by simp) (by simp) hAB
      exact h3long (isLong_three_of_isKBalanced_two_of_disjoint_isSubparallel
        hBal2 hA.two_le_mk hdisj (hpar.2 A (by simp) B (by simp)).1)
    · obtain ⟨o, ho, _⟩ := hconc.2
      have hoA : o ∈ A := ho A (by simp)
      have hoB : o ∈ B := ho B (by simp)
      have hoC : o ∈ C := ho C (by simp)
      have hoa : o ≠ a := fun h => ha.2 (Or.inl (h ▸ hoB))
      have hoa' : o ≠ a' := fun h => ha'.2 (Or.inl (h ▸ hoB))
      have hoc : o ≠ c := fun h => hc.2 (Or.inl (h ▸ hoA))
      have hoc' : o ≠ c' := fun h => hc'.2 (Or.inl (h ▸ hoA))
      have hA_eq : A = {o, a} := (hA.line_eq hoA ha.1 hoa).symm.trans (hpair o a)
      have hC_eq : C = {o, c} := (hC.line_eq hoC hc.1 hoc).symm.trans (hpair o c)
      have haa' : a' = a := by
        have hmem : a' ∈ ({o, a} : Set X) := hA_eq ▸ ha'.1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        exact hmem.resolve_left hoa'.symm
      have hcc' : c' = c := by
        have hmem : c' ∈ ({o, c} : Set X) := hC_eq ▸ hc'.1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        exact hmem.resolve_left hoc'.symm
      rw [haa', hcc']
      exact isParallel_refl _

end Liner
