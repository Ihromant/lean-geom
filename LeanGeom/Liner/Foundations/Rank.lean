import LeanGeom.Liner.Foundations.Exchange

/-!
# Rank, Dimension, Planes, and Ranked Liners (§2.2–2.3)

Rank (`rank`), dimension (`dim`, `cardPred`, `dimAdd`), planes (`IsPlane`, `IsPlaneLiner`),
coplanar and skew lines (`Coplanar`, `Skew`, `disjoint_of_skew`), ranked and `κ`-ranked liners
(`IsRanked`, `IsKRanked`), and the equivalence `IsKRanked X κ ↔ HasKExchange X κ`.
-/

open Set Cardinal

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-! ## 2.2. The rank and dimension in liners -/

/-- Definition 2.2.1: The rank `‖A‖` of a set `A` is the smallest cardinality of a set `B`
    with `A ⊆ flatHull B`. -/
noncomputable def rank (A : Set X) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ B : Set X, A ⊆ flatHull B ∧ #B = κ}

lemma rank_le_mk_of_subset_flatHull {A B : Set X} (h : A ⊆ flatHull B) :
    rank A ≤ #B :=
  csInf_le (OrderBot.bddBelow _) ⟨B, h, rfl⟩

lemma rank_le_mk (A : Set X) : rank A ≤ #A :=
  rank_le_mk_of_subset_flatHull (subset_flatHull A)

lemma exists_set_mk_eq_rank (A : Set X) :
    ∃ B : Set X, A ⊆ flatHull B ∧ #B = rank A := by
  have hne : {κ : Cardinal.{u} | ∃ B : Set X, A ⊆ flatHull B ∧ #B = κ}.Nonempty :=
    ⟨#A, A, subset_flatHull A, rfl⟩
  exact csInf_mem hne

lemma rank_mono {A B : Set X} (h : A ⊆ B) : rank A ≤ rank B := by
  rcases exists_set_mk_eq_rank B with ⟨C, hBC, hC⟩
  rw [← hC]
  exact rank_le_mk_of_subset_flatHull (h.trans hBC)

lemma rank_flatHull (A : Set X) : rank (flatHull A) = rank A := by
  apply le_antisymm
  · rcases exists_set_mk_eq_rank A with ⟨B, hAB, hB⟩
    rw [← hB]
    exact rank_le_mk_of_subset_flatHull (flatHull_minimal (isFlat_flatHull B) hAB)
  · exact rank_mono (subset_flatHull A)

lemma rank_empty : rank (∅ : Set X) = 0 := by
  apply le_antisymm
  · calc rank (∅ : Set X) ≤ #(∅ : Set X) := rank_le_mk ∅
      _ = 0 := by simp
  · exact bot_le

lemma rank_singleton (x : X) : rank ({x} : Set X) = 1 := by
  apply le_antisymm
  · calc rank ({x} : Set X) ≤ #({x} : Set X) := rank_le_mk {x}
      _ = 1 := Cardinal.mk_singleton x
  · rcases exists_set_mk_eq_rank ({x} : Set X) with ⟨B, hxB, hB⟩
    rw [← hB]
    have hBne : B.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      subst h
      rw [flatHull_empty] at hxB
      exact hxB rfl
    exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr hBne.to_subtype)

lemma rank_ne_zero_of_nonempty {A : Set X} (hA : A.Nonempty) : rank A ≠ 0 := by
  rcases hA with ⟨x, hx⟩
  intro h0
  have h1 : (1 : Cardinal.{u}) ≤ rank A := by
    rw [← rank_singleton x]
    exact rank_mono (singleton_subset_iff.mpr hx)
  rw [h0] at h1
  exact not_le_of_gt zero_lt_one h1

omit [Liner X] in
lemma mk_diff_singleton_lt {S : Set X} {x : X} (hx : x ∈ S) (hfin : S.Finite) :
    #(S \ {x} : Set X) < #S := by
  have hx_not : x ∉ S \ {x} := fun h => h.2 rfl
  have hEq : #S = #(S \ {x} : Set X) + 1 := by
    have := Cardinal.mk_insert hx_not
    rwa [insert_sdiff_singleton, insert_eq_of_mem hx] at this
  have hlt : #(S \ {x} : Set X) < ℵ₀ :=
    Cardinal.lt_aleph0_iff_set_finite.mpr (hfin.subset sdiff_subset)
  rcases Cardinal.lt_aleph0.mp hlt with ⟨k, hk⟩
  rw [hEq, hk]
  exact_mod_cast Nat.lt_succ_self k

omit [Liner X] in
lemma mk_sdiff_singleton_eq {S : Set X} {x : X} {n : ℕ}
    (hx : x ∈ S) (hS : #S = ((n + 1 : ℕ) : Cardinal.{u})) :
    #(S \ {x} : Set X) = (n : Cardinal.{u}) := by
  have hx_not : x ∉ S \ {x} := fun h => h.2 rfl
  have hEq : #S = #(S \ {x} : Set X) + 1 := by
    have := Cardinal.mk_insert hx_not
    rwa [insert_sdiff_singleton, insert_eq_of_mem hx] at this
  have hfin : #(S \ {x} : Set X) < ℵ₀ :=
    lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset sdiff_subset)
      (hS ▸ Cardinal.natCast_lt_aleph0)
  rcases Cardinal.lt_aleph0.mp hfin with ⟨m, hm⟩
  rw [hS, hm] at hEq
  have hmn : n + 1 = m + 1 := by exact_mod_cast hEq
  rw [hm]
  exact_mod_cast (Nat.add_right_cancel hmn).symm

/-- Proposition 2.2.3 (Claim 2.2.4, finite rank case):
    If `X` has the `κ`-Exchange Property and `rank A ≤ κ`, `rank A < ℵ₀`, then there exists
    `A' ⊆ A` with `#A' = rank A` and `A ⊆ flatHull A'`. -/
lemma exists_subset_mk_eq_rank_of_lt_aleph0 {κ : Cardinal.{u}} (hX : HasKExchange X κ)
    {A : Set X} (hA : rank A ≤ κ) (hfin : rank A < ℵ₀) :
    ∃ A' : Set X, A' ⊆ A ∧ #A' = rank A ∧ A ⊆ flatHull A' := by
  classical
  let S : Set ℕ :=
    {n : ℕ | ∃ B : Set X, #B = rank A ∧ A ⊆ flatHull B ∧ #(B \ A : Set X) = n}
  have hSne : S.Nonempty := by
    rcases exists_set_mk_eq_rank A with ⟨B, hAB, hB⟩
    have hBA_lt : #(B \ A : Set X) < ℵ₀ :=
      lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset sdiff_subset) (hB ▸ hfin)
    rcases Cardinal.lt_aleph0.mp hBA_lt with ⟨n, hn⟩
    exact ⟨n, B, hB, hAB, hn⟩
  let n := Nat.find hSne
  rcases Nat.find_spec hSne with ⟨B, hB, hAB, hBA⟩
  refine ⟨B, ?_, hB, hAB⟩
  by_contra hnot
  rw [Set.not_subset] at hnot
  rcases hnot with ⟨b, hbB, hbA⟩
  have hb_diff : b ∈ B \ A := ⟨hbB, hbA⟩
  let B' : Set X := B \ {b}
  have hB_fin : B.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hB ▸ hfin)
  have hB'_lt : #B' < #B := mk_diff_singleton_lt hbB hB_fin
  have hnotA : ¬ A ⊆ flatHull B' := by
    intro hsub
    exact not_lt_of_ge (rank_le_mk_of_subset_flatHull hsub) (hB ▸ hB'_lt)
  rw [Set.not_subset] at hnotA
  rcases hnotA with ⟨a, haA, haB'⟩
  have ha_in : a ∈ flatHull (insert b B') := by
    rw [insert_sdiff_singleton, insert_eq_of_mem hbB]
    exact hAB haA
  have hb_in : b ∈ flatHull (insert a B') :=
    hX B' (lt_of_lt_of_le (hB ▸ hB'_lt) hA) b a ha_in haB'
  let B'' : Set X := insert a B'
  have ha_not_B' : a ∉ B' := fun h => haB' (subset_flatHull B' h)
  have hB''_card : #B'' = rank A := by
    rw [← hB]
    have h1 : #B'' = #B' + 1 := Cardinal.mk_insert ha_not_B'
    have h2 : #B = #B' + 1 := by
      have := Cardinal.mk_insert (fun h => h.2 rfl : b ∉ B')
      rwa [insert_sdiff_singleton, insert_eq_of_mem hbB] at this
    rw [h1, h2]
  have hAB'' : A ⊆ flatHull B'' := by
    refine hAB.trans (flatHull_minimal (isFlat_flatHull B'') ?_)
    intro z hz
    by_cases hzb : z = b
    · exact hzb ▸ hb_in
    · exact subset_flatHull B'' (mem_insert_of_mem a ⟨hz, hzb⟩)
  have hdiff_sub : B'' \ A = (B \ A) \ {b} := by
    ext z
    simp only [B'', B', mem_sdiff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | ⟨hzB, hzb⟩, hzA⟩
      · exact (hzA haA).elim
      · exact ⟨⟨hzB, hzA⟩, hzb⟩
    · rintro ⟨⟨hzB, hzA⟩, hzb⟩
      exact ⟨Or.inr ⟨hzB, hzb⟩, hzA⟩
  have hdiff_lt : #(B'' \ A : Set X) < #(B \ A : Set X) := by
    rw [hdiff_sub]
    exact mk_diff_singleton_lt hb_diff (hB_fin.subset sdiff_subset)
  rw [hBA] at hdiff_lt
  rcases Cardinal.lt_aleph0.mp (lt_trans hdiff_lt Cardinal.natCast_lt_aleph0) with ⟨m, hm⟩
  have hm_lt : m < n := by
    rw [hm] at hdiff_lt
    exact_mod_cast hdiff_lt
  exact Nat.find_min hSne hm_lt ⟨B'', hB''_card, hAB'', hm⟩

/-- Predecessor of a cardinal in `WithBot Cardinal`:
    `0 ↦ ⊥` (`-1`), `n + 1 ↦ n`, `κ ↦ κ` for `κ ≥ ℵ₀`. -/
noncomputable def cardPred (κ : Cardinal.{u}) : WithBot Cardinal.{u} :=
  if _ : κ = 0 then ⊥
  else if hfin : κ < ℵ₀ then
    ↑(((Classical.choose (Cardinal.lt_aleph0.mp hfin) - 1 : ℕ) : Cardinal.{u}))
  else ↑κ

lemma cardPred_nat_succ (n : ℕ) :
    cardPred (((n + 1 : ℕ) : Cardinal.{u})) = ↑(n : Cardinal.{u}) := by
  have hne : (((n + 1 : ℕ) : Cardinal.{u})) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hfin : (((n + 1 : ℕ) : Cardinal.{u})) < ℵ₀ := Cardinal.natCast_lt_aleph0
  have hch : Classical.choose (Cardinal.lt_aleph0.mp hfin) = n + 1 := by
    exact_mod_cast (Classical.choose_spec (Cardinal.lt_aleph0.mp hfin)).symm
  unfold cardPred
  rw [dite_eq_right hne, dite_eq_left hfin, hch, Nat.add_sub_cancel]

lemma cardPred_of_aleph0_le {κ : Cardinal.{u}} (h : ℵ₀ ≤ κ) :
    cardPred κ = ↑κ := by
  have hne : κ ≠ 0 := by
    rintro rfl
    exact not_lt_of_ge h (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 0))
  simp [cardPred, hne, not_lt.mpr h]

lemma cardPred_add {a : Cardinal.{u}} (ha : a ≠ 0) (b : Cardinal.{u}) :
    cardPred (a + b) = cardPred a + ↑b := by
  by_cases ha_fin : a < ℵ₀
  · rcases Cardinal.lt_aleph0.mp ha_fin with ⟨n, rfl⟩
    cases n with
    | zero => exact (ha (by simp)).elim
    | succ k =>
      rw [cardPred_nat_succ k]
      by_cases hb_fin : b < ℵ₀
      · rcases Cardinal.lt_aleph0.mp hb_fin with ⟨m, rfl⟩
        have hEq : ((k + 1 : ℕ) : Cardinal.{u}) + (m : Cardinal.{u}) =
            ((k + m + 1 : ℕ) : Cardinal.{u}) := by
          exact_mod_cast Nat.add_right_comm k 1 m
        rw [hEq, cardPred_nat_succ (k + m), Nat.cast_add, WithBot.coe_add]
      · push Not at hb_fin
        have hsum : ((k + 1 : ℕ) : Cardinal.{u}) + b = b :=
          Cardinal.add_eq_right hb_fin (Cardinal.natCast_lt_aleph0.le.trans hb_fin)
        have hsum' : (k : Cardinal.{u}) + b = b :=
          Cardinal.add_eq_right hb_fin (Cardinal.natCast_lt_aleph0.le.trans hb_fin)
        rw [hsum, cardPred_of_aleph0_le hb_fin, ← WithBot.coe_add, hsum']
  · push Not at ha_fin
    rw [cardPred_of_aleph0_le (ha_fin.trans le_self_add), cardPred_of_aleph0_le ha_fin,
      WithBot.coe_add]

/-- Dimension addition matching the book's convention `(-1) + κ = κ - 1`. -/
noncomputable def dimAdd (d : WithBot Cardinal.{u}) (κ : Cardinal.{u}) : WithBot Cardinal.{u} :=
  match d with
  | ⊥ => cardPred κ
  | (a : Cardinal.{u}) => ↑(a + κ)

lemma cardPred_add_eq_dimAdd (a b : Cardinal.{u}) :
    cardPred (a + b) = dimAdd (cardPred a) b := by
  by_cases ha : a = 0
  · subst ha
    simp [cardPred, dimAdd]
  · rw [cardPred_add ha b]
    have hne : cardPred a ≠ ⊥ := by
      unfold cardPred
      rw [dite_eq_right ha]
      split_ifs <;> exact WithBot.coe_ne_bot
    rcases WithBot.ne_bot_iff_exists.mp hne with ⟨c, hc⟩
    rw [← hc]
    exact (WithBot.coe_add c b).symm

/-- Definition 2.2.2: The dimension `dim A := ‖A‖ - 1` of a subset `A` (with `dim ∅ = ⊥`). -/
noncomputable def dim (A : Set X) : WithBot Cardinal.{u} :=
  cardPred (rank A)

lemma dim_empty : dim (∅ : Set X) = ⊥ := by
  simp [dim, cardPred, rank_empty]

lemma dim_singleton (x : X) : dim ({x} : Set X) = (0 : Cardinal.{u}) := by
  rw [dim, rank_singleton]; exact cardPred_nat_succ 0

/-- Proposition 2.2.3 (Claim 2.2.4 & Claim 2.2.5):
    If `X` has the `κ`-Exchange Property and `rank A ≤ κ`, then there exists `A' ⊆ A`
    with `#A' = rank A` and `A ⊆ flatHull A'`. -/
theorem exists_subset_mk_eq_rank {κ : Cardinal.{u}} (hX : HasKExchange X κ)
    {A : Set X} (hA : rank A ≤ κ) :
    ∃ A' : Set X, A' ⊆ A ∧ #A' = rank A ∧ A ⊆ flatHull A' := by
  by_cases hfin : rank A < ℵ₀
  · exact exists_subset_mk_eq_rank_of_lt_aleph0 hX hA hfin
  · -- Claim 2.2.5: infinite rank case
    classical
    push Not at hfin
    rcases exists_set_mk_eq_rank A with ⟨C, hAC, hC⟩
    have hC_inf : ℵ₀ ≤ #C := hC ▸ hfin
    have : Infinite C := Cardinal.infinite_iff.mpr hC_inf
    let imgF (F : Finset C) : Set X := Subtype.val '' (F : Set C)
    have hF_rank_lt : ∀ F : Finset C, rank (A ∩ flatHull (imgF F)) < ℵ₀ := by
      intro F
      calc rank (A ∩ flatHull (imgF F))
          ≤ rank (flatHull (imgF F)) := rank_mono inter_subset_right
        _ = rank (imgF F) := rank_flatHull _
        _ ≤ #(imgF F) := rank_le_mk _
        _ = #(F : Set C) := Cardinal.mk_image_eq Subtype.val_injective
        _ = (F.card : Cardinal.{u}) := by simp
        _ < ℵ₀ := Cardinal.natCast_lt_aleph0
    have hF_exists : ∀ F : Finset C,
        ∃ B : Set X, B ⊆ A ∩ flatHull (imgF F) ∧
          #B = rank (A ∩ flatHull (imgF F)) ∧
          A ∩ flatHull (imgF F) ⊆ flatHull B := by
      intro F
      exact exists_subset_mk_eq_rank_of_lt_aleph0 hX
        ((rank_mono inter_subset_left).trans hA) (hF_rank_lt F)
    choose B hB_sub hB_card hB_hull using hF_exists
    let A' : Set X := ⋃ F : Finset C, B F
    have hA'_sub : A' ⊆ A := iUnion_subset fun F => (hB_sub F).trans inter_subset_left
    have hAA' : A ⊆ flatHull A' := by
      intro a ha
      have haC : a ∈ flatHull C := hAC ha
      rw [mem_flatHull_iff_exists_finset] at haC
      rcases haC with ⟨G, hGC, haG⟩
      let F : Finset C := G.attach.map
        ⟨fun x => ⟨x.1, hGC x.2⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
      have hFG : imgF F = (G : Set X) := by
        ext z
        constructor
        · rintro ⟨⟨w, _⟩, hw, rfl⟩
          simp only [F, Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
            Subtype.exists] at hw
          rcases hw with ⟨u, hu, hEq⟩
          exact (Subtype.mk.inj hEq) ▸ hu
        · intro hz
          refine ⟨⟨z, hGC hz⟩, ?_, rfl⟩
          simp only [F, Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
            Subtype.exists]
          exact ⟨z, hz, rfl⟩
      have haF : a ∈ A ∩ flatHull (imgF F) := ⟨ha, hFG.symm ▸ haG⟩
      exact flatHull_mono (subset_iUnion B F) (hB_hull F haF)
    refine ⟨A', hA'_sub, le_antisymm ?_ (rank_le_mk_of_subset_flatHull hAA'), hAA'⟩
    calc #A' ≤ Cardinal.sum (fun F : Finset C => #(B F)) := Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : Finset C => (ℵ₀ : Cardinal.{u})) := by
          refine Cardinal.sum_le_sum _ _ fun F => ?_
          rw [hB_card F]
          exact (hF_rank_lt F).le
      _ = #(Finset C) * ℵ₀ := Cardinal.sum_const' (Finset C) ℵ₀
      _ = #C * ℵ₀ := by rw [Cardinal.mk_finset_of_infinite]
      _ = #C := Cardinal.mul_eq_left hC_inf hC_inf Cardinal.aleph0_ne_zero
      _ = rank A := hC

/-- Claim 2.2.8 (finite rank case of Proposition 2.2.7). -/
lemma exists_subsets_mk_eq_rank_union_of_lt_aleph0 {κ : Cardinal.{u}} (hX : HasKExchange X κ)
    {A B : Set X} (hAB : rank (A ∪ B) ≤ κ) (hfin : rank (A ∪ B) < ℵ₀) :
    ∃ A' B' : Set X, A' ⊆ A ∧ B' ⊆ B \ flatHull A ∧
      A ⊆ flatHull A' ∧ B ⊆ flatHull (A' ∪ B') ∧ #(A' ∪ B' : Set X) = rank (A ∪ B) := by
  classical
  let S : Set ℕ :=
    {n : ℕ | ∃ C : Set X, C ⊆ A ∪ B ∧ #C = rank (A ∪ B) ∧
      A ∪ B ⊆ flatHull C ∧ #(C \ A : Set X) = n}
  have hSne : S.Nonempty := by
    rcases exists_subset_mk_eq_rank hX hAB with ⟨C, hCsub, hCcard, hABC⟩
    have hCA_lt : #(C \ A : Set X) < ℵ₀ :=
      lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset sdiff_subset) (hCcard ▸ hfin)
    rcases Cardinal.lt_aleph0.mp hCA_lt with ⟨n, hn⟩
    exact ⟨n, C, hCsub, hCcard, hABC, hn⟩
  let n := Nat.find hSne
  rcases Nat.find_spec hSne with ⟨C, hCsub, hCcard, hABC, hCA⟩
  have hC_fin : C.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hCcard ▸ hfin)
  have hA_sub_hull : A ⊆ flatHull (A ∩ C) := by
    by_contra hnot
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨a, haA, haAC⟩
    let T : Set ℕ := {m : ℕ | ∃ M : Set X, M ⊆ C ∧ A ∩ C ⊆ M ∧ a ∈ flatHull M ∧ #M = m}
    have hTne : T.Nonempty := by
      rcases Cardinal.lt_aleph0.mp (hCcard ▸ hfin) with ⟨m, hm⟩
      exact ⟨m, C, Subset.rfl, inter_subset_right, hABC (Or.inl haA), hm⟩
    let m := Nat.find hTne
    rcases Nat.find_spec hTne with ⟨M, hMC, hACM, haM, hMcard⟩
    have hM_fin : M.Finite := hC_fin.subset hMC
    have hne : A ∩ C ≠ M := fun hEq => haAC (hEq ▸ haM)
    have hssub : A ∩ C ⊂ M := ssubset_iff_subset_ne.mpr ⟨hACM, hne⟩
    rcases exists_of_ssubset hssub with ⟨x, hxM, hxAC⟩
    have hxC : x ∈ C := hMC hxM
    have hxA : x ∉ A := fun hxA => hxAC ⟨hxA, hxC⟩
    let M' : Set X := M \ {x}
    have hM'_lt : #M' < #M := mk_diff_singleton_lt hxM hM_fin
    have haM' : a ∉ flatHull M' := by
      intro haM'
      have hACM' : A ∩ C ⊆ M' := fun z hz => ⟨hACM hz, fun hzx => hxAC (hzx ▸ hz)⟩
      rcases Cardinal.lt_aleph0.mp (lt_trans hM'_lt (hMcard ▸ Cardinal.natCast_lt_aleph0)) with
        ⟨k, hk⟩
      have hk_lt : k < m := by
        rw [hk, hMcard] at hM'_lt
        exact_mod_cast hM'_lt
      exact Nat.find_min hTne hk_lt ⟨M', sdiff_subset.trans hMC, hACM', haM', hk⟩
    have hM'_lt_k : #M' < κ :=
      lt_of_lt_of_le (lt_of_lt_of_le hM'_lt (Cardinal.mk_le_mk_of_subset hMC)) (hCcard ▸ hAB)
    have ha_in : a ∈ flatHull (insert x M') := by
      rwa [insert_sdiff_singleton, insert_eq_of_mem hxM]
    have hx_in : x ∈ flatHull (insert a M') := hX M' hM'_lt_k x a ha_in haM'
    let C' : Set X := insert a (C \ {x})
    have ha_not_C : a ∉ C := fun haC => haAC (subset_flatHull _ ⟨haA, haC⟩)
    have hC'_sub : C' ⊆ A ∪ B := insert_subset (Or.inl haA) (sdiff_subset.trans hCsub)
    have hC'_card : #C' = rank (A ∪ B) := by
      rw [← hCcard]
      have h1 : #C' = #(C \ {x} : Set X) + 1 := Cardinal.mk_insert (fun h => ha_not_C h.1)
      have h2 : #C = #(C \ {x} : Set X) + 1 := by
        have := Cardinal.mk_insert (fun h => h.2 rfl : x ∉ C \ {x})
        rwa [insert_sdiff_singleton, insert_eq_of_mem hxC] at this
      rw [h1, h2]
    have hABC' : A ∪ B ⊆ flatHull C' := by
      refine hABC.trans (flatHull_minimal (isFlat_flatHull C') ?_)
      intro z hz
      by_cases hzx : z = x
      · subst hzx
        exact flatHull_mono (insert_subset_insert (sdiff_subset_sdiff_left hMC)) hx_in
      · exact subset_flatHull C' (mem_insert_of_mem a ⟨hz, hzx⟩)
    have hdiff_eq : C' \ A = (C \ A) \ {x} := by
      ext z
      simp only [C', mem_sdiff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | ⟨hzC, hzx⟩, hzA⟩
        · exact (hzA haA).elim
        · exact ⟨⟨hzC, hzA⟩, hzx⟩
      · rintro ⟨⟨hzC, hzA⟩, hzx⟩
        exact ⟨Or.inr ⟨hzC, hzx⟩, hzA⟩
    have hdiff_lt : #(C' \ A : Set X) < #(C \ A : Set X) := by
      rw [hdiff_eq]
      exact mk_diff_singleton_lt ⟨hxC, hxA⟩ (hC_fin.subset sdiff_subset)
    rw [hCA] at hdiff_lt
    rcases Cardinal.lt_aleph0.mp (lt_trans hdiff_lt Cardinal.natCast_lt_aleph0) with ⟨k, hk⟩
    have hk_lt : k < n := by
      rw [hk] at hdiff_lt
      exact_mod_cast hdiff_lt
    exact Nat.find_min hSne hk_lt ⟨C', hC'_sub, hC'_card, hABC', hk⟩
  let A' : Set X := A ∩ C
  let B' : Set X := C \ flatHull A
  have hB'_sub : B' ⊆ B \ flatHull A := by
    intro z ⟨hzC, hzA⟩
    refine ⟨?_, hzA⟩
    rcases hCsub hzC with hzA' | hzB
    · exact (hzA (subset_flatHull A hzA')).elim
    · exact hzB
  have hC_sub_hull : C ⊆ flatHull (A' ∪ B') := by
    intro z hzC
    by_cases hzA : z ∈ flatHull A
    · exact flatHull_mono subset_union_left (flatHull_minimal (isFlat_flatHull A') hA_sub_hull hzA)
    · exact subset_flatHull _ (Or.inr ⟨hzC, hzA⟩)
  have hB_sub_hull : B ⊆ flatHull (A' ∪ B') :=
    (subset_union_right.trans hABC).trans (flatHull_minimal (isFlat_flatHull _) hC_sub_hull)
  have hAB_sub_hull : A ∪ B ⊆ flatHull (A' ∪ B') :=
    union_subset (hA_sub_hull.trans (flatHull_mono subset_union_left)) hB_sub_hull
  have hcard : #(A' ∪ B' : Set X) = rank (A ∪ B) :=
    le_antisymm
      ((Cardinal.mk_le_mk_of_subset (union_subset inter_subset_right sdiff_subset)).trans hCcard.le)
      (rank_le_mk_of_subset_flatHull hAB_sub_hull)
  exact ⟨A', B', inter_subset_left, hB'_sub, hA_sub_hull, hB_sub_hull, hcard⟩

/-- Proposition 2.2.7 (Claims 2.2.8 & 2.2.9). -/
theorem exists_subsets_mk_eq_rank_union {κ : Cardinal.{u}} (hX : HasKExchange X κ)
    {A B : Set X} (hAB : rank (A ∪ B) ≤ κ) :
    ∃ A' B' : Set X, A' ⊆ A ∧ B' ⊆ B \ flatHull A ∧
      A ⊆ flatHull A' ∧ B ⊆ flatHull (A' ∪ B') ∧ #(A' ∪ B' : Set X) = rank (A ∪ B) := by
  by_cases hfin : rank (A ∪ B) < ℵ₀
  · exact exists_subsets_mk_eq_rank_union_of_lt_aleph0 hX hAB hfin
  · classical
    push Not at hfin
    rcases exists_subset_mk_eq_rank hX hAB with ⟨D, _, hDcard, hABD⟩
    have hD_inf : ℵ₀ ≤ #D := hDcard ▸ hfin
    have : Infinite D := Cardinal.infinite_iff.mpr hD_inf
    let imgF (F : Finset D) : Set X := Subtype.val '' (F : Set D)
    let AF (F : Finset D) : Set X := A ∩ flatHull (imgF F)
    let BF (F : Finset D) : Set X := (B \ flatHull A) ∩ flatHull (imgF F)
    have hF_rank_lt : ∀ F : Finset D, rank (AF F ∪ BF F) < ℵ₀ := by
      intro F
      have hsub : AF F ∪ BF F ⊆ flatHull (imgF F) :=
        union_subset inter_subset_right inter_subset_right
      calc rank (AF F ∪ BF F)
          ≤ rank (flatHull (imgF F)) := rank_mono hsub
        _ = rank (imgF F) := rank_flatHull _
        _ ≤ #(imgF F) := rank_le_mk _
        _ = #(F : Set D) := Cardinal.mk_image_eq Subtype.val_injective
        _ = (F.card : Cardinal.{u}) := by simp
        _ < ℵ₀ := Cardinal.natCast_lt_aleph0
    have hF_exists : ∀ F : Finset D,
        ∃ A' B' : Set X, A' ⊆ AF F ∧ B' ⊆ BF F \ flatHull (AF F) ∧
          AF F ⊆ flatHull A' ∧ BF F ⊆ flatHull (A' ∪ B') ∧
          #(A' ∪ B' : Set X) = rank (AF F ∪ BF F) := by
      intro F
      have hle : rank (AF F ∪ BF F) ≤ κ :=
        (rank_mono (union_subset_union inter_subset_left
          (inter_subset_left.trans sdiff_subset))).trans hAB
      exact exists_subsets_mk_eq_rank_union_of_lt_aleph0 hX hle (hF_rank_lt F)
    choose A'F B'F hA'F_sub hB'F_sub hAF_hull hBF_hull hF_card using hF_exists
    let A' : Set X := ⋃ F : Finset D, A'F F
    let B' : Set X := ⋃ F : Finset D, B'F F
    have hA'_sub : A' ⊆ A := iUnion_subset fun F => (hA'F_sub F).trans inter_subset_left
    have hB'_sub : B' ⊆ B \ flatHull A :=
      iUnion_subset fun F => (hB'F_sub F).trans (sdiff_subset.trans inter_subset_left)
    have hA_hull : A ⊆ flatHull A' := by
      intro a ha
      have haD : a ∈ flatHull D := hABD (Or.inl ha)
      rw [mem_flatHull_iff_exists_finset] at haD
      rcases haD with ⟨G, hGD, haG⟩
      let F : Finset D := G.attach.map
        ⟨fun x => ⟨x.1, hGD x.2⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
      have hFG : imgF F = (G : Set X) := by
        ext z
        constructor
        · rintro ⟨⟨w, _⟩, hw, rfl⟩
          simp only [F, Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
            Subtype.exists] at hw
          rcases hw with ⟨u, hu, hEq⟩
          exact (Subtype.mk.inj hEq) ▸ hu
        · intro hz
          refine ⟨⟨z, hGD hz⟩, ?_, rfl⟩
          simp only [F, Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
            Subtype.exists]
          exact ⟨z, hz, rfl⟩
      exact flatHull_mono (subset_iUnion A'F F) (hAF_hull F ⟨ha, hFG.symm ▸ haG⟩)
    have hB_hull : B ⊆ flatHull (A' ∪ B') := by
      intro b hb
      by_cases hbA : b ∈ flatHull A
      · exact flatHull_mono subset_union_left (flatHull_minimal (isFlat_flatHull A') hA_hull hbA)
      · have hbD : b ∈ flatHull D := hABD (Or.inr hb)
        rw [mem_flatHull_iff_exists_finset] at hbD
        rcases hbD with ⟨G, hGD, hbG⟩
        let F : Finset D := G.attach.map
          ⟨fun x => ⟨x.1, hGD x.2⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
        have hFG : imgF F = (G : Set X) := by
          ext z
          constructor
          · rintro ⟨⟨w, _⟩, hw, rfl⟩
            simp only [F, Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
              Subtype.exists] at hw
            rcases hw with ⟨u, hu, hEq⟩
            exact (Subtype.mk.inj hEq) ▸ hu
          · intro hz
            refine ⟨⟨z, hGD hz⟩, ?_, rfl⟩
            simp only [F, Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
              Subtype.exists]
            exact ⟨z, hz, rfl⟩
        have hbF : b ∈ BF F := ⟨⟨hb, hbA⟩, hFG.symm ▸ hbG⟩
        exact flatHull_mono (union_subset_union (subset_iUnion A'F F) (subset_iUnion B'F F))
          (hBF_hull F hbF)
    have hAB_hull : A ∪ B ⊆ flatHull (A' ∪ B') :=
      union_subset (hA_hull.trans (flatHull_mono subset_union_left)) hB_hull
    refine ⟨A', B', hA'_sub, hB'_sub, hA_hull, hB_hull,
      le_antisymm ?_ (rank_le_mk_of_subset_flatHull hAB_hull)⟩
    have hunion : A' ∪ B' = ⋃ F : Finset D, (A'F F ∪ B'F F) := by
      ext z; simp [A', B', exists_or]
    rw [hunion]
    calc #(⋃ F : Finset D, (A'F F ∪ B'F F) : Set X)
        ≤ Cardinal.sum (fun F : Finset D => #(A'F F ∪ B'F F : Set X)) :=
            Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : Finset D => (ℵ₀ : Cardinal.{u})) := by
          refine Cardinal.sum_le_sum _ _ fun F => ?_
          rw [hF_card F]
          exact (hF_rank_lt F).le
      _ = #(Finset D) * ℵ₀ := Cardinal.sum_const' (Finset D) ℵ₀
      _ = #D * ℵ₀ := by rw [Cardinal.mk_finset_of_infinite]
      _ = #D := Cardinal.mul_eq_left hD_inf hD_inf Cardinal.aleph0_ne_zero
      _ = rank (A ∪ B) := hDcard

/-- Proposition 2.2.10: A subset `S` is a line iff it is a flat of rank 2. -/
theorem isLine_iff_isFlat_and_rank_eq_two (S : Set X) :
    IsLine S ↔ IsFlat S ∧ rank S = 2 := by
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    refine ⟨isFlat_of_isLine ⟨x, y, hxy, rfl⟩, le_antisymm ?_ ?_⟩
    · have hsub : line x y ⊆ flatHull ({x, y} : Set X) := by rw [flatHull_pair]
      calc rank (line x y) ≤ #({x, y} : Set X) := rank_le_mk_of_subset_flatHull hsub
        _ = 2 := by
          rw [Cardinal.mk_insert (show x ∉ ({y} : Set X) from hxy), Cardinal.mk_singleton]
          exact one_add_one_eq_two
    · by_contra hlt
      push Not at hlt
      rcases exists_set_mk_eq_rank (line x y) with ⟨B, hSB, hB⟩
      rw [← hB] at hlt
      have hBsub : B.Subsingleton := by
        rw [← Cardinal.mk_le_one_iff_set_subsingleton]
        have hfin : #B < ℵ₀ :=
          lt_trans hlt (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 2))
        rcases Cardinal.lt_aleph0.mp hfin with ⟨n, hn⟩
        rw [hn] at hlt ⊢
        have hn2 : n < 2 := by exact_mod_cast hlt
        exact_mod_cast Nat.le_of_lt_succ hn2
      have hxB : x ∈ flatHull B := hSB (refl_left x y)
      have hyB : y ∈ flatHull B := hSB (refl_right x y)
      rcases hBsub.eq_empty_or_singleton with rfl | ⟨z, rfl⟩
      · rw [flatHull_empty] at hxB; exact hxB
      · rw [flatHull_singleton] at hxB hyB
        exact hxy (hxB.trans hyB.symm)
  · rintro ⟨hSflat, hSrank⟩
    rcases exists_set_mk_eq_rank S with ⟨B, hSB, hB⟩
    rw [hSrank] at hB
    have hB_pair : ∃ x y : X, x ≠ y ∧ B = {x, y} := by
      rcases Cardinal.mk_eq_two_iff.mp hB with ⟨x, y, hxy, hEq⟩
      refine ⟨x.1, y.1, Subtype.coe_ne_coe.mpr hxy, ?_⟩
      ext z
      constructor
      · intro hz
        have hmem : (⟨z, hz⟩ : B) ∈ ({x, y} : Set B) := by
          rw [hEq]; trivial
        rcases hmem with h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (congrArg Subtype.val h)
      · rintro (rfl | rfl)
        · exact x.2
        · exact y.2
    rcases hB_pair with ⟨x, y, hxy, rfl⟩
    rw [flatHull_pair] at hSB
    have hS_nontriv : ∃ a b : X, a ∈ S ∧ b ∈ S ∧ a ≠ b := by
      by_contra h
      push Not at h
      have hsub : S.Subsingleton := fun a ha b hb => h a b ha hb
      have hle : rank S ≤ 1 :=
        (rank_le_mk S).trans (Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub)
      rw [hSrank] at hle
      exact not_le.mpr (show (1 : Cardinal.{u}) < 2 by exact_mod_cast Nat.one_lt_two) hle
    rcases hS_nontriv with ⟨a, b, ha, hb, hab⟩
    have hab_sub : line a b ⊆ S := hSflat a ha b hb
    have hline_eq : line a b = line x y := line_eq_of_mem (hSB ha) (hSB hb) hab
    have hS_eq : S = line a b := Subset.antisymm (hSB.trans hline_eq.symm.subset) hab_sub
    exact ⟨a, b, hab, hS_eq⟩

/-- Definition 2.2.11: A plane is a flat of rank 3. -/
def IsPlane (P : Set X) : Prop :=
  IsFlat P ∧ rank P = 3

/-- Definition 2.2.11 (liner version): A liner `X` is a plane if `rank univ = 3`. -/
def IsPlaneLiner (X : Type u) [Liner X] : Prop :=
  rank (Set.univ : Set X) = 3

/-- Proposition 2.2.12: For a line `S` and `x ∉ S`, `flatHull (insert x S)` is a plane. -/
theorem isPlane_flatHull_insert {S : Set X} (hS : IsLine S) {x : X} (hx : x ∉ S) :
    IsPlane (flatHull (insert x S)) := by
  refine ⟨isFlat_flatHull _, le_antisymm ?_ ?_⟩
  · rcases hS with ⟨a, b, hab, rfl⟩
    have hsub : flatHull (insert x (line a b)) ⊆ flatHull ({x, a, b} : Set X) := by
      refine flatHull_minimal (isFlat_flatHull _) ?_
      refine insert_subset (subset_flatHull _ (Or.inl rfl)) ?_
      rw [← flatHull_pair]
      exact flatHull_mono (fun z hz => Or.inr hz)
    calc rank (flatHull (insert x (line a b)))
        ≤ #({x, a, b} : Set X) := rank_le_mk_of_subset_flatHull hsub
      _ ≤ 3 := by
        calc #({x, a, b} : Set X) ≤ #({a, b} : Set X) + 1 := Cardinal.mk_insert_le
          _ = 2 + 1 := by
            rw [Cardinal.mk_insert (show a ∉ ({b} : Set X) from hab), Cardinal.mk_singleton,
              one_add_one_eq_two]
          _ = 3 := by exact_mod_cast (rfl : 2 + 1 = 3)
  · have h2 : (2 : Cardinal.{u}) ≤ rank (flatHull (insert x S)) := by
      rw [← (isLine_iff_isFlat_and_rank_eq_two S).mp hS |>.2]
      exact rank_mono ((subset_insert x S).trans (subset_flatHull _))
    by_contra hlt
    push Not at hlt
    have hEq2 : rank (flatHull (insert x S)) = 2 := by
      have hle2 : rank (flatHull (insert x S)) ≤ 2 := by
        have hfin : rank (flatHull (insert x S)) < ℵ₀ :=
          lt_trans hlt (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 3))
        rcases Cardinal.lt_aleph0.mp hfin with ⟨n, hn⟩
        rw [hn] at hlt ⊢
        have hn3 : n < 3 := by exact_mod_cast hlt
        exact_mod_cast Nat.le_of_lt_succ hn3
      exact le_antisymm hle2 h2
    have hPline : IsLine (flatHull (insert x S)) :=
      (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_flatHull _, hEq2⟩
    rcases hS with ⟨a, b, hab, rfl⟩
    rcases hPline with ⟨u, v, _, hEq⟩
    have ha : a ∈ line u v := hEq ▸ subset_flatHull _ (mem_insert_of_mem x (refl_left a b))
    have hb : b ∈ line u v := hEq ▸ subset_flatHull _ (mem_insert_of_mem x (refl_right a b))
    have hline : line a b = line u v := line_eq_of_mem ha hb hab
    exact hx (hline.symm ▸ hEq ▸ subset_flatHull _ (mem_insert x _))

/-- Definition 2.2.13: Coplanar and skew lines. -/
def Coplanar (S T : Set X) : Prop :=
  IsLine S ∧ IsLine T ∧ rank (S ∪ T) ≤ 3

def Skew (S T : Set X) : Prop :=
  IsLine S ∧ IsLine T ∧ rank (S ∪ T) = 4

/-- Exercise 2.2.14: Any two skew lines are disjoint. -/
theorem disjoint_of_skew {S T : Set X} (h : Skew S T) : Disjoint S T := by
  rcases h with ⟨⟨a, b, _, rfl⟩, ⟨c, d, _, rfl⟩, hrank⟩
  rw [Set.disjoint_left]
  intro x hxS hxT
  have hS : ∃ s, line a b = line x s := by
    by_cases hxa : x = a
    · exact ⟨b, hxa ▸ rfl⟩
    · exact ⟨a, (line_eq_of_mem hxS (refl_left a b) hxa).symm⟩
  have hT : ∃ t, line c d = line x t := by
    by_cases hxc : x = c
    · exact ⟨d, hxc ▸ rfl⟩
    · exact ⟨c, (line_eq_of_mem hxT (refl_left c d) hxc).symm⟩
  rcases hS with ⟨s, hs⟩
  rcases hT with ⟨t, ht⟩
  have hsub : line a b ∪ line c d ⊆ flatHull ({x, s, t} : Set X) := by
    rw [hs, ht, ← flatHull_pair x s, ← flatHull_pair x t]
    exact union_subset
      (flatHull_mono (by rintro z (rfl | rfl) <;> simp))
      (flatHull_mono (by rintro z (rfl | rfl) <;> simp))
  have hle : rank (line a b ∪ line c d) ≤ 3 := by
    calc rank (line a b ∪ line c d) ≤ #({x, s, t} : Set X) := rank_le_mk_of_subset_flatHull hsub
      _ ≤ #({s, t} : Set X) + 1 := Cardinal.mk_insert_le
      _ ≤ (#({t} : Set X) + 1) + 1 := add_le_add Cardinal.mk_insert_le le_rfl
      _ = 3 := by
        rw [Cardinal.mk_singleton, one_add_one_eq_two]
        exact_mod_cast (rfl : 2 + 1 = 3)
  rw [hrank] at hle
  exact not_le.mpr (show (3 : Cardinal.{u}) < 4 by exact_mod_cast Nat.lt_succ_self 3) hle

/-! ## 2.3. Ranked liners -/

/-- Definition 2.3.1: A liner is ranked if
    any two nested flats of the same finite rank are equal. -/
def IsRanked (X : Type u) [Liner X] : Prop :=
  ∀ A B : Set X, IsFlat A → IsFlat B → A ⊆ B → rank A = rank B → rank A < ℵ₀ → A = B

/-- Definition 2.3.3: A liner is `κ`-ranked if any two nested flats of the same finite rank `≤ κ`
    are equal. -/
def IsKRanked (X : Type u) [Liner X] (κ : Cardinal.{u}) : Prop :=
  ∀ A B : Set X, IsFlat A → IsFlat B → A ⊆ B → rank A = rank B → rank A < ℵ₀ → rank A ≤ κ → A = B

lemma isKRanked_mono {κ₁ κ₂ : Cardinal.{u}} (h : κ₁ ≤ κ₂) (hX : IsKRanked X κ₂) :
    IsKRanked X κ₁ :=
  fun A B hA hB hAB hEq hfin hle => hX A B hA hB hAB hEq hfin (hle.trans h)

lemma cardinal_le_nat_of_lt_succ {c : Cardinal.{u}} {k : ℕ}
    (h : c < ((k + 1 : ℕ) : Cardinal.{u})) : c ≤ (k : Cardinal.{u}) := by
  have hfin : c < ℵ₀ := lt_trans h Cardinal.natCast_lt_aleph0
  rcases Cardinal.lt_aleph0.mp hfin with ⟨n, rfl⟩
  have hn : n < k + 1 := by exact_mod_cast h
  exact_mod_cast Nat.le_of_lt_succ hn

lemma cardinal_add_one_le_of_lt {a b : Cardinal.{u}} (hfin : a < ℵ₀) (h : a < b) :
    a + 1 ≤ b := by
  rcases Cardinal.lt_aleph0.mp hfin with ⟨n, rfl⟩
  by_cases hbfin : b < ℵ₀
  · rcases Cardinal.lt_aleph0.mp hbfin with ⟨m, rfl⟩
    have hnm : n < m := by exact_mod_cast h
    exact_mod_cast Nat.succ_le_of_lt hnm
  · push Not at hbfin
    have h1 : (n : Cardinal.{u}) + 1 < ℵ₀ := by
      exact_mod_cast Cardinal.natCast_lt_aleph0 (n := n + 1)
    exact h1.le.trans hbfin

/-- Theorem 2.3.5 (Finite case): For `n : ℕ`, `IsKRanked X n ↔ HasKExchange X n`. -/
theorem isKRanked_iff_hasKExchange_nat (n : ℕ) :
    IsKRanked X (n : Cardinal.{u}) ↔ HasKExchange X (n : Cardinal.{u}) := by
  induction n with
  | zero =>
    constructor
    · intro _ A hA
      exact absurd hA (not_lt_of_ge bot_le)
    · intro _ A B hA hB _ hEq _ hle
      have hA0 : rank A = 0 := le_antisymm hle bot_le
      have hB0 : rank B = 0 := hEq.symm.trans hA0
      have eq_empty : ∀ C : Set X, rank C = 0 → C = ∅ := by
        intro C hC
        rcases exists_set_mk_eq_rank C with ⟨D, hCD, hD⟩
        rw [hC, Cardinal.mk_eq_zero_iff] at hD
        have : D = ∅ := Set.isEmpty_coe_sort.mp hD
        rw [this, flatHull_empty] at hCD
        exact subset_empty_iff.mp hCD
      rw [eq_empty A hA0, eq_empty B hB0]
  | succ k ih =>
    constructor
    · intro hR A hA x y hy hyA
      have hRk : IsKRanked X (k : Cardinal.{u}) :=
        isKRanked_mono (by exact_mod_cast Nat.le_succ k) hR
      have hA_le : rank A ≤ k :=
        (rank_le_mk A).trans (cardinal_le_nat_of_lt_succ hA)
      have hA_fin : rank A < ℵ₀ := lt_of_le_of_lt hA_le Cardinal.natCast_lt_aleph0
      have hAx_le_succ : rank (insert x A) ≤ rank A + 1 := by
        rcases exists_set_mk_eq_rank A with ⟨B, hAB, hB⟩
        have hsub : insert x A ⊆ flatHull (insert x B) :=
          insert_subset (subset_flatHull _ (mem_insert x B))
            (hAB.trans (flatHull_mono (subset_insert x B)))
        calc rank (insert x A) ≤ #(insert x B : Set X) := rank_le_mk_of_subset_flatHull hsub
          _ ≤ #B + 1 := Cardinal.mk_insert_le
          _ = rank A + 1 := by rw [hB]
      have hAy_le_succ : rank (insert y A) ≤ rank A + 1 := by
        rcases exists_set_mk_eq_rank A with ⟨B, hAB, hB⟩
        have hsub : insert y A ⊆ flatHull (insert y B) :=
          insert_subset (subset_flatHull _ (mem_insert y B))
            (hAB.trans (flatHull_mono (subset_insert y B)))
        calc rank (insert y A) ≤ #(insert y B : Set X) := rank_le_mk_of_subset_flatHull hsub
          _ ≤ #B + 1 := Cardinal.mk_insert_le
          _ = rank A + 1 := by rw [hB]
      have hAx_le : rank (insert x A) ≤ ((k + 1 : ℕ) : Cardinal.{u}) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact hAx_le_succ.trans (add_le_add hA_le le_rfl)
      have hAy_le : rank (insert y A) ≤ rank (insert x A) := by
        rw [← rank_flatHull (insert y A), ← rank_flatHull (insert x A)]
        exact rank_mono (flatHull_minimal (isFlat_flatHull _)
          (insert_subset hy ((subset_insert x A).trans (subset_flatHull _))))
      have hA_lt_Ay : rank A < rank (insert y A) := by
        apply lt_of_le_of_ne (rank_mono (subset_insert y A))
        intro hEq
        have hflatEq : flatHull A = flatHull (insert y A) :=
          hRk (flatHull A) (flatHull (insert y A)) (isFlat_flatHull _) (isFlat_flatHull _)
            (flatHull_mono (subset_insert y A))
            (by rw [rank_flatHull, rank_flatHull, hEq])
            (by rw [rank_flatHull]; exact hA_fin)
            (by rw [rank_flatHull]; exact hA_le)
        exact hyA (hflatEq ▸ subset_flatHull _ (mem_insert y A))
      have hA_lt_Ax : rank A < rank (insert x A) := lt_of_lt_of_le hA_lt_Ay hAy_le
      have hEq_rank : rank (insert y A) = rank (insert x A) := by
        have h1 : rank (insert y A) = rank A + 1 :=
          le_antisymm hAy_le_succ (cardinal_add_one_le_of_lt hA_fin hA_lt_Ay)
        have h2 : rank (insert x A) = rank A + 1 :=
          le_antisymm hAx_le_succ (cardinal_add_one_le_of_lt hA_fin hA_lt_Ax)
        exact h1.trans h2.symm
      have hflatEq : flatHull (insert y A) = flatHull (insert x A) :=
        hR (flatHull (insert y A)) (flatHull (insert x A))
          (isFlat_flatHull _) (isFlat_flatHull _)
          (flatHull_minimal (isFlat_flatHull _)
            (insert_subset hy ((subset_insert x A).trans (subset_flatHull _))))
          (by rw [rank_flatHull, rank_flatHull, hEq_rank])
          (by rw [rank_flatHull, hEq_rank]; exact lt_of_le_of_lt hAx_le Cardinal.natCast_lt_aleph0)
          (by rw [rank_flatHull, hEq_rank]; exact hAx_le)
      exact hflatEq ▸ subset_flatHull _ (mem_insert x A)
    · intro hE A B hA hB hAB hEq hfin hle
      by_cases hlt : rank A ≤ k
      · exact (ih.mpr (hasKExchange_mono (by exact_mod_cast Nat.le_succ k) hE))
          A B hA hB hAB hEq hfin hlt
      · push Not at hlt
        have hArank : rank A = ((k + 1 : ℕ) : Cardinal.{u}) :=
          le_antisymm hle (by
            simpa [Nat.cast_add, Nat.cast_one] using
              cardinal_add_one_le_of_lt Cardinal.natCast_lt_aleph0 hlt)
        by_contra hne
        have hssub : A ⊂ B := ssubset_iff_subset_ne.mpr ⟨hAB, hne⟩
        rcases exists_of_ssubset hssub with ⟨b, hbB, hbA⟩
        have hAb_rank : rank (insert b A) = ((k + 1 : ℕ) : Cardinal.{u}) :=
          le_antisymm ((rank_mono (insert_subset hbB hAB)).trans (hEq.symm.trans hArank).le)
            (hArank ▸ rank_mono (subset_insert b A))
        rcases exists_subset_mk_eq_rank hE hAb_rank.le with ⟨C, hCsub, hCcard, hAbC⟩
        have hbC : b ∈ C := by
          by_contra hbC
          have hCA : C ⊆ A := fun z hz => by
            rcases hCsub hz with rfl | hzA
            · exact (hbC hz).elim
            · exact hzA
          exact hbA (flatHull_minimal hA hCA (hAbC (mem_insert b A)))
        let C' : Set X := C \ {b}
        have hC_fin : C.Finite :=
          Cardinal.lt_aleph0_iff_set_finite.mp
            (by rw [hCcard, hAb_rank]; exact Cardinal.natCast_lt_aleph0)
        have hC'_lt : #C' < ((k + 1 : ℕ) : Cardinal.{u}) := by
          rw [← hAb_rank, ← hCcard]
          exact mk_diff_singleton_lt hbC hC_fin
        have hnotA : ¬ A ⊆ flatHull C' := by
          intro hsub
          exact not_lt_of_ge (rank_le_mk_of_subset_flatHull hsub) (hArank.symm ▸ hC'_lt)
        rw [Set.not_subset] at hnotA
        rcases hnotA with ⟨a, haA, haC'⟩
        have ha_in : a ∈ flatHull (insert b C') := by
          rw [insert_sdiff_singleton, insert_eq_of_mem hbC]
          exact hAbC (mem_insert_of_mem b haA)
        have hb_in : b ∈ flatHull (insert a C') := hE C' hC'_lt b a ha_in haC'
        have hC'_sub_A : C' ⊆ A := fun z ⟨hzC, hzb⟩ => by
          rcases hCsub hzC with rfl | hzA
          · exact (hzb rfl).elim
          · exact hzA
        exact hbA (flatHull_minimal hA (insert_subset haA hC'_sub_A) hb_in)

/-- Theorem 2.3.5: For any cardinal `κ`, `IsKRanked X κ ↔ HasKExchange X κ`. -/
theorem isKRanked_iff_hasKExchange (κ : Cardinal.{u}) :
    IsKRanked X κ ↔ HasKExchange X κ := by
  by_cases hfin : κ < ℵ₀
  · rcases Cardinal.lt_aleph0.mp hfin with ⟨n, rfl⟩
    exact isKRanked_iff_hasKExchange_nat n
  · push Not at hfin
    constructor
    · intro hR
      have hEx : HasExchange X := by
        rw [hasExchange_iff_forall_nat_kExchange]
        intro n
        exact (isKRanked_iff_hasKExchange_nat n).mp
          (isKRanked_mono (Cardinal.natCast_lt_aleph0.le.trans hfin) hR)
      exact hasKExchange_of_hasExchange hEx κ
    · intro hE A B hA hB hAB hEq hAfin _
      rcases Cardinal.lt_aleph0.mp hAfin with ⟨n, hn⟩
      have hEn : HasKExchange X (n : Cardinal.{u}) :=
        hasKExchange_mono (Cardinal.natCast_lt_aleph0.le.trans hfin) hE
      exact (isKRanked_iff_hasKExchange_nat n).mpr hEn A B hA hB hAB hEq hAfin hn.le

/-- Exercise 2.3.4: Every liner is 2-ranked. -/
theorem isKRanked_two : IsKRanked X 2 :=
  (isKRanked_iff_hasKExchange 2).mpr hasKExchange_two

/-- Corollary 2.3.6: A liner is ranked iff it has the Exchange Property. -/
theorem isRanked_iff_hasExchange : IsRanked X ↔ HasExchange X := by
  constructor
  · intro hR
    rw [hasExchange_iff_forall_nat_kExchange]
    intro n
    exact (isKRanked_iff_hasKExchange_nat n).mp
      (fun A B hA hB hAB hEq hfin _ => hR A B hA hB hAB hEq hfin)
  · intro hE A B hA hB hAB hEq hfin
    exact (isKRanked_iff_hasKExchange ℵ₀).mpr (hasKExchange_of_hasExchange hE ℵ₀)
      A B hA hB hAB hEq hfin hfin.le

/-- Proposition 2.3.7 (1): In a 3-ranked liner, `P` is a plane iff `P = flatHull {x, y, z}`
    for some `x ≠ y` and `z ∉ line x y`. -/
theorem isPlane_iff_exists_triple (h3 : IsKRanked X 3) (P : Set X) :
    IsPlane P ↔ ∃ x y z : X, x ≠ y ∧ z ∉ line x y ∧ P = flatHull ({x, y, z} : Set X) := by
  constructor
  · rintro ⟨hPflat, hPrank⟩
    have hE : HasKExchange X 3 := (isKRanked_iff_hasKExchange 3).mp h3
    rcases exists_subset_mk_eq_rank hE hPrank.le with ⟨B, hBP, hBcard, hPB⟩
    rw [hPrank] at hBcard
    have hBne : B.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      subst h
      simp at hBcard
    rcases hBne with ⟨x, hxB⟩
    have hB1 : #(B \ {x} : Set X) = 2 :=
      mk_sdiff_singleton_eq hxB (by simpa using hBcard)
    have hB1ne : (B \ {x}).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h] at hB1
      simp at hB1
    rcases hB1ne with ⟨y, hyB, hyx⟩
    have hB2 : #((B \ {x}) \ {y} : Set X) = 1 :=
      mk_sdiff_singleton_eq ⟨hyB, hyx⟩ (by simpa using hB1)
    have hB2ne : ((B \ {x}) \ {y}).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h] at hB2
      simp at hB2
    rcases hB2ne with ⟨z, ⟨hzB, hzx⟩, hzy⟩
    have hB3 : #(((B \ {x}) \ {y}) \ {z} : Set X) = 0 :=
      mk_sdiff_singleton_eq ⟨⟨hzB, hzx⟩, hzy⟩ (by simpa using hB2)
    have hB3empty : ((B \ {x}) \ {y}) \ {z} = ∅ :=
      Set.isEmpty_coe_sort.mp (Cardinal.mk_eq_zero_iff.mp hB3)
    have hBeq : B = {x, y, z} := by
      ext w
      constructor
      · intro hwB
        by_contra hw
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hw
        have : w ∈ ((B \ {x}) \ {y}) \ {z} := ⟨⟨⟨hwB, hw.1⟩, hw.2.1⟩, hw.2.2⟩
        rw [hB3empty] at this
        exact this
      · rintro (rfl | rfl | rfl) <;> assumption
    have hPeq : P = flatHull ({x, y, z} : Set X) := by
      rw [← hBeq]
      exact Subset.antisymm hPB (flatHull_minimal hPflat hBP)
    refine ⟨x, y, z, Ne.symm hyx, ?_, hPeq⟩
    intro hzxy
    have hsub : ({x, y, z} : Set X) ⊆ line x y := by
      rintro w (rfl | rfl | rfl)
      · exact refl_left w y
      · exact refl_right x w
      · exact hzxy
    have hPle : rank P ≤ 2 := by
      rw [hPeq]
      have h1 : flatHull ({x, y, z} : Set X) ⊆ flatHull ({x, y} : Set X) :=
        flatHull_minimal (isFlat_flatHull _) (by rwa [flatHull_pair])
      calc rank (flatHull ({x, y, z} : Set X))
          ≤ rank (flatHull ({x, y} : Set X)) := rank_mono h1
        _ = rank ({x, y} : Set X) := rank_flatHull _
        _ ≤ #({x, y} : Set X) := rank_le_mk _
        _ ≤ 2 := by
          calc #({x, y} : Set X) ≤ #({y} : Set X) + 1 := Cardinal.mk_insert_le
            _ = 1 + 1 := by rw [Cardinal.mk_singleton]
            _ = 2 := one_add_one_eq_two
    rw [hPrank] at hPle
    exact not_le.mpr (show (2 : Cardinal.{u}) < 3 by exact_mod_cast Nat.lt_succ_self 2) hPle
  · rintro ⟨x, y, z, hxy, hzxy, rfl⟩
    have hQ : IsPlane (flatHull (insert z (line x y))) :=
      isPlane_flatHull_insert ⟨x, y, hxy, rfl⟩ hzxy
    have hEq : flatHull (insert z (line x y)) = flatHull ({x, y, z} : Set X) := by
      rw [← flatHull_pair x y, flatHull_insert_flatHull]
      congr 1; ext w; simp [or_comm, or_left_comm]
    rwa [hEq] at hQ

/-- Proposition 2.3.7 (2): In a 3-ranked liner, any plane is the flat hull of any 3 non-collinear
    points in it. -/
theorem plane_eq_flatHull_triple (h3 : IsKRanked X 3) {P : Set X} (hP : IsPlane P)
    {x y z : X} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) (hz : z ∈ P) (hzxy : z ∉ line x y) :
    P = flatHull ({x, y, z} : Set X) := by
  have hL : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
  have hQ : IsPlane (flatHull (insert z (line x y))) := isPlane_flatHull_insert hL hzxy
  have hEq_hull : flatHull (insert z (line x y)) = flatHull ({x, y, z} : Set X) := by
    rw [← flatHull_pair x y, flatHull_insert_flatHull]
    congr 1; ext w; simp [or_comm, or_left_comm]
  rw [hEq_hull] at hQ
  have hsub : flatHull ({x, y, z} : Set X) ⊆ P :=
    flatHull_minimal hP.1 (by intro w hw; rcases hw with rfl | rfl | rfl <;> assumption)
  exact (h3 _ P hQ.1 hP.1 hsub (hQ.2.trans hP.2.symm)
    (by rw [hQ.2]; exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 3)) hQ.2.le).symm

/-- Exercise 2.3.8: A liner is 3-ranked iff every plane is the flat hull of any 3
    non-collinear points in it. -/
theorem isKRanked_three_iff_planes :
    IsKRanked X 3 ↔
      ∀ P : Set X, IsPlane P → ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ z ∈ P, z ∉ line x y →
        P = flatHull ({x, y, z} : Set X) := by
  constructor
  · exact fun h3 _ hP _ hx _ hy hxy _ hz hzxy =>
      plane_eq_flatHull_triple h3 hP hx hy hxy hz hzxy
  · intro hplanes A B hA hB hAB hEq hfin hle
    by_cases hle2 : rank A ≤ 2
    · exact isKRanked_two A B hA hB hAB hEq hfin hle2
    · push Not at hle2
      have hA3 : rank A = 3 :=
        le_antisymm hle (by
          have h := cardinal_add_one_le_of_lt
            (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 2)) hle2
          have h21 : (2 : Cardinal.{u}) + 1 = 3 := by exact_mod_cast (rfl : 2 + 1 = 3)
          rwa [h21] at h)
      have hB3 : rank B = 3 := hEq.symm.trans hA3
      have hxy : ∃ x ∈ A, ∃ y ∈ A, x ≠ y := by
        by_contra h
        push Not at h
        have hsub : A.Subsingleton := fun a ha b hb => h a ha b hb
        have hle1 : rank A ≤ 1 :=
          (rank_le_mk A).trans (Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub)
        rw [hA3] at hle1
        exact not_le.mpr
          (show (1 : Cardinal.{u}) < 3 by exact_mod_cast (by decide : 1 < 3)) hle1
      rcases hxy with ⟨x, hxA, y, hyA, hxy⟩
      have hz : ∃ z ∈ A, z ∉ line x y := by
        by_contra h
        push Not at h
        have hsub : A ⊆ flatHull ({x, y} : Set X) := by
          rw [flatHull_pair]
          exact fun z hz => h z hz
        have hle2' : rank A ≤ 2 := by
          calc rank A ≤ #({x, y} : Set X) := rank_le_mk_of_subset_flatHull hsub
            _ ≤ #({y} : Set X) + 1 := Cardinal.mk_insert_le
            _ = 2 := by rw [Cardinal.mk_singleton, one_add_one_eq_two]
        rw [hA3] at hle2'
        exact not_le.mpr (show (2 : Cardinal.{u}) < 3 by exact_mod_cast Nat.lt_succ_self 2) hle2'
      rcases hz with ⟨z, hzA, hzxy⟩
      have hAeq := hplanes A ⟨hA, hA3⟩ x hxA y hyA hxy z hzA hzxy
      have hBeq := hplanes B ⟨hB, hB3⟩ x (hAB hxA) y (hAB hyA) hxy z (hAB hzA) hzxy
      exact hAeq.trans hBeq.symm

lemma LinerEquiv.rank_image {Y : Type u} [Liner Y] (e : LinerEquiv X Y) (A : Set X) :
    rank (e '' A) = rank A := by
  unfold rank; congr 1; ext κ; simp only [mem_ofPred_eq]
  rw [e.exists_set]
  simp only [← image_flatHull e, Set.image_subset_image_iff e.injective,
    Cardinal.mk_image_eq (f := e) e.injective]

lemma LinerEquiv.isPlane_image_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) (P : Set X) :
    IsPlane (e '' P) ↔ IsPlane P := by
  simp only [IsPlane, e.isFlat_image_iff, e.rank_image]
end Liner
