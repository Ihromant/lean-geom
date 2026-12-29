import LeanGeom.Liner.ProjectiveAutomorphisms.FiniteAut
import LeanGeom.Liner.Completion
import LeanGeom.Liner.Desargues
import LeanGeom.Liner.Pappian

/-!
# Automorphisms of Finite Desarguesian Proaffine Spaces (§25.8)

Formalization of Chapter 25, Section 25.8:
- `stabAut` (`Aut(Y, B)`) and `stabProj` (`Proj(Y, B)`)
- `card_proj_stabilizer_flat_finite_pappian`
- `card_aut_stabilizer_flat_finite_pappian`
- `card_aut_finite_desarguesian_proaffine` (Thm 25.8.1)
-/

namespace Liner

open scoped Cardinal

section ProaffineAut

variable {Y : Type u} [Liner Y]

/-- The subgroup `Aut(Y, B)` of automorphisms of `Y` stabilizing a subset `B ⊆ Y` (§25.8). -/
def stabAut (B : Set Y) : Subgroup (LinerEquiv Y Y) where
  carrier := {A | A '' B = B}
  one_mem' := Set.image_id B
  mul_mem' {A C} hA hC := by
    change (A ∘ C) '' B = B
    rw [Set.image_comp, hC, hA]
  inv_mem' {A} hA := by
    change A.symm '' B = B
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hA] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      rwa [A.symm_apply_apply]
    · intro hx
      exact ⟨A x, hA ▸ ⟨x, hx, rfl⟩, A.symm_apply_apply x⟩

/-- The subgroup `Proj(Y, B) = Proj(Y) ∩ Aut(Y, B)` (§25.8). -/
def stabProj (hPS : IsProjectiveSpace Y) (B : Set Y) : Subgroup (LinerEquiv Y Y) :=
  projSubgroup hPS ⊓ stabAut B

/-- Helper: Ordered `k`-tuples of independent points in `Y` whose first `b` entries lie in `B`. -/
private abbrev StabIndepTuple (Y : Type u) [Liner Y] (B : Set Y) (b k : ℕ) :=
  {f : Fin k → Y // Function.Injective f ∧ IsIndependent (Set.range f) ∧
    ∀ i : Fin k, i.val < b → f i ∈ B}

/-- Helper: A flat spanned by an independent `k`-tuple has rank `k`. -/
private lemma rank_flatHull_range_stab (hPS : IsProjectiveSpace Y) {B : Set Y} {b k : ℕ}
    (t : StabIndepTuple Y B b k) :
    rank (flatHull (Set.range t.1)) = (k : Cardinal.{u}) := by
  rw [rank_flatHull]
  have hEx := hasKExchange_of_hasExchange hPS.hasExchange (rank (Set.range t.1))
  have hmax : IsMaximalRelIndependent ∅ (Set.range t.1) (Set.range t.1) :=
    ⟨Set.Subset.rfl, (isIndependent_iff_relIndependent_empty _).mp t.2.2.1,
      fun _ h1 h2 _ => Set.Subset.antisymm h1 h2⟩
  have hmk := mk_eq_rank_of_isMaximalIndependent hEx hmax
  have : Fintype (Set.range t.1) := Fintype.ofEquiv (Fin k) (Equiv.ofInjective t.1 t.2.1)
  rw [← hmk, Cardinal.mk_fintype, Fintype.card_congr (Equiv.ofInjective t.1 t.2.1).symm,
    Fintype.card_fin]

/-- Helper: Cardinality of a flat of rank `k` in a finite projective space of order `l`. -/
private lemma natCard_flat_of_hasProjectiveOrder' [Finite Y] (hPS : IsProjectiveSpace Y)
    {l k : ℕ} (hOrd : HasProjectiveOrder Y l) {F : Set Y} (hF : IsFlat F)
    (hrk : rank F = (k : Cardinal.{u})) :
    Nat.card F = ∑ i ∈ Finset.range k, l ^ i := by
  have hOrdF : HasProjectiveOrder F l := ⟨hPS.isProjective.subliner hF, hOrd.2.subliner_two hF⟩
  have hrkF : rank (Set.univ : Set F) = (k : Cardinal.{u}) := by
    rw [rank_univ_subliner_of_isFlat hF (hasKExchange_of_hasExchange hPS.hasExchange _), hrk]
  have := Fintype.ofFinite F
  have hmk := (mk_eq_geom_sum_of_hasProjectiveOrder hOrdF hrkF).1
  rw [Cardinal.mk_fintype, ← Nat.card_eq_fintype_card] at hmk
  exact_mod_cast hmk

/-- Helper: Cardinality of `StabIndepTuple Y B b k` for `k ≤ b`. -/
private lemma natCard_stabIndepTuple_le [Finite Y] (hPS : IsProjectiveSpace Y) {l : ℕ}
    (hOrd : HasProjectiveOrder Y l) {B : Set Y} (hB : IsFlat B) (b k : ℕ) (hkb : k ≤ b) :
    Nat.card (StabIndepTuple Y B b k) =
      ∏ i ∈ Finset.range k, (Nat.card B - ∑ j ∈ Finset.range i, l ^ j) := by
  induction k with
  | zero =>
    rw [Finset.prod_range_zero]
    have : Unique (StabIndepTuple Y B b 0) :=
      { default := ⟨Fin.elim0, fun i => i.elim0, fun _ ⟨i, _⟩ => i.elim0, fun i => i.elim0⟩
        uniq := fun t => Subtype.ext (funext fun i => i.elim0) }
    exact Nat.card_unique
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih (Nat.le_of_succ_le hkb)]
    let e : StabIndepTuple Y B b (k + 1) ≃
        Σ t : StabIndepTuple Y B b k, {x : B // x.1 ∉ flatHull (Set.range t.1)} :=
      { toFun := fun f =>
          let t : StabIndepTuple Y B b k :=
            ⟨Fin.init f.1,
              fun i j h => Fin.castSucc_injective k (f.2.1 h),
              (isIndependent_iff_relIndependent_empty _).mpr
                (isRelIndependent_subset ((isIndependent_iff_relIndependent_empty _).mp f.2.2.1)
                  (fun _ ⟨i, hi⟩ => ⟨i.castSucc, hi⟩)),
              fun i hi => f.2.2.2 i.castSucc hi⟩
          ⟨t, ⟨⟨f.1 (Fin.last k), f.2.2.2 (Fin.last k) hkb⟩, fun hmem => by
            have hsub : Set.range (Fin.init f.1) ⊆ Set.range f.1 \ {f.1 (Fin.last k)} := by
              rintro x ⟨i, rfl⟩
              exact ⟨⟨i.castSucc, rfl⟩, fun h => Fin.castSucc_ne_last i (f.2.1 h)⟩
            exact f.2.2.1 (f.1 (Fin.last k)) ⟨Fin.last k, rfl⟩ (flatHull_mono hsub hmem)⟩⟩
        invFun := fun ⟨t, x⟩ =>
          ⟨Fin.snoc t.1 x.1.1,
            by
              intro i j
              refine Fin.lastCases ?_ (fun i' => ?_) i <;>
                refine Fin.lastCases ?_ (fun j' => ?_) j <;>
                intro h
              · rfl
              · exfalso
                simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
                exact x.2 (subset_flatHull _ ⟨j', h.symm⟩)
              · exfalso
                simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
                exact x.2 (subset_flatHull _ ⟨i', h⟩)
              · simp only [Fin.snoc_castSucc] at h
                exact congrArg Fin.castSucc (t.2.1 h),
            by
              have hrange : Set.range (Fin.snoc t.1 x.1.1) = insert x.1.1 (Set.range t.1) := by
                ext y
                simp only [Set.mem_range, Set.mem_insert_iff]
                constructor
                · rintro ⟨i, rfl⟩
                  refine Fin.lastCases (Or.inl (Fin.snoc_last _ _)) (fun j => Or.inr ?_) i
                  exact ⟨j, by simp⟩
                · rintro (rfl | ⟨j, rfl⟩)
                  · exact ⟨Fin.last k, Fin.snoc_last _ _⟩
                  · exact ⟨j.castSucc, Fin.snoc_castSucc _ _ _⟩
              rw [hrange, isIndependent_iff_relIndependent_empty]
              exact isRelIndependent_insert
                ((isIndependent_iff_relIndependent_empty _).mp t.2.2.1)
                (hPS.isRanked.isKRanked _)
                (by rw [Set.empty_union]; exact x.2),
            fun i hi => by
              refine Fin.lastCases ?_ (fun j => ?_) i
              · rw [Fin.snoc_last]; exact x.1.2
              · rw [Fin.snoc_castSucc]; exact t.2.2.2 j (Nat.lt_of_lt_of_le j.isLt
                (Nat.le_of_succ_le hkb))⟩
        left_inv := fun f => Subtype.ext (Fin.snoc_init_self f.1)
        right_inv := fun ⟨t, x⟩ => by
          ext i
          · simp
          · simp }
    have := Fintype.ofFinite B
    have : Fintype (StabIndepTuple Y B b k) := Fintype.ofFinite _
    have : ∀ t : StabIndepTuple Y B b k, Fintype {x : B // x.1 ∉ flatHull (Set.range t.1)} :=
      fun _ => Fintype.ofFinite _
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
    have hfib : ∀ t : StabIndepTuple Y B b k,
        Fintype.card {x : B // x.1 ∉ flatHull (Set.range t.1)} =
          Nat.card B - ∑ j ∈ Finset.range k, l ^ j := by
      intro t
      classical
      have hsubB : flatHull (Set.range t.1) ⊆ B :=
        flatHull_minimal hB (by rintro _ ⟨i, rfl⟩; exact t.2.2.2 i (Nat.lt_of_lt_of_le i.isLt
        (Nat.le_of_succ_le hkb)))
      have hcard_F : Nat.card (flatHull (Set.range t.1)) = ∑ j ∈ Finset.range k, l ^ j :=
        natCard_flat_of_hasProjectiveOrder' hPS hOrd (isFlat_flatHull _)
          (rank_flatHull_range_stab hPS t)
      let eF : {x : B // x.1 ∈ flatHull (Set.range t.1)} ≃ flatHull (Set.range t.1) :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hsubB y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_congr eF, hcard_F]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Helper: Cardinality of `StabIndepTuple Y B b k` for `b ≤ k`. -/
private lemma natCard_stabIndepTuple_ge [Finite Y] (hPS : IsProjectiveSpace Y) {l : ℕ}
    (hOrd : HasProjectiveOrder Y l) {B : Set Y} (hB : IsFlat B) (b k : ℕ) (hbk : b ≤ k) :
    Nat.card (StabIndepTuple Y B b k) =
      (∏ i ∈ Finset.range b, (Nat.card B - ∑ j ∈ Finset.range i, l ^ j)) *
      (∏ i ∈ Finset.Ico b k, (Nat.card Y - ∑ j ∈ Finset.range i, l ^ j)) := by
  induction k, hbk using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.prod_empty, mul_one]
    exact natCard_stabIndepTuple_le hPS hOrd hB b b le_rfl
  | succ k hbk ih =>
    rw [Finset.prod_Ico_succ_top hbk, ← mul_assoc, ← ih]
    let e : StabIndepTuple Y B b (k + 1) ≃
        Σ t : StabIndepTuple Y B b k, {x : Y // x ∉ flatHull (Set.range t.1)} :=
      { toFun := fun f =>
          let t : StabIndepTuple Y B b k :=
            ⟨Fin.init f.1,
              fun i j h => Fin.castSucc_injective k (f.2.1 h),
              (isIndependent_iff_relIndependent_empty _).mpr
                (isRelIndependent_subset ((isIndependent_iff_relIndependent_empty _).mp f.2.2.1)
                  (fun _ ⟨i, hi⟩ => ⟨i.castSucc, hi⟩)),
              fun i hi => f.2.2.2 i.castSucc hi⟩
          ⟨t, ⟨f.1 (Fin.last k), fun hmem => by
            have hsub : Set.range (Fin.init f.1) ⊆ Set.range f.1 \ {f.1 (Fin.last k)} := by
              rintro x ⟨i, rfl⟩
              exact ⟨⟨i.castSucc, rfl⟩, fun h => Fin.castSucc_ne_last i (f.2.1 h)⟩
            exact f.2.2.1 (f.1 (Fin.last k)) ⟨Fin.last k, rfl⟩ (flatHull_mono hsub hmem)⟩⟩
        invFun := fun ⟨t, x⟩ =>
          ⟨Fin.snoc t.1 x.1,
            by
              intro i j
              refine Fin.lastCases ?_ (fun i' => ?_) i <;>
                refine Fin.lastCases ?_ (fun j' => ?_) j <;>
                intro h
              · rfl
              · exfalso
                simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
                exact x.2 (subset_flatHull _ ⟨j', h.symm⟩)
              · exfalso
                simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
                exact x.2 (subset_flatHull _ ⟨i', h⟩)
              · simp only [Fin.snoc_castSucc] at h
                exact congrArg Fin.castSucc (t.2.1 h),
            by
              have hrange : Set.range (Fin.snoc t.1 x.1) = insert x.1 (Set.range t.1) := by
                ext y
                simp only [Set.mem_range, Set.mem_insert_iff]
                constructor
                · rintro ⟨i, rfl⟩
                  refine Fin.lastCases (Or.inl (Fin.snoc_last _ _)) (fun j => Or.inr ?_) i
                  exact ⟨j, by simp⟩
                · rintro (rfl | ⟨j, rfl⟩)
                  · exact ⟨Fin.last k, Fin.snoc_last _ _⟩
                  · exact ⟨j.castSucc, Fin.snoc_castSucc _ _ _⟩
              rw [hrange, isIndependent_iff_relIndependent_empty]
              exact isRelIndependent_insert
                ((isIndependent_iff_relIndependent_empty _).mp t.2.2.1)
                (hPS.isRanked.isKRanked _)
                (by rw [Set.empty_union]; exact x.2),
            fun i => by
              refine Fin.lastCases ?_ (fun j => ?_) i
              · intro hi; exfalso; simp only [Fin.val_last] at hi; omega
              · intro hi; rw [Fin.snoc_castSucc]; exact t.2.2.2 j hi⟩
        left_inv := fun f => Subtype.ext (Fin.snoc_init_self f.1)
        right_inv := fun ⟨t, x⟩ => by
          ext i
          · simp
          · simp }
    have := Fintype.ofFinite Y
    have : Fintype (StabIndepTuple Y B b k) := Fintype.ofFinite _
    have : ∀ t : StabIndepTuple Y B b k, Fintype {x : Y // x ∉ flatHull (Set.range t.1)} :=
      fun _ => Fintype.ofFinite _
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
    have hfib : ∀ t : StabIndepTuple Y B b k,
        Fintype.card {x : Y // x ∉ flatHull (Set.range t.1)} =
          Nat.card Y - ∑ j ∈ Finset.range k, l ^ j := by
      intro t
      classical
      have hcard_F : Nat.card (flatHull (Set.range t.1)) = ∑ j ∈ Finset.range k, l ^ j :=
        natCard_flat_of_hasProjectiveOrder' hPS hOrd (isFlat_flatHull _)
          (rank_flatHull_range_stab hPS t)
      rw [Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        hcard_F]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Helper: Existence of a projective reper `r₀` adapted to a proper flat `B ⊊ Set.univ`, with
`r₀.dom ∩ B` maximal independent in `B` and `r₀.origin ∉ B`. -/
private lemma exists_adapted_projectiveReper (hPS : IsProjectiveSpace Y) {B : Set Y}
    (hB : IsFlat B) (hBne : B ≠ Set.univ) :
    ∃ r₀ : ProjectiveReper Y,
      IsMaximalRelIndependent ∅ B (r₀.dom ∩ B) ∧ r₀.origin ∉ B := by
  obtain ⟨M_B, _, hM_B⟩ := exists_maximal_relIndependent (∅ : Set Y) B
    (Set.empty_subset _) (fun _ h => h.elim)
  obtain ⟨M', _, hM'⟩ := exists_maximal_relIndependent M_B Set.univ
    (Set.empty_subset _) (fun _ h => h.elim)
  have hEx := hasKExchange_of_hasExchange hPS.hasExchange
  have hspan_B : flatHull M_B = B :=
    Set.Subset.antisymm (flatHull_minimal hB hM_B.1)
      (by
        have h := subset_flatHull_union_of_isMaximalRelIndependent (hEx _) hM_B
        rwa [Set.empty_union] at h)
  have hM'_disj : Disjoint M' B := by
    rw [← hspan_B]
    exact disjoint_flatHull_of_isRelIndependent hM'.2.1
  have hM'_ne : M'.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hsub := subset_flatHull_union_of_isMaximalRelIndependent (hEx _) hM'
    rw [h, Set.union_empty, hspan_B] at hsub
    exact hBne (Set.eq_univ_of_univ_subset hsub)
  obtain ⟨o, ho⟩ := hM'_ne
  have hind_all : IsRelIndependent ∅ (M_B ∪ M') :=
    isRelIndependent_union hM_B.2.1 (by rw [Set.empty_union]; exact hM'.2.1) (hEx _)
  have hspan_all : flatHull (M_B ∪ M') = Set.univ :=
    Set.eq_univ_of_univ_subset (subset_flatHull_union_of_isMaximalRelIndependent (hEx _) hM')
  have hmax_all : IsMaximalRelIndependent ∅ Set.univ (M_B ∪ M') := by
    refine ⟨Set.subset_univ _, hind_all, fun J hsub _ hJ => ?_⟩
    ext x
    constructor
    · exact fun hx => hsub hx
    · intro hxJ
      by_contra hx
      have hsub' : M_B ∪ M' ⊆ J \ {x} := fun z hz => ⟨hsub hz, fun h => hx (h ▸ hz)⟩
      exact hJ x hxJ
        (by rw [Set.empty_union]; exact flatHull_mono hsub' (hspan_all ▸ Set.mem_univ x))
  have hinter_eq : (M_B ∪ M') ∩ B = M_B := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union]
    constructor
    · rintro ⟨hx | hx, hxB⟩
      · exact hx
      · exact absurd hxB (Set.disjoint_left.mp hM'_disj hx)
    · intro hx; exact ⟨Or.inl hx, hM_B.1 hx⟩
  classical
  refine ⟨{
    dom := M_B ∪ M'
    hdom := hmax_all
    origin := o
    horigin := Or.inr ho
    toFun := fun x =>
      if hxo : x.1 = o then o
      else Classical.choose (hPS.isLong_three.exists_third_point (Ne.symm hxo))
    map_origin := dite_eq_left rfl
    map_mem := fun x hxo => by
      rw [dite_eq_right hxo]
      have hspec := Classical.choose_spec (hPS.isLong_three.exists_third_point (Ne.symm hxo))
      exact ⟨hspec.1, hspec.2.1, hspec.2.2⟩ },
    hinter_eq ▸ hM_B, Set.disjoint_left.mp hM'_disj ho⟩

/-- Helper: Ordered reper tuples adapted to a flat `B` of rank `b` in a space of rank `d + 1`. -/
private abbrev StabReperTuple (Y : Type u) [Liner Y] (B : Set Y) (b d : ℕ) :=
  Σ t : StabIndepTuple Y B b (d + 1),
    ∀ i : Fin d, {y : Y // y ∈ line (t.1 (Fin.last d)) (t.1 i.castSucc) ∧
      y ≠ t.1 (Fin.last d) ∧ y ≠ t.1 i.castSucc}

/-- Cardinality of `Proj(Y, B)` for a proper flat `B` of rank `b` in a finite Pappian projective
space `Y` of rank `r` (§25.8). -/
theorem card_proj_stabilizer_flat_finite_pappian [Finite Y] (hPS : IsProjectiveSpace Y)
    (hPap : IsPappian Y) {B : Set Y} (hB : IsFlat B) (hBne : B ≠ Set.univ)
    {r b : ℕ} (hrank : rank (Set.univ : Set Y) = (r : Cardinal.{u}))
    (hrankB : rank B = (b : Cardinal.{u})) :
    let l := Nat.card (FiniteProscalar Y)
    (l - 1) * Nat.card (stabProj hPS B) =
      (∏ k ∈ Finset.range b, (l ^ b - l ^ k)) *
      (∏ k ∈ Finset.Ico b r, (l ^ r - l ^ k)) := by
  obtain ⟨hfinF, h2l, hOrd⟩ := finite_proscalar_and_hasProjectiveOrder hPS hPap
  set l := Nat.card (FiniteProscalar Y)
  have h3r : 3 ≤ r := by
    have h := hPS.three_le_rank
    rw [hrank] at h
    exact_mod_cast h
  have hbr : b < r := by
    have hle : (b : Cardinal.{u}) ≤ (r : Cardinal.{u}) := by
      rw [← hrankB, ← hrank]; exact rank_mono (Set.subset_univ B)
    have hle' : b ≤ r := by exact_mod_cast hle
    have hne : b ≠ r := by
      intro heq
      apply hBne
      apply hPS.isRanked B Set.univ hB isFlat_univ (Set.subset_univ B)
      · rw [hrankB, hrank, heq]
      · rw [hrankB]; exact Cardinal.natCast_lt_aleph0
    omega
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, r = d + 1 := ⟨r - 1, by omega⟩
  have hbd : b ≤ d := by omega
  obtain ⟨r₀, hr₀_B, hr₀_orig⟩ := exists_adapted_projectiveReper hPS hB hBne
  have hspan_B : flatHull (r₀.dom ∩ B) = B :=
    Set.Subset.antisymm (flatHull_minimal hB Set.inter_subset_right)
      (by
        have h := subset_flatHull_union_of_isMaximalRelIndependent
          (hasKExchange_of_hasExchange hPS.hasExchange _) hr₀_B
        rwa [Set.empty_union] at h)
  have := Fintype.ofFinite r₀.dom
  have := Fintype.ofFinite (r₀.dom ∩ B : Set Y)
  have := Fintype.ofFinite (r₀.dom \ B : Set Y)
  have hr₀_card : Nat.card r₀.dom = d + 1 := by
    have hmk := mk_eq_rank_of_isMaximalIndependent
      (hasKExchange_of_hasExchange hPS.hasExchange _) r₀.hdom
    rw [hrank, Cardinal.mk_fintype, ← Nat.card_eq_fintype_card] at hmk
    exact_mod_cast hmk
  have hr₀B_card : Nat.card (r₀.dom ∩ B : Set Y) = b := by
    have hmk := mk_eq_rank_of_isMaximalIndependent
      (hasKExchange_of_hasExchange hPS.hasExchange _) hr₀_B
    rw [hrankB, Cardinal.mk_fintype, ← Nat.card_eq_fintype_card] at hmk
    exact_mod_cast hmk
  have hr₀diff_card : Nat.card (r₀.dom \ B : Set Y) = d + 1 - b := by
    classical
    let e_split : r₀.dom ≃ (r₀.dom ∩ B : Set Y) ⊕ (r₀.dom \ B : Set Y) :=
      { toFun := fun x =>
          if hx : x.1 ∈ B then Sum.inl ⟨x.1, x.2, hx⟩ else Sum.inr ⟨x.1, x.2, hx⟩
        invFun := fun s => match s with
          | Sum.inl x => ⟨x.1, x.2.1⟩
          | Sum.inr x => ⟨x.1, x.2.1⟩
        left_inv := fun x => by by_cases hx : x.1 ∈ B <;> simp [hx]
        right_inv := fun s => by
          cases s with
          | inl x => simp [x.2.2]
          | inr x => simp [x.2.2] }
    have hsum : Nat.card r₀.dom =
      Nat.card (r₀.dom ∩ B : Set Y) + Nat.card (r₀.dom \ B : Set Y) := by
      rw [Nat.card_congr e_split, Nat.card_eq_fintype_card, Fintype.card_sum,
        ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    omega
  -- Enumerate `r₀.dom` so that indices `< b` are in `r₀.dom ∩ B` and `Fin.last d` is `r₀.origin`
  have eB : Fin b ≃ (r₀.dom ∩ B : Set Y) :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hr₀B_card])).symm
  have eDiff_raw : Fin (d + 1 - b) ≃ (r₀.dom \ B : Set Y) :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hr₀diff_card])).symm
  let o_diff : (r₀.dom \ B : Set Y) := ⟨r₀.origin, r₀.horigin, hr₀_orig⟩
  let last_diff : Fin (d + 1 - b) := ⟨d - b, by omega⟩
  let eDiff : Fin (d + 1 - b) ≃ (r₀.dom \ B : Set Y) :=
    (Equiv.swap last_diff (eDiff_raw.symm o_diff)).trans eDiff_raw
  have heDiff_last : eDiff last_diff = o_diff := by
    simp only [eDiff, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]
  let e_fin : Fin (d + 1) ≃ Fin b ⊕ Fin (d + 1 - b) :=
    (finCongr (by omega : d + 1 = b + (d + 1 - b))).trans finSumFinEquiv.symm
  let e_split : (r₀.dom ∩ B : Set Y) ⊕ (r₀.dom \ B : Set Y) ≃ r₀.dom :=
    { toFun := fun s => match s with
        | Sum.inl x => ⟨x.1, x.2.1⟩
        | Sum.inr x => ⟨x.1, x.2.1⟩
      invFun := fun x => by
        classical exact if hx : x.1 ∈ B then Sum.inl ⟨x.1, x.2, hx⟩ else Sum.inr ⟨x.1, x.2, hx⟩
      left_inv := fun s => by
        classical
        cases s with
        | inl x => simp [x.2.2]
        | inr x => simp [x.2.2]
      right_inv := fun x => by
        classical
        by_cases hx : x.1 ∈ B <;> simp [hx] }
  let e₀ : Fin (d + 1) ≃ r₀.dom := (e_fin.trans (Equiv.sumCongr eB eDiff)).trans e_split
  let o₀ : r₀.dom := ⟨r₀.origin, r₀.horigin⟩
  have he₀_last : e₀ (Fin.last d) = o₀ := by
    have h1 : e_fin (Fin.last d) = Sum.inr last_diff := by
      apply finSumFinEquiv.injective
      simp only [e_fin, Equiv.trans_apply, Equiv.apply_symm_apply]
      ext
      simp [last_diff]
      omega
    change e_split (Equiv.sumCongr eB eDiff (e_fin (Fin.last d))) = o₀
    rw [h1]
    simp only [Equiv.sumCongr_apply, Sum.map_inr, heDiff_last]
    rfl
  have he₀_memB : ∀ i : Fin (d + 1), i.val < b → (e₀ i).1 ∈ B := fun i hi => by
    have h1 : e_fin i = Sum.inl ⟨i.val, hi⟩ := by
      apply finSumFinEquiv.injective
      simp only [e_fin, Equiv.trans_apply, Equiv.apply_symm_apply]
      ext
      simp
    change (e_split (Equiv.sumCongr eB eDiff (e_fin i))).1 ∈ B
    rw [h1]
    exact (eB ⟨i.val, hi⟩).2.2
  have he₀_castSucc_ne : ∀ i : Fin d, (e₀ i.castSucc).1 ≠ r₀.origin := fun i h => by
    have h1 : e₀ i.castSucc = e₀ (Fin.last d) := (Subtype.ext h).trans he₀_last.symm
    exact Fin.castSucc_ne_last i (e₀.injective h1)
  -- Bijection `stabProj hPS B ≃ StabReperTuple Y B b d`
  let toTuple : stabProj hPS B → StabReperTuple Y B b d := fun A =>
    let t : StabIndepTuple Y B b (d + 1) :=
      ⟨fun i => A.1 (e₀ i).1,
        fun i j h => e₀.injective (Subtype.ext (A.1.injective h)),
        by
          have hrange : Set.range (fun i => A.1 (e₀ i).1) = A.1 '' r₀.dom := by
            ext y
            simp only [Set.mem_range, Set.mem_image]
            constructor
            · rintro ⟨i, rfl⟩; exact ⟨(e₀ i).1, (e₀ i).2, rfl⟩
            · rintro ⟨x, hx, rfl⟩
              exact ⟨e₀.symm ⟨x, hx⟩, by rw [e₀.apply_symm_apply]⟩
          rw [hrange]
          rintro y ⟨x, hx, rfl⟩ hmem
          have heq : (A.1 '' r₀.dom) \ {A.1 x} = A.1 '' (r₀.dom \ {x}) := by
            ext z
            simp only [Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
            constructor
            · rintro ⟨⟨w, hw, rfl⟩, hne⟩
              exact ⟨w, ⟨hw, fun h => hne (congrArg A.1 h)⟩, rfl⟩
            · rintro ⟨w, ⟨hw, hne⟩, rfl⟩
              exact ⟨⟨w, hw, rfl⟩, fun h => hne (A.1.injective h)⟩
          rw [heq, ← image_flatHull A.1] at hmem
          obtain ⟨w, hw, hAw⟩ := hmem
          have hwx : w = x := A.1.injective hAw
          subst hwx
          exact r₀.hdom.2.1 w hx (by rwa [Set.empty_union]),
        fun i hi => by
          have hAB : A.1 '' B = B := A.2.2
          exact hAB.subset ⟨(e₀ i).1, he₀_memB i hi, rfl⟩⟩
    ⟨t, fun i =>
      let hrm := r₀.map_mem (e₀ i.castSucc) (he₀_castSucc_ne i)
      ⟨A.1 (r₀.toFun (e₀ i.castSucc)),
        by
          have h1 : A.1 (r₀.toFun (e₀ i.castSucc)) ∈ line (A.1 r₀.origin) (A.1 (e₀ i.castSucc).1) :=
            A.1.mem_line_iff.mpr hrm.1
          change A.1 (r₀.toFun (e₀ i.castSucc)) ∈
            line (A.1 (e₀ (Fin.last d)).1) (A.1 (e₀ i.castSucc).1)
          rwa [he₀_last],
        fun h => hrm.2.1 (A.1.injective (h.trans (by
          change A.1 (e₀ (Fin.last d)).1 = A.1 r₀.origin
          rw [he₀_last]))),
        fun h => hrm.2.2 (A.1.injective h)⟩⟩
  have hbij : Function.Bijective toTuple := by
    constructor
    · intro A C hAC
      have hdom_eq : ∀ x ∈ r₀.dom, A.1 x = C.1 x := fun x hx => by
        have h1 : (toTuple A).1.1 (e₀.symm ⟨x, hx⟩) = (toTuple C).1.1 (e₀.symm ⟨x, hx⟩) :=
          congrFun (congrArg (fun p : StabReperTuple Y B b d => p.1.1) hAC) (e₀.symm ⟨x, hx⟩)
        simpa only [toTuple, e₀.apply_symm_apply] using h1
      have hrng_eq : ∀ x ∈ r₀.rng, A.1 x = C.1 x := by
        rintro _ ⟨e, rfl⟩
        by_cases heo : e = o₀
        · rw [heo, r₀.map_origin]; exact hdom_eq r₀.origin r₀.horigin
        · have hi_ne : e₀.symm e ≠ Fin.last d := fun h =>
            heo (by rw [← e₀.apply_symm_apply e, h, he₀_last])
          let i : Fin d := ⟨(e₀.symm e).val, by
            have := (e₀.symm e).isLt
            have hne : (e₀.symm e).val ≠ d := fun hv => hi_ne (Fin.ext hv)
            omega⟩
          have he_eq : e = e₀ i.castSucc := by
            have : i.castSucc = e₀.symm e := Fin.ext rfl
            rw [this, e₀.apply_symm_apply]
          rw [he_eq]
          exact congrArg (fun p : StabReperTuple Y B b d => (p.2 i).1) hAC
      have hfix : ∀ x ∈ r₀.dom ∪ r₀.rng, (C.1⁻¹ * A.1) x = x := fun x hx => by
        change C.1.symm (A.1 x) = x
        rcases hx with hx | hx
        · rw [hdom_eq x hx, C.1.symm_apply_apply]
        · rw [hrng_eq x hx, C.1.symm_apply_apply]
      have hproj : IsProjectivity (C.1⁻¹ * A.1) := (projSubgroup hPS).mul_mem
        ((projSubgroup hPS).inv_mem C.2.1) A.2.1
      have hone := (eq_one_iff_fix_reper_of_isProjectivity hPS hPap r₀ hproj).mpr hfix
      apply Subtype.ext
      exact (eq_of_inv_mul_eq_one hone).symm
    · rintro ⟨t, y⟩
      have ht_max : IsMaximalRelIndependent ∅ (Set.univ : Set Y) (Set.range t.1) := by
        refine ⟨Set.subset_univ _, (isIndependent_iff_relIndependent_empty _).mp t.2.2.1, ?_⟩
        intro J hsub _ hJ
        have hfh_univ : flatHull (Set.range t.1) = Set.univ := by
          apply hPS.isRanked _ _ (isFlat_flatHull _) isFlat_univ (Set.subset_univ _)
          · rw [rank_flatHull_range_stab hPS t, hrank]
          · rw [rank_flatHull_range_stab hPS t]; exact Cardinal.natCast_lt_aleph0
        ext x
        constructor
        · exact fun hx => hsub hx
        · intro hxJ
          by_contra hx
          have hsub' : Set.range t.1 ⊆ J \ {x} := fun z hz => ⟨hsub hz, fun h => hx (h ▸ hz)⟩
          have hmem : x ∈ flatHull (∅ ∪ (J \ {x})) := by
            rw [Set.empty_union]
            exact flatHull_mono hsub' (hfh_univ ▸ Set.mem_univ x)
          exact hJ x hxJ hmem
      let te : Fin (d + 1) ≃ Set.range t.1 := Equiv.ofBijective
        (fun i => ⟨t.1 i, i, rfl⟩)
        ⟨fun i j h => t.2.1 (congrArg Subtype.val h), fun ⟨_, i, rfl⟩ => ⟨i, rfl⟩⟩
      let r' : ProjectiveReper Y :=
        { dom := Set.range t.1
          hdom := ht_max
          origin := t.1 (Fin.last d)
          horigin := ⟨Fin.last d, rfl⟩
          toFun := fun z =>
            if h : (te.symm z).val < d then (y ⟨(te.symm z).val, h⟩).1
            else t.1 (Fin.last d)
          map_origin := by
            have hlast : te.symm ⟨t.1 (Fin.last d), ⟨Fin.last d, rfl⟩⟩ = Fin.last d := by
              apply te.injective; rw [te.apply_symm_apply]; rfl
            rw [hlast]
            simp
          map_mem := fun z hz => by
            have hne : te.symm z ≠ Fin.last d := fun h => by
              have hz_eq : z = te (Fin.last d) := te.symm_apply_eq.mp h
              exact hz (congrArg Subtype.val hz_eq)
            have hlt : (te.symm z).val < d := by
              have := (te.symm z).isLt
              have hnv : (te.symm z).val ≠ d := fun hv => hne (Fin.ext hv)
              omega
            rw [dite_eq_left hlt]
            have hzval : z.1 = t.1 (⟨(te.symm z).val, hlt⟩ : Fin d).castSucc := by
              have h1 : te.symm z = (⟨(te.symm z).val, hlt⟩ : Fin d).castSucc := Fin.ext rfl
              have h2 := congrArg te h1
              rw [te.apply_symm_apply] at h2
              exact congrArg Subtype.val h2
            rw [hzval]
            exact (y ⟨(te.symm z).val, hlt⟩).2 }
      classical
      let f_dom : r₀.dom ≃ r'.dom := e₀.symm.trans te
      have hf_dom_orig : f_dom o₀ = ⟨r'.origin, r'.horigin⟩ := by
        simp only [f_dom, Equiv.trans_apply, ← he₀_last, Equiv.symm_apply_apply]; rfl
      let ψ_to : (r₀.dom ∪ r₀.rng : Set Y) → (r'.dom ∪ r'.rng : Set Y) := fun x =>
        if hx : x.1 ∈ r₀.dom then ⟨(f_dom ⟨x.1, hx⟩).1, Or.inl (f_dom ⟨x.1, hx⟩).2⟩
        else
          let e := Classical.choose (x.2.resolve_left hx)
          ⟨r'.toFun (f_dom e), Or.inr ⟨f_dom e, rfl⟩⟩
      let ψ_inv : (r'.dom ∪ r'.rng : Set Y) → (r₀.dom ∪ r₀.rng : Set Y) := fun z =>
        if hz : z.1 ∈ r'.dom then ⟨(f_dom.symm ⟨z.1, hz⟩).1, Or.inl (f_dom.symm ⟨z.1, hz⟩).2⟩
        else
          let e' := Classical.choose (z.2.resolve_left hz)
          ⟨r₀.toFun (f_dom.symm e'), Or.inr ⟨f_dom.symm e', rfl⟩⟩
      have hleft : Function.LeftInverse ψ_inv ψ_to := fun x => by
        apply Subtype.ext
        by_cases hx : x.1 ∈ r₀.dom
        · dsimp only [ψ_to]; rw [dite_eq_left hx]
          dsimp only [ψ_inv]; rw [dite_eq_left (f_dom ⟨x.1, hx⟩).2]
          exact congrArg (Subtype.val : r₀.dom → Y) (f_dom.symm_apply_apply ⟨x.1, hx⟩)
        · dsimp only [ψ_to]; rw [dite_eq_right hx]
          set e := Classical.choose (x.2.resolve_left hx)
          have he : r₀.toFun e = x.1 := Classical.choose_spec (x.2.resolve_left hx)
          have hnot : r'.toFun (f_dom e) ∉ r'.dom := fun hmem => by
            have heo : e ≠ o₀ := fun h => hx (by rw [← he, h, r₀.map_origin]; exact r₀.horigin)
            have hfne : (f_dom e).1 ≠ r'.origin := fun h =>
              heo (f_dom.injective ((Subtype.ext h).trans hf_dom_orig.symm))
            have hinter : r'.toFun (f_dom e) ∈ r'.dom ∩ r'.rng := ⟨hmem, ⟨f_dom e, rfl⟩⟩
            rw [r'.dom_inter_rng, Set.mem_singleton_iff] at hinter
            exact (r'.map_mem (f_dom e) hfne).2.1 hinter
          dsimp only [ψ_inv]; rw [dite_eq_right hnot]
          have hch : ∀ (h : r'.toFun (f_dom e) ∈ r'.rng), Classical.choose h = f_dom e :=
            fun h => r'.injective (Classical.choose_spec h)
          rw [hch, f_dom.symm_apply_apply]
          exact he
      have hright : Function.RightInverse ψ_inv ψ_to := fun z => by
        apply Subtype.ext
        by_cases hz : z.1 ∈ r'.dom
        · dsimp only [ψ_inv]; rw [dite_eq_left hz]
          dsimp only [ψ_to]; rw [dite_eq_left (f_dom.symm ⟨z.1, hz⟩).2]
          exact congrArg (Subtype.val : r'.dom → Y) (f_dom.apply_symm_apply ⟨z.1, hz⟩)
        · dsimp only [ψ_inv]; rw [dite_eq_right hz]
          set e' := Classical.choose (z.2.resolve_left hz)
          have he' : r'.toFun e' = z.1 := Classical.choose_spec (z.2.resolve_left hz)
          have hnot : r₀.toFun (f_dom.symm e') ∉ r₀.dom := fun hmem => by
            have he'o : e' ≠ ⟨r'.origin, r'.horigin⟩ :=
              fun h => hz (by rw [← he', h, r'.map_origin]; exact r'.horigin)
            have hfne : (f_dom.symm e').1 ≠ r₀.origin := fun h =>
              he'o (by
                have h1 : f_dom.symm e' = o₀ := Subtype.ext h
                have h2 := congrArg f_dom h1
                rwa [f_dom.apply_symm_apply, hf_dom_orig] at h2)
            have hinter : r₀.toFun (f_dom.symm e') ∈ r₀.dom ∩ r₀.rng :=
              ⟨hmem, ⟨f_dom.symm e', rfl⟩⟩
            rw [r₀.dom_inter_rng, Set.mem_singleton_iff] at hinter
            exact (r₀.map_mem (f_dom.symm e') hfne).2.1 hinter
          dsimp only [ψ_to]; rw [dite_eq_right hnot]
          have hch : ∀ (h : r₀.toFun (f_dom.symm e') ∈ r₀.rng),
              Classical.choose h = f_dom.symm e' :=
            fun h => r₀.injective (Classical.choose_spec h)
          rw [hch, f_dom.apply_symm_apply]
          exact he'
      let ψ : (r₀.dom ∪ r₀.rng : Set Y) ≃ (r'.dom ∪ r'.rng : Set Y) :=
        { toFun := ψ_to, invFun := ψ_inv, left_inv := hleft, right_inv := hright }
      have hψ_dom : ∀ x : r₀.dom, (ψ ⟨x.1, Or.inl x.2⟩).1 ∈ r'.dom := fun x => by
        change (ψ_to ⟨x.1, Or.inl x.2⟩).1 ∈ r'.dom
        dsimp only [ψ_to]; rw [dite_eq_left x.2]; exact (f_dom x).2
      have hψ_comm : ∀ x : r₀.dom,
          (ψ ⟨r₀.toFun x, Or.inr ⟨x, rfl⟩⟩).1 =
            r'.toFun ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩ := fun x => by
        have hfx : (⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩ : r'.dom) = f_dom x := by
          apply Subtype.ext
          change (ψ_to ⟨x.1, Or.inl x.2⟩).1 = (f_dom x).1
          dsimp only [ψ_to]; rw [dite_eq_left x.2]
        rw [hfx]
        change (ψ_to ⟨r₀.toFun x, Or.inr ⟨x, rfl⟩⟩).1 = r'.toFun (f_dom x)
        dsimp only [ψ_to]
        by_cases h1 : r₀.toFun x ∈ r₀.dom
        · rw [dite_eq_left h1]
          have hinter : r₀.toFun x ∈ r₀.dom ∩ r₀.rng := ⟨h1, ⟨x, rfl⟩⟩
          rw [r₀.dom_inter_rng, Set.mem_singleton_iff] at hinter
          have hx_eq : x = o₀ := r₀.injective (hinter.trans r₀.map_origin.symm)
          subst hx_eq
          have h1' : (⟨r₀.toFun o₀, h1⟩ : r₀.dom) = o₀ := Subtype.ext r₀.map_origin
          rw [h1', hf_dom_orig, r'.map_origin]
        · rw [dite_eq_right h1]
          have hch : ∀ (h : r₀.toFun x ∈ r₀.rng), Classical.choose h = x :=
            fun h => r₀.injective (Classical.choose_spec h)
          rw [hch]
      obtain ⟨Φ, ⟨hΦ_proj, hΦ_ext⟩, _⟩ :=
        existsUnique_projectivity_of_reper_equiv hPS hPap r₀ r' ψ hψ_dom hψ_comm
      have hΦ_B : Φ '' B = B := by
        have hsub : Φ '' B ⊆ B := by
          have h1 : Φ '' B = flatHull (Φ '' (r₀.dom ∩ B)) :=
            (congrArg (Φ '' ·) hspan_B.symm).trans (image_flatHull Φ _)
          rw [h1]
          apply flatHull_minimal hB
          rintro _ ⟨x, ⟨hx_dom, hxB⟩, rfl⟩
          have hi : (e₀.symm ⟨x, hx_dom⟩).val < b := by
            have h1 : e_fin (e₀.symm ⟨x, hx_dom⟩) =
                Sum.inl (eB.symm ⟨x, hx_dom, hxB⟩) := by
              simp only [e₀, Equiv.symm_trans_apply, Equiv.apply_symm_apply,
                e_split, Equiv.coe_fn_symm_mk, hxB, ↓reduceDIte,
                Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl]
            have h2 := congrArg finSumFinEquiv h1
            simp only [e_fin, Equiv.trans_apply, Equiv.apply_symm_apply] at h2
            have h3 := congrArg Fin.val h2
            simp only [finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_left,
              Fin.val_castAdd] at h3
            rw [h3]
            exact (eB.symm ⟨x, hx_dom, hxB⟩).isLt
          have hΦx : Φ x = t.1 (e₀.symm ⟨x, hx_dom⟩) := by
            rw [hΦ_ext ⟨x, Or.inl hx_dom⟩]
            change (ψ_to ⟨x, Or.inl hx_dom⟩).1 = t.1 (e₀.symm ⟨x, hx_dom⟩)
            dsimp only [ψ_to]; rw [dite_eq_left hx_dom]
            rfl
          rw [hΦx]
          exact t.2.2.2 _ hi
        apply hPS.isRanked (Φ '' B) B ((Φ.isFlat_image_iff B).mpr hB) hB hsub
        · rw [Φ.rank_image B]
        · rw [Φ.rank_image B, hrankB]; exact Cardinal.natCast_lt_aleph0
      refine ⟨⟨Φ, hΦ_proj, hΦ_B⟩, ?_⟩
      have ht_eq : (toTuple ⟨Φ, hΦ_proj, hΦ_B⟩).1 = t := by
        apply Subtype.ext
        funext i
        change Φ (e₀ i).1 = t.1 i
        rw [hΦ_ext ⟨(e₀ i).1, Or.inl (e₀ i).2⟩]
        change (ψ_to ⟨(e₀ i).1, Or.inl (e₀ i).2⟩).1 = t.1 i
        dsimp only [ψ_to]; rw [dite_eq_left (e₀ i).2]
        simp only [f_dom, Equiv.trans_apply, Subtype.coe_eta, Equiv.symm_apply_apply]; rfl
      refine Sigma.ext ht_eq ?_
      have hheq : ∀ (t₁ t₂ : StabIndepTuple Y B b (d + 1)) (ht : t₁ = t₂)
          (f₁ : ∀ i : Fin d, {y : Y // y ∈ line (t₁.1 (Fin.last d)) (t₁.1 i.castSucc) ∧
            y ≠ t₁.1 (Fin.last d) ∧ y ≠ t₁.1 i.castSucc})
          (f₂ : ∀ i : Fin d, {y : Y // y ∈ line (t₂.1 (Fin.last d)) (t₂.1 i.castSucc) ∧
            y ≠ t₂.1 (Fin.last d) ∧ y ≠ t₂.1 i.castSucc}),
          (∀ i : Fin d, (f₁ i).1 = (f₂ i).1) → HEq f₁ f₂ := by
        rintro t₁ _ rfl f₁ f₂ h
        exact heq_of_eq (funext fun i => Subtype.ext (h i))
      exact hheq _ _ ht_eq _ _ fun i => by
        change Φ (r₀.toFun (e₀ i.castSucc)) = (y i).1
        rw [hΦ_ext ⟨r₀.toFun (e₀ i.castSucc), Or.inr ⟨e₀ i.castSucc, rfl⟩⟩,
          hψ_comm (e₀ i.castSucc)]
        have hfx : (⟨(ψ ⟨(e₀ i.castSucc).1, Or.inl (e₀ i.castSucc).2⟩).1,
            hψ_dom (e₀ i.castSucc)⟩ : r'.dom) = te i.castSucc := by
          apply Subtype.ext
          change (ψ_to ⟨(e₀ i.castSucc).1, Or.inl (e₀ i.castSucc).2⟩).1 = (te i.castSucc).1
          dsimp only [ψ_to]; rw [dite_eq_left (e₀ i.castSucc).2]
          simp only [f_dom, Equiv.trans_apply, Subtype.coe_eta, Equiv.symm_apply_apply]
        rw [hfx]
        change (if h : (te.symm (te i.castSucc)).val < d then
          (y ⟨(te.symm (te i.castSucc)).val, h⟩).1 else t.1 (Fin.last d)) = (y i).1
        rw [te.symm_apply_apply]
        simp
  -- Compute `Nat.card (StabReperTuple Y B b d)`
  have := Fintype.ofFinite (StabIndepTuple Y B b (d + 1))
  have : ∀ t : StabIndepTuple Y B b (d + 1),
      Fintype (∀ i : Fin d,
        {y : Y // y ∈ line (t.1 (Fin.last d)) (t.1 i.castSucc) ∧
          y ≠ t.1 (Fin.last d) ∧ y ≠ t.1 i.castSucc}) :=
    fun _ => Fintype.ofFinite _
  have hcard_proj : Nat.card (stabProj hPS B) =
      Nat.card (StabIndepTuple Y B b (d + 1)) * (l - 1) ^ d := by
    rw [Nat.card_congr (Equiv.ofBijective toTuple hbij), Nat.card_eq_fintype_card,
      Fintype.card_sigma, Nat.card_eq_fintype_card]
    have hfib : ∀ t : StabIndepTuple Y B b (d + 1),
        Fintype.card (∀ i : Fin d,
          {y : Y // y ∈ line (t.1 (Fin.last d)) (t.1 i.castSucc) ∧
            y ≠ t.1 (Fin.last d) ∧ y ≠ t.1 i.castSucc}) = (l - 1) ^ d := by
      intro t
      have : ∀ i : Fin d, Fintype {y : Y // y ∈ line (t.1 (Fin.last d)) (t.1 i.castSucc) ∧
          y ≠ t.1 (Fin.last d) ∧ y ≠ t.1 i.castSucc} := fun _ => Fintype.ofFinite _
      have hline_card : ∀ i : Fin d,
          Fintype.card {y : Y // y ∈ line (t.1 (Fin.last d)) (t.1 i.castSucc) ∧
            y ≠ t.1 (Fin.last d) ∧ y ≠ t.1 i.castSucc} = l - 1 := by
        intro i
        have hne : t.1 (Fin.last d) ≠ t.1 i.castSucc :=
          fun h => Fin.castSucc_ne_last i (t.2.1 h).symm
        have := Fintype.ofFinite (line (t.1 (Fin.last d)) (t.1 i.castSucc))
        have hL_card : Nat.card (line (t.1 (Fin.last d)) (t.1 i.castSucc)) = l + 1 := by
          have h := hOrd.2.mk_line_pair hne
          rw [Cardinal.mk_fintype, ← Nat.card_eq_fintype_card] at h
          exact_mod_cast h
        let e_sdiff : {y : Y // y ∈ line (t.1 (Fin.last d)) (t.1 i.castSucc) ∧
            y ≠ t.1 (Fin.last d) ∧ y ≠ t.1 i.castSucc} ≃
            {y : line (t.1 (Fin.last d)) (t.1 i.castSucc) //
              y.1 ≠ t.1 (Fin.last d) ∧ y.1 ≠ t.1 i.castSucc} :=
          { toFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
            invFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        classical
        rw [Fintype.card_congr e_sdiff]
        have hpair : Fintype.card {y : line (t.1 (Fin.last d)) (t.1 i.castSucc) //
            ¬ (y.1 ≠ t.1 (Fin.last d) ∧ y.1 ≠ t.1 i.castSucc)} = 2 := by
          let ep : Fin 2 ≃ {y : line (t.1 (Fin.last d)) (t.1 i.castSucc) //
              ¬ (y.1 ≠ t.1 (Fin.last d) ∧ y.1 ≠ t.1 i.castSucc)} :=
            { toFun := fun k => match k with
                | ⟨0, _⟩ => ⟨⟨t.1 (Fin.last d), refl_left _ _⟩, fun h => h.1 rfl⟩
                | ⟨1, _⟩ => ⟨⟨t.1 i.castSucc, refl_right _ _⟩, fun h => h.2 rfl⟩
              invFun := fun y => if y.1.1 = t.1 (Fin.last d) then 0 else 1
              left_inv := fun k => by
                fin_cases k
                · simp
                · simp [hne.symm]
              right_inv := fun y => by
                by_cases h0 : y.1.1 = t.1 (Fin.last d)
                · simp only [h0, ↓reduceIte]; exact Subtype.ext (Subtype.ext h0.symm)
                · simp only [h0, ↓reduceIte]
                  have h1 : y.1.1 = t.1 i.castSucc := by
                    by_contra h1; exact y.2 ⟨h0, h1⟩
                  exact Subtype.ext (Subtype.ext h1.symm) }
          rw [← Fintype.card_congr ep, Fintype.card_fin]
        have hsum := Fintype.card_subtype_compl (fun y : line (t.1 (Fin.last d)) (t.1 i.castSucc) =>
          y.1 ≠ t.1 (Fin.last d) ∧ y.1 ≠ t.1 i.castSucc)
        rw [hpair, ← Nat.card_eq_fintype_card, hL_card] at hsum
        omega
      trans ∏ i : Fin d, Fintype.card {y : Y // y ∈ line (t.1 (Fin.last d)) (t.1 i.castSucc) ∧
          y ≠ t.1 (Fin.last d) ∧ y ≠ t.1 i.castSucc}
      · convert Fintype.card_pi
        infer_instance
      · simp [hline_card]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  -- Combine with `natCard_stabIndepTuple_ge`
  have hY_card : (l - 1) * Nat.card Y = l ^ (d + 1) - 1 := by
    have := Fintype.ofFinite Y
    have h := mk_eq_geom_sum_of_hasProjectiveOrder hOrd hrank
    have h1 : Nat.card Y = ∑ k ∈ Finset.range (d + 1), l ^ k := by
      have hmk := h.1
      rw [Cardinal.mk_fintype, ← Nat.card_eq_fintype_card] at hmk
      exact_mod_cast hmk
    rw [h1]
    exact h.2
  have hB_card : (l - 1) * Nat.card B = l ^ b - 1 := by
    have h1 : Nat.card B = ∑ k ∈ Finset.range b, l ^ k :=
      natCard_flat_of_hasProjectiveOrder' hPS hOrd hB hrankB
    rw [h1]
    have hl1 : 1 ≤ l := by omega
    have hlb1 : 1 ≤ l ^ b := Nat.one_le_pow b l (by omega)
    zify [hl1, hlb1]
    rw [mul_comm]
    exact geom_sum_mul (l : ℤ) b
  rw [hcard_proj, natCard_stabIndepTuple_ge hPS hOrd hB b (d + 1) (by omega)]
  have hpow : (l - 1) ^ (d + 1) = (l - 1) ^ b * (l - 1) ^ (d + 1 - b) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  calc (l - 1) * (((∏ k ∈ Finset.range b, (Nat.card B - ∑ j ∈ Finset.range k, l ^ j)) *
        (∏ k ∈ Finset.Ico b (d + 1), (Nat.card Y - ∑ j ∈ Finset.range k, l ^ j))) *
        (l - 1) ^ d)
      = (l - 1) ^ (d + 1) *
          ((∏ k ∈ Finset.range b, (Nat.card B - ∑ j ∈ Finset.range k, l ^ j)) *
          (∏ k ∈ Finset.Ico b (d + 1), (Nat.card Y - ∑ j ∈ Finset.range k, l ^ j))) := by ring
    _ = ((∏ _k ∈ Finset.range b, (l - 1)) *
          (∏ k ∈ Finset.range b, (Nat.card B - ∑ j ∈ Finset.range k, l ^ j))) *
        ((∏ _k ∈ Finset.Ico b (d + 1), (l - 1)) *
          (∏ k ∈ Finset.Ico b (d + 1), (Nat.card Y - ∑ j ∈ Finset.range k, l ^ j))) := by
            rw [hpow, Finset.prod_const, Finset.card_range, Finset.prod_const, Nat.card_Ico]
            ring
    _ = (∏ k ∈ Finset.range b, ((l - 1) * (Nat.card B - ∑ j ∈ Finset.range k, l ^ j))) *
        (∏ k ∈ Finset.Ico b (d + 1), ((l - 1) * (Nat.card Y - ∑ j ∈ Finset.range k, l ^ j))) := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    _ = (∏ k ∈ Finset.range b, (l ^ b - l ^ k)) *
        (∏ k ∈ Finset.Ico b (d + 1), (l ^ (d + 1) - l ^ k)) := by
          congr 1
          · apply Finset.prod_congr rfl
            intro k hk
            have hkb : k < b := Finset.mem_range.mp hk
            have hsum_k : (l - 1) * (∑ j ∈ Finset.range k, l ^ j) = l ^ k - 1 := by
              have hl1 : 1 ≤ l := by omega
              have hlk1 : 1 ≤ l ^ k := Nat.one_le_pow k l (by omega)
              zify [hl1, hlk1]
              rw [mul_comm]
              exact geom_sum_mul (l : ℤ) k
            have h1 : 1 ≤ l ^ k := Nat.one_le_pow k l (by omega)
            have h2 : l ^ k ≤ l ^ b := Nat.pow_le_pow_right (by omega) (le_of_lt hkb)
            rw [Nat.mul_sub_left_distrib, hB_card, hsum_k]
            omega
          · apply Finset.prod_congr rfl
            intro k hk
            have hkr : k < d + 1 := (Finset.mem_Ico.mp hk).2
            have hsum_k : (l - 1) * (∑ j ∈ Finset.range k, l ^ j) = l ^ k - 1 := by
              have hl1 : 1 ≤ l := by omega
              have hlk1 : 1 ≤ l ^ k := Nat.one_le_pow k l (by omega)
              zify [hl1, hlk1]
              rw [mul_comm]
              exact geom_sum_mul (l : ℤ) k
            have h1 : 1 ≤ l ^ k := Nat.one_le_pow k l (by omega)
            have h2 : l ^ k ≤ l ^ (d + 1) := Nat.pow_le_pow_right (by omega) (le_of_lt hkr)
            rw [Nat.mul_sub_left_distrib, hY_card, hsum_k]
            omega

/-- Cardinality of `Aut(Y, B)` for a proper flat `B` of rank `b` in a finite Pappian projective
space `Y` of rank `r` (§25.8). -/
theorem card_aut_stabilizer_flat_finite_pappian [Finite Y] (hPS : IsProjectiveSpace Y)
    (hPap : IsPappian Y) {B : Set Y} (hB : IsFlat B) (hBne : B ≠ Set.univ)
    {r b : ℕ} (hrank : rank (Set.univ : Set Y) = (r : Cardinal.{u}))
    (hrankB : rank B = (b : Cardinal.{u})) :
    let l := Nat.card (FiniteProscalar Y)
    ∃ p n : ℕ, p.Prime ∧ l = p ^ n ∧
      (l - 1) * Nat.card (stabAut B) =
        n * (∏ k ∈ Finset.range b, (l ^ b - l ^ k)) *
          (∏ k ∈ Finset.Ico b r, (l ^ r - l ^ k)) := by
  let := proscalarProfield hPS
  let := proscalarField hPS
  obtain ⟨hfinF, _, _⟩ := finite_proscalar_and_hasProjectiveOrder hPS hPap
  have : Fintype (FiniteProscalar Y) := Fintype.ofFinite (FiniteProscalar Y)
  obtain ⟨p, hp⟩ := CharP.exists (FiniteProscalar Y)
  have : CharP (FiniteProscalar Y) p := hp
  have hp_ne : p ≠ 0 := by
    rintro rfl
    have : CharZero (FiniteProscalar Y) := CharP.charP_to_charZero (FiniteProscalar Y)
    have : Infinite (FiniteProscalar Y) := Infinite.of_injective Nat.cast Nat.cast_injective
    exact not_finite (FiniteProscalar Y)
  have hp_prime : Nat.Prime p :=
    (CharP.char_is_prime_or_zero (FiniteProscalar Y) p).resolve_right hp_ne
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨n, _, hcardF⟩ := FiniteField.card (FiniteProscalar Y) p
  have hcardF' : Nat.card (FiniteProscalar Y) = p ^ (n : ℕ) := by
    rw [Nat.card_eq_fintype_card, hcardF]
  have hAutF : Nat.card (RingAut (FiniteProscalar Y)) = (n : ℕ) :=
    (finiteField_ringAut_cyclic (FiniteProscalar Y) p (n : ℕ) hcardF').1
  obtain ⟨r₀, hr₀_B, _⟩ := exists_adapted_projectiveReper hPS hB hBne
  have hspan_B : flatHull (r₀.dom ∩ B) = B :=
    Set.Subset.antisymm (flatHull_minimal hB Set.inter_subset_right)
      (by
        have h := subset_flatHull_union_of_isMaximalRelIndependent
          (hasKExchange_of_hasExchange hPS.hasExchange _) hr₀_B
        rwa [Set.empty_union] at h)
  have hAutr_le : autReperSubgroup r₀ ≤ stabAut B := by
    intro C hC
    change C '' B = B
    rw [← hspan_B, image_flatHull C]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_inter_iff]
    constructor
    · rintro ⟨x, ⟨hx_dom, hxB⟩, rfl⟩
      rw [hC x (Or.inl hx_dom)]
      exact ⟨hx_dom, hxB⟩
    · rintro ⟨hy_dom, hyB⟩
      exact ⟨y, ⟨hy_dom, hyB⟩, hC y (Or.inl hy_dom)⟩
  -- Bijection `stabProj hPS B × autReperSubgroup r₀ ≃ stabAut B`
  let f : stabProj hPS B × autReperSubgroup r₀ → stabAut B := fun p =>
    ⟨p.1.1 * p.2.1, (stabAut B).mul_mem p.1.2.2 (hAutr_le p.2.2)⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨P₁, hP₁⟩, ⟨C₁, hC₁⟩⟩ ⟨⟨P₂, hP₂⟩, ⟨C₂, hC₂⟩⟩ h
      have heq : P₁ * C₁ = P₂ * C₂ := congrArg Subtype.val h
      have hmem : P₂⁻¹ * P₁ ∈ autReperSubgroup r₀ ⊓ projSubgroup hPS := by
        refine ⟨?_, (projSubgroup hPS).mul_mem ((projSubgroup hPS).inv_mem hP₂.1) hP₁.1⟩
        have h1 : P₂⁻¹ * P₁ = C₂ * C₁⁻¹ := by
          calc P₂⁻¹ * P₁ = P₂⁻¹ * (P₁ * C₁) * C₁⁻¹ := by group
            _ = P₂⁻¹ * (P₂ * C₂) * C₁⁻¹ := by rw [heq]
            _ = C₂ * C₁⁻¹ := by group
        rw [h1]
        exact (autReperSubgroup r₀).mul_mem hC₂ ((autReperSubgroup r₀).inv_mem hC₁)
      rw [autReperSubgroup_inf_projSubgroup hPS hPap r₀, Subgroup.mem_bot] at hmem
      have hPeq : P₁ = P₂ := (eq_of_inv_mul_eq_one hmem).symm
      subst hPeq
      have hCeq : C₁ = C₂ := mul_left_cancel heq
      subst hCeq
      rfl
    · rintro ⟨A, hA⟩
      obtain ⟨P, hP, C, hC, rfl⟩ := aut_eq_projSubgroup_mul_autReperSubgroup hPS hPap r₀ A
      have hPB : P ∈ stabAut B := by
        have h1 : P = (P * C) * C⁻¹ := by group
        rw [h1]
        exact (stabAut B).mul_mem hA ((stabAut B).inv_mem (hAutr_le hC))
      exact ⟨⟨⟨P, hP, hPB⟩, ⟨C, hC⟩⟩, rfl⟩
  have hAut_card : Nat.card (stabAut B) =
      Nat.card (stabProj hPS B) * Nat.card (ProcorpsAut (Proscalar Y)) := by
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod,
      Nat.card_congr (autReperSubgroupEquivProscalarAut hPS hPap r₀).toEquiv]
  have hProAut : Nat.card (ProcorpsAut (Proscalar Y)) = (n : ℕ) := by
    rw [Nat.card_congr (procorpsAutEquivFiniteRingAut hPS).toEquiv, hAutF]
  refine ⟨p, (n : ℕ), hp_prime, hcardF', ?_⟩
  rw [hAut_card, hProAut]
  have hproj := card_proj_stabilizer_flat_finite_pappian hPS hPap hB hBne hrank hrankB
  calc (Nat.card (FiniteProscalar Y) - 1) * (Nat.card (stabProj hPS B) * (n : ℕ))
      = (n : ℕ) * ((Nat.card (FiniteProscalar Y) - 1) * Nat.card (stabProj hPS B)) := by ring
    _ = (n : ℕ) * ((∏ k ∈ Finset.range b, (Nat.card (FiniteProscalar Y) ^ b -
          Nat.card (FiniteProscalar Y) ^ k)) *
        (∏ k ∈ Finset.Ico b r, (Nat.card (FiniteProscalar Y) ^ r -
          Nat.card (FiniteProscalar Y) ^ k))) := by rw [hproj]
    _ = _ := by ring

/-- Theorem 25.8.1: For every finite Desarguesian regular 3-long proaffine space `X` of rank `r`
with spread completion `X̄ = SpreadCompletion X` and boundary `∂X` of rank `b`,
`l = |FiniteProscalar X̄| = p ^ n` for a prime `p` and `n : ℕ`, and
`(l - 1) * |Aut(X)| = n * (∏_{k=0}^{b-1} (l^b - l^k)) * (∏_{k=b}^{r-1} (l^r - l^k))`. -/
theorem card_aut_finite_desarguesian_proaffine {X : Type u} [Liner X] [Finite X]
    (h3 : IsLong X 3) (hPA : IsProaffine X) (hReg : IsRegular X) (hDes : IsDesarguesian X)
    {r b : ℕ} (h3r : 3 ≤ r)
    (hrank : rank (Set.univ : Set X) = (r : Cardinal.{u}))
    (hCR : IsCompletelyRegular X :=
      isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDes hPA hReg)
    (hrankB : letI := spreadCompletionLiner hCR.1;
      rank (Sum.inr '' (Set.univ : Set (Boundary X)) : Set (SpreadCompletion X)) =
        (b : Cardinal.{u})) :
    letI := spreadCompletionLiner hCR.1
    let l := Nat.card (FiniteProscalar (SpreadCompletion X))
    ∃ p n : ℕ, p.Prime ∧ l = p ^ n ∧
      (l - 1) * Nat.card (LinerEquiv X X) =
        n * (∏ k ∈ Finset.range b, (l ^ b - l ^ k)) *
          (∏ k ∈ Finset.Ico b r, (l ^ r - l ^ k)) := by
  let := spreadCompletionLiner hCR.1
  have hXne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have he : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
    rw [he, rank_empty] at hrank
    have : r = 0 := by exact_mod_cast hrank.symm
    omega
  obtain ⟨h3rk, hProj, h3bar⟩ := spreadCompletion_isProjective_and_three_long_of_three_long hCR h3
  have hPC : IsProjectiveCompletion (Set.range (Sum.inl : X → SpreadCompletion X)) :=
    isProjectiveCompletion_range_inl_of_isCompletelyRegular hCR hXne (Or.inl h3)
  let e_inl : LinerEquiv X (Set.range (Sum.inl : X → SpreadCompletion X)) :=
    { toEquiv := Equiv.ofInjective Sum.inl Sum.inl_injective
      map_L_iff := fun {x y z} => Iff.rfl }
  have h3_inl : IsLong (Set.range (Sum.inl : X → SpreadCompletion X)) 3 := by
    intro L hL
    have hL' : IsLine (e_inl.symm '' L) := (e_inl.symm.isLine_image_iff L).mpr hL
    have hmk : #(e_inl.symm '' L) = #L := Cardinal.mk_image_eq e_inl.symm.injective
    rw [← hmk]
    exact h3 _ hL'
  have hrank_inl :
      rank (Set.univ : Set (Set.range (Sum.inl : X → SpreadCompletion X))) =
        rank (Set.univ : Set X) := by
    have himg : e_inl '' (Set.univ : Set X) = Set.univ := by
      rw [Set.image_univ, e_inl.surjective.range_eq]
    rw [← himg, e_inl.rank_image Set.univ]
  have hrank_bar : rank (Set.univ : Set (SpreadCompletion X)) = (r : Cardinal.{u}) := by
    rw [← rank_eq_of_isProjectiveCompletion hPC h3_inl, hrank_inl, hrank]
  have h3rk_bar : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set (SpreadCompletion X)) := by
    rw [hrank_bar]; exact_mod_cast h3r
  have hPS : IsProjectiveSpace (SpreadCompletion X) := ⟨h3bar, hProj, h3rk_bar⟩
  have : Finite (Boundary X) := by
    have : Finite (Set (Set X)) := inferInstance
    exact Subtype.finite
  have : Finite (SpreadCompletion X) := inferInstance
  have hPapX : IsPappian X :=
    isPappian_of_finite_isDesarguesian_isProaffine_isRegular hDes hPA hReg
  have hPap : IsPappian (SpreadCompletion X) :=
    (isPappian_iff_spreadCompletion_of_isCompletelyRegular hCR).mp hPapX
  set B : Set (SpreadCompletion X) := Sum.inr '' (Set.univ : Set (Boundary X))
  have hB : IsFlat B := isFlat_boundary hCR.1
  have hBne : B ≠ Set.univ := by
    intro h
    obtain ⟨x⟩ := hXne
    have : (Sum.inl x : SpreadCompletion X) ∈ B := h ▸ Set.mem_univ _
    obtain ⟨d, _, hd⟩ := this
    cases hd
  -- Bijection `LinerEquiv X X ≃ stabAut B` via Theorem 8.2.11
  -- (`existsUnique_spreadCompletion_equiv`)
  let extAut : LinerEquiv X X → stabAut B := fun A =>
    let E := Classical.choose (existsUnique_spreadCompletion_equiv hCR.1 hCR.1 A)
    have hE : ∀ x : X, E (Sum.inl x) = Sum.inl (A x) :=
      (Classical.choose_spec (existsUnique_spreadCompletion_equiv hCR.1 hCR.1 A)).1
    ⟨E, by
      ext y
      simp only [B, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
        cases hy : E (Sum.inr d) with
        | inl x =>
          exfalso
          have : E (Sum.inl (A.symm x)) = E (Sum.inr d) := by
            rw [hE, A.apply_symm_apply, hy]
          exact nomatch E.injective this
        | inr d' => exact ⟨d', rfl⟩
      · rintro ⟨d, rfl⟩
        cases hy : E.symm (Sum.inr d) with
        | inl x =>
          exfalso
          have := congrArg E hy
          rw [E.apply_symm_apply, hE] at this
          cases this
        | inr d' =>
          exact ⟨Sum.inr d', ⟨d', rfl⟩, by rw [← hy, E.apply_symm_apply]⟩⟩
  have hext_bij : Function.Bijective extAut := by
    constructor
    · intro A₁ A₂ h
      have hE : (extAut A₁).1 = (extAut A₂).1 := congrArg Subtype.val h
      ext x
      have h1 := (Classical.choose_spec (existsUnique_spreadCompletion_equiv hCR.1 hCR.1 A₁)).1 x
      have h2 := (Classical.choose_spec (existsUnique_spreadCompletion_equiv hCR.1 hCR.1 A₂)).1 x
      have h3' : (extAut A₁).1 (Sum.inl x) = (extAut A₂).1 (Sum.inl x) :=
        congrArg (fun f : LinerEquiv (SpreadCompletion X) (SpreadCompletion X) => f (Sum.inl x)) hE
      rw [h1, h2] at h3'
      exact Sum.inl.inj h3'
    · rintro ⟨E, hEB⟩
      have hE_inl : ∀ x : X, ∃ y : X, E (Sum.inl x) = Sum.inl y := fun x => by
        cases h : E (Sum.inl x) with
        | inl y => exact ⟨y, rfl⟩
        | inr d =>
          exfalso
          have hmem : E (Sum.inl x) ∈ B := h ▸ ⟨d, Set.mem_univ d, rfl⟩
          rw [← hEB] at hmem
          obtain ⟨z, hzB, hzE⟩ := hmem
          have hzx : z = Sum.inl x := E.injective hzE
          obtain ⟨d', _, hd'⟩ := hzB
          exact nomatch hd'.trans hzx
      have hEsymm_inl : ∀ x : X, ∃ y : X, E.symm (Sum.inl x) = Sum.inl y := fun x => by
        cases h : E.symm (Sum.inl x) with
        | inl y => exact ⟨y, rfl⟩
        | inr d =>
          exfalso
          have h1 := congrArg E h
          rw [E.apply_symm_apply] at h1
          have hmem : (Sum.inl x : SpreadCompletion X) ∈ B :=
            hEB ▸ ⟨Sum.inr d, ⟨d, Set.mem_univ d, rfl⟩, h1.symm⟩
          obtain ⟨d', _, hd'⟩ := hmem
          cases hd'
      let A : LinerEquiv X X :=
        { toFun := fun x => Classical.choose (hE_inl x)
          invFun := fun x => Classical.choose (hEsymm_inl x)
          left_inv := fun x => Sum.inl.inj (by
            have h1 := Classical.choose_spec (hE_inl x)
            have h2 := Classical.choose_spec (hEsymm_inl (Classical.choose (hE_inl x)))
            rw [← h2, ← h1, E.symm_apply_apply])
          right_inv := fun x => Sum.inl.inj (by
            have h1 := Classical.choose_spec (hEsymm_inl x)
            have h2 := Classical.choose_spec (hE_inl (Classical.choose (hEsymm_inl x)))
            rw [← h2, ← h1, E.apply_symm_apply])
          map_L_iff := fun {x y z} => by
            have hx := Classical.choose_spec (hE_inl x)
            have hy := Classical.choose_spec (hE_inl y)
            have hz := Classical.choose_spec (hE_inl z)
            have h1 : @L (SpreadCompletion X) (spreadCompletionLiner hCR.1)
                (Sum.inl (Classical.choose (hE_inl x)))
                (Sum.inl (Classical.choose (hE_inl y)))
                (Sum.inl (Classical.choose (hE_inl z))) ↔ L x y z := by
              rw [← hx, ← hy, ← hz]
              exact E.map_L_iff
            exact h1 }
      refine ⟨A, Subtype.ext ?_⟩
      exact (Classical.choose_spec (existsUnique_spreadCompletion_equiv hCR.1 hCR.1 A)).2 E
        (fun x => Classical.choose_spec (hE_inl x)) |>.symm
  rw [Nat.card_congr (Equiv.ofBijective extAut hext_bij)]
  exact card_aut_stabilizer_flat_finite_pappian hPS hPap hB hBne hrank_bar hrankB

end ProaffineAut

end Liner
