import LeanGeom.Liner.ProjectiveAutomorphisms.AutGroup
import LeanGeom.Liner.AffineAutomorphisms.FiniteFieldAut
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Automorphisms of Finite Pappian Projective Spaces (§25.7)

Formalization of Chapter 25, Section 25.7:
- `finite_proscalar_and_hasProjectiveOrder`
- `procorpsAutEquivFiniteRingAut`
- `card_projSubgroup_finite_pappian` (Thm 25.7.1)
- `card_aut_finite_pappian` (Thm 25.7.2)
-/

namespace Liner

open scoped Cardinal

section FiniteAut

variable {X : Type u} [Liner X]

/-- Helper: A finite Pappian projective space has finite proscalar field of order `l ≥ 2`
and projective order `l`. -/
theorem finite_proscalar_and_hasProjectiveOrder [Finite X] (hPS : IsProjectiveSpace X)
    (hPap : IsPappian X) :
    Finite (FiniteProscalar X) ∧
    2 ≤ Nat.card (FiniteProscalar X) ∧
    HasProjectiveOrder X (Nat.card (FiniteProscalar X)) := by
  obtain ⟨z, u, i, ht⟩ := hPS.exists_collinearTriple
  have hL : IsLine (line z u) := ⟨z, u, ht.1, rfl⟩
  let φ := projCoordChart hPS hPap hL (refl_left z u) (refl_right z u)
    (isCollinearTriple_iff_mem_line.mp ht).2.2.2 ht.1 ht.2.1 ht.2.2.1
  have : Finite (Proscalar X) := Finite.of_equiv (line z u) φ
  have : Finite (Option (FiniteProscalar X)) :=
    Finite.of_equiv (Proscalar X) (proscalarEquivProjExt hPS)
  have : Finite (FiniteProscalar X) := Finite.of_injective Option.some (Option.some_injective _)
  have := Fintype.ofFinite (FiniteProscalar X)
  have hcard_L : Nat.card (line z u) = Nat.card (FiniteProscalar X) + 1 := by
    rw [Nat.card_congr φ, Nat.card_congr (proscalarEquivProjExt hPS), Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_option]
  have := Fintype.ofFinite (line z u)
  have h3 : 3 ≤ Nat.card (line z u) := by
    have h := hPS.isLong_three (line z u) hL
    rw [Cardinal.mk_fintype, ← Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  have h2l : 2 ≤ Nat.card (FiniteProscalar X) := by omega
  obtain ⟨μ, h2bal⟩ := isKBalanced_two_of_isLong_three_and_isProjective
    hPS.isLong_three hPS.isProjective
  have hμ : μ = ((Nat.card (FiniteProscalar X) + 1 : ℕ) : Cardinal.{u}) := by
    rw [← h2bal.mk_line hL, Cardinal.mk_fintype, ← Nat.card_eq_fintype_card, hcard_L]
  exact ⟨inferInstance, h2l, hPS.isProjective, hμ ▸ h2bal⟩

/-- Helper: Ordered `k`-tuples of independent points in `X`. -/
private abbrev IndepTuple (X : Type u) [Liner X] (k : ℕ) :=
  {f : Fin k → X // Function.Injective f ∧ IsIndependent (Set.range f)}

/-- Helper: A flat spanned by an independent `k`-tuple has rank `k`. -/
private lemma rank_flatHull_range_indepTuple (hPS : IsProjectiveSpace X) {k : ℕ}
    (t : IndepTuple X k) :
    rank (flatHull (Set.range t.1)) = (k : Cardinal.{u}) := by
  rw [rank_flatHull]
  have hEx := hasKExchange_of_hasExchange hPS.hasExchange (rank (Set.range t.1))
  have hmax : IsMaximalRelIndependent ∅ (Set.range t.1) (Set.range t.1) :=
    ⟨Set.Subset.rfl, (isIndependent_iff_relIndependent_empty _).mp t.2.2,
      fun _ h1 h2 _ => Set.Subset.antisymm h1 h2⟩
  have hmk := mk_eq_rank_of_isMaximalIndependent hEx hmax
  have : Fintype (Set.range t.1) := Fintype.ofEquiv (Fin k) (Equiv.ofInjective t.1 t.2.1)
  rw [← hmk, Cardinal.mk_fintype, Fintype.card_congr (Equiv.ofInjective t.1 t.2.1).symm,
    Fintype.card_fin]

/-- Helper: Cardinality of a flat of rank `k` in a finite projective space of order `l`. -/
private lemma natCard_flat_of_hasProjectiveOrder [Finite X] (hPS : IsProjectiveSpace X)
    {l k : ℕ} (hOrd : HasProjectiveOrder X l) {F : Set X} (hF : IsFlat F)
    (hrk : rank F = (k : Cardinal.{u})) :
    Nat.card F = ∑ i ∈ Finset.range k, l ^ i := by
  have hOrdF : HasProjectiveOrder F l := ⟨hPS.isProjective.subliner hF, hOrd.2.subliner_two hF⟩
  have hrkF : rank (Set.univ : Set F) = (k : Cardinal.{u}) := by
    rw [rank_univ_subliner_of_isFlat hF (hasKExchange_of_hasExchange hPS.hasExchange _), hrk]
  have := Fintype.ofFinite F
  have hmk := (mk_eq_geom_sum_of_hasProjectiveOrder hOrdF hrkF).1
  rw [Cardinal.mk_fintype, ← Nat.card_eq_fintype_card] at hmk
  exact_mod_cast hmk

/-- Helper: Inductive cardinality of `IndepTuple X k` in a finite projective space of order `l`. -/
private lemma natCard_indepTuple [Finite X] (hPS : IsProjectiveSpace X) {l : ℕ}
    (hOrd : HasProjectiveOrder X l) (k : ℕ) :
    Nat.card (IndepTuple X k) =
      ∏ i ∈ Finset.range k, (Nat.card X - ∑ j ∈ Finset.range i, l ^ j) := by
  induction k with
  | zero =>
    rw [Finset.prod_range_zero]
    have : Unique (IndepTuple X 0) :=
      { default := ⟨Fin.elim0, fun i => i.elim0, fun _ ⟨i, _⟩ => i.elim0⟩
        uniq := fun t => Subtype.ext (funext fun i => i.elim0) }
    exact Nat.card_unique
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    let e : IndepTuple X (k + 1) ≃
        Σ t : IndepTuple X k, {x : X // x ∉ flatHull (Set.range t.1)} :=
      { toFun := fun f =>
          let t : IndepTuple X k :=
            ⟨Fin.init f.1,
              fun i j h => Fin.castSucc_injective k (f.2.1 h),
              (isIndependent_iff_relIndependent_empty _).mpr
                (isRelIndependent_subset ((isIndependent_iff_relIndependent_empty _).mp f.2.2)
                  (fun _ ⟨i, hi⟩ => ⟨i.castSucc, hi⟩))⟩
          ⟨t, ⟨f.1 (Fin.last k), fun hmem => by
            have hsub : Set.range (Fin.init f.1) ⊆ Set.range f.1 \ {f.1 (Fin.last k)} := by
              rintro x ⟨i, rfl⟩
              exact ⟨⟨i.castSucc, rfl⟩, fun h => Fin.castSucc_ne_last i (f.2.1 h)⟩
            exact f.2.2 (f.1 (Fin.last k)) ⟨Fin.last k, rfl⟩ (flatHull_mono hsub hmem)⟩⟩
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
                ((isIndependent_iff_relIndependent_empty _).mp t.2.2)
                (hPS.isRanked.isKRanked _)
                (by rw [Set.empty_union]; exact x.2)⟩
        left_inv := fun f => Subtype.ext (Fin.snoc_init_self f.1)
        right_inv := fun ⟨t, x⟩ => by
          ext i
          · simp
          · simp }
    have := Fintype.ofFinite X
    have : Fintype (IndepTuple X k) := Fintype.ofFinite _
    have : ∀ t : IndepTuple X k, Fintype {x : X // x ∉ flatHull (Set.range t.1)} :=
      fun _ => Fintype.ofFinite _
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
    have hfib : ∀ t : IndepTuple X k,
        Fintype.card {x : X // x ∉ flatHull (Set.range t.1)} =
          Nat.card X - ∑ j ∈ Finset.range k, l ^ j := by
      intro t
      classical
      have hcard_F : Nat.card (flatHull (Set.range t.1)) = ∑ j ∈ Finset.range k, l ^ j :=
        natCard_flat_of_hasProjectiveOrder hPS hOrd (isFlat_flatHull _)
          (rank_flatHull_range_indepTuple hPS t)
      rw [Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        hcard_F]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Helper: Existence of a projective reper in any projective space. -/
private lemma exists_projectiveReper (hPS : IsProjectiveSpace X) :
    Nonempty (ProjectiveReper X) := by
  obtain ⟨M, _, hM⟩ := exists_maximal_relIndependent (∅ : Set X) Set.univ
    (Set.empty_subset _) (fun _ h => h.elim)
  have hMne : M.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hsub := subset_flatHull_union_of_isMaximalRelIndependent
      (hasKExchange_of_hasExchange hPS.hasExchange _) hM
    rw [h, Set.union_empty, flatHull_empty] at hsub
    obtain ⟨z, _, _, _⟩ := hPS.exists_collinearTriple
    exact hsub (Set.mem_univ z)
  obtain ⟨o, ho⟩ := hMne
  classical
  refine ⟨{
    dom := M
    hdom := hM
    origin := o
    horigin := ho
    toFun := fun x =>
      if hxo : x.1 = o then o
      else Classical.choose (hPS.isLong_three.exists_third_point (Ne.symm hxo))
    map_origin := dite_eq_left rfl
    map_mem := fun x hxo => by
      rw [dite_eq_right hxo]
      have hspec := Classical.choose_spec (hPS.isLong_three.exists_third_point (Ne.symm hxo))
      exact ⟨hspec.1, hspec.2.1, hspec.2.2⟩ }⟩

/-- Helper: Ordered reper tuples `(x_0, ..., x_d, y_1, ..., y_d)` for rank `d + 1`. -/
private abbrev ReperTuple (X : Type u) [Liner X] (d : ℕ) :=
  Σ t : IndepTuple X (d + 1),
    ∀ i : Fin d, {y : X // y ∈ line (t.1 0) (t.1 i.succ) ∧ y ≠ t.1 0 ∧ y ≠ t.1 i.succ}

/-- Theorem 25.7.1: For every finite Pappian projective space `X` of rank `r`,
`(l - 1) * |Proj(X)| = ∏_{k = 0}^{r - 1} (l^r - l^k)`, where `l = |FiniteProscalar X|`. -/
theorem card_projSubgroup_finite_pappian [Finite X] (hPS : IsProjectiveSpace X)
    (hPap : IsPappian X) {r : ℕ} (hrank : rank (Set.univ : Set X) = (r : Cardinal.{u})) :
    let l := Nat.card (FiniteProscalar X)
    (l - 1) * Nat.card (projSubgroup hPS) = ∏ k ∈ Finset.range r, (l ^ r - l ^ k) := by
  obtain ⟨hfinF, h2l, hOrd⟩ := finite_proscalar_and_hasProjectiveOrder hPS hPap
  set l := Nat.card (FiniteProscalar X)
  have h3r : 3 ≤ r := by
    have h := hPS.three_le_rank
    rw [hrank] at h
    exact_mod_cast h
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, r = d + 1 := ⟨r - 1, by omega⟩
  obtain ⟨r₀⟩ := exists_projectiveReper hPS
  have := Fintype.ofFinite r₀.dom
  have hr₀_card : Nat.card r₀.dom = d + 1 := by
    have hmk := mk_eq_rank_of_isMaximalIndependent
      (hasKExchange_of_hasExchange hPS.hasExchange _) r₀.hdom
    rw [hrank, Cardinal.mk_fintype, ← Nat.card_eq_fintype_card] at hmk
    exact_mod_cast hmk
  have := Fintype.ofFinite r₀.dom
  have hdom_equiv_raw : Fin (d + 1) ≃ r₀.dom :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hr₀_card])).symm
  -- Adjust the enumeration so that `0 ↦ r₀.origin`
  let o₀ : r₀.dom := ⟨r₀.origin, r₀.horigin⟩
  let e₀ : Fin (d + 1) ≃ r₀.dom :=
    (Equiv.swap (0 : Fin (d + 1)) (hdom_equiv_raw.symm o₀)).trans hdom_equiv_raw
  have he₀_zero : e₀ 0 = o₀ := by
    simp only [e₀, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]
  have he₀_succ_ne : ∀ i : Fin d, (e₀ i.succ).1 ≠ r₀.origin := fun i h => by
    have h1 : e₀ i.succ = e₀ 0 := (Subtype.ext h).trans he₀_zero.symm
    exact Fin.succ_ne_zero i (e₀.injective h1)
  -- Bijection `projSubgroup hPS ≃ ReperTuple X d`
  let toTuple : projSubgroup hPS → ReperTuple X d := fun A =>
    let t : IndepTuple X (d + 1) :=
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
          exact r₀.hdom.2.1 w hx (by rwa [Set.empty_union])⟩
    ⟨t, fun i =>
      let hrm := r₀.map_mem (e₀ i.succ) (he₀_succ_ne i)
      ⟨A.1 (r₀.toFun (e₀ i.succ)),
        by
          have h1 : A.1 (r₀.toFun (e₀ i.succ)) ∈ line (A.1 r₀.origin) (A.1 (e₀ i.succ).1) :=
            A.1.mem_line_iff.mpr hrm.1
          change A.1 (r₀.toFun (e₀ i.succ)) ∈ line (A.1 (e₀ 0).1) (A.1 (e₀ i.succ).1)
          rwa [he₀_zero],
        fun h => hrm.2.1 (A.1.injective (h.trans (by
          change A.1 (e₀ 0).1 = A.1 r₀.origin
          rw [he₀_zero]))),
        fun h => hrm.2.2 (A.1.injective h)⟩⟩
  have hbij : Function.Bijective toTuple := by
    constructor
    · intro A B hAB
      have hdom_eq : ∀ x ∈ r₀.dom, A.1 x = B.1 x := fun x hx => by
        have h1 : (toTuple A).1.1 (e₀.symm ⟨x, hx⟩) = (toTuple B).1.1 (e₀.symm ⟨x, hx⟩) :=
          congrFun (congrArg (fun p : ReperTuple X d => p.1.1) hAB) (e₀.symm ⟨x, hx⟩)
        simpa only [toTuple, e₀.apply_symm_apply] using h1
      have hrng_eq : ∀ x ∈ r₀.rng, A.1 x = B.1 x := by
        rintro _ ⟨e, rfl⟩
        by_cases heo : e = o₀
        · rw [heo, r₀.map_origin]; exact hdom_eq r₀.origin r₀.horigin
        · have hi0 : e₀.symm e ≠ 0 := fun h => heo (by rw [← e₀.apply_symm_apply e, h, he₀_zero])
          obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hi0
          have he_eq : e = e₀ i.succ := by rw [hi, e₀.apply_symm_apply]
          rw [he_eq]
          exact congrArg (fun p : ReperTuple X d => (p.2 i).1) hAB
      have hfix : ∀ x ∈ r₀.dom ∪ r₀.rng, (B.1⁻¹ * A.1) x = x := fun x hx => by
        change B.1.symm (A.1 x) = x
        rcases hx with hx | hx
        · rw [hdom_eq x hx, B.1.symm_apply_apply]
        · rw [hrng_eq x hx, B.1.symm_apply_apply]
      have hproj : IsProjectivity (B.1⁻¹ * A.1) := (projSubgroup hPS).mul_mem
        ((projSubgroup hPS).inv_mem B.2) A.2
      have hone := (eq_one_iff_fix_reper_of_isProjectivity hPS hPap r₀ hproj).mpr hfix
      apply Subtype.ext
      exact eq_of_inv_mul_eq_one hone |>.symm
    · rintro ⟨t, y⟩
      -- Construct the target projective reper `r'`
      have ht_max : IsMaximalRelIndependent ∅ (Set.univ : Set X) (Set.range t.1) := by
        refine ⟨Set.subset_univ _, (isIndependent_iff_relIndependent_empty _).mp t.2.2, ?_⟩
        intro J hsub _ hJ
        have hfh_univ : flatHull (Set.range t.1) = Set.univ := by
          apply hPS.isRanked _ _ (isFlat_flatHull _) isFlat_univ (Set.subset_univ _)
          · rw [rank_flatHull_range_indepTuple hPS t, hrank]
          · rw [rank_flatHull_range_indepTuple hPS t]; exact Cardinal.natCast_lt_aleph0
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
      let r' : ProjectiveReper X :=
        { dom := Set.range t.1
          hdom := ht_max
          origin := t.1 0
          horigin := ⟨0, rfl⟩
          toFun := fun z =>
            match h : te.symm z with
            | ⟨0, _⟩ => t.1 0
            | ⟨i + 1, hi⟩ => (y ⟨i, Nat.lt_of_succ_lt_succ hi⟩).1
          map_origin := by
            have h0 : te.symm ⟨t.1 0, ⟨0, rfl⟩⟩ = 0 := by
              apply te.injective; rw [te.apply_symm_apply]; rfl
            split
            · rfl
            · exfalso
              rename_i i hi heq
              exact Fin.succ_ne_zero ⟨i, Nat.lt_of_succ_lt_succ hi⟩ (heq.symm.trans h0)
          map_mem := fun z hz => by
            cases h : te.symm z with
            | mk n hn =>
              cases n with
              | zero =>
                exfalso
                have hz0 : z = te 0 := (te.symm_apply_eq.mp h)
                exact hz (congrArg Subtype.val hz0)
              | succ i =>
                have hzi : z = te ⟨i + 1, hn⟩ := te.symm_apply_eq.mp h
                have hzval : z.1 = t.1 (Fin.succ ⟨i, Nat.lt_of_succ_lt_succ hn⟩) :=
                  congrArg Subtype.val hzi
                rw [hzval]
                exact (y ⟨i, Nat.lt_of_succ_lt_succ hn⟩).2 }
      -- Build the bijection `ψ : (r₀.dom ∪ r₀.rng) ≃ (r'.dom ∪ r'.rng)`
      classical
      let f_dom : r₀.dom ≃ r'.dom := e₀.symm.trans te
      have hf_dom_orig : f_dom o₀ = ⟨r'.origin, r'.horigin⟩ := by
        simp only [f_dom, Equiv.trans_apply, ← he₀_zero, Equiv.symm_apply_apply]; rfl
      let ψ_to : (r₀.dom ∪ r₀.rng : Set X) → (r'.dom ∪ r'.rng : Set X) := fun x =>
        if hx : x.1 ∈ r₀.dom then ⟨(f_dom ⟨x.1, hx⟩).1, Or.inl (f_dom ⟨x.1, hx⟩).2⟩
        else
          let e := Classical.choose (x.2.resolve_left hx)
          ⟨r'.toFun (f_dom e), Or.inr ⟨f_dom e, rfl⟩⟩
      let ψ_inv : (r'.dom ∪ r'.rng : Set X) → (r₀.dom ∪ r₀.rng : Set X) := fun z =>
        if hz : z.1 ∈ r'.dom then ⟨(f_dom.symm ⟨z.1, hz⟩).1, Or.inl (f_dom.symm ⟨z.1, hz⟩).2⟩
        else
          let e' := Classical.choose (z.2.resolve_left hz)
          ⟨r₀.toFun (f_dom.symm e'), Or.inr ⟨f_dom.symm e', rfl⟩⟩
      have hleft : Function.LeftInverse ψ_inv ψ_to := fun x => by
        apply Subtype.ext
        by_cases hx : x.1 ∈ r₀.dom
        · dsimp only [ψ_to]; rw [dite_eq_left hx]
          dsimp only [ψ_inv]; rw [dite_eq_left (f_dom ⟨x.1, hx⟩).2]
          exact congrArg (Subtype.val : r₀.dom → X) (f_dom.symm_apply_apply ⟨x.1, hx⟩)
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
          exact congrArg (Subtype.val : r'.dom → X) (f_dom.apply_symm_apply ⟨z.1, hz⟩)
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
      let ψ : (r₀.dom ∪ r₀.rng : Set X) ≃ (r'.dom ∪ r'.rng : Set X) :=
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
      refine ⟨⟨Φ, hΦ_proj⟩, ?_⟩
      have ht_eq : (toTuple ⟨Φ, hΦ_proj⟩).1 = t := by
        apply Subtype.ext
        funext i
        change Φ (e₀ i).1 = t.1 i
        rw [hΦ_ext ⟨(e₀ i).1, Or.inl (e₀ i).2⟩]
        change (ψ_to ⟨(e₀ i).1, Or.inl (e₀ i).2⟩).1 = t.1 i
        dsimp only [ψ_to]; rw [dite_eq_left (e₀ i).2]
        simp only [f_dom, Equiv.trans_apply, Subtype.coe_eta, Equiv.symm_apply_apply]; rfl
      refine Sigma.ext ht_eq ?_
      have hheq : ∀ (t₁ t₂ : IndepTuple X (d + 1)) (ht : t₁ = t₂)
          (f₁ : ∀ i : Fin d, {y : X // y ∈ line (t₁.1 0) (t₁.1 i.succ) ∧
            y ≠ t₁.1 0 ∧ y ≠ t₁.1 i.succ})
          (f₂ : ∀ i : Fin d, {y : X // y ∈ line (t₂.1 0) (t₂.1 i.succ) ∧
            y ≠ t₂.1 0 ∧ y ≠ t₂.1 i.succ}),
          (∀ i : Fin d, (f₁ i).1 = (f₂ i).1) → HEq f₁ f₂ := by
        rintro t₁ _ rfl f₁ f₂ h
        exact heq_of_eq (funext fun i => Subtype.ext (h i))
      exact hheq _ _ ht_eq _ _ fun i => by
        change Φ (r₀.toFun (e₀ i.succ)) = (y i).1
        rw [hΦ_ext ⟨r₀.toFun (e₀ i.succ), Or.inr ⟨e₀ i.succ, rfl⟩⟩, hψ_comm (e₀ i.succ)]
        have hfx : (⟨(ψ ⟨(e₀ i.succ).1, Or.inl (e₀ i.succ).2⟩).1,
            hψ_dom (e₀ i.succ)⟩ : r'.dom) = te i.succ := by
          apply Subtype.ext
          change (ψ_to ⟨(e₀ i.succ).1, Or.inl (e₀ i.succ).2⟩).1 = (te i.succ).1
          dsimp only [ψ_to]; rw [dite_eq_left (e₀ i.succ).2]
          simp only [f_dom, Equiv.trans_apply, Subtype.coe_eta, Equiv.symm_apply_apply]
        rw [hfx]
        change (match h : te.symm (te i.succ) with
          | ⟨0, _⟩ => t.1 0
          | ⟨j + 1, hj⟩ => (y ⟨j, Nat.lt_of_succ_lt_succ hj⟩).1) = (y i).1
        rw [te.symm_apply_apply]
        rfl
  -- Compute `Nat.card (ReperTuple X d)`
  have := Fintype.ofFinite (IndepTuple X (d + 1))
  have : ∀ t : IndepTuple X (d + 1),
      Fintype (∀ i : Fin d,
        {y : X // y ∈ line (t.1 0) (t.1 i.succ) ∧ y ≠ t.1 0 ∧ y ≠ t.1 i.succ}) :=
    fun _ => Fintype.ofFinite _
  have hcard_proj : Nat.card (projSubgroup hPS) =
      Nat.card (IndepTuple X (d + 1)) * (l - 1) ^ d := by
    rw [Nat.card_congr (Equiv.ofBijective toTuple hbij), Nat.card_eq_fintype_card,
      Fintype.card_sigma, Nat.card_eq_fintype_card]
    have hfib : ∀ t : IndepTuple X (d + 1),
        Fintype.card (∀ i : Fin d,
          {y : X // y ∈ line (t.1 0) (t.1 i.succ) ∧ y ≠ t.1 0 ∧ y ≠ t.1 i.succ}) =
          (l - 1) ^ d := by
      intro t
      have : ∀ i : Fin d, Fintype {y : X // y ∈ line (t.1 0) (t.1 i.succ) ∧
          y ≠ t.1 0 ∧ y ≠ t.1 i.succ} := fun _ => Fintype.ofFinite _
      have hline_card : ∀ i : Fin d,
          Fintype.card {y : X // y ∈ line (t.1 0) (t.1 i.succ) ∧ y ≠ t.1 0 ∧ y ≠ t.1 i.succ} =
            l - 1 := by
        intro i
        have hne : t.1 0 ≠ t.1 i.succ := fun h => Fin.succ_ne_zero i (t.2.1 h).symm
        have := Fintype.ofFinite (line (t.1 0) (t.1 i.succ))
        have hL_card : Nat.card (line (t.1 0) (t.1 i.succ)) = l + 1 := by
          have h := hOrd.2.mk_line_pair hne
          rw [Cardinal.mk_fintype, ← Nat.card_eq_fintype_card] at h
          exact_mod_cast h
        let e_sdiff : {y : X // y ∈ line (t.1 0) (t.1 i.succ) ∧ y ≠ t.1 0 ∧ y ≠ t.1 i.succ} ≃
            {y : line (t.1 0) (t.1 i.succ) // y.1 ≠ t.1 0 ∧ y.1 ≠ t.1 i.succ} :=
          { toFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
            invFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        classical
        rw [Fintype.card_congr e_sdiff]
        have hpair : Fintype.card {y : line (t.1 0) (t.1 i.succ) //
            ¬ (y.1 ≠ t.1 0 ∧ y.1 ≠ t.1 i.succ)} = 2 := by
          let ep : Fin 2 ≃ {y : line (t.1 0) (t.1 i.succ) //
              ¬ (y.1 ≠ t.1 0 ∧ y.1 ≠ t.1 i.succ)} :=
            { toFun := fun k => match k with
                | ⟨0, _⟩ => ⟨⟨t.1 0, refl_left _ _⟩, fun h => h.1 rfl⟩
                | ⟨1, _⟩ => ⟨⟨t.1 i.succ, refl_right _ _⟩, fun h => h.2 rfl⟩
              invFun := fun y => if y.1.1 = t.1 0 then 0 else 1
              left_inv := fun k => by
                fin_cases k
                · simp
                · simp [hne.symm]
              right_inv := fun y => by
                by_cases h0 : y.1.1 = t.1 0
                · simp only [h0, ↓reduceIte]; exact Subtype.ext (Subtype.ext h0.symm)
                · simp only [h0, ↓reduceIte]
                  have h1 : y.1.1 = t.1 i.succ := by
                    by_contra h1; exact y.2 ⟨h0, h1⟩
                  exact Subtype.ext (Subtype.ext h1.symm) }
          rw [← Fintype.card_congr ep, Fintype.card_fin]
        have hsum := Fintype.card_subtype_compl (fun y : line (t.1 0) (t.1 i.succ) =>
          y.1 ≠ t.1 0 ∧ y.1 ≠ t.1 i.succ)
        rw [hpair, ← Nat.card_eq_fintype_card, hL_card] at hsum
        omega
      trans ∏ i : Fin d, Fintype.card {y : X // y ∈ line (t.1 0) (t.1 i.succ) ∧
          y ≠ t.1 0 ∧ y ≠ t.1 i.succ}
      · convert Fintype.card_pi
        infer_instance
      · simp [hline_card]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  -- Combine with `natCard_indepTuple` and Cor 3.4.4
  have hX_card : (l - 1) * Nat.card X = l ^ (d + 1) - 1 := by
    have := Fintype.ofFinite X
    have h := mk_eq_geom_sum_of_hasProjectiveOrder hOrd hrank
    have h1 : Nat.card X = ∑ k ∈ Finset.range (d + 1), l ^ k := by
      have hmk := h.1
      rw [Cardinal.mk_fintype, ← Nat.card_eq_fintype_card] at hmk
      exact_mod_cast hmk
    rw [h1]
    exact h.2
  rw [hcard_proj, natCard_indepTuple hPS hOrd (d + 1)]
  calc (l - 1) * ((∏ k ∈ Finset.range (d + 1), (Nat.card X - ∑ j ∈ Finset.range k, l ^ j)) *
        (l - 1) ^ d)
      = (l - 1) ^ (d + 1) *
          ∏ k ∈ Finset.range (d + 1), (Nat.card X - ∑ j ∈ Finset.range k, l ^ j) := by ring
    _ = (∏ _k ∈ Finset.range (d + 1), (l - 1)) *
          ∏ k ∈ Finset.range (d + 1), (Nat.card X - ∑ j ∈ Finset.range k, l ^ j) := by
            rw [Finset.prod_const, Finset.card_range]
    _ = ∏ k ∈ Finset.range (d + 1), ((l - 1) * (Nat.card X - ∑ j ∈ Finset.range k, l ^ j)) := by
            rw [← Finset.prod_mul_distrib]
    _ = ∏ k ∈ Finset.range (d + 1), (l ^ (d + 1) - l ^ k) := by
          apply Finset.prod_congr rfl
          intro k hk
          have hkr : k < d + 1 := Finset.mem_range.mp hk
          have hsum_k : (l - 1) * (∑ j ∈ Finset.range k, l ^ j) = l ^ k - 1 := by
            have hl1 : 1 ≤ l := by omega
            have hlk1 : 1 ≤ l ^ k := Nat.one_le_pow k l (by omega)
            zify [hl1, hlk1]
            rw [mul_comm]
            exact geom_sum_mul (l : ℤ) k
          have h1 : 1 ≤ l ^ k := Nat.one_le_pow k l (by omega)
          have h2 : l ^ k ≤ l ^ (d + 1) := Nat.pow_le_pow_right (by omega) (le_of_lt hkr)
          rw [Nat.mul_sub_left_distrib, hX_card, hsum_k]
          omega

/-- Canonical group isomorphism `ProcorpsAut (Proscalar X) ≃* RingAut (FiniteProscalar X)`. -/
noncomputable def procorpsAutEquivFiniteRingAut (hPS : IsProjectiveSpace X) :
    letI := proscalarProfield hPS
    letI := proscalarField hPS
    ProcorpsAut (Proscalar X) ≃* RingAut (FiniteProscalar X) :=
  letI := proscalarProfield hPS
  letI := proscalarField hPS
  letI := projExtProfield (FiniteProscalar X)
  have hfin_map : ∀ (I : ProcorpsAut (Proscalar X)) (a : FiniteProscalar X),
      (I ⟨a.1, a.2.1⟩).1 ≠ inftyProscalar X := fun I a h => by
    have h1 : I ⟨a.1, a.2.1⟩ = Procorps.infty := Subtype.ext h
    have h2 : (⟨a.1, a.2.1⟩ : Proscalar X) = Procorps.infty :=
      I.injective (h1.trans I.map_infty.symm)
    exact a.2.2 (congrArg Subtype.val h2)
  have haddX : ∀ a b : FiniteProscalar X,
      ((⟨a.1, a.2.1⟩ : Proscalar X) + ⟨b.1, b.2.1⟩).1 = (a + b).1 := fun a b => by
    have ha : a.1 ≠ inftyProscalar X := a.2.2
    have hb : b.1 ≠ inftyProscalar X := b.2.2
    change ((proscalarEquivProjExt hPS).symm
      (projExtAdd (proscalarEquivProjExt hPS ⟨a.1, a.2.1⟩)
        (proscalarEquivProjExt hPS ⟨b.1, b.2.1⟩))).1 = _
    simp only [proscalarEquivProjExt, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      ha, hb, ↓reduceDIte, projExtAdd]
  have hmulX : ∀ a b : FiniteProscalar X,
      ((⟨a.1, a.2.1⟩ : Proscalar X) * ⟨b.1, b.2.1⟩).1 = (a * b).1 := fun a b => by
    have ha : a.1 ≠ inftyProscalar X := a.2.2
    have hb : b.1 ≠ inftyProscalar X := b.2.2
    change ((proscalarEquivProjExt hPS).symm
      (projExtMul (proscalarEquivProjExt hPS ⟨a.1, a.2.1⟩)
        (proscalarEquivProjExt hPS ⟨b.1, b.2.1⟩))).1 = _
    simp only [proscalarEquivProjExt, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      ha, hb, ↓reduceDIte, projExtMul]
  let toRing : ProcorpsAut (Proscalar X) → RingAut (FiniteProscalar X) := fun I =>
    { toFun := fun a => ⟨(I ⟨a.1, a.2.1⟩).1, ⟨(I ⟨a.1, a.2.1⟩).2, hfin_map I a⟩⟩
      invFun := fun b => ⟨(I.symm ⟨b.1, b.2.1⟩).1, ⟨(I.symm ⟨b.1, b.2.1⟩).2, hfin_map I.symm b⟩⟩
      left_inv := fun a => Subtype.ext
        (congrArg (Subtype.val : Proscalar X → _) (I.toEquiv.symm_apply_apply ⟨a.1, a.2.1⟩))
      right_inv := fun b => Subtype.ext
        (congrArg (Subtype.val : Proscalar X → _) (I.toEquiv.apply_symm_apply ⟨b.1, b.2.1⟩))
      map_mul' := fun a b => Subtype.ext (by
        change (I ⟨(a * b).1, (a * b).2.1⟩).1 = _
        have h1 : (⟨(a * b).1, (a * b).2.1⟩ : Proscalar X) =
            ⟨a.1, a.2.1⟩ * ⟨b.1, b.2.1⟩ := Subtype.ext (hmulX a b).symm
        rw [h1, I.map_mul]
        exact hmulX ⟨(I ⟨a.1, a.2.1⟩).1, ⟨(I ⟨a.1, a.2.1⟩).2, hfin_map I a⟩⟩
          ⟨(I ⟨b.1, b.2.1⟩).1, ⟨(I ⟨b.1, b.2.1⟩).2, hfin_map I b⟩⟩)
      map_add' := fun a b => Subtype.ext (by
        change (I ⟨(a + b).1, (a + b).2.1⟩).1 = _
        have h1 : (⟨(a + b).1, (a + b).2.1⟩ : Proscalar X) =
            ⟨a.1, a.2.1⟩ + ⟨b.1, b.2.1⟩ := Subtype.ext (haddX a b).symm
        rw [h1, I.map_add]
        exact haddX ⟨(I ⟨a.1, a.2.1⟩).1, ⟨(I ⟨a.1, a.2.1⟩).2, hfin_map I a⟩⟩
          ⟨(I ⟨b.1, b.2.1⟩).1, ⟨(I ⟨b.1, b.2.1⟩).2, hfin_map I b⟩⟩) }
  let fromRing : RingAut (FiniteProscalar X) → ProcorpsAut (Proscalar X) := fun J =>
    let eOpt : Option (FiniteProscalar X) ≃ Option (FiniteProscalar X) :=
      Equiv.optionCongr J.toEquiv
    let ePro : Proscalar X ≃ Proscalar X :=
      (proscalarEquivProjExt hPS).trans (eOpt.trans (proscalarEquivProjExt hPS).symm)
    { toEquiv := ePro
      map_add' := fun x y => by
        change (proscalarEquivProjExt hPS).symm
          (eOpt (proscalarEquivProjExt hPS ((proscalarEquivProjExt hPS).symm
            (projExtAdd (proscalarEquivProjExt hPS x) (proscalarEquivProjExt hPS y))))) =
          (proscalarEquivProjExt hPS).symm
            (projExtAdd (proscalarEquivProjExt hPS ((proscalarEquivProjExt hPS).symm
            (eOpt (proscalarEquivProjExt hPS x))))
              (proscalarEquivProjExt hPS ((proscalarEquivProjExt hPS).symm
              (eOpt (proscalarEquivProjExt hPS y)))))
        simp only [Equiv.apply_symm_apply]
        congr 1
        cases proscalarEquivProjExt hPS x <;> cases proscalarEquivProjExt hPS y <;>
          simp [eOpt, projExtAdd, map_zero, map_add]
      map_mul' := fun x y => by
        change (proscalarEquivProjExt hPS).symm
          (eOpt (proscalarEquivProjExt hPS ((proscalarEquivProjExt hPS).symm
            (projExtMul (proscalarEquivProjExt hPS x) (proscalarEquivProjExt hPS y))))) =
          (proscalarEquivProjExt hPS).symm
            (projExtMul
              (proscalarEquivProjExt hPS ((proscalarEquivProjExt hPS).symm
              (eOpt (proscalarEquivProjExt hPS x))))
              (proscalarEquivProjExt hPS ((proscalarEquivProjExt hPS).symm
              (eOpt (proscalarEquivProjExt hPS y)))))
        simp only [Equiv.apply_symm_apply]
        congr 1
        cases proscalarEquivProjExt hPS x <;> cases proscalarEquivProjExt hPS y <;>
          simp [eOpt, projExtMul, map_mul]
      map_zero' := by
        change (proscalarEquivProjExt hPS).symm
          (eOpt (proscalarEquivProjExt hPS ((proscalarEquivProjExt hPS).symm (some 0)))) =
          (proscalarEquivProjExt hPS).symm (some 0)
        simp only [Equiv.apply_symm_apply]
        congr 1
        simp [eOpt, map_zero]
      map_one' := by
        change (proscalarEquivProjExt hPS).symm
          (eOpt (proscalarEquivProjExt hPS ((proscalarEquivProjExt hPS).symm (some 1)))) =
          (proscalarEquivProjExt hPS).symm (some 1)
        simp only [Equiv.apply_symm_apply]
        congr 1
        simp [eOpt, map_one]
      map_infty' := by
        change (proscalarEquivProjExt hPS).symm
          (eOpt (proscalarEquivProjExt hPS ((proscalarEquivProjExt hPS).symm none))) =
          (proscalarEquivProjExt hPS).symm none
        simp only [Equiv.apply_symm_apply]
        rfl }
  { toFun := toRing
    invFun := fromRing
    left_inv := fun I => ProcorpsEquiv.ext fun p => by
      by_cases hpi : p = Procorps.infty
      · subst hpi; rw [(fromRing (toRing I)).map_infty, I.map_infty]
      · have hpi' : p.1 ≠ inftyProscalar X := fun h => hpi (Subtype.ext h)
        apply Subtype.ext
        change ((proscalarEquivProjExt hPS).symm (Equiv.optionCongr (toRing I).toEquiv
          (proscalarEquivProjExt hPS p))).1 = (I p).1
        simp only [proscalarEquivProjExt, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
          hpi', ↓reduceDIte, Equiv.optionCongr_apply, Option.map_some]
        rfl
    right_inv := fun J => RingEquiv.ext fun a => Subtype.ext (by
      have ha : a.1 ≠ inftyProscalar X := a.2.2
      change ((proscalarEquivProjExt hPS).symm (Equiv.optionCongr J.toEquiv
        (proscalarEquivProjExt hPS ⟨a.1, a.2.1⟩))).1 = (J a).1
      simp only [proscalarEquivProjExt, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        ha, ↓reduceDIte, Equiv.optionCongr_apply, Option.map_some]
      rfl)
    map_mul' := fun I₁ I₂ => RingEquiv.ext fun a => Subtype.ext rfl }

/-- Theorem 25.7.2: For every finite Pappian projective space `X` of rank `r`,
`l = |FiniteProscalar X| = p ^ n` for a prime `p` and `n : ℕ`, and
`(l - 1) * |Aut(X)| = n * ∏_{k = 0}^{r - 1} (l^r - l^k)`. -/
theorem card_aut_finite_pappian [Finite X] (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    {r : ℕ} (hrank : rank (Set.univ : Set X) = (r : Cardinal.{u})) :
    let l := Nat.card (FiniteProscalar X)
    ∃ p n : ℕ, p.Prime ∧ l = p ^ n ∧
      (l - 1) * Nat.card (LinerEquiv X X) = n * ∏ k ∈ Finset.range r, (l ^ r - l ^ k) := by
  let := proscalarProfield hPS
  let := proscalarField hPS
  obtain ⟨hfinF, _, _⟩ := finite_proscalar_and_hasProjectiveOrder hPS hPap
  have : Fintype (FiniteProscalar X) := Fintype.ofFinite (FiniteProscalar X)
  obtain ⟨p, hp⟩ := CharP.exists (FiniteProscalar X)
  have : CharP (FiniteProscalar X) p := hp
  have hp_ne : p ≠ 0 := by
    rintro rfl
    have : CharZero (FiniteProscalar X) := CharP.charP_to_charZero (FiniteProscalar X)
    have : Infinite (FiniteProscalar X) := Infinite.of_injective Nat.cast Nat.cast_injective
    exact not_finite (FiniteProscalar X)
  have hp_prime : Nat.Prime p :=
    (CharP.char_is_prime_or_zero (FiniteProscalar X) p).resolve_right hp_ne
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨n, _, hcardF⟩ := FiniteField.card (FiniteProscalar X) p
  have hcardF' : Nat.card (FiniteProscalar X) = p ^ (n : ℕ) := by
    rw [Nat.card_eq_fintype_card, hcardF]
  have hAutF : Nat.card (RingAut (FiniteProscalar X)) = (n : ℕ) :=
    (finiteField_ringAut_cyclic (FiniteProscalar X) p (n : ℕ) hcardF').1
  obtain ⟨r₀⟩ := exists_projectiveReper hPS
  have hAut_card : Nat.card (LinerEquiv X X) =
      Nat.card (projSubgroup hPS) * Nat.card (ProcorpsAut (Proscalar X)) := by
    rw [← Nat.card_congr (projAutEquivSemidirectProduct hPS hPap r₀).toEquiv,
      ← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun s => (s.left, s.right)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hProAut : Nat.card (ProcorpsAut (Proscalar X)) = (n : ℕ) := by
    rw [Nat.card_congr (procorpsAutEquivFiniteRingAut hPS).toEquiv, hAutF]
  refine ⟨p, (n : ℕ), hp_prime, hcardF', ?_⟩
  rw [hAut_card, hProAut, ← card_projSubgroup_finite_pappian hPS hPap hrank]
  ring

end FiniteAut

end Liner
