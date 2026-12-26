import LeanGeom.Liner.Foundations
import LeanGeom.Liner.Axioms
import LeanGeom.Liner.Completion
import LeanGeom.Liner.Desargues
import LeanGeom.Liner.Thales
import LeanGeom.Liner.Scalars
import LeanGeom.Liner.Isomorphisms.AffineIsomorphisms
import LeanGeom.Liner.Isomorphisms.ProjectiveSpaces
import LeanGeom.Liner.Isomorphisms.ProjectiveAutomorphisms
import LeanGeom.Liner.Isomorphisms.ProaffineClassification

/-!
# Projective Repers and Frames in Desarguesian Projective Spaces (Chapter 18, §18.8)

This file formalizes §18.8 of *Liner Geometry*:
- **Definition 18.8.1** (`ProjectiveReper`) and **Exercise 18.8.2** (`ProjectiveReper.map`).
- **Proposition 18.8.3**: injectivity, `dom ∩ rng = {origin}`, maximal independence of `rng`,
  inverse reper `ProjectiveReper.inv`, and hyperplane `flatHull (dom \ rng)`.
- **Theorem 18.8.4** (Steiner and 4-long cases) and **Corollary 18.8.5**: extending
  reper-equivariant bijections `dom r ∪ rng r ≃ dom r' ∪ rng r'` to isomorphisms / automorphisms.
- **Definition 18.8.6** (`IsProjectiveFrame`), **Proposition 18.8.7**, and **Theorem 18.8.8**:
  every bijection between projective frames in a finite-rank Desarguesian projective space
  extends to an automorphism.
-/

namespace Liner

universe u

open scoped Cardinal

section ProjectiveReperDef

variable {X Y : Type u} [Liner X] [Liner Y]

/-- **Definition 18.8.1.** A projective reper in a liner `X` is a function `r` whose domain
`dom` is a maximal independent set in `X`, with a unique fixed point `origin ∈ dom`, such
that `r x ∈ line origin x \ {origin, x}` for every `x ∈ dom \ {origin}`. -/
structure ProjectiveReper (X : Type u) [Liner X] where
  dom : Set X
  hdom : IsMaximalRelIndependent ∅ (Set.univ : Set X) dom
  origin : X
  horigin : origin ∈ dom
  toFun : dom → X
  map_origin : toFun ⟨origin, horigin⟩ = origin
  map_mem : ∀ x : dom, x.1 ≠ origin →
    toFun x ∈ line origin x.1 ∧ toFun x ≠ origin ∧ toFun x ≠ x.1

/-- The range of a projective reper. -/
def ProjectiveReper.rng (r : ProjectiveReper X) : Set X :=
  Set.range r.toFun

/-- **Exercise 18.8.2.** Image of a projective reper under a liner isomorphism `e : X ≃ Y`. -/
def ProjectiveReper.map (r : ProjectiveReper X) (e : LinerEquiv X Y) : ProjectiveReper Y where
  dom := e '' r.dom
  hdom := by
    refine ⟨Set.subset_univ _, ?_, fun J hsub _ hJ => ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ hmem
      rw [Set.empty_union] at hmem
      have h1 : e '' r.dom \ {e a} = e '' (r.dom \ {a}) := by
        ext y; simp only [Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, hne⟩
          exact ⟨z, ⟨hz, fun h => hne (congrArg e h)⟩, rfl⟩
        · rintro ⟨z, ⟨hz, hne⟩, rfl⟩
          exact ⟨⟨z, hz, rfl⟩, fun h => hne (e.injective h)⟩
      rw [h1, ← image_flatHull e] at hmem
      rcases hmem with ⟨z, hz, hza⟩
      exact r.hdom.2.1 a ha (by rw [Set.empty_union]; exact (e.injective hza) ▸ hz)
    · have hsub' : r.dom ⊆ e.symm '' J :=
        fun x hx => ⟨e x, hsub ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
      have hJ' : IsRelIndependent (∅ : Set X) (e.symm '' J) := by
        rintro _ ⟨y, hy, rfl⟩ hmem
        rw [Set.empty_union] at hmem
        have h1 : e.symm '' J \ {e.symm y} = e.symm '' (J \ {y}) := by
          ext x; simp only [Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
          constructor
          · rintro ⟨⟨z, hz, rfl⟩, hne⟩
            exact ⟨z, ⟨hz, fun h => hne (congrArg e.symm h)⟩, rfl⟩
          · rintro ⟨z, ⟨hz, hne⟩, rfl⟩
            exact ⟨⟨z, hz, rfl⟩, fun h => hne (e.symm.injective h)⟩
        rw [h1, ← image_flatHull e.symm] at hmem
        rcases hmem with ⟨z, hz, hzy⟩
        exact hJ y hy (by rw [Set.empty_union]; exact (e.symm.injective hzy) ▸ hz)
      have heq := r.hdom.2.2 (e.symm '' J) hsub' (Set.subset_univ _) hJ'
      rw [heq]
      ext y; simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rw [e.apply_symm_apply]; exact hz
      · intro hy; exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  origin := e r.origin
  horigin := ⟨r.origin, r.horigin, rfl⟩
  toFun := fun y => e (r.toFun ⟨e.symm y.1, by
    rcases y.2 with ⟨x, hx, hxy⟩
    have : e.symm y.1 = x := by rw [← hxy, e.symm_apply_apply]
    exact this ▸ hx⟩)
  map_origin := by
    have h1 : (⟨e.symm (e r.origin), by rw [e.symm_apply_apply]; exact r.horigin⟩ : r.dom) =
        ⟨r.origin, r.horigin⟩ :=
      Subtype.ext (e.symm_apply_apply r.origin)
    dsimp only
    rw [h1, r.map_origin]
  map_mem := fun y hy => by
    have hne : e.symm y.1 ≠ r.origin := fun h => hy (by rw [← h, e.apply_symm_apply])
    have hm := r.map_mem ⟨e.symm y.1, by
      rcases y.2 with ⟨x, hx, hxy⟩
      have : e.symm y.1 = x := by rw [← hxy, e.symm_apply_apply]
      exact this ▸ hx⟩ hne
    refine ⟨?_, fun h => hm.2.1 (e.injective h),
      fun h => hm.2.2 (e.injective (h.trans (e.apply_symm_apply y.1).symm))⟩
    have h1 : e (r.toFun _) ∈ line (e r.origin) (e (e.symm y.1)) := e.mem_line_iff.mpr hm.1
    rwa [e.apply_symm_apply] at h1

/-- **Proposition 18.8.3 (1).** A projective reper `r` is injective on `r.dom`. -/
lemma ProjectiveReper.injective (r : ProjectiveReper X) : Function.Injective r.toFun := by
  intro x x' hEq
  by_contra hne
  have hne' : x.1 ≠ x'.1 := fun h => hne (Subtype.ext h)
  by_cases hx' : x'.1 = r.origin
  · have hx : x.1 ≠ r.origin := fun h => hne' (h.trans hx'.symm)
    have h1 : r.toFun x' = r.origin := by
      have : x' = ⟨r.origin, r.horigin⟩ := Subtype.ext hx'
      rw [this, r.map_origin]
    exact (r.map_mem x hx).2.1 (hEq.trans h1)
  · by_cases hx : x.1 = r.origin
    · have h1 : r.toFun x = r.origin := by
        have : x = ⟨r.origin, r.horigin⟩ := Subtype.ext hx
        rw [this, r.map_origin]
      exact (r.map_mem x' hx').2.1 (hEq.symm.trans h1)
    · have hm := r.map_mem x hx
      have hm' := r.map_mem x' hx'
      have hline1 : line r.origin (r.toFun x) = line r.origin x.1 :=
        line_eq_of_mem (refl_left r.origin x.1) hm.1 hm.2.1.symm
      have hline2 : line r.origin (r.toFun x') = line r.origin x'.1 :=
        line_eq_of_mem (refl_left r.origin x'.1) hm'.1 hm'.2.1.symm
      have hx'_mem : x'.1 ∈ line r.origin x.1 := by
        rw [← hline1, hEq, hline2]; exact refl_right r.origin x'.1
      have hsub : line r.origin x.1 ⊆ flatHull (∅ ∪ (r.dom \ {x'.1})) := by
        rw [Set.empty_union]
        exact isFlat_flatHull (r.dom \ {x'.1}) r.origin
          (subset_flatHull (r.dom \ {x'.1}) ⟨r.horigin, fun h => hx' h.symm⟩)
          x.1 (subset_flatHull (r.dom \ {x'.1}) ⟨x.2, hne'⟩)
      exact r.hdom.2.1 x'.1 x'.2 (hsub hx'_mem)

/-- **Proposition 18.8.3 (2).** `r.dom ∩ r.rng = {r.origin}`. -/
lemma ProjectiveReper.dom_inter_rng (r : ProjectiveReper X) :
    r.dom ∩ r.rng = {r.origin} := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, ProjectiveReper.rng, Set.mem_range]
  constructor
  · rintro ⟨hy_dom, x, rfl⟩
    by_contra hne
    have hx : x.1 ≠ r.origin := fun h => by
      have : x = ⟨r.origin, r.horigin⟩ := Subtype.ext h
      exact hne (by rw [this, r.map_origin])
    have hm := r.map_mem x hx
    have hsub : line r.origin x.1 ⊆ flatHull (∅ ∪ (r.dom \ {r.toFun x})) := by
      rw [Set.empty_union]
      exact isFlat_flatHull (r.dom \ {r.toFun x}) r.origin
        (subset_flatHull (r.dom \ {r.toFun x}) ⟨r.horigin, fun h => hm.2.1 h.symm⟩)
        x.1 (subset_flatHull (r.dom \ {r.toFun x}) ⟨x.2, hm.2.2.symm⟩)
    exact r.hdom.2.1 (r.toFun x) hy_dom (hsub hm.1)
  · rintro rfl
    exact ⟨r.horigin, ⟨r.origin, r.horigin⟩, r.map_origin⟩

/-- **Proposition 18.8.3 (3).** In a projective space `X`, `r.rng` is maximal independent. -/
lemma ProjectiveReper.rng_isMaximalIndependent (hProj : IsProjective X) (r : ProjectiveReper X) :
    IsMaximalRelIndependent ∅ (Set.univ : Set X) r.rng := by
  have hEx : HasExchange X := (isRanked_and_hasExchange_of_isProjective hProj).2
  have hRk : IsRanked X := (isRanked_and_hasExchange_of_isProjective hProj).1
  have hind : IsRelIndependent (∅ : Set X) r.rng := by
    rintro b ⟨a, rfl⟩ hmem
    rw [Set.empty_union] at hmem
    by_cases hao : a.1 = r.origin
    · have ha_eq : a = ⟨r.origin, r.horigin⟩ := Subtype.ext hao
      rw [ha_eq, r.map_origin] at hmem
      have hex_fin : ∃ F : Finset X, (F : Set X) ⊆ r.rng \ {r.origin} ∧
          r.origin ∈ flatHull (F : Set X) := mem_flatHull_iff_exists_finset.mp hmem
      let P : ℕ → Prop := fun n => ∃ F : Finset X, F.card = n ∧
        (F : Set X) ⊆ r.rng \ {r.origin} ∧ r.origin ∈ flatHull (F : Set X)
      have hP : ∃ n, P n := by
        rcases hex_fin with ⟨F, hF1, hF2⟩
        exact ⟨F.card, F, rfl, hF1, hF2⟩
      classical
      let n := Nat.find hP
      obtain ⟨F, hFcard, hFsub, hoF⟩ := Nat.find_spec hP
      have hFind : IsIndependent (F : Set X) := by
        intro y hyF hy_in
        have hFerase : (F.erase y : Set X) = (F : Set X) \ {y} := Finset.coe_erase y F
        have hlt : (F.erase y).card < n := by
          rw [Finset.card_erase_of_mem hyF, hFcard]
          have : 0 < F.card := Finset.card_pos.mpr ⟨y, hyF⟩
          omega
        have ho_erase : r.origin ∈ flatHull (F.erase y : Set X) := by
          rw [hFerase]
          have hsub : (F : Set X) ⊆ flatHull ((F : Set X) \ {y}) := by
            intro z hz
            by_cases hzy : z = y
            · exact hzy ▸ hy_in
            · exact subset_flatHull _ ⟨hz, hzy⟩
          exact flatHull_minimal (isFlat_flatHull _) hsub hoF
        exact Nat.find_min hP hlt ⟨F.erase y, rfl,
          (Finset.coe_subset.mpr (Finset.erase_subset y F)).trans hFsub, ho_erase⟩
      have hF_dom : ∀ y ∈ F, ∃ x : r.dom, r.toFun x = y ∧ x.1 ∈ flatHull (F : Set X) := by
        intro y hyF
        rcases (hFsub hyF).1 with ⟨x, rfl⟩
        have hxo : x.1 ≠ r.origin := fun h =>
          (hFsub hyF).2 (by
            have : x = ⟨r.origin, r.horigin⟩ := Subtype.ext h
            rw [this, r.map_origin]; rfl)
        have hm := r.map_mem x hxo
        have hx_in : x.1 ∈ line r.origin (r.toFun x) := mem_line_right_of_mem hm.1 hm.2.1.symm
        exact ⟨x, rfl, isFlat_flatHull _ r.origin hoF (r.toFun x) (subset_flatHull _ hyF) hx_in⟩
      let g : F → X := fun y => (Classical.choose (hF_dom y.1 y.2)).1
      let G : Set X := Set.range g
      have hg_inj : Function.Injective g := by
        intro y₁ y₂ h
        have h1 := (Classical.choose_spec (hF_dom y₁.1 y₁.2)).1
        have h2 := (Classical.choose_spec (hF_dom y₂.1 y₂.2)).1
        have hx : Classical.choose (hF_dom y₁.1 y₁.2) = Classical.choose (hF_dom y₂.1 y₂.2) :=
          Subtype.ext h
        exact Subtype.ext (h1.symm.trans (by rw [hx, h2]))
      have hG_sub_F : G ⊆ flatHull (F : Set X) := by
        rintro _ ⟨y, rfl⟩; exact (Classical.choose_spec (hF_dom y.1 y.2)).2
      have hG_sub_dom : G ⊆ r.dom \ {r.origin} := by
        rintro _ ⟨y, rfl⟩
        refine ⟨(Classical.choose (hF_dom y.1 y.2)).2, fun h => ?_⟩
        have h1 := (Classical.choose_spec (hF_dom y.1 y.2)).1
        have h2 : Classical.choose (hF_dom y.1 y.2) = ⟨r.origin, r.horigin⟩ := Subtype.ext h
        rw [h2, r.map_origin] at h1
        exact (hFsub y.2).2 h1.symm
      have hG_ind : IsIndependent G :=
        (isIndependent_iff_relIndependent_empty _).mpr
          (isRelIndependent_subset r.hdom.2.1 (hG_sub_dom.trans Set.sdiff_subset))
      have hF_rk : rank (flatHull (F : Set X)) = #(F : Set X) := by
        have hFmax : IsMaximalRelIndependent ∅ (flatHull (F : Set X)) (F : Set X) := by
          refine ⟨subset_flatHull _, (isIndependent_iff_relIndependent_empty _).mp hFind,
            fun J hFJ hJsub hJ => ?_⟩
          apply Set.Subset.antisymm hFJ
          intro x hxJ; by_contra hxF
          have hsub : (F : Set X) ⊆ J \ {x} := fun z hz => ⟨hFJ hz, fun h => hxF (h ▸ hz)⟩
          exact hJ x hxJ (by rw [Set.empty_union]; exact flatHull_mono hsub (hJsub hxJ))
        exact (mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hEx _) hFmax).symm
      have hG_rk : rank (flatHull G) = #G := by
        have hGmax : IsMaximalRelIndependent ∅ (flatHull G) G := by
          refine ⟨subset_flatHull _, (isIndependent_iff_relIndependent_empty _).mp hG_ind,
            fun J hGJ hJsub hJ => ?_⟩
          apply Set.Subset.antisymm hGJ
          intro x hxJ; by_contra hxG
          have hsub : G ⊆ J \ {x} := fun z hz => ⟨hGJ hz, fun h => hxG (h ▸ hz)⟩
          exact hJ x hxJ (by rw [Set.empty_union]; exact flatHull_mono hsub (hJsub hxJ))
        exact (mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hEx _) hGmax).symm
      have hGF_mk : #G = #(F : Set X) := Cardinal.mk_range_eq g hg_inj
      have hG_fin : rank (flatHull G) < ℵ₀ := by
        rw [hG_rk, hGF_mk]
        exact Cardinal.lt_aleph0_iff_finite.mpr F.finite_toSet
      have hGF_eq : flatHull G = flatHull (F : Set X) :=
        hRk _ _ (isFlat_flatHull G) (isFlat_flatHull (F : Set X))
          (flatHull_minimal (isFlat_flatHull _) hG_sub_F) (by rw [hG_rk, hF_rk, hGF_mk]) hG_fin
      have ho_in : r.origin ∈ flatHull (∅ ∪ (r.dom \ {r.origin})) := by
        rw [Set.empty_union]
        exact flatHull_mono hG_sub_dom (hGF_eq.symm ▸ hoF)
      exact r.hdom.2.1 r.origin r.horigin ho_in
    · have hm := r.map_mem a hao
      have hrng_sub : r.rng \ {r.toFun a} ⊆ flatHull (r.dom \ {a.1}) := by
        rintro _ ⟨⟨x, rfl⟩, hne⟩
        have hxa : x.1 ≠ a.1 := fun h => hne (congrArg r.toFun (Subtype.ext h))
        by_cases hxo : x.1 = r.origin
        · have : x = ⟨r.origin, r.horigin⟩ := Subtype.ext hxo
          rw [this, r.map_origin]
          exact subset_flatHull _ ⟨r.horigin, fun h => hao h.symm⟩
        · exact isFlat_flatHull (r.dom \ {a.1}) r.origin
            (subset_flatHull (r.dom \ {a.1}) ⟨r.horigin, fun h => hao h.symm⟩)
            x.1 (subset_flatHull (r.dom \ {a.1}) ⟨x.2, hxa⟩) (r.map_mem x hxo).1
      have hba : r.toFun a ∈ flatHull (r.dom \ {a.1}) :=
        flatHull_minimal (isFlat_flatHull _) hrng_sub hmem
      have ha_in : a.1 ∈ flatHull (∅ ∪ (r.dom \ {a.1})) := by
        rw [Set.empty_union]
        exact isFlat_flatHull (r.dom \ {a.1}) r.origin
          (subset_flatHull (r.dom \ {a.1}) ⟨r.horigin, fun h => hao h.symm⟩)
          (r.toFun a) hba (mem_line_right_of_mem hm.1 hm.2.1.symm)
      exact r.hdom.2.1 a.1 a.2 ha_in
  have hspan : flatHull r.rng = Set.univ := by
    have hdom_sub : r.dom ⊆ flatHull r.rng := by
      intro x hx
      by_cases hxo : x = r.origin
      · subst hxo
        exact subset_flatHull _ ⟨⟨r.origin, r.horigin⟩, r.map_origin⟩
      · have hm := r.map_mem ⟨x, hx⟩ hxo
        exact isFlat_flatHull r.rng r.origin
          (subset_flatHull r.rng ⟨⟨r.origin, r.horigin⟩, r.map_origin⟩)
          (r.toFun ⟨x, hx⟩) (subset_flatHull r.rng ⟨⟨x, hx⟩, rfl⟩)
          (mem_line_right_of_mem hm.1 hm.2.1.symm)
    have hdom_span : Set.univ ⊆ flatHull r.dom := by
      have := subset_flatHull_union_of_isMaximalRelIndependent
        (hasKExchange_of_hasExchange hEx _) r.hdom
      simpa only [Set.empty_union] using this
    exact Set.eq_univ_of_univ_subset
      (hdom_span.trans (flatHull_minimal (isFlat_flatHull _) hdom_sub))
  refine ⟨Set.subset_univ _, hind, fun J hsub _ hJ => ?_⟩
  apply Set.Subset.antisymm hsub
  intro x hxJ; by_contra hxnot
  have hsub' : r.rng ⊆ J \ {x} := fun y hy => ⟨hsub hy, fun h => hxnot (h ▸ hy)⟩
  exact hJ x hxJ (by rw [Set.empty_union]; exact flatHull_mono hsub' (hspan.symm ▸ Set.mem_univ x))

/-- **Proposition 18.8.3 (4).** The inverse of a projective reper `r` in a projective space `X`. -/
noncomputable def ProjectiveReper.inv (hProj : IsProjective X) (r : ProjectiveReper X) :
    ProjectiveReper X where
  dom := r.rng
  hdom := r.rng_isMaximalIndependent hProj
  origin := r.origin
  horigin := ⟨⟨r.origin, r.horigin⟩, r.map_origin⟩
  toFun := fun y => (Classical.choose y.2).1
  map_origin := by
    have hmem : r.origin ∈ r.rng := ⟨⟨r.origin, r.horigin⟩, r.map_origin⟩
    have hspec : r.toFun (Classical.choose hmem) = r.origin := Classical.choose_spec hmem
    exact congrArg Subtype.val (r.injective (hspec.trans r.map_origin.symm))
  map_mem := fun y hy => by
    set x := Classical.choose y.2
    have hx : r.toFun x = y.1 := Classical.choose_spec y.2
    have hxo : x.1 ≠ r.origin := fun h => by
      have : x = ⟨r.origin, r.horigin⟩ := Subtype.ext h
      exact hy (hx.symm.trans (by rw [this, r.map_origin]))
    have hm := r.map_mem x hxo
    rw [hx] at hm
    exact ⟨mem_line_right_of_mem hm.1 hm.2.1.symm, hxo, hm.2.2.symm⟩

lemma ProjectiveReper.inv_toFun (hProj : IsProjective X) (r : ProjectiveReper X) (x : r.dom) :
    (r.inv hProj).toFun ⟨r.toFun x, x, rfl⟩ = x.1 := by
  dsimp only [ProjectiveReper.inv]
  have hmem : r.toFun x ∈ r.rng := ⟨x, rfl⟩
  have hspec : r.toFun (Classical.choose hmem) = r.toFun x := Classical.choose_spec hmem
  exact congrArg Subtype.val (r.injective hspec)

lemma ProjectiveReper.inv_rng (hProj : IsProjective X) (r : ProjectiveReper X) :
    (r.inv hProj).rng = r.dom := by
  ext x
  simp only [ProjectiveReper.rng, Set.mem_range]
  constructor
  · rintro ⟨y, rfl⟩; exact (Classical.choose y.2).2
  · intro hx; exact ⟨⟨r.toFun ⟨x, hx⟩, ⟨x, hx⟩, rfl⟩, r.inv_toFun hProj ⟨x, hx⟩⟩

/-- **Proposition 18.8.3 (5).** `H = flatHull (r.dom \ r.rng)` is a hyperplane in `X`,
and `Set.univ \ H` is affine and regular. -/
lemma ProjectiveReper.hyperplane_dom_sdiff_rng (hProj : IsProjective X) (r : ProjectiveReper X) :
    IsHyperplane (flatHull (r.dom \ r.rng)) Set.univ ∧
    IsAffine (Set.univ \ flatHull (r.dom \ r.rng) : Set X) ∧
    IsRegular (Set.univ \ flatHull (r.dom \ r.rng) : Set X) := by
  have hEx : HasExchange X := (isRanked_and_hasExchange_of_isProjective hProj).2
  have hsdiff : r.dom \ r.rng = r.dom \ {r.origin} := by
    ext x
    constructor
    · rintro ⟨hx1, hx2⟩
      exact ⟨hx1, fun h => hx2 (by rw [h]; exact ⟨⟨r.origin, r.horigin⟩, r.map_origin⟩)⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨hx1, fun hx_rng => hx2 (Set.mem_singleton_iff.mp (r.dom_inter_rng ▸ ⟨hx1, hx_rng⟩))⟩
  have hoH : r.origin ∉ flatHull (r.dom \ r.rng) := by
    rw [hsdiff]
    have := r.hdom.2.1 r.origin r.horigin
    simpa only [Set.empty_union] using this
  have hH_o : flatHull (insert r.origin (flatHull (r.dom \ r.rng))) = Set.univ := by
    rw [flatHull_insert_flatHull, hsdiff,
      Set.insert_sdiff_singleton, Set.insert_eq_of_mem r.horigin]
    apply Set.eq_univ_of_univ_subset
    have := subset_flatHull_union_of_isMaximalRelIndependent
      (hasKExchange_of_hasExchange hEx _) r.hdom
    simpa only [Set.empty_union] using this
  have hH : IsHyperplane (flatHull (r.dom \ r.rng)) Set.univ := by
    refine ⟨isFlat_flatHull _, isFlat_univ,
      ⟨Set.subset_univ _, fun h => hoH (h (Set.mem_univ r.origin))⟩, fun C hC hHC _ => ?_⟩
    by_cases hEq : C = flatHull (r.dom \ r.rng)
    · exact Or.inl hEq
    · right
      have hex : ∃ x ∈ C, x ∉ flatHull (r.dom \ r.rng) := by
        by_contra hall; push Not at hall
        exact hEq (Set.Subset.antisymm hall hHC)
      rcases hex with ⟨x, hxC, hxH⟩
      have ho_in : r.origin ∈ flatHull (insert x (flatHull (r.dom \ r.rng))) :=
        hEx _ (isFlat_flatHull _) r.origin hoH x (hH_o.symm ▸ Set.mem_univ x) hxH
      have hsub : insert r.origin (flatHull (r.dom \ r.rng)) ⊆ C :=
        Set.insert_subset (flatHull_minimal hC (Set.insert_subset hxC hHC) ho_in) hHC
      exact Set.eq_univ_of_univ_subset (hH_o ▸ flatHull_minimal hC hsub)
  exact ⟨hH, isAffine_and_isRegular_sdiff_of_isHyperplane hProj hH⟩

end ProjectiveReperDef

section ReperExtension

variable {X Y : Type u} [Liner X] [Liner Y]

private lemma ProjectiveReper.dom_subset_compl_rng_sdiff_dom
    (hProj : IsProjective X) (r : ProjectiveReper X) :
    r.dom ⊆ Set.univ \ flatHull (r.rng \ r.dom) := by
  have hsdiff : r.rng \ r.dom = r.rng \ {r.origin} := by
    ext x
    constructor
    · rintro ⟨hx1, hx2⟩; exact ⟨hx1, fun h => hx2 (h ▸ r.horigin)⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨hx1, fun hx_dom => hx2 (Set.mem_singleton_iff.mp (r.dom_inter_rng ▸ ⟨hx_dom, hx1⟩))⟩
  have hoH : r.origin ∉ flatHull (r.rng \ r.dom) := by
    rw [hsdiff]
    have := (r.rng_isMaximalIndependent hProj).2.1 r.origin ⟨⟨r.origin, r.horigin⟩, r.map_origin⟩
    simpa only [Set.empty_union] using this
  intro x hx
  refine ⟨Set.mem_univ x, fun hxH => ?_⟩
  by_cases hxo : x = r.origin
  · exact hoH (hxo ▸ hxH)
  · have hm := r.map_mem ⟨x, hx⟩ hxo
    have hrxH : r.toFun ⟨x, hx⟩ ∈ flatHull (r.rng \ r.dom) := by
      apply subset_flatHull
      refine ⟨⟨⟨x, hx⟩, rfl⟩, fun hdom => ?_⟩
      exact hm.2.1 (Set.mem_singleton_iff.mp (r.dom_inter_rng ▸ ⟨hdom, ⟨⟨x, hx⟩, rfl⟩⟩))
    have hline : line x (r.toFun ⟨x, hx⟩) = line r.origin x :=
      line_eq_of_mem (refl_right r.origin x) hm.1 hm.2.2.symm
    exact hoH (isFlat_flatHull _ x hxH (r.toFun ⟨x, hx⟩) hrxH (hline ▸ refl_left r.origin x))

/-- Helper: a reper-equivariant bijection `ψ : dom r ∪ rng r ≃ dom r' ∪ rng r'` restricts to
a bijection `r.dom ≃ r'.dom` sending `r.origin` to `r'.origin`. -/
private noncomputable def reperDomEquiv (r : ProjectiveReper X) (r' : ProjectiveReper Y)
    (ψ : (r.dom ∪ r.rng : Set X) ≃ (r'.dom ∪ r'.rng : Set Y))
    (hψ_dom : ∀ x : r.dom, (ψ ⟨x.1, Or.inl x.2⟩).1 ∈ r'.dom)
    (hψ_comm : ∀ x : r.dom,
      (ψ ⟨r.toFun x, Or.inr ⟨x, rfl⟩⟩).1 =
        r'.toFun ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩) :
    r.dom ≃ r'.dom := by
  have hψ_orig : (ψ ⟨r.origin, Or.inl r.horigin⟩).1 = r'.origin := by
    have h1 := hψ_comm ⟨r.origin, r.horigin⟩
    have hsub : (⟨r.toFun ⟨r.origin, r.horigin⟩, Or.inr ⟨⟨r.origin, r.horigin⟩, rfl⟩⟩ :
        (r.dom ∪ r.rng : Set X)) = ⟨r.origin, Or.inl r.horigin⟩ :=
      Subtype.ext r.map_origin
    rw [hsub] at h1
    by_contra hne
    exact (r'.map_mem ⟨_, hψ_dom ⟨r.origin, r.horigin⟩⟩ hne).2.2 h1.symm
  refine Equiv.ofBijective (fun x => ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩) ⟨?_, ?_⟩
  · intro x₁ x₂ h
    have hψ_eq : ψ ⟨x₁.1, Or.inl x₁.2⟩ = ψ ⟨x₂.1, Or.inl x₂.2⟩ :=
      Subtype.ext (congrArg (fun z : r'.dom => z.1) h)
    exact Subtype.ext (congrArg (fun z : (r.dom ∪ r.rng : Set X) => z.1) (ψ.injective hψ_eq))
  · intro y
    by_cases hyo : y.1 = r'.origin
    · exact ⟨⟨r.origin, r.horigin⟩, Subtype.ext (hψ_orig.trans hyo.symm)⟩
    · set x' := ψ.symm ⟨y.1, Or.inl y.2⟩
      rcases x'.2 with hx_dom | ⟨z, hz⟩
      · refine ⟨⟨x'.1, hx_dom⟩, Subtype.ext ?_⟩
        exact congrArg (fun z : (r'.dom ∪ r'.rng : Set Y) => z.1)
          (ψ.apply_symm_apply ⟨y.1, Or.inl y.2⟩)
      · exfalso
        have h1 := hψ_comm z
        have h2 : (ψ ⟨r.toFun z, Or.inr ⟨z, rfl⟩⟩).1 = y.1 := by
          have : (⟨r.toFun z, Or.inr ⟨z, rfl⟩⟩ : (r.dom ∪ r.rng : Set X)) = x' := Subtype.ext hz
          rw [this]
          exact congrArg Subtype.val (ψ.apply_symm_apply ⟨y.1, Or.inl y.2⟩)
        rw [h2] at h1
        exact hyo (Set.mem_singleton_iff.mp (r'.dom_inter_rng ▸ ⟨y.2, ⟨_, h1.symm⟩⟩))

/-- **Theorem 18.8.4 (Steiner case).** For two Steiner projective spaces `X, Y` of rank `≥ 3`,
every reper-equivariant bijection `ψ : dom r ∪ rng r ≃ dom r' ∪ rng r'` extends to a unique
liner isomorphism `Φ : LinerEquiv X Y`. -/
theorem existsUnique_linerEquiv_of_reper_equiv_steiner
    (hSX : IsSteiner X) (hProjX : IsProjective X) (hrkX : 3 ≤ rank (Set.univ : Set X))
    (hSY : IsSteiner Y) (hProjY : IsProjective Y)
    (r : ProjectiveReper X) (r' : ProjectiveReper Y)
    (ψ : (r.dom ∪ r.rng : Set X) ≃ (r'.dom ∪ r'.rng : Set Y))
    (hψ_dom : ∀ x : r.dom, (ψ ⟨x.1, Or.inl x.2⟩).1 ∈ r'.dom)
    (hψ_comm : ∀ x : r.dom,
      (ψ ⟨r.toFun x, Or.inr ⟨x, rfl⟩⟩).1 =
        r'.toFun ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩) :
    ∃! Φ : LinerEquiv X Y, ∀ x : (r.dom ∪ r.rng : Set X), Φ x.1 = (ψ x).1 := by
  have h3X : IsLong X 3 := fun L hL => (hSX.mk_line hL).ge
  have h3Y : IsLong Y 3 := fun L hL => (hSY.mk_line hL).ge
  have hExX : HasExchange X := (isRanked_and_hasExchange_of_isProjective hProjX).2
  have hExY : HasExchange Y := (isRanked_and_hasExchange_of_isProjective hProjY).2
  have hRegX : IsRegular X :=
    isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hProjX)
  have hRegY : IsRegular Y :=
    isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hProjY)
  have hDesX : IsDesarguesian X :=
    isDesarguesian_of_isSteiner_isKRegular_three hSX (isRegular_iff_forall_isKRegular.mp hRegX 3)
  have hDesY : IsDesarguesian Y :=
    isDesarguesian_of_isSteiner_isKRegular_three hSY (isRegular_iff_forall_isKRegular.mp hRegY 3)
  let fDom : r.dom ≃ r'.dom := reperDomEquiv r r' ψ hψ_dom hψ_comm
  have hrkEq : rank (Set.univ : Set X) = rank (Set.univ : Set Y) := by
    rw [← mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hExX _) r.hdom,
        ← mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hExY _) r'.hdom]
    exact Cardinal.mk_congr fDom
  have hrkY : 3 ≤ rank (Set.univ : Set Y) := hrkEq ▸ hrkX
  have hNoTh : ∀ {Z : Type u} [Liner Z],
    IsSteiner Z → IsProjective Z → ¬ HasThalesianComplement Z := by
    rintro Z _ hSZ hProjZ ⟨H, hH, hAffH, _⟩
    obtain ⟨a, b, hab⟩ := hAffH.exists_two_ne
    obtain ⟨c, hc, hca, hcb⟩ := hAffH.isLong_three.exists_third_point hab
    have hline : line a.1 b.1 = {a.1, b.1, c.1} := by
      have hmid : c.1 = midpoint hSZ a.1 b.1 := by
        have hc' : c.1 ∈ line a.1 b.1 := hc
        rw [line_eq_triple_midpoint hSZ a.1 b.1] at hc'
        rcases hc' with h | h | h
        · exact (hca (Subtype.ext h)).elim
        · exact (hcb (Subtype.ext h)).elim
        · exact h
      rw [line_eq_triple_midpoint hSZ a.1 b.1, hmid]
    obtain ⟨z, hzL, hzH⟩ := line_inter_hyperplane_nonempty hProjZ
      ⟨a.1, b.1, fun h => hab (Subtype.ext h), rfl⟩ hH
    rw [hline] at hzL
    rcases hzL with rfl | rfl | rfl
    · exact a.2.2 hzH
    · exact b.2.2 hzH
    · exact c.2.2 hzH
  let := projScalarDivisionRing X
  let := projScalarDivisionRing Y
  have hSc : Nonempty (ProjScalar X ≃+* ProjScalar Y) :=
    ⟨(projScalarEquivNeg (hNoTh hSX hProjX)).trans (projScalarEquivNeg (hNoTh hSY hProjY)).symm⟩
  obtain ⟨E⟩ := (nonempty_linerEquiv_iff_of_isDesarguesian_projective
    h3X hProjX hrkX hDesX h3Y hProjY hrkY hDesY).mpr ⟨hrkEq, hSc⟩
  let rE := r.map E
  let eEDom : r.dom ≃ rE.dom :=
    Equiv.ofBijective (fun x => ⟨E x.1, x.1, x.2, rfl⟩)
      ⟨fun _ _ h => Subtype.ext (E.injective (congrArg Subtype.val h)),
       fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
  obtain ⟨Ψ, hΨ⟩ := exists_aut_of_maximalIndependent_equiv
    h3Y hProjY hrkY hDesY rE.hdom r'.hdom (eEDom.symm.trans fDom)
  let Φ : LinerEquiv X Y :=
    { toEquiv := E.toEquiv.trans Ψ.toEquiv
      map_L_iff := fun {a b c} => by
        change L (Ψ (E a)) (Ψ (E b)) (Ψ (E c)) ↔ L a b c
        rw [Ψ.map_L_iff, E.map_L_iff] }
  have hΦ_dom : ∀ x : r.dom, Φ x.1 = (ψ ⟨x.1, Or.inl x.2⟩).1 := by
    intro x
    have h1 := hΨ (eEDom x)
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h1
    exact h1
  have hΦ_orig : Φ r.origin = r'.origin := by
    have h1 := hψ_comm ⟨r.origin, r.horigin⟩
    have hsub : (⟨r.toFun ⟨r.origin, r.horigin⟩, Or.inr ⟨⟨r.origin, r.horigin⟩, rfl⟩⟩ :
        (r.dom ∪ r.rng : Set X)) = ⟨r.origin, Or.inl r.horigin⟩ :=
      Subtype.ext r.map_origin
    rw [hsub] at h1
    have h2 : (ψ ⟨r.origin, Or.inl r.horigin⟩).1 = r'.origin := by
      by_contra hne
      exact (r'.map_mem ⟨_, hψ_dom ⟨r.origin, r.horigin⟩⟩ hne).2.2 h1.symm
    exact (hΦ_dom ⟨r.origin, r.horigin⟩).trans h2
  have hΦ_mid : ∀ a b : X, a ≠ b → Φ (midpoint hSX a b) = midpoint hSY (Φ a) (Φ b) := by
    intro a b hab
    have hmem : Φ (midpoint hSX a b) ∈ line (Φ a) (Φ b) :=
      Φ.mem_line_iff.mpr (midpoint_mem_line hSX a b)
    rw [line_eq_triple_midpoint hSY (Φ a) (Φ b)] at hmem
    rcases hmem with h | h | h
    · exact (midpoint_ne_left hSX hab (Φ.injective h)).elim
    · exact (midpoint_ne_right hSX hab (Φ.injective h)).elim
    · exact h
  have hΦ_ext : ∀ x : (r.dom ∪ r.rng : Set X), Φ x.1 = (ψ x).1 := by
    rintro ⟨y, hy | ⟨x, rfl⟩⟩
    · exact hΦ_dom ⟨y, hy⟩
    · by_cases hxo : x.1 = r.origin
      · have hx : x = ⟨r.origin, r.horigin⟩ := Subtype.ext hxo
        subst hx
        have hsub : (⟨r.toFun ⟨r.origin, r.horigin⟩, Or.inr ⟨⟨r.origin, r.horigin⟩, rfl⟩⟩ :
            (r.dom ∪ r.rng : Set X)) = ⟨r.origin, Or.inl r.horigin⟩ :=
          Subtype.ext r.map_origin
        rw [hsub]
        exact hΦ_dom ⟨r.origin, r.horigin⟩
      · have hm := r.map_mem x hxo
        have hrx_mid : r.toFun x = midpoint hSX r.origin x.1 := by
          have h1 := hm.1
          rw [line_eq_triple_midpoint hSX r.origin x.1] at h1
          rcases h1 with h | h | h
          · exact (hm.2.1 h).elim
          · exact (hm.2.2 h).elim
          · exact h
        have hψx_ne : (ψ ⟨x.1, Or.inl x.2⟩).1 ≠ r'.origin := fun h => by
          have h1 := hΦ_dom x
          rw [h, ← hΦ_orig] at h1
          exact hxo (Φ.injective h1)
        have hm' := r'.map_mem ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩ hψx_ne
        have hr'x_mid : r'.toFun ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩ =
            midpoint hSY r'.origin (ψ ⟨x.1, Or.inl x.2⟩).1 := by
          have h1 := hm'.1
          rw [line_eq_triple_midpoint hSY r'.origin (ψ ⟨x.1, Or.inl x.2⟩).1] at h1
          rcases h1 with h | h | h
          · exact (hm'.2.1 h).elim
          · exact (hm'.2.2 h).elim
          · exact h
        dsimp only
        rw [hψ_comm x, hrx_mid, hΦ_mid r.origin x.1 (Ne.symm hxo), hΦ_orig, hΦ_dom x, hr'x_mid]
  refine ⟨Φ, hΦ_ext, fun Φ' hΦ'_ext => ?_⟩
  set S : Set X := {x : X | Φ' x = Φ x}
  have hSflat : IsFlat S := by
    intro a ha b hb c hc
    by_cases hab : a = b
    · subst hab; rw [line_self] at hc; exact hc ▸ ha
    · rw [line_eq_triple_midpoint hSX a b] at hc
      rcases hc with rfl | rfl | rfl
      · exact ha
      · exact hb
      · have hΦ'_mid : Φ' (midpoint hSX a b) = midpoint hSY (Φ' a) (Φ' b) := by
          have hmem : Φ' (midpoint hSX a b) ∈ line (Φ' a) (Φ' b) :=
            Φ'.mem_line_iff.mpr (midpoint_mem_line hSX a b)
          rw [line_eq_triple_midpoint hSY (Φ' a) (Φ' b)] at hmem
          rcases hmem with h | h | h
          · exact (midpoint_ne_left hSX hab (Φ'.injective h)).elim
          · exact (midpoint_ne_right hSX hab (Φ'.injective h)).elim
          · exact h
        change Φ' (midpoint hSX a b) = Φ (midpoint hSX a b)
        rw [hΦ'_mid, hΦ_mid a b hab, ha, hb]
  have hspan : Set.univ ⊆ flatHull r.dom := by
    have := subset_flatHull_union_of_isMaximalRelIndependent
      (hasKExchange_of_hasExchange hExX _) r.hdom
    simpa only [Set.empty_union] using this
  ext x
  exact flatHull_minimal hSflat
    (fun z hz => (hΦ'_ext ⟨z, Or.inl hz⟩).trans (hΦ_ext ⟨z, Or.inl hz⟩).symm)
    (hspan (Set.mem_univ x))

/-- **Theorem 18.8.4 (4-long case).** For two 4-long Desarguesian projective spaces `X, Y`,
every reper-equivariant bijection `ψ : dom r ∪ rng r ≃ dom r' ∪ rng r'` and scalar ring
isomorphism `I : Scalar A ≃+* Scalar B` (where `A = X \ flatHull (rng r \ dom r)` and
`B = Y \ flatHull (rng r' \ dom r')`) extend to a unique liner isomorphism `Φ : LinerEquiv X Y`. -/
theorem existsUnique_linerEquiv_of_reper_equiv_fourLong
    (h4X : IsLong X 4) (hProjX : IsProjective X)
    (hDesX : IsDesarguesian X)
    (h4Y : IsLong Y 4) (hProjY : IsProjective Y)
    (hDesY : IsDesarguesian Y)
    (r : ProjectiveReper X) (r' : ProjectiveReper Y)
    (hAffA : IsAffineSpace (Set.univ \ flatHull (r.rng \ r.dom) : Set X))
    (hAffB : IsAffineSpace (Set.univ \ flatHull (r'.rng \ r'.dom) : Set Y))
    (hThA : IsThalesian (Set.univ \ flatHull (r.rng \ r.dom) : Set X))
    (hThB : IsThalesian (Set.univ \ flatHull (r'.rng \ r'.dom) : Set Y))
    (I : letI := thalesianScalarDivisionRing hAffA hThA
         letI := thalesianScalarDivisionRing hAffB hThB
         Scalar (Set.univ \ flatHull (r.rng \ r.dom) : Set X) ≃+*
           Scalar (Set.univ \ flatHull (r'.rng \ r'.dom) : Set Y))
    (ψ : (r.dom ∪ r.rng : Set X) ≃ (r'.dom ∪ r'.rng : Set Y))
    (hψ_dom : ∀ x : r.dom, (ψ ⟨x.1, Or.inl x.2⟩).1 ∈ r'.dom)
    (hψ_comm : ∀ x : r.dom,
      (ψ ⟨r.toFun x, Or.inr ⟨x, rfl⟩⟩).1 =
        r'.toFun ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩) :
    letI := thalesianScalarDivisionRing hAffA hThA
    letI := thalesianScalarDivisionRing hAffB hThB
    ∃! Φ : LinerEquiv X Y,
      (∀ x : (r.dom ∪ r.rng : Set X), Φ x.1 = (ψ x).1) ∧
      ∃ φ : LinerEquiv (Set.univ \ flatHull (r.rng \ r.dom) : Set X)
          (Set.univ \ flatHull (r'.rng \ r'.dom) : Set Y),
        (∀ a, (φ a).1 = Φ a.1) ∧ φ.mapScalarRingEquiv hAffA hAffB hThA = I := by
  let := thalesianScalarDivisionRing hAffA hThA
  let := thalesianScalarDivisionRing hAffB hThB
  set H := flatHull (r.rng \ r.dom)
  set H' := flatHull (r'.rng \ r'.dom)
  let A := (Set.univ \ H : Set X)
  let B := (Set.univ \ H' : Set Y)
  have h3X : IsLong X 3 := fun L hL => le_trans (by norm_num) (h4X L hL)
  have h3Y : IsLong Y 3 := fun L hL => le_trans (by norm_num) (h4Y L hL)
  have hH : IsHyperplane H Set.univ := by
    have h := ((r.inv hProjX).hyperplane_dom_sdiff_rng hProjX).1
    rwa [r.inv_rng hProjX] at h
  have hH' : IsHyperplane H' Set.univ := by
    have h := ((r'.inv hProjY).hyperplane_dom_sdiff_rng hProjY).1
    rwa [r'.inv_rng hProjY] at h
  have hDesA : IsDesarguesian A := isDesarguesian_sdiff_of_isProjective hProjX hDesX hH.1
  have hDesB : IsDesarguesian B := isDesarguesian_sdiff_of_isProjective hProjY hDesY hH'.1
  have hdomA : r.dom ⊆ Set.univ \ H := r.dom_subset_compl_rng_sdiff_dom hProjX
  have hdom'B : r'.dom ⊆ Set.univ \ H' := r'.dom_subset_compl_rng_sdiff_dom hProjY
  have hPCA : IsProjectiveCompletion A := by
    refine ⟨⟨h3X, ?_⟩, hProjX, fun hrk2 => ?_⟩
    · rw [Set.sdiff_sdiff_cancel_left (Set.subset_univ _), flatHull_eq_self hH.1]
      exact hH.2.2.1.ne
    · have : (3 : Cardinal) ≤ 2 := hAffA.three_le_rank.trans hrk2.le
      norm_num at this
  have hPCB : IsProjectiveCompletion B := by
    refine ⟨⟨h3Y, ?_⟩, hProjY, fun hrk2 => ?_⟩
    · rw [Set.sdiff_sdiff_cancel_left (Set.subset_univ _), flatHull_eq_self hH'.1]
      exact hH'.2.2.1.ne
    · have : (3 : Cardinal) ≤ 2 := hAffB.three_le_rank.trans hrk2.le
      norm_num at this
  -- Lift r.dom and r'.dom to maximal independent sets MA ⊆ A and MB ⊆ B
  let MA : Set A := {a : A | a.1 ∈ r.dom}
  let MB : Set B := {b : B | b.1 ∈ r'.dom}
  have hvalMA : Subtype.val '' MA = r.dom := by
    ext x; simp only [Set.mem_image, MA, Set.mem_ofPred_eq]
    exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ ha, fun hx => ⟨⟨x, hdomA hx⟩, hx, rfl⟩⟩
  have hvalMB : Subtype.val '' MB = r'.dom := by
    ext y; simp only [Set.mem_image, MB, Set.mem_ofPred_eq]
    exact ⟨fun ⟨b, hb, hby⟩ => hby ▸ hb, fun hy => ⟨⟨y, hdom'B hy⟩, hy, rfl⟩⟩
  have hMA_max : IsMaximalRelIndependent ∅ (Set.univ : Set A) MA := by
    have hExX : HasExchange X := (isRanked_and_hasExchange_of_isProjective hProjX).2
    have hspan_dom : flatHull r.dom = Set.univ := by
      apply Set.eq_univ_of_univ_subset
      have := subset_flatHull_union_of_isMaximalRelIndependent
        (hasKExchange_of_hasExchange hExX _) r.hdom
      simpa only [Set.empty_union] using this
    refine ⟨Set.subset_univ _, ?_, fun J hsub _ hJ => ?_⟩
    · intro a ha hmem
      rw [Set.empty_union] at hmem
      have h1 : a.1 ∈ flatHull (r.dom \ {a.1}) := by
        have hsub' : Subtype.val '' (MA \ {a}) = r.dom \ {a.1} := by
          ext x; simp only [Set.mem_image, Set.mem_sdiff,
            Set.mem_singleton_iff, MA, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨z, ⟨hz, hza⟩, rfl⟩; exact ⟨hz, fun h => hza (Subtype.ext h)⟩
          · rintro ⟨hx, hxa⟩; exact ⟨⟨x, hdomA hx⟩,
            ⟨hx, fun h => hxa (congrArg Subtype.val h)⟩, rfl⟩
        rw [← hsub']
        exact image_flatHull_subset_flatHull_image _ ⟨a, hmem, rfl⟩
      exact r.hdom.2.1 a.1 ha (by rw [Set.empty_union]; exact h1)
    · apply Set.Subset.antisymm hsub
      intro a haJ; by_contra haMA
      have hsub' : MA ⊆ J \ {a} := fun z hz => ⟨hsub hz, fun h => haMA (h ▸ hz)⟩
      have hflatJ : flatHull (J \ {a}) = Set.univ := by
        have hnotH : ¬ Subtype.val '' flatHull (J \ {a}) ⊆ flatHull (Set.univ \ A) := by
          intro h
          have hoA : (⟨r.origin, hdomA r.horigin⟩ : A) ∈ flatHull (J \ {a}) :=
            subset_flatHull _ (hsub' r.horigin)
          have := h ⟨_, hoA, rfl⟩
          rw [Set.sdiff_sdiff_cancel_left (Set.subset_univ _), flatHull_eq_self hH.1] at this
          exact (hdomA r.horigin).2 this
        have hpre := preimage_flatHull_eq_of_isProjectiveCompletion hPCA hAffA.isLong_three
          (isFlat_flatHull (J \ {a})) hnotH
        have hdom_sub : r.dom ⊆ flatHull (Subtype.val '' flatHull (J \ {a})) := by
          rw [← hvalMA]
          exact flatHull_mono (Set.image_mono (hsub'.trans (subset_flatHull _))) |> fun h =>
            (subset_flatHull _).trans h
        have huniv : flatHull (Subtype.val '' flatHull (J \ {a})) = Set.univ :=
          Set.eq_univ_of_univ_subset (hspan_dom ▸ flatHull_minimal (isFlat_flatHull _) hdom_sub)
        rw [← hpre, huniv, Set.preimage_univ]
      exact hJ a haJ (by rw [Set.empty_union, hflatJ]; exact Set.mem_univ a)
  have hMB_max : IsMaximalRelIndependent ∅ (Set.univ : Set B) MB := by
    have hExY : HasExchange Y := (isRanked_and_hasExchange_of_isProjective hProjY).2
    have hspan_dom : flatHull r'.dom = Set.univ := by
      apply Set.eq_univ_of_univ_subset
      have := subset_flatHull_union_of_isMaximalRelIndependent
        (hasKExchange_of_hasExchange hExY _) r'.hdom
      simpa only [Set.empty_union] using this
    refine ⟨Set.subset_univ _, ?_, fun J hsub _ hJ => ?_⟩
    · intro b hb hmem
      rw [Set.empty_union] at hmem
      have h1 : b.1 ∈ flatHull (r'.dom \ {b.1}) := by
        have hsub' : Subtype.val '' (MB \ {b}) = r'.dom \ {b.1} := by
          ext y; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff,
            MB, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨z, ⟨hz, hzb⟩, rfl⟩; exact ⟨hz, fun h => hzb (Subtype.ext h)⟩
          · rintro ⟨hy, hyb⟩; exact ⟨⟨y, hdom'B hy⟩,
            ⟨hy, fun h => hyb (congrArg Subtype.val h)⟩, rfl⟩
        rw [← hsub']
        exact image_flatHull_subset_flatHull_image _ ⟨b, hmem, rfl⟩
      exact r'.hdom.2.1 b.1 hb (by rw [Set.empty_union]; exact h1)
    · apply Set.Subset.antisymm hsub
      intro b hbJ; by_contra hbMB
      have hsub' : MB ⊆ J \ {b} := fun z hz => ⟨hsub hz, fun h => hbMB (h ▸ hz)⟩
      have hflatJ : flatHull (J \ {b}) = Set.univ := by
        have hnotH : ¬ Subtype.val '' flatHull (J \ {b}) ⊆ flatHull (Set.univ \ B) := by
          intro h
          have hoB : (⟨r'.origin, hdom'B r'.horigin⟩ : B) ∈ flatHull (J \ {b}) :=
            subset_flatHull _ (hsub' r'.horigin)
          have := h ⟨_, hoB, rfl⟩
          rw [Set.sdiff_sdiff_cancel_left (Set.subset_univ _), flatHull_eq_self hH'.1] at this
          exact (hdom'B r'.horigin).2 this
        have hpre := preimage_flatHull_eq_of_isProjectiveCompletion hPCB hAffB.isLong_three
          (isFlat_flatHull (J \ {b})) hnotH
        have hdom_sub : r'.dom ⊆ flatHull (Subtype.val '' flatHull (J \ {b})) := by
          rw [← hvalMB]
          exact (subset_flatHull _).trans (flatHull_mono (Set.image_mono
            (hsub'.trans (subset_flatHull _))))
        have huniv : flatHull (Subtype.val '' flatHull (J \ {b})) = Set.univ :=
          Set.eq_univ_of_univ_subset (hspan_dom ▸ flatHull_minimal (isFlat_flatHull _) hdom_sub)
        rw [← hpre, huniv, Set.preimage_univ]
      exact hJ b hbJ (by rw [Set.empty_union, hflatJ]; exact Set.mem_univ b)
  let fDom : r.dom ≃ r'.dom := reperDomEquiv r r' ψ hψ_dom hψ_comm
  let eMA : r.dom ≃ MA :=
    Equiv.ofBijective (fun x => ⟨⟨x.1, hdomA x.2⟩, x.2⟩)
      ⟨fun _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h),
       fun ⟨⟨x, _⟩, hx⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
  let eMB : r'.dom ≃ MB :=
    Equiv.ofBijective (fun y => ⟨⟨y.1, hdom'B y.2⟩, y.2⟩)
      ⟨fun _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h),
       fun ⟨⟨y, _⟩, hy⟩ => ⟨⟨y, hy⟩, rfl⟩⟩
  let fM : MA ≃ MB := (eMA.symm.trans fDom).trans eMB
  obtain ⟨φ, ⟨hφ_ext, hφ_sc⟩, hφ_uniq⟩ :=
    existsUnique_linerEquiv_of_maximalIndependent_equiv hAffA hAffB hDesA hDesB hMA_max hMB_max fM I
  obtain ⟨Φ, hΦ_ext, hΦ_uniq⟩ :=
    existsUnique_linerEquiv_of_isProjectiveCompletion hPCA hPCB hAffA.isLong_three φ
  have hΦ_H : Φ '' H = H' := by
    ext y
    constructor
    · rintro ⟨x, hxH, rfl⟩
      by_contra hnot
      set b : B := ⟨Φ x, Set.mem_univ _, hnot⟩
      have h1 : Φ (φ.symm b).1 = Φ x := by
        rw [hΦ_ext (φ.symm b)]; exact congrArg Subtype.val (φ.apply_symm_apply b)
      exact (φ.symm b).2.2 ((Φ.injective h1) ▸ hxH)
    · intro hyH'
      refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
      by_contra hnot
      set a : A := ⟨Φ.symm y, Set.mem_univ _, hnot⟩
      have h1 := hΦ_ext a
      rw [Φ.apply_symm_apply] at h1
      exact (φ a).2.2 (h1 ▸ hyH')
  have hΦ_dom : ∀ x : r.dom, Φ x.1 = (ψ ⟨x.1, Or.inl x.2⟩).1 := by
    intro x
    have h1 := hΦ_ext ⟨x.1, hdomA x.2⟩
    have h2 := hφ_ext (eMA x)
    simp only [fM, Equiv.trans_apply, Equiv.symm_apply_apply] at h2
    exact h1.trans (congrArg Subtype.val h2)
  have hΦ_orig : Φ r.origin = r'.origin := by
    have h1 := hψ_comm ⟨r.origin, r.horigin⟩
    have hsub : (⟨r.toFun ⟨r.origin, r.horigin⟩, Or.inr ⟨⟨r.origin, r.horigin⟩, rfl⟩⟩ :
        (r.dom ∪ r.rng : Set X)) = ⟨r.origin, Or.inl r.horigin⟩ :=
      Subtype.ext r.map_origin
    rw [hsub] at h1
    have h2 : (ψ ⟨r.origin, Or.inl r.horigin⟩).1 = r'.origin := by
      by_contra hne
      exact (r'.map_mem ⟨_, hψ_dom ⟨r.origin, r.horigin⟩⟩ hne).2.2 h1.symm
    exact (hΦ_dom ⟨r.origin, r.horigin⟩).trans h2
  have hΦ_all : ∀ x : (r.dom ∪ r.rng : Set X), Φ x.1 = (ψ x).1 := by
    rintro ⟨y, hy | ⟨x, rfl⟩⟩
    · exact hΦ_dom ⟨y, hy⟩
    · by_cases hxo : x.1 = r.origin
      · have hx : x = ⟨r.origin, r.horigin⟩ := Subtype.ext hxo
        subst hx
        have hsub : (⟨r.toFun ⟨r.origin, r.horigin⟩, Or.inr ⟨⟨r.origin, r.horigin⟩, rfl⟩⟩ :
            (r.dom ∪ r.rng : Set X)) = ⟨r.origin, Or.inl r.horigin⟩ :=
          Subtype.ext r.map_origin
        rw [hsub]
        exact hΦ_dom ⟨r.origin, r.horigin⟩
      · have hm := r.map_mem x hxo
        have hrxH : r.toFun x ∈ H := by
          apply subset_flatHull
          refine ⟨⟨x, rfl⟩, fun hdom => ?_⟩
          exact hm.2.1 (Set.mem_singleton_iff.mp (r.dom_inter_rng ▸ ⟨hdom, ⟨x, rfl⟩⟩))
        have hΦrx_H' : Φ (r.toFun x) ∈ H' := hΦ_H ▸ ⟨r.toFun x, hrxH, rfl⟩
        have hΦrx_L : Φ (r.toFun x) ∈ line r'.origin (ψ ⟨x.1, Or.inl x.2⟩).1 := by
          rw [← hΦ_orig, ← hΦ_dom x]
          exact Φ.mem_line_iff.mpr hm.1
        have hψx_ne : (ψ ⟨x.1, Or.inl x.2⟩).1 ≠ r'.origin := fun h => by
          have h1 := hΦ_dom x
          rw [h, ← hΦ_orig] at h1
          exact hxo (Φ.injective h1)
        have hm' := r'.map_mem ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩ hψx_ne
        have hr'xH' : r'.toFun ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩ ∈ H' := by
          apply subset_flatHull
          refine ⟨⟨_, rfl⟩, fun hdom => ?_⟩
          exact hm'.2.1 (Set.mem_singleton_iff.mp (r'.dom_inter_rng ▸ ⟨hdom, ⟨_, rfl⟩⟩))
        have hinter : (line r'.origin (ψ ⟨x.1, Or.inl x.2⟩).1 ∩ H').Subsingleton :=
          inter_subsingleton_of_isProflat (isProflat_of_isFlat hH'.1)
            (hdom'B r'.horigin).2 (hdom'B (hψ_dom x)).2
        rw [hψ_comm x]
        exact hinter ⟨hΦrx_L, hΦrx_H'⟩ ⟨hm'.1, hr'xH'⟩
  refine ⟨Φ, ⟨hΦ_all, φ, fun a => (hΦ_ext a).symm, hφ_sc⟩,
    fun Φ' ⟨hΦ'_all, φ', hφ'_eq, hφ'_sc⟩ => ?_⟩
  have hφ'_dom : ∀ x : MA, φ' x.1 = (fM x).1 := by
    intro x
    apply Subtype.ext
    rw [hφ'_eq x.1, hΦ'_all ⟨x.1.1, Or.inl x.2⟩, ← hΦ_dom ⟨x.1.1, x.2⟩, hΦ_ext x.1, hφ_ext x]
  have hφ_eq : φ' = φ := hφ_uniq φ' ⟨hφ'_dom, hφ'_sc⟩
  exact hΦ_uniq Φ' (fun a => (hφ'_eq a).symm.trans (by rw [hφ_eq]))

/-- **Corollary 18.8.5.** Let `r, r'` be two projective repers in a Desarguesian projective
space `X`. Every reper-equivariant bijection `ψ : dom r ∪ rng r ≃ dom r' ∪ rng r'` extends
to an automorphism `Φ : LinerEquiv X X`. -/
theorem exists_aut_of_reper_equiv
    (h3 : IsLong X 3) (hProj : IsProjective X) (hrk : 3 ≤ rank (Set.univ : Set X))
    (hDes : IsDesarguesian X)
    (r r' : ProjectiveReper X)
    (ψ : (r.dom ∪ r.rng : Set X) ≃ (r'.dom ∪ r'.rng : Set X))
    (hψ_dom : ∀ x : r.dom, (ψ ⟨x.1, Or.inl x.2⟩).1 ∈ r'.dom)
    (hψ_comm : ∀ x : r.dom,
      (ψ ⟨r.toFun x, Or.inr ⟨x, rfl⟩⟩).1 =
        r'.toFun ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩) :
    ∃ Φ : LinerEquiv X X, ∀ x : (r.dom ∪ r.rng : Set X), Φ x.1 = (ψ x).1 := by
  by_cases h4 : IsLong X 4
  · set H := flatHull (r.rng \ r.dom)
    set H' := flatHull (r'.rng \ r'.dom)
    let A := (Set.univ \ H : Set X)
    let B := (Set.univ \ H' : Set X)
    have hH_all := (r.inv hProj).hyperplane_dom_sdiff_rng hProj
    rw [r.inv_rng hProj] at hH_all
    have hH'_all := (r'.inv hProj).hyperplane_dom_sdiff_rng hProj
    rw [r'.inv_rng hProj] at hH'_all
    have h3_sdiff : ∀ {K : Set X}, IsHyperplane K Set.univ → IsLong (Set.univ \ K : Set X) 3 := by
      rintro K hK S ⟨a, b, hab, rfl⟩
      have hab' : a.1 ≠ b.1 := fun e => hab (Subtype.ext e)
      have h4L : (4 : Cardinal.{u}) ≤ #(line a.1 b.1) := h4 _ ⟨a.1, b.1, hab', rfl⟩
      have hinter : (line a.1 b.1 ∩ K).Subsingleton :=
        inter_subsingleton_of_isProflat (isProflat_of_isFlat hK.1) a.2.2 b.2.2
      have hle1 : #(line a.1 b.1 ∩ K : Set X) ≤ 1 :=
        Cardinal.mk_le_one_iff_set_subsingleton.mpr hinter
      have hcard_eq : #(line a b : Set (Set.univ \ K : Set X)) = #(line a.1 b.1 \ K : Set X) :=
        Cardinal.mk_congr
          { toFun := fun x => ⟨x.1.1, x.2, x.1.2.2⟩
            invFun := fun y => ⟨⟨y.1, trivial, y.2.2⟩, y.2.1⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hcard_eq]
      have hdisj : Disjoint (line a.1 b.1 \ K) (line a.1 b.1 ∩ K) :=
        Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
      have hadd : #(line a.1 b.1 \ K : Set X) + #(line a.1 b.1 ∩ K : Set X) = #(line a.1 b.1) := by
        rw [← Cardinal.mk_union_of_disjoint hdisj, Set.sdiff_union_inter]
      by_contra hlt; push Not at hlt
      have hsum : #(line a.1 b.1) < 4 := by
        rw [← hadd]
        have h3' : #(line a.1 b.1 \ K : Set X) ≤ 2 :=
          cardinal_le_nat_of_lt_succ (by norm_num; exact hlt)
        have hle3 : #(line a.1 b.1 \ K : Set X) + #(line a.1 b.1 ∩ K : Set X) ≤ 2 + 1 :=
          add_le_add h3' hle1
        exact hle3.trans_lt (by norm_num)
      exact not_lt_of_ge h4L hsum
    have h3A : IsLong A 3 := h3_sdiff hH_all.1
    have h3B : IsLong B 3 := h3_sdiff hH'_all.1
    have hrk_sdiff : ∀ {K : Set X}, IsHyperplane K Set.univ → IsLong (Set.univ \ K : Set X) 3 →
        3 ≤ rank (Set.univ : Set (Set.univ \ K : Set X)) := by
      intro K hK h3K
      have hPC : IsProjectiveCompletion (Set.univ \ K : Set X) := by
        refine ⟨⟨h3, ?_⟩, hProj, fun hrk2 => ?_⟩
        · rw [Set.sdiff_sdiff_cancel_left (Set.subset_univ _), flatHull_eq_self hK.1]
          exact hK.2.2.1.ne
        · rw [Set.sdiff_sdiff_cancel_left (Set.subset_univ _)]
          by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
          have e : LinerEquiv (Set.univ \ K : Set X) X :=
            { toEquiv := Equiv.ofBijective Subtype.val
                ⟨Subtype.val_injective,
                fun x => ⟨⟨x, Set.mem_univ x, by rw [hempty]; exact id⟩, rfl⟩⟩
              map_L_iff := fun {_ _ _} => Iff.rfl }
          have h1 := e.rank_image Set.univ
          rw [Set.image_univ, e.surjective.range_eq] at h1
          have : (3 : Cardinal) ≤ 2 := hrk.trans (h1.trans hrk2).le
          norm_num at this
      rwa [rank_eq_of_isProjectiveCompletion hPC h3K]
    have hAffA : IsAffineSpace A := ⟨h3A, hH_all.2.1, hH_all.2.2, hrk_sdiff hH_all.1 h3A⟩
    have hAffB : IsAffineSpace B := ⟨h3B, hH'_all.2.1, hH'_all.2.2, hrk_sdiff hH'_all.1 h3B⟩
    have hThA : IsThalesian A :=
      isThalesian_of_isDesarguesian_isProclus
      (isDesarguesian_sdiff_of_isProjective hProj hDes hH_all.1.1)
        (isProclus_of_isPlayfair hAffA.isPlayfair)
    have hThB : IsThalesian B :=
      isThalesian_of_isDesarguesian_isProclus
      (isDesarguesian_sdiff_of_isProjective hProj hDes hH'_all.1.1)
        (isProclus_of_isPlayfair hAffB.isPlayfair)
    obtain ⟨eAB⟩ := nonempty_linerEquiv_sdiff_hyperplanes h3 hProj hrk hDes hH_all.1 hH'_all.1
    let := thalesianScalarDivisionRing hAffA hThA
    let := thalesianScalarDivisionRing hAffB hThB
    let I := eAB.mapScalarRingEquiv hAffA hAffB hThA
    obtain ⟨Φ, ⟨hΦ, _⟩, _⟩ :=
      existsUnique_linerEquiv_of_reper_equiv_fourLong h4 hProj hDes h4 hProj hDes
        r r' hAffA hAffB hThA hThB I ψ hψ_dom hψ_comm
    exact ⟨Φ, hΦ⟩
  · obtain ⟨μ, hμ⟩ := isKBalanced_two_of_isLong_three_and_isProjective h3 hProj
    have hμ3 : μ = 3 := by
      have hlt4 : μ < 4 := by
        by_contra hge; push Not at hge
        exact h4 (fun L hL => hge.trans (hμ.mk_line hL).symm.le)
      obtain ⟨a, _, b, _, hab⟩ :=
        exists_pair_ne_of_two_le_mk ((le_trans (by norm_num) hrk).trans (rank_le_mk _))
      have h3le : (3 : Cardinal.{u}) ≤ μ :=
        (h3 (line a b) ⟨a, b, hab, rfl⟩).trans (hμ.mk_line_pair hab).le
      exact cardinal_eq_nat_of_le_of_lt (n := 3) (by simpa using h3le) (by simpa using hlt4)
    have hS : IsSteiner X := by rw [IsSteiner, ← hμ3]; exact hμ
    obtain ⟨Φ, hΦ, _⟩ :=
      existsUnique_linerEquiv_of_reper_equiv_steiner hS hProj hrk hS hProj r r' ψ hψ_dom hψ_comm
    exact ⟨Φ, hΦ⟩

end ReperExtension

section ProjectiveFrames

variable {X : Type u} [Liner X]

/-- **Definition 18.8.6.** A subset `M ⊆ X` of a projective space `X` of finite rank is a
projective frame if `#M = rank Set.univ + 1` and `M \ {x}` is independent for every `x ∈ M`. -/
def IsProjectiveFrame (M : Set X) : Prop :=
  rank (Set.univ : Set X) < ℵ₀ ∧
  #M = rank (Set.univ : Set X) + 1 ∧
  ∀ x ∈ M, IsIndependent (M \ {x})

/-- **Proposition 18.8.7.** Let `M` be a projective frame in a projective space `X` of finite
rank `≥ 3`, and let `o, u ∈ M` be distinct points. There exists a projective reper `r` in `X`
with `r.dom = M \ {u}`, `r.origin = o`, `{r e} = line o e ∩ flatHull (M \ {o, e})` and
`flatHull (M \ {o, e}) = flatHull (insert (r e) (M \ {o, u, e}))` for every `e ∈ M \ {o, u}`,
and `{u} = ⋂ e, flatHull (insert (r e) (M \ {o, u, e}))`. -/
theorem exists_reper_of_isProjectiveFrame (hProj : IsProjective X)
    (hrk : 3 ≤ rank (Set.univ : Set X))
    {M : Set X} (hM : IsProjectiveFrame M) {o u : X} (ho : o ∈ M) (hu : u ∈ M) (hou : o ≠ u) :
    ∃ r : ProjectiveReper X,
      r.dom = M \ {u} ∧
      r.origin = o ∧
      (∀ e : r.dom, e.1 ≠ o →
        line o e.1 ∩ flatHull (M \ {o, e.1}) = {r.toFun e} ∧
        flatHull (M \ {o, e.1}) = flatHull (insert (r.toFun e) (M \ {o, u, e.1}))) ∧
      ({u} : Set X) = ⋂ e : {e : r.dom // e.1 ≠ o},
        flatHull (insert (r.toFun e.1) (M \ {o, u, e.1.1})) := by
  have hEx : HasExchange X := (isRanked_and_hasExchange_of_isProjective hProj).2
  have hRk : IsRanked X := (isRanked_and_hasExchange_of_isProjective hProj).1
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hM.1
  have hn3 : 3 ≤ n := Nat.cast_le.mp (hn ▸ hrk)
  have hM_card : #M = ((n + 1 : ℕ) : Cardinal.{u}) := by
    rw [hM.2.1, hn]; norm_cast
  have hM_fin : M.Finite :=
    Cardinal.lt_aleph0_iff_finite.mp (hM_card ▸ Cardinal.lt_aleph0.mpr ⟨n + 1, rfl⟩)
  have hmax_sdiff : ∀ x ∈ M, IsMaximalRelIndependent ∅ (Set.univ : Set X) (M \ {x}) := by
    intro x hxM
    have hcard : #(M \ {x} : Set X) = (n : Cardinal.{u}) :=
      mk_sdiff_singleton_eq hxM (by simpa using hM_card)
    refine ⟨Set.subset_univ _, (isIndependent_iff_relIndependent_empty _).mp (hM.2.2 x hxM),
      fun J hsub _ hJ => ?_⟩
    obtain ⟨K, hJK, hKmax⟩ := exists_maximal_relIndependent ∅ (Set.univ : Set X)
      (Set.subset_univ J) hJ
    have hKcard : #K = (n : Cardinal.{u}) :=
      (mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hEx _) hKmax).trans hn
    have hKfin : K.Finite :=
      Cardinal.lt_aleph0_iff_finite.mp (hKcard ▸ Cardinal.lt_aleph0.mpr ⟨n, rfl⟩)
    have hsubK : M \ {x} ⊆ K := hsub.trans hJK
    have hEqK : M \ {x} = K := by
      by_contra hne
      have hss : M \ {x} ⊂ K := hsubK.ssubset_of_ne hne
      rcases Set.exists_of_ssubset hss with ⟨z, hzK, hznot⟩
      have hlt : #(M \ {x} : Set X) < #K :=
        (Cardinal.mk_le_mk_of_subset (show (M \ {x} : Set X) ⊆ K \ {z} from
          fun y hy => ⟨hsubK hy, fun h => hznot (h ▸ hy)⟩)).trans_lt
          (mk_diff_singleton_lt hzK hKfin)
      rw [hcard, hKcard] at hlt
      exact lt_irrefl _ hlt
    exact Set.Subset.antisymm hsub (hJK.trans hEqK.symm.subset)
  have hHyp_e : ∀ e ∈ M, e ≠ o → IsHyperplane (flatHull (M \ {o, e})) Set.univ := by
    intro e heM heo
    have hind : IsIndependent (M \ {o, e}) :=
      (isIndependent_iff_relIndependent_empty _).mpr
        (isRelIndependent_subset ((isIndependent_iff_relIndependent_empty _).mp (hM.2.2 o ho))
          (fun x hx => ⟨hx.1, fun h => hx.2 (Or.inl h)⟩))
    have hcard_oe : #(M \ {o, e} : Set X) = ((n - 1 : ℕ) : Cardinal.{u}) := by
      have h1 : M \ {o, e} = (M \ {o}) \ {e} := by
        ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [h1]
      have hmo : #(M \ {o} : Set X) = (n : Cardinal.{u}) :=
        mk_sdiff_singleton_eq ho (by simpa using hM_card)
      have hmo' : #(M \ {o} : Set X) = ((n - 1 : ℕ) : Cardinal.{u}) + 1 := by
        rw [hmo]; norm_cast; omega
      exact mk_sdiff_singleton_eq ⟨heM, heo⟩ (by simpa using hmo')
    have hmax_oe : IsMaximalRelIndependent ∅ (flatHull (M \ {o, e})) (M \ {o, e}) := by
      refine ⟨subset_flatHull _, (isIndependent_iff_relIndependent_empty _).mp hind,
        fun J hsub hJsub hJ => ?_⟩
      apply Set.Subset.antisymm hsub
      intro x hxJ; by_contra hxnot
      have hsub' : M \ {o, e} ⊆ J \ {x} := fun y hy => ⟨hsub hy, fun h => hxnot (h ▸ hy)⟩
      exact hJ x hxJ (by rw [Set.empty_union]; exact flatHull_mono hsub' (hJsub hxJ))
    have hrk_oe : rank (flatHull (M \ {o, e})) = ((n - 1 : ℕ) : Cardinal.{u}) := by
      rw [← mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hEx _) hmax_oe,
        hcard_oe]
    have hrel : relRank (flatHull (M \ {o, e})) Set.univ = 1 := by
      have h1 := rank_eq_add_relRank (flatHull_mono (Set.subset_univ (flatHull (M \ {o, e}))))
        (hasKExchange_of_hasExchange hEx _)
      rw [hn, hrk_oe] at h1
      have hn_eq : (n : Cardinal.{u}) = ((n - 1 : ℕ) : Cardinal.{u}) + 1 := by norm_cast; omega
      rw [hn_eq] at h1
      exact (cardinal_add_left_cancel h1 (Or.inl (Cardinal.lt_aleph0.mpr ⟨n - 1, rfl⟩))).symm
    exact isHyperplane_of_relRank_eq_one isFlat_univ (isFlat_flatHull _) (Set.subset_univ _)
      (hRk.isKRanked _) hrel
  have ho_not_He : ∀ e ∈ M, e ≠ o → o ∉ flatHull (M \ {o, e}) := by
    intro e heM heo
    have h1 : M \ {o, e} = (M \ {e}) \ {o} := by
      ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [h1]
    exact hM.2.2 e heM o ⟨ho, heo.symm⟩
  have he_not_He : ∀ e ∈ M, e ≠ o → e ∉ flatHull (M \ {o, e}) := by
    intro e heM heo
    have h1 : M \ {o, e} = (M \ {o}) \ {e} := by
      ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [h1]
    exact hM.2.2 o ho e ⟨heM, heo⟩
  have hex_re : ∀ e : (M \ {u} : Set X), e.1 ≠ o →
      ∃ y : X, line o e.1 ∩ flatHull (M \ {o, e.1}) = {y} := by
    intro e heo
    have hH := hHyp_e e.1 e.2.1 heo
    obtain ⟨y, hyL, hyH⟩ := line_inter_hyperplane_nonempty hProj ⟨o, e.1, heo.symm, rfl⟩ hH
    have hsub := inter_subsingleton_of_isProflat (isProflat_of_isFlat hH.1)
      (ho_not_He e.1 e.2.1 heo) (he_not_He e.1 e.2.1 heo)
    refine ⟨y, Set.Subset.antisymm (fun z hz => Set.mem_singleton_iff.mpr (hsub hz ⟨hyL, hyH⟩))
      (Set.singleton_subset_iff.mpr ⟨hyL, hyH⟩)⟩
  classical
  let r : ProjectiveReper X :=
    { dom := M \ {u}
      hdom := hmax_sdiff u hu
      origin := o
      horigin := ⟨ho, hou⟩
      toFun := fun e => if heo : e.1 = o then o else Classical.choose (hex_re e heo)
      map_origin := by simp
      map_mem := fun e heo => by
        simp only [dite_eq_right heo]
        set y := Classical.choose (hex_re e heo)
        have hy : line o e.1 ∩ flatHull (M \ {o, e.1}) = {y} := Classical.choose_spec (hex_re e heo)
        have hymem : y ∈ line o e.1 ∩ flatHull (M \ {o, e.1}) := hy.symm ▸ Set.mem_singleton y
        exact ⟨hymem.1, fun h => ho_not_He e.1 e.2.1 heo (h ▸ hymem.2),
          fun h => he_not_He e.1 e.2.1 heo (h ▸ hymem.2)⟩ }
  have hr_inter : ∀ e : r.dom, e.1 ≠ o → line o e.1 ∩ flatHull (M \ {o, e.1}) = {r.toFun e} := by
    intro e heo
    change line o e.1 ∩ flatHull (M \ {o, e.1}) =
      {if h : e.1 = o then o else Classical.choose (hex_re e h)}
    simp only [dite_eq_right heo]
    exact Classical.choose_spec (hex_re e heo)
  have hr_span : ∀ e : r.dom, e.1 ≠ o →
      flatHull (M \ {o, e.1}) = flatHull (insert (r.toFun e) (M \ {o, u, e.1})) := by
    intro e heo
    have hsub1 : flatHull (insert (r.toFun e) (M \ {o, u, e.1})) ⊆ flatHull (M \ {o, e.1}) := by
      refine flatHull_minimal (isFlat_flatHull _) (Set.insert_subset ?_ ?_)
      · exact (hr_inter e heo ▸ Set.mem_singleton (r.toFun e)).2
      · exact fun x hx => subset_flatHull _ ⟨hx.1, fun h => hx.2
        (by rcases h with rfl | rfl <;> simp)⟩
    have hre_not : r.toFun e ∉ flatHull (M \ {o, u, e.1}) := by
      intro hmem
      have hm := r.map_mem e heo
      have he_in : e.1 ∈ line o (r.toFun e) := mem_line_right_of_mem hm.1 hm.2.1.symm
      have hsub2 : insert o (M \ {o, u, e.1}) ⊆ (M \ {u}) \ {e.1} := by
        rintro x (rfl | ⟨hxM, hxnot⟩)
        · exact ⟨⟨ho, hou⟩, heo.symm⟩
        · exact ⟨⟨hxM, fun h => hxnot (Or.inr (Or.inl h))⟩, fun h => hxnot (Or.inr (Or.inr h))⟩
      have he_flat : e.1 ∈ flatHull ((M \ {u}) \ {e.1}) :=
        isFlat_flatHull _ o (subset_flatHull _ (hsub2 (Set.mem_insert _ _)))
          (r.toFun e) (flatHull_mono (fun x hx => hsub2 (Set.mem_insert_of_mem o hx)) hmem) he_in
      exact hM.2.2 u hu e.1 e.2 he_flat
    have hsub_u : M \ {o, e.1} = insert u (M \ {o, u, e.1}) := by
      ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxM, hxnot⟩
        by_cases hxu : x = u
        · exact Or.inl hxu
        · exact Or.inr ⟨hxM, fun h => by rcases h with rfl | rfl | rfl <;> tauto⟩
      · rintro (rfl | ⟨hxM, hxnot⟩)
        · exact ⟨hu, fun h => h.elim (fun h => hou h.symm) (fun h => e.2.2 h.symm)⟩
        · exact ⟨hxM, fun h => hxnot (by rcases h with rfl | rfl <;> simp)⟩
    have hu_in : u ∈ flatHull (insert (r.toFun e) (M \ {o, u, e.1})) := by
      rw [← flatHull_insert_flatHull]
      apply hEx _ (isFlat_flatHull _) u
      · have h1 : M \ {o, u, e.1} ⊆ (M \ {o}) \ {u} :=
          fun x hx => ⟨⟨hx.1, fun h => hx.2 (Or.inl h)⟩, fun h => hx.2 (Or.inr (Or.inl h))⟩
        exact fun h => hM.2.2 o ho u ⟨hu, hou.symm⟩ (flatHull_mono h1 h)
      · rw [flatHull_insert_flatHull, ← hsub_u]
        exact (hr_inter e heo ▸ Set.mem_singleton (r.toFun e)).2
      · exact hre_not
    refine Set.Subset.antisymm ?_ hsub1
    rw [hsub_u]
    exact flatHull_minimal (isFlat_flatHull _)
      (Set.insert_subset hu_in (Set.subset_insert _ _ |>.trans (subset_flatHull _)))
  have hr_inter_all : ({u} : Set X) = ⋂ e : {e : r.dom // e.1 ≠ o},
      flatHull (insert (r.toFun e.1) (M \ {o, u, e.1.1})) := by
    have hMou_fin : (M \ {o, u}).Finite := hM_fin.subset Set.sdiff_subset
    let F : Finset X := hMou_fin.toFinset
    have hFcoe : (F : Set X) = M \ {o, u} := hMou_fin.coe_toFinset
    have hFne : F.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hMsub : M ⊆ {o, u} := by
        intro x hxM; by_contra hxnot
        have : x ∈ (F : Set X) := by rw [hFcoe]; exact ⟨hxM, hxnot⟩
        rw [hempty] at this; simp at this
      have hle2 : #M ≤ 2 := (Cardinal.mk_le_mk_of_subset hMsub).trans (mk_pair_le_two o u)
      rw [hM_card] at hle2
      have : n + 1 ≤ 2 := Nat.cast_le.mp hle2
      omega
    have hFsub : (F : Set X) ⊆ M \ {o} := by
      rw [hFcoe]; exact fun x hx => ⟨hx.1, fun h => hx.2 (Or.inl h)⟩
    have hbi := flatHull_sdiff_eq_biInter hEx (hM.2.2 o ho) hFne hFsub
    have hsdiff_eq : (M \ {o}) \ (F : Set X) = {u} := by
      rw [hFcoe]
      ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hxM, hxo⟩, hnot⟩
        by_contra hxu; exact hnot ⟨hxM, Or.inr hxu |> fun _ => by tauto⟩
      · rintro rfl; exact ⟨⟨hu, hou.symm⟩, fun h => h.2 (Or.inr rfl)⟩
    rw [hsdiff_eq, flatHull_singleton] at hbi
    rw [hbi]
    ext x
    simp only [Set.mem_iInter]
    constructor
    · rintro hx ⟨e, heo⟩
      rw [← hr_span e heo]
      have heF : e.1 ∈ F := by
        rw [← Finset.mem_coe, hFcoe]
        exact ⟨e.2.1, fun h => h.elim heo e.2.2⟩
      have h1 : (M \ {o}) \ {e.1} = M \ {o, e.1} := by
        ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [← h1]
      exact hx e.1 heF
    · intro hx e heF
      rw [← Finset.mem_coe, hFcoe] at heF
      have heo : e ≠ o := fun h => heF.2 (Or.inl h)
      have heu : e ≠ u := fun h => heF.2 (Or.inr h)
      have h1 : (M \ {o}) \ {e} = M \ {o, e} := by
        ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [h1, hr_span ⟨e, heF.1, heu⟩ heo]
      exact hx ⟨⟨e, heF.1, heu⟩, heo⟩
  exact ⟨r, rfl, rfl, fun e heo => ⟨hr_inter e heo, hr_span e heo⟩, hr_inter_all⟩

/-- **Theorem 18.8.8.** Let `X` be a Desarguesian projective space of finite rank. Every
bijection `φ : M ≃ M'` between projective frames `M, M'` in `X` extends to an automorphism
`Φ : LinerEquiv X X`. -/
theorem exists_aut_of_projectiveFrame_equiv
    (h3 : IsLong X 3) (hProj : IsProjective X) (hrk : 3 ≤ rank (Set.univ : Set X))
    (hDes : IsDesarguesian X)
    {M M' : Set X} (hM : IsProjectiveFrame M) (hM' : IsProjectiveFrame M')
    (φ : M ≃ M') :
    ∃ Φ : LinerEquiv X X, ∀ x : M, Φ x.1 = (φ x).1 := by
  have h2M : (2 : Cardinal.{u}) ≤ #M := by
    rw [hM.2.1]
    exact (by norm_num : (2 : Cardinal.{u}) ≤ 3 + 1).trans (add_le_add hrk le_rfl)
  obtain ⟨o, ho, u, hu, hou⟩ := exists_pair_ne_of_two_le_mk h2M
  set o' := (φ ⟨o, ho⟩).1
  set u' := (φ ⟨u, hu⟩).1
  have ho' : o' ∈ M' := (φ ⟨o, ho⟩).2
  have hu' : u' ∈ M' := (φ ⟨u, hu⟩).2
  have hou' : o' ≠ u' := fun h => hou (congrArg Subtype.val (φ.injective (Subtype.ext h)))
  obtain ⟨r, hr_dom, hr_orig, hr_prop, hr_u⟩ :=
    exists_reper_of_isProjectiveFrame hProj hrk hM ho hu hou
  obtain ⟨r', hr'_dom, hr'_orig, hr'_prop, hr'_u⟩ :=
    exists_reper_of_isProjectiveFrame hProj hrk hM' ho' hu' hou'
  -- Build reper-equivariant bijection ψ : dom r ∪ rng r ≃ dom r' ∪ rng r'
  have hφ_dom : ∀ x : r.dom, (φ ⟨x.1, (hr_dom.subset x.2).1⟩).1 ∈ r'.dom := by
    intro x
    rw [hr'_dom]
    exact ⟨(φ ⟨x.1, (hr_dom.subset x.2).1⟩).2, fun h =>
      (hr_dom.subset x.2).2 (congrArg Subtype.val (φ.injective (Subtype.ext h)))⟩
  have hφ_inv_dom : ∀ y : r'.dom, (φ.symm ⟨y.1, (hr'_dom.subset y.2).1⟩).1 ∈ r.dom := by
    intro y
    rw [hr_dom]
    refine ⟨(φ.symm ⟨y.1, (hr'_dom.subset y.2).1⟩).2, fun h => (hr'_dom.subset y.2).2 ?_⟩
    have h1 : (⟨y.1, (hr'_dom.subset y.2).1⟩ : M') = φ ⟨u, hu⟩ := by
      rw [← φ.apply_symm_apply ⟨y.1, (hr'_dom.subset y.2).1⟩]
      congr 1; exact Subtype.ext h
    exact congrArg Subtype.val h1
  classical
  let ψFun : (r.dom ∪ r.rng : Set X) → (r'.dom ∪ r'.rng : Set X) := fun x =>
    if hx : x.1 ∈ r.dom then ⟨(φ ⟨x.1, (hr_dom.subset hx).1⟩).1, Or.inl (hφ_dom ⟨x.1, hx⟩)⟩
    else
      have hxrng : ∃ a : r.dom, r.toFun a = x.1 := ((Set.mem_union _ _ _).mp x.2).resolve_left hx
      let pre := Classical.choose hxrng
      ⟨r'.toFun ⟨(φ ⟨pre.1, (hr_dom.subset pre.2).1⟩).1, hφ_dom pre⟩, Or.inr ⟨_, rfl⟩⟩
  let ψInv : (r'.dom ∪ r'.rng : Set X) → (r.dom ∪ r.rng : Set X) := fun y =>
    if hy : y.1 ∈ r'.dom then ⟨(φ.symm ⟨y.1, (hr'_dom.subset hy).1⟩).1,
      Or.inl (hφ_inv_dom ⟨y.1, hy⟩)⟩
    else
      have hyrng : ∃ a : r'.dom, r'.toFun a = y.1 := ((Set.mem_union _ _ _).mp y.2).resolve_left hy
      let pre := Classical.choose hyrng
      ⟨r.toFun ⟨(φ.symm ⟨pre.1, (hr'_dom.subset pre.2).1⟩).1, hφ_inv_dom pre⟩, Or.inr ⟨_, rfl⟩⟩
  have hψ_left : ∀ x, ψInv (ψFun x) = x := by
    intro x
    apply Subtype.ext
    dsimp only [ψFun, ψInv]
    by_cases hx : x.1 ∈ r.dom
    · simp only [dite_eq_left hx, dite_eq_left (hφ_dom ⟨x.1, hx⟩)]
      exact congrArg Subtype.val (φ.symm_apply_apply ⟨x.1, (hr_dom.subset hx).1⟩)
    · simp only [dite_eq_right hx]
      have hxrng : x.1 ∈ r.rng := x.2.resolve_left hx
      let pre := Classical.choose hxrng
      have hpre : r.toFun pre = x.1 := Classical.choose_spec hxrng
      have hpre_o : pre.1 ≠ r.origin := fun h =>
        hx (hpre ▸ (by have : pre = ⟨r.origin, r.horigin⟩ :=
            Subtype.ext h; rw [this, r.map_origin]; exact r.horigin))
      have hφpre_o : (φ ⟨pre.1, (hr_dom.subset pre.2).1⟩).1 ≠ r'.origin := fun h => by
        rw [hr'_orig] at h
        have : pre.1 = o := congrArg Subtype.val (φ.injective (Subtype.ext h))
        exact hpre_o (this.trans hr_orig.symm)
      have hnot_dom : r'.toFun ⟨(φ ⟨pre.1, (hr_dom.subset pre.2).1⟩).1, hφ_dom pre⟩ ∉ r'.dom :=
        fun h =>
        (r'.map_mem _ hφpre_o).2.1
          (Set.mem_singleton_iff.mp (r'.dom_inter_rng.subset ⟨h, ⟨_, rfl⟩⟩))
      rw [dite_eq_right hnot_dom]
      have hmem : ∃ a : r'.dom, r'.toFun a =
          r'.toFun ⟨(φ ⟨pre.1, (hr_dom.subset pre.2).1⟩).1, hφ_dom pre⟩ := ⟨_, rfl⟩
      have hch : Classical.choose hmem =
          ⟨(φ ⟨pre.1, (hr_dom.subset pre.2).1⟩).1, hφ_dom pre⟩ :=
        r'.injective (Classical.choose_spec hmem)
      have hback : (⟨(φ.symm ⟨(Classical.choose hmem).1,
        (hr'_dom.subset (Classical.choose hmem).2).1⟩).1,
          hφ_inv_dom (Classical.choose hmem)⟩ : r.dom) = pre := by
        apply Subtype.ext
        dsimp only
        rw [hch]
        exact congrArg Subtype.val (φ.symm_apply_apply ⟨pre.1, (hr_dom.subset pre.2).1⟩)
      exact (congrArg r.toFun hback).trans hpre
  have hψ_right : ∀ y, ψFun (ψInv y) = y := by
    intro y
    apply Subtype.ext
    dsimp only [ψFun, ψInv]
    by_cases hy : y.1 ∈ r'.dom
    · simp only [dite_eq_left hy, dite_eq_left (hφ_inv_dom ⟨y.1, hy⟩)]
      exact congrArg Subtype.val (φ.apply_symm_apply ⟨y.1, (hr'_dom.subset hy).1⟩)
    · simp only [dite_eq_right hy]
      have hyrng : ∃ a : r'.dom, r'.toFun a = y.1 := ((Set.mem_union _ _ _).mp y.2).resolve_left hy
      let pre := Classical.choose hyrng
      have hpre : r'.toFun pre = y.1 := Classical.choose_spec hyrng
      have hpre_o : pre.1 ≠ r'.origin := fun h =>
        hy (hpre ▸ (by have : pre = ⟨r'.origin, r'.horigin⟩ :=
            Subtype.ext h; rw [this, r'.map_origin]; exact r'.horigin))
      have hφpre_o : (φ.symm ⟨pre.1, (hr'_dom.subset pre.2).1⟩).1 ≠ r.origin := fun h => by
        rw [hr_orig] at h
        have : pre.1 = o' := by
          have := congrArg (fun z : M => (φ z).1) (Subtype.ext h : φ.symm ⟨pre.1,
            (hr'_dom.subset pre.2).1⟩ = ⟨o, ho⟩)
          simpa [o'] using this
        exact hpre_o (this.trans hr'_orig.symm)
      have hnot_dom : r.toFun ⟨(φ.symm ⟨pre.1,
        (hr'_dom.subset pre.2).1⟩).1, hφ_inv_dom pre⟩ ∉ r.dom := fun h =>
        (r.map_mem _ hφpre_o).2.1
          (Set.mem_singleton_iff.mp (r.dom_inter_rng.subset ⟨h, ⟨_, rfl⟩⟩))
      rw [dite_eq_right hnot_dom]
      have hmem : ∃ a : r.dom, r.toFun a =
          r.toFun ⟨(φ.symm ⟨pre.1, (hr'_dom.subset pre.2).1⟩).1, hφ_inv_dom pre⟩ := ⟨_, rfl⟩
      have hch : Classical.choose hmem =
          ⟨(φ.symm ⟨pre.1, (hr'_dom.subset pre.2).1⟩).1, hφ_inv_dom pre⟩ :=
        r.injective (Classical.choose_spec hmem)
      have hback : (⟨(φ ⟨(Classical.choose hmem).1, (hr_dom.subset (Classical.choose hmem).2).1⟩).1,
          hφ_dom (Classical.choose hmem)⟩ : r'.dom) = pre := by
        apply Subtype.ext
        dsimp only
        rw [hch]
        exact congrArg Subtype.val (φ.apply_symm_apply ⟨pre.1, (hr'_dom.subset pre.2).1⟩)
      exact (congrArg r'.toFun hback).trans hpre
  let ψ : (r.dom ∪ r.rng : Set X) ≃ (r'.dom ∪ r'.rng : Set X) :=
    ⟨ψFun, ψInv, hψ_left, hψ_right⟩
  have hψ_dom : ∀ x : r.dom, (ψ ⟨x.1, Or.inl x.2⟩).1 ∈ r'.dom := fun x => by
    simp only [ψ, ψFun, Equiv.coe_fn_mk, dite_eq_left x.2]
    exact hφ_dom x
  have hψ_comm : ∀ x : r.dom,
      (ψ ⟨r.toFun x, Or.inr ⟨x, rfl⟩⟩).1 = r'.toFun ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩ := by
    intro x
    by_cases hxo : x.1 = r.origin
    · have hx : x = ⟨r.origin, r.horigin⟩ := Subtype.ext hxo
      subst hx
      simp only [r.map_origin, ψ, ψFun, Equiv.coe_fn_mk, dite_eq_left r.horigin]
      have h1 : (⟨(φ ⟨r.origin, (hr_dom.subset r.horigin).1⟩).1,
        hφ_dom ⟨r.origin, r.horigin⟩⟩ : r'.dom) =
          ⟨r'.origin, r'.horigin⟩ := by
        apply Subtype.ext
        change (φ ⟨r.origin, (hr_dom.subset r.horigin).1⟩).1 = r'.origin
        rw [hr'_orig]
        exact congrArg (fun z : M => (φ z).1) (Subtype.ext hr_orig)
      rw [h1, r'.map_origin, hr'_orig]
      exact congrArg (fun z : M => (φ z).1) (Subtype.ext hr_orig)
    · have hnot : r.toFun x ∉ r.dom := fun h =>
        (r.map_mem x hxo).2.1 (Set.mem_singleton_iff.mp (r.dom_inter_rng.subset ⟨h, ⟨x, rfl⟩⟩))
      simp only [ψ, ψFun, Equiv.coe_fn_mk, dite_eq_right hnot, dite_eq_left x.2]
      have hmem : ∃ a : r.dom, r.toFun a = r.toFun x := ⟨x, rfl⟩
      have hch : Classical.choose hmem = x :=
        r.injective (Classical.choose_spec hmem)
      congr 1; exact Subtype.ext (by rw [hch])
  obtain ⟨Φ, hΦ⟩ := exists_aut_of_reper_equiv h3 hProj hrk hDes r r' ψ hψ_dom hψ_comm
  have hΦ_dom : ∀ x : r.dom, Φ x.1 = (φ ⟨x.1, (hr_dom.subset x.2).1⟩).1 := by
    intro x
    have h1 := hΦ ⟨x.1, Or.inl x.2⟩
    simpa only [ψ, ψFun, Equiv.coe_fn_mk, dite_eq_left x.2] using h1
  have hΦ_u : Φ u = u' := by
    have hmem : Φ u ∈ ({u'} : Set X) := by
      rw [hr'_u, Set.mem_iInter]
      rintro ⟨e', he'o'⟩
      let e_val := (φ.symm ⟨e'.1, (hr'_dom.subset e'.2).1⟩).1
      have he_dom : e_val ∈ r.dom := hφ_inv_dom e'
      let e : r.dom := ⟨e_val, he_dom⟩
      have heo : e.1 ≠ o := fun h => he'o' (by
        have h1 : (⟨e'.1, (hr'_dom.subset e'.2).1⟩ : M') = φ ⟨o, ho⟩ := by
          rw [← φ.apply_symm_apply ⟨e'.1, (hr'_dom.subset e'.2).1⟩]
          congr 1; exact Subtype.ext h
        exact congrArg Subtype.val h1)
      have hu_in : u ∈ flatHull (insert (r.toFun e) (M \ {o, u, e.1})) := by
        have h1 : u ∈ ({u} : Set X) := Set.mem_singleton u
        rw [hr_u, Set.mem_iInter] at h1
        exact h1 ⟨e, heo⟩
      have hΦu : Φ u ∈ flatHull (Φ '' insert (r.toFun e) (M \ {o, u, e.1})) := by
        rw [← image_flatHull Φ]; exact ⟨u, hu_in, rfl⟩
      refine flatHull_mono ?_ hΦu
      rintro _ ⟨z, rfl | ⟨hzM, hznot⟩, rfl⟩
      · left
        have h1 := hΦ ⟨r.toFun e, Or.inr ⟨e, rfl⟩⟩
        rw [h1, hψ_comm e]
        congr 1; apply Subtype.ext
        simp only [ψ, ψFun, Equiv.coe_fn_mk, dite_eq_left e.2]
        exact congrArg Subtype.val (φ.apply_symm_apply ⟨e'.1, (hr'_dom.subset e'.2).1⟩)
      · right
        have hzu : z ≠ u := fun h => hznot (Or.inr (Or.inl h))
        have hzdom : z ∈ r.dom := hr_dom.symm.subset ⟨hzM, hzu⟩
        rw [hΦ_dom ⟨z, hzdom⟩]
        refine ⟨(φ ⟨z, hzM⟩).2, fun h => ?_⟩
        rcases h with h | h | h
        · exact hznot (Or.inl (congrArg Subtype.val (φ.injective (Subtype.ext h))))
        · exact hzu (congrArg Subtype.val (φ.injective (Subtype.ext h)))
        · have : z = e_val := by
            have := congrArg (fun w : M' => (φ.symm w).1)
              (Subtype.ext h : φ ⟨z, hzM⟩ = ⟨e'.1, (hr'_dom.subset e'.2).1⟩)
            simpa [e_val] using this
          exact hznot (Or.inr (Or.inr this))
    exact Set.mem_singleton_iff.mp hmem
  refine ⟨Φ, fun x => ?_⟩
  by_cases hxu : x.1 = u
  · have hx : x = ⟨u, hu⟩ := Subtype.ext hxu
    subst hx; exact hΦ_u
  · exact hΦ_dom ⟨x.1, hr_dom.symm ▸ ⟨x.2, hxu⟩⟩

end ProjectiveFrames

end Liner
