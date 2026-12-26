import LeanGeom.Liner.Foundations
import LeanGeom.Liner.Axioms
import LeanGeom.Liner.Spread
import LeanGeom.Liner.Completion
import LeanGeom.Liner.Desargues
import LeanGeom.Liner.Isomorphisms.ProjectiveAutomorphisms
import LeanGeom.Liner.Isomorphisms.ProjectiveRepers

/-!
# Homogeneity of Desarguesian Proaffine Spaces (Chapter 18, §18.9)

This file formalizes §18.9 of *Liner Geometry*:
- **Theorem 18.9.1**: point-transitivity of the automorphism group of a Desarguesian
  proaffine space.
- **Definition 18.9.2** (`IsPointHomogeneous`, `IsLineHomogeneous`) and **Corollary 18.9.3**.
- **Proposition 18.9.5**: transitivity on ordered pairs of distinct points on lines that are
  both spreading or both non-spreading.
- **Corollary 18.9.6**: a Desarguesian proaffine space is line-homogeneous if and only if
  it is affine or projective.
-/

namespace Liner

universe u

open scoped Cardinal

section HomogeneityDefs

/-- **Definition 18.9.2 (1).** A liner `X` is point-homogeneous if its automorphism group
acts transitively on `X`. -/
def IsPointHomogeneous (X : Type u) [Liner X] : Prop :=
  ∀ x y : X, ∃ A : LinerEquiv X X, A x = y

/-- **Definition 18.9.2 (2).** A liner `X` is line-homogeneous if its automorphism group
acts transitively on the set of lines of `X`. -/
def IsLineHomogeneous (X : Type u) [Liner X] : Prop :=
  ∀ L Λ : Set X, IsLine L → IsLine Λ → ∃ A : LinerEquiv X X, A '' L = Λ

end HomogeneityDefs

section ProaffineHelpers

variable {X : Type u} [Liner X]

/-- Restrict an automorphism of `SpreadCompletion X` preserving the boundary to an
automorphism of `X`. -/
private noncomputable def restrictSpreadAut (h3rk : IsKRanked X 3)
    (Φ : letI := spreadCompletionLiner h3rk;
         LinerEquiv (SpreadCompletion X) (SpreadCompletion X))
    (hΦ_bd : Φ '' Set.range (Sum.inr : Boundary X → SpreadCompletion X) =
      Set.range (Sum.inr : Boundary X → SpreadCompletion X)) :
    LinerEquiv X X := by
  letI := spreadCompletionLiner h3rk
  set bd : Set (SpreadCompletion X) := Set.range (Sum.inr : Boundary X → SpreadCompletion X)
  have hΦ_inl : ∀ x : X, ∃ y : X, Φ (Sum.inl x) = Sum.inl y := by
    intro x
    rcases h : Φ (Sum.inl x) with y | d'
    · exact ⟨y, rfl⟩
    · exfalso
      have hmem : Φ (Sum.inl x) ∈ Φ '' bd := by rw [hΦ_bd, h]; exact ⟨d', rfl⟩
      rcases hmem with ⟨_, ⟨d, rfl⟩, hEq⟩
      exact Sum.inr_ne_inl (Φ.injective hEq)
  have hΦ_inv : ∀ y : X, ∃ x : X, Φ.symm (Sum.inl y) = Sum.inl x := by
    intro y
    rcases h : Φ.symm (Sum.inl y) with x | d
    · exact ⟨x, rfl⟩
    · exfalso
      have hmem : Φ (Sum.inr d) ∈ bd := hΦ_bd ▸ ⟨Sum.inr d, ⟨d, rfl⟩, rfl⟩
      rw [← h, Φ.apply_symm_apply] at hmem
      rcases hmem with ⟨d', hd'⟩
      exact Sum.inr_ne_inl hd'
  exact
    { toEquiv :=
        { toFun := fun x => Classical.choose (hΦ_inl x)
          invFun := fun y => Classical.choose (hΦ_inv y)
          left_inv := fun x => Sum.inl.inj (by
            rw [← Classical.choose_spec (hΦ_inv _), ← Classical.choose_spec (hΦ_inl x),
              Φ.symm_apply_apply])
          right_inv := fun y => Sum.inl.inj (by
            rw [← Classical.choose_spec (hΦ_inl _), ← Classical.choose_spec (hΦ_inv y),
              Φ.apply_symm_apply]) }
      map_L_iff := fun {a b c} => by
        change L (Sum.inl (Classical.choose (hΦ_inl a)) : SpreadCompletion X)
          (Sum.inl (Classical.choose (hΦ_inl b)) : SpreadCompletion X)
          (Sum.inl (Classical.choose (hΦ_inl c)) : SpreadCompletion X) ↔
          L (Sum.inl a : SpreadCompletion X) (Sum.inl b : SpreadCompletion X)
            (Sum.inl c : SpreadCompletion X)
        rw [← Classical.choose_spec (hΦ_inl a), ← Classical.choose_spec (hΦ_inl b),
          ← Classical.choose_spec (hΦ_inl c)]
        exact Φ.map_L_iff }

private lemma restrictSpreadAut_inl (h3rk : IsKRanked X 3)
    (Φ : letI := spreadCompletionLiner h3rk;
         LinerEquiv (SpreadCompletion X) (SpreadCompletion X))
    (hΦ_bd : Φ '' Set.range (Sum.inr : Boundary X → SpreadCompletion X) =
      Set.range (Sum.inr : Boundary X → SpreadCompletion X)) (x : X) :
    (Sum.inl (restrictSpreadAut h3rk Φ hΦ_bd x) : SpreadCompletion X) = Φ (Sum.inl x) := by
  let := spreadCompletionLiner h3rk
  dsimp only [restrictSpreadAut]
  exact (Classical.choose_spec (show ∃ y : X, Φ (Sum.inl x) = Sum.inl y by
    rcases h : Φ (Sum.inl x) with y | d'
    · exact ⟨y, rfl⟩
    · exfalso
      have hmem : Φ (Sum.inl x) ∈ Φ '' Set.range (Sum.inr : Boundary X → SpreadCompletion X) := by
        rw [hΦ_bd, h]; exact ⟨d', rfl⟩
      rcases hmem with ⟨_, ⟨d, rfl⟩, hEq⟩
      exact Sum.inr_ne_inl (Φ.injective hEq))).symm

/-- Union of a maximal independent set `M_bd` of a flat `B` with a maximal `B`-independent
set `M` in `Set.univ` is maximal independent in `Set.univ`. -/
private lemma union_isMaximalIndependent_of_rel (hEx : HasExchange X)
    {B M_bd M : Set X} (hB : IsFlat B)
    (hMbd : IsMaximalRelIndependent ∅ B M_bd)
    (hM : IsMaximalRelIndependent B Set.univ M) :
    IsMaximalRelIndependent ∅ (Set.univ : Set X) (M_bd ∪ M) := by
  have hMbd_span : flatHull M_bd = B := by
    apply Set.Subset.antisymm (flatHull_minimal hB hMbd.1)
    have := subset_flatHull_union_of_isMaximalRelIndependent
      (hasKExchange_of_hasExchange hEx _) hMbd
    simpa only [Set.empty_union] using this
  have hM_rel : IsRelIndependent (∅ ∪ M_bd) M := by
    rw [Set.empty_union]
    exact (isRelIndependent_of_flatHull_eq (hMbd_span.trans (flatHull_eq_self hB).symm)).mpr hM.2.1
  have hind : IsRelIndependent (∅ : Set X) (M_bd ∪ M) :=
    isRelIndependent_union hMbd.2.1 hM_rel (hasKExchange_of_hasExchange hEx _)
  have hspan : flatHull (M_bd ∪ M) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    have h1 := subset_flatHull_union_of_isMaximalRelIndependent
      (hasKExchange_of_hasExchange hEx _) hM
    rwa [← hMbd_span, flatHull_union_flatHull_left] at h1
  refine ⟨Set.subset_univ _, hind, fun J hsub _ hJ => ?_⟩
  apply Set.Subset.antisymm hsub
  intro x hxJ; by_contra hxnot
  have hsub' : M_bd ∪ M ⊆ J \ {x} := fun z hz => ⟨hsub hz, fun h => hxnot (h ▸ hz)⟩
  exact hJ x hxJ (by rw [Set.empty_union]; exact flatHull_mono hsub' (hspan.symm ▸ Set.mem_univ x))

/-- Rank of `SpreadCompletion X` is `≥ 3` whenever `X` is a 3-long completely regular liner
of rank `≥ 3`. -/
private lemma spreadCompletion_three_le_rank (h3 : IsLong X 3) (hCR : IsCompletelyRegular X)
    (hrk : 3 ≤ rank (Set.univ : Set X)) :
    letI := spreadCompletionLiner hCR.1
    IsProjectiveCompletion (Set.range (Sum.inl : X → SpreadCompletion X)) ∧
    3 ≤ rank (Set.univ : Set (SpreadCompletion X)) := by
  let := spreadCompletionLiner hCR.1
  have hXne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hempty : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
    rw [hempty, rank_empty] at hrk
    norm_num at hrk
  have hPC : IsProjectiveCompletion (Set.range (Sum.inl : X → SpreadCompletion X)) :=
    isProjectiveCompletion_range_inl_of_isCompletelyRegular hCR hXne (Or.inl h3)
  have eInl : LinerEquiv X (Set.range (Sum.inl : X → SpreadCompletion X)) :=
    { toEquiv := Equiv.ofBijective (fun x => ⟨Sum.inl x, x, rfl⟩)
        ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩
      map_L_iff := fun {_ _ _} => Iff.rfl }
  have h3_rng : IsLong (Set.range (Sum.inl : X → SpreadCompletion X)) 3 := by
    rintro S ⟨a, b, hab, rfl⟩
    have h1 := h3 _ ⟨eInl.symm a, eInl.symm b, fun h => hab (eInl.symm.injective h), rfl⟩
    have h2 : #(eInl '' line (eInl.symm a) (eInl.symm b)) =
        #(line (eInl.symm a) (eInl.symm b)) := Cardinal.mk_image_eq eInl.injective
    rw [eInl.image_line, eInl.apply_symm_apply, eInl.apply_symm_apply] at h2
    exact h1.trans h2.symm.le
  refine ⟨hPC, ?_⟩
  rw [← rank_eq_of_isProjectiveCompletion hPC h3_rng]
  have h1 := eInl.rank_image Set.univ
  rw [Set.image_univ, eInl.surjective.range_eq] at h1
  rwa [h1]

/-- Extend a bijection `f : A ≃ B` on domains of projective repers `r, r'` (sending `r.origin`
to `r'.origin`) to a reper-equivariant bijection `r.dom ∪ r.rng ≃ r'.dom ∪ r'.rng`. -/
private noncomputable def extendDomEquivToReper (r r' : ProjectiveReper X)
    (f : r.dom ≃ r'.dom) (hf_orig : (f ⟨r.origin, r.horigin⟩).1 = r'.origin) :
    { ψ : (r.dom ∪ r.rng : Set X) ≃ (r'.dom ∪ r'.rng : Set X) //
      (∀ x : r.dom, (ψ ⟨x.1, Or.inl x.2⟩).1 = (f x).1) ∧
      (∀ x : r.dom, (ψ ⟨x.1, Or.inl x.2⟩).1 ∈ r'.dom) ∧
      (∀ x : r.dom, (ψ ⟨r.toFun x, Or.inr ⟨x, rfl⟩⟩).1 = r'.toFun (f x)) } := by
  classical
  let ψFun : (r.dom ∪ r.rng : Set X) → (r'.dom ∪ r'.rng : Set X) := fun x =>
    if hx : x.1 ∈ r.dom then ⟨(f ⟨x.1, hx⟩).1, Or.inl (f ⟨x.1, hx⟩).2⟩
    else
      have hxrng : ∃ a : r.dom, r.toFun a = x.1 := ((Set.mem_union _ _ _).mp x.2).resolve_left hx
      let pre := Classical.choose hxrng
      ⟨r'.toFun (f pre), Or.inr ⟨f pre, rfl⟩⟩
  let ψInv : (r'.dom ∪ r'.rng : Set X) → (r.dom ∪ r.rng : Set X) := fun y =>
    if hy : y.1 ∈ r'.dom then ⟨(f.symm ⟨y.1, hy⟩).1, Or.inl (f.symm ⟨y.1, hy⟩).2⟩
    else
      have hyrng : ∃ a : r'.dom, r'.toFun a = y.1 := ((Set.mem_union _ _ _).mp y.2).resolve_left hy
      let pre := Classical.choose hyrng
      ⟨r.toFun (f.symm pre), Or.inr ⟨f.symm pre, rfl⟩⟩
  have hf_symm_orig : (f.symm ⟨r'.origin, r'.horigin⟩).1 = r.origin := by
    have h1 : f ⟨r.origin, r.horigin⟩ = ⟨r'.origin, r'.horigin⟩ := Subtype.ext hf_orig
    have h2 := congrArg f.symm h1
    rw [f.symm_apply_apply] at h2
    exact congrArg Subtype.val h2.symm
  have hleft : ∀ x, ψInv (ψFun x) = x := by
    intro x; apply Subtype.ext
    dsimp only [ψFun, ψInv]
    by_cases hx : x.1 ∈ r.dom
    · simp only [dite_eq_left hx, dite_eq_left (f ⟨x.1, hx⟩).2]
      exact congrArg Subtype.val (f.symm_apply_apply ⟨x.1, hx⟩)
    · simp only [dite_eq_right hx]
      have hxrng : ∃ a : r.dom, r.toFun a = x.1 := ((Set.mem_union _ _ _).mp x.2).resolve_left hx
      let pre := Classical.choose hxrng
      have hpre : r.toFun pre = x.1 := Classical.choose_spec hxrng
      have hpre_o : pre.1 ≠ r.origin := fun h =>
        hx (hpre ▸ (by have : pre = ⟨r.origin, r.horigin⟩ := Subtype.ext h
                       rw [this, r.map_origin]; exact r.horigin))
      have hfpre_o : (f pre).1 ≠ r'.origin := fun h =>
        hpre_o (congrArg Subtype.val (f.injective (Subtype.ext (h.trans hf_orig.symm))))
      have hnot_dom : r'.toFun (f pre) ∉ r'.dom := fun h =>
        (r'.map_mem (f pre) hfpre_o).2.1
          (Set.mem_singleton_iff.mp (r'.dom_inter_rng.subset ⟨h, ⟨f pre, rfl⟩⟩))
      rw [dite_eq_right hnot_dom]
      have hmem : ∃ a : r'.dom, r'.toFun a = r'.toFun (f pre) := ⟨f pre, rfl⟩
      have hch : Classical.choose hmem = f pre := r'.injective (Classical.choose_spec hmem)
      dsimp only
      rw [hch, f.symm_apply_apply]
      exact hpre
  have hright : ∀ y, ψFun (ψInv y) = y := by
    intro y; apply Subtype.ext
    dsimp only [ψFun, ψInv]
    by_cases hy : y.1 ∈ r'.dom
    · simp only [dite_eq_left hy, dite_eq_left (f.symm ⟨y.1, hy⟩).2]
      exact congrArg Subtype.val (f.apply_symm_apply ⟨y.1, hy⟩)
    · simp only [dite_eq_right hy]
      have hyrng : ∃ a : r'.dom, r'.toFun a = y.1 := ((Set.mem_union _ _ _).mp y.2).resolve_left hy
      let pre := Classical.choose hyrng
      have hpre : r'.toFun pre = y.1 := Classical.choose_spec hyrng
      have hpre_o : pre.1 ≠ r'.origin := fun h =>
        hy (hpre ▸ (by have : pre = ⟨r'.origin, r'.horigin⟩ := Subtype.ext h
                       rw [this, r'.map_origin]; exact r'.horigin))
      have hfpre_o : (f.symm pre).1 ≠ r.origin := fun h =>
        hpre_o (congrArg Subtype.val (f.symm.injective (Subtype.ext (h.trans hf_symm_orig.symm))))
      have hnot_dom : r.toFun (f.symm pre) ∉ r.dom := fun h =>
        (r.map_mem (f.symm pre) hfpre_o).2.1
          (Set.mem_singleton_iff.mp (r.dom_inter_rng.subset ⟨h, ⟨f.symm pre, rfl⟩⟩))
      rw [dite_eq_right hnot_dom]
      have hmem : ∃ a : r.dom, r.toFun a = r.toFun (f.symm pre) := ⟨f.symm pre, rfl⟩
      have hch : Classical.choose hmem = f.symm pre := r.injective (Classical.choose_spec hmem)
      dsimp only
      rw [hch, f.apply_symm_apply]
      exact hpre
  refine ⟨⟨ψFun, ψInv, hleft, hright⟩, fun x => by simp [ψFun, x.2],
    fun x => by simp [ψFun, x.2], fun x => ?_⟩
  by_cases hxo : x.1 = r.origin
  · have hx : x = ⟨r.origin, r.horigin⟩ := Subtype.ext hxo
    subst hx
    simp only [r.map_origin, ψFun, Equiv.coe_fn_mk, dite_eq_left r.horigin]
    have h1 : f ⟨r.origin, r.horigin⟩ = ⟨r'.origin, r'.horigin⟩ := Subtype.ext hf_orig
    rw [h1, r'.map_origin]
  · have hnot : r.toFun x ∉ r.dom := fun h =>
      (r.map_mem x hxo).2.1 (Set.mem_singleton_iff.mp (r.dom_inter_rng.subset ⟨h, ⟨x, rfl⟩⟩))
    simp only [ψFun, Equiv.coe_fn_mk, dite_eq_right hnot]
    have hmem : ∃ a : r.dom, r.toFun a = r.toFun x := ⟨x, rfl⟩
    have hch : Classical.choose hmem = x := r.injective (Classical.choose_spec hmem)
    rw [hch]

end ProaffineHelpers

section HomogeneityTheorems

variable {X : Type u} [Liner X]

/-- **Theorem 18.9.1** (and **Corollary 18.9.3**). Every Desarguesian proaffine space `X`
is point-homogeneous: for any `x, y ∈ X`, there exists an automorphism `F : LinerEquiv X X`
with `F x = y`. -/
theorem isPointHomogeneous_of_isDesarguesian_proaffine
    (h3 : IsLong X 3) (hPA : IsProaffine X) (hReg : IsRegular X)
    (hrk : 3 ≤ rank (Set.univ : Set X)) (hDes : IsDesarguesian X) :
    IsPointHomogeneous X := by
  intro x y
  have hCR : IsCompletelyRegular X :=
    isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDes hPA hReg
  let := spreadCompletionLiner hCR.1
  obtain ⟨hPC, hrkSC⟩ := spreadCompletion_three_le_rank h3 hCR hrk
  have hProj : IsProjective (SpreadCompletion X) := hPC.2.1
  have hDesSC : IsDesarguesian (SpreadCompletion X) := isDesarguesian_spreadCompletion hDes hCR
  have hEx : HasExchange (SpreadCompletion X) := (isRanked_and_hasExchange_of_isProjective hProj).2
  set bd : Set (SpreadCompletion X) := Set.range (Sum.inr : Boundary X → SpreadCompletion X)
  have hbd_flat : IsFlat bd := by
    have h := isFlat_boundary hCR.1
    rwa [Set.image_univ] at h
  obtain ⟨Mbd, _, hMbd⟩ := exists_maximal_relIndependent (∅ : Set (SpreadCompletion X)) bd
    (Set.empty_subset _) (fun _ h => False.elim h)
  have hind_pt : ∀ a : X, IsRelIndependent bd ({Sum.inl a} : Set (SpreadCompletion X)) := by
    intro a _ ha hmem
    rw [Set.mem_singleton_iff] at ha; subst ha
    rw [Set.sdiff_self, Set.union_empty, flatHull_eq_self hbd_flat] at hmem
    rcases hmem with ⟨d, hd⟩
    exact Sum.inr_ne_inl hd
  obtain ⟨Mx, hxMx, hMx⟩ := exists_maximal_relIndependent bd Set.univ
    (Set.subset_univ {Sum.inl x}) (hind_pt x)
  obtain ⟨My, hyMy, hMy⟩ := exists_maximal_relIndependent bd Set.univ
    (Set.subset_univ {Sum.inl y}) (hind_pt y)
  have hx_mem : (Sum.inl x : SpreadCompletion X) ∈ Mx := hxMx (Set.mem_singleton _)
  have hy_mem : (Sum.inl y : SpreadCompletion X) ∈ My := hyMy (Set.mem_singleton _)
  have hU_x := union_isMaximalIndependent_of_rel hEx hbd_flat hMbd hMx
  have hU_y := union_isMaximalIndependent_of_rel hEx hbd_flat hMbd hMy
  have hdisj_x : Disjoint Mbd Mx :=
    ((disjoint_flatHull_of_isRelIndependent hMx.2.1).symm).mono_left
      (hMbd.1.trans (subset_flatHull bd))
  have hdisj_y : Disjoint Mbd My :=
    ((disjoint_flatHull_of_isRelIndependent hMy.2.1).symm).mono_left
      (hMbd.1.trans (subset_flatHull bd))
  have hcard : #((Mx \ {Sum.inl x} : Set (SpreadCompletion X))) =
      #((My \ {Sum.inl y} : Set (SpreadCompletion X))) := by
    rw [mk_sdiff_singleton_eq_sub_one hx_mem, mk_sdiff_singleton_eq_sub_one hy_mem,
      mk_eq_relRank_of_isMaximalRelIndependent (hasKExchange_of_hasExchange hEx _) hMx,
      mk_eq_relRank_of_isMaximalRelIndependent (hasKExchange_of_hasExchange hEx _) hMy]
  rcases Cardinal.eq.mp hcard with ⟨g⟩
  classical
  let φFun : ↑(Mbd ∪ Mx) → ↑(Mbd ∪ My) := fun z =>
    if hz : z.1 ∈ Mbd then ⟨z.1, Or.inl hz⟩
    else if hzx : z.1 = Sum.inl x then ⟨Sum.inl y, Or.inr hy_mem⟩
    else
      have hzMx : z.1 ∈ Mx := z.2.resolve_left hz
      ⟨(g ⟨z.1, hzMx, hzx⟩).1, Or.inr (g ⟨z.1, hzMx, hzx⟩).2.1⟩
  let φInv : ↑(Mbd ∪ My) → ↑(Mbd ∪ Mx) := fun w =>
    if hw : w.1 ∈ Mbd then ⟨w.1, Or.inl hw⟩
    else if hwy : w.1 = Sum.inl y then ⟨Sum.inl x, Or.inr hx_mem⟩
    else
      have hwMy : w.1 ∈ My := w.2.resolve_left hw
      ⟨(g.symm ⟨w.1, hwMy, hwy⟩).1, Or.inr (g.symm ⟨w.1, hwMy, hwy⟩).2.1⟩
  let φ : ↑(Mbd ∪ Mx) ≃ ↑(Mbd ∪ My) :=
    { toFun := φFun
      invFun := φInv
      left_inv := fun ⟨z, hz⟩ => by
        apply Subtype.ext; dsimp only [φFun, φInv]
        by_cases hzM : z ∈ Mbd
        · simp [hzM]
        · by_cases hzx : z = Sum.inl x
          · subst hzx
            have hynot : (Sum.inl y : SpreadCompletion X) ∉ Mbd :=
              fun h => Set.disjoint_left.mp hdisj_y h hy_mem
            simp [hzM, hynot]
          · have hzMx : z ∈ Mx := hz.resolve_left hzM
            have hg_not_Mbd : (g ⟨z, hzMx, hzx⟩).1 ∉ Mbd :=
              fun h => Set.disjoint_left.mp hdisj_y h (g ⟨z, hzMx, hzx⟩).2.1
            have hg_ne_y : (g ⟨z, hzMx, hzx⟩).1 ≠ Sum.inl y := (g ⟨z, hzMx, hzx⟩).2.2
            simp [hzM, hzx, hg_not_Mbd, hg_ne_y]
      right_inv := fun ⟨w, hw⟩ => by
        apply Subtype.ext; dsimp only [φFun, φInv]
        by_cases hwM : w ∈ Mbd
        · simp [hwM]
        · by_cases hwy : w = Sum.inl y
          · subst hwy
            have hxnot : (Sum.inl x : SpreadCompletion X) ∉ Mbd :=
              fun h => Set.disjoint_left.mp hdisj_x h hx_mem
            simp [hwM, hxnot]
          · have hwMy : w ∈ My := hw.resolve_left hwM
            have hg_not_Mbd : (g.symm ⟨w, hwMy, hwy⟩).1 ∉ Mbd :=
              fun h => Set.disjoint_left.mp hdisj_x h (g.symm ⟨w, hwMy, hwy⟩).2.1
            have hg_ne_x : (g.symm ⟨w, hwMy, hwy⟩).1 ≠ Sum.inl x := (g.symm ⟨w, hwMy, hwy⟩).2.2
            simp [hwM, hwy, hg_not_Mbd, hg_ne_x] }
  obtain ⟨Φ, hΦ⟩ := exists_aut_of_maximalIndependent_equiv
    hPC.1.1 hProj hrkSC hDesSC hU_x hU_y φ
  have hMbd_span : flatHull Mbd = bd := by
    apply Set.Subset.antisymm (flatHull_minimal hbd_flat hMbd.1)
    have := subset_flatHull_union_of_isMaximalRelIndependent
      (hasKExchange_of_hasExchange hEx _) hMbd
    simpa only [Set.empty_union] using this
  have hΦ_Mbd : Φ '' Mbd = Mbd := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 := hΦ ⟨z, Or.inl hz⟩
      simp only [φ, φFun, Equiv.coe_fn_mk, dite_eq_left hz] at h1
      rwa [h1]
    · intro hw
      refine ⟨w, hw, ?_⟩
      have h1 := hΦ ⟨w, Or.inl hw⟩
      simpa only [φ, φFun, Equiv.coe_fn_mk, dite_eq_left hw] using h1
  have hΦ_bd : Φ '' bd = bd := by
    rw [← hMbd_span, image_flatHull Φ, hΦ_Mbd]
  have hxnot : (Sum.inl x : SpreadCompletion X) ∉ Mbd :=
    fun h => Set.disjoint_left.mp hdisj_x h hx_mem
  have hΦx : Φ (Sum.inl x) = Sum.inl y := by
    have h1 := hΦ ⟨Sum.inl x, Or.inr hx_mem⟩
    simpa only [φ, φFun, Equiv.coe_fn_mk, dite_eq_right hxnot, dite_eq_left rfl, ↓reduceDIte]
      using h1
  exact ⟨restrictSpreadAut hCR.1 Φ hΦ_bd,
    Sum.inl.inj ((restrictSpreadAut_inl hCR.1 Φ hΦ_bd x).trans hΦx)⟩

/-- **Proposition 18.9.5.** Let `L, Λ` be two lines in a Desarguesian proaffine space `X`
that are both spreading or both non-spreading. For any distinct `o, e ∈ L` and distinct
`o', e' ∈ Λ`, there exists an automorphism `A : LinerEquiv X X` with `A o = o'`, `A e = e'`,
and `A '' L = Λ`. -/
theorem exists_aut_map_pair_of_spreading_iff
    (h3 : IsLong X 3) (hPA : IsProaffine X) (hReg : IsRegular X)
    (hrk : 3 ≤ rank (Set.univ : Set X)) (hDes : IsDesarguesian X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)
    (hsp : IsSpreadingLine L ↔ IsSpreadingLine Λ)
    {o e o' e' : X} (ho : o ∈ L) (he : e ∈ L) (hoe : o ≠ e)
    (ho' : o' ∈ Λ) (he' : e' ∈ Λ) (hoe' : o' ≠ e') :
    ∃ A : LinerEquiv X X, A o = o' ∧ A e = e' ∧ A '' L = Λ := by
  have hCR : IsCompletelyRegular X :=
    isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDes hPA hReg
  let := spreadCompletionLiner hCR.1
  obtain ⟨hPC, hrkSC⟩ := spreadCompletion_three_le_rank h3 hCR hrk
  have h3sc : IsLong (SpreadCompletion X) 3 := hPC.1.1
  have hProj : IsProjective (SpreadCompletion X) := hPC.2.1
  have hDesSC : IsDesarguesian (SpreadCompletion X) := isDesarguesian_spreadCompletion hDes hCR
  have hEx : HasExchange (SpreadCompletion X) := (isRanked_and_hasExchange_of_isProjective hProj).2
  set bd : Set (SpreadCompletion X) := Set.range (Sum.inr : Boundary X → SpreadCompletion X)
  have hbd_flat : IsFlat bd := by
    have h := isFlat_boundary hCR.1
    rwa [Set.image_univ] at h
  have hL_eq : L = line o e := (hL.line_eq ho he hoe).symm
  have hΛ_eq : Λ = line o' e' := (hΛ.line_eq ho' he' hoe').symm
  suffices hpair : ∃ A : LinerEquiv X X, A o = o' ∧ A e = e' by
    rcases hpair with ⟨A, hAo, hAe⟩
    refine ⟨A, hAo, hAe, ?_⟩
    rw [hL_eq, A.image_line, hAo, hAe, ← hΛ_eq]
  by_cases hLsp : IsSpreadingLine L
  · -- Case 2: both L and Λ are spreading
    have hΛsp : IsSpreadingLine Λ := hsp.mp hLsp
    set dL : Boundary X := Boundary.ofSpreading hLsp
    set dΛ : Boundary X := Boundary.ofSpreading hΛsp
    have hind_bd : ∀ d : Boundary X,
        IsRelIndependent (∅ : Set (SpreadCompletion X)) ({Sum.inr d} : Set (SpreadCompletion X)) :=
      fun d _ ha hmem => by
        rw [Set.mem_singleton_iff] at ha; subst ha
        simp [flatHull_empty] at hmem
    obtain ⟨Mbd, hdL_Mbd, hMbd⟩ := exists_maximal_relIndependent
      (∅ : Set (SpreadCompletion X)) bd (Set.singleton_subset_iff.mpr ⟨dL, rfl⟩) (hind_bd dL)
    obtain ⟨Mbd', hdΛ_Mbd', hMbd'⟩ := exists_maximal_relIndependent
      (∅ : Set (SpreadCompletion X)) bd (Set.singleton_subset_iff.mpr ⟨dΛ, rfl⟩) (hind_bd dΛ)
    have hdL_mem : (Sum.inr dL : SpreadCompletion X) ∈ Mbd := hdL_Mbd (Set.mem_singleton _)
    have hdΛ_mem : (Sum.inr dΛ : SpreadCompletion X) ∈ Mbd' := hdΛ_Mbd' (Set.mem_singleton _)
    have hind_pt : ∀ a : X, IsRelIndependent bd ({Sum.inl a} : Set (SpreadCompletion X)) := by
      intro a _ ha hmem
      rw [Set.mem_singleton_iff] at ha; subst ha
      rw [Set.sdiff_self, Set.union_empty, flatHull_eq_self hbd_flat] at hmem
      rcases hmem with ⟨d, hd⟩
      exact Sum.inr_ne_inl hd
    obtain ⟨M, hoM, hM⟩ := exists_maximal_relIndependent bd Set.univ
      (Set.subset_univ {Sum.inl o}) (hind_pt o)
    obtain ⟨M', ho'M', hM'⟩ := exists_maximal_relIndependent bd Set.univ
      (Set.subset_univ {Sum.inl o'}) (hind_pt o')
    have ho_mem : (Sum.inl o : SpreadCompletion X) ∈ M := hoM (Set.mem_singleton _)
    have ho'_mem : (Sum.inl o' : SpreadCompletion X) ∈ M' := ho'M' (Set.mem_singleton _)
    have hU := union_isMaximalIndependent_of_rel hEx hbd_flat hMbd hM
    have hU' := union_isMaximalIndependent_of_rel hEx hbd_flat hMbd' hM'
    have hdisj : Disjoint Mbd M :=
      ((disjoint_flatHull_of_isRelIndependent hM.2.1).symm).mono_left
        (hMbd.1.trans (subset_flatHull bd))
    have hdisj' : Disjoint Mbd' M' :=
      ((disjoint_flatHull_of_isRelIndependent hM'.2.1).symm).mono_left
        (hMbd'.1.trans (subset_flatHull bd))
    have he_line : (Sum.inl e : SpreadCompletion X) ∈
        line (Sum.inl o : SpreadCompletion X) (Sum.inr dL) := by
      have hLine := spreadCompletion_line_of_isSpreadingLine hCR.1 hLsp
      have hEq := hLine.line_eq (Or.inr ⟨o, ho, rfl⟩) (Or.inl rfl) Sum.inl_ne_inr
      rw [hEq]
      exact Or.inr ⟨e, he, rfl⟩
    have he'_line : (Sum.inl e' : SpreadCompletion X) ∈
        line (Sum.inl o' : SpreadCompletion X) (Sum.inr dΛ) := by
      have hLine := spreadCompletion_line_of_isSpreadingLine hCR.1 hΛsp
      have hEq := hLine.line_eq (Or.inr ⟨o', ho', rfl⟩) (Or.inl rfl) Sum.inl_ne_inr
      rw [hEq]
      exact Or.inr ⟨e', he', rfl⟩
    classical
    let r : ProjectiveReper (SpreadCompletion X) :=
      { dom := Mbd ∪ M
        hdom := hU
        origin := Sum.inl o
        horigin := Or.inr ho_mem
        toFun := fun x =>
          if hx : x.1 = Sum.inl o then Sum.inl o
          else if x.1 = Sum.inr dL then Sum.inl e
          else Classical.choose (h3sc.exists_third_point (Ne.symm hx))
        map_origin := by simp
        map_mem := fun x hx => by
          simp only [dite_eq_right hx]
          split_ifs with hxd
          · rw [hxd]
            exact ⟨he_line, fun h => hoe (Sum.inl.inj h).symm, Sum.inl_ne_inr⟩
          · exact Classical.choose_spec (h3sc.exists_third_point (Ne.symm hx)) }
    let r' : ProjectiveReper (SpreadCompletion X) :=
      { dom := Mbd' ∪ M'
        hdom := hU'
        origin := Sum.inl o'
        horigin := Or.inr ho'_mem
        toFun := fun x =>
          if hx : x.1 = Sum.inl o' then Sum.inl o'
          else if x.1 = Sum.inr dΛ then Sum.inl e'
          else Classical.choose (h3sc.exists_third_point (Ne.symm hx))
        map_origin := by simp
        map_mem := fun x hx => by
          simp only [dite_eq_right hx]
          split_ifs with hxd
          · rw [hxd]
            exact ⟨he'_line, fun h => hoe' (Sum.inl.inj h).symm, Sum.inl_ne_inr⟩
          · exact Classical.choose_spec (h3sc.exists_third_point (Ne.symm hx)) }
    have hcard_bd : #((Mbd \ {Sum.inr dL} : Set (SpreadCompletion X))) =
        #((Mbd' \ {Sum.inr dΛ} : Set (SpreadCompletion X))) := by
      rw [mk_sdiff_singleton_eq_sub_one hdL_mem, mk_sdiff_singleton_eq_sub_one hdΛ_mem,
        mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hEx _) hMbd,
        mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hEx _) hMbd']
    have hcard_M : #((M \ {Sum.inl o} : Set (SpreadCompletion X))) =
        #((M' \ {Sum.inl o'} : Set (SpreadCompletion X))) := by
      rw [mk_sdiff_singleton_eq_sub_one ho_mem, mk_sdiff_singleton_eq_sub_one ho'_mem,
        mk_eq_relRank_of_isMaximalRelIndependent (hasKExchange_of_hasExchange hEx _) hM,
        mk_eq_relRank_of_isMaximalRelIndependent (hasKExchange_of_hasExchange hEx _) hM']
    rcases Cardinal.eq.mp hcard_bd with ⟨gBd⟩
    rcases Cardinal.eq.mp hcard_M with ⟨gM⟩
    let fFun : r.dom → r'.dom := fun z =>
      if hz : z.1 ∈ Mbd then
        if hzd : z.1 = Sum.inr dL then ⟨Sum.inr dΛ, Or.inl hdΛ_mem⟩
        else ⟨(gBd ⟨z.1, hz, hzd⟩).1, Or.inl (gBd ⟨z.1, hz, hzd⟩).2.1⟩
      else if hzo : z.1 = Sum.inl o then ⟨Sum.inl o', Or.inr ho'_mem⟩
      else
        have hzM : z.1 ∈ M := z.2.resolve_left hz
        ⟨(gM ⟨z.1, hzM, hzo⟩).1, Or.inr (gM ⟨z.1, hzM, hzo⟩).2.1⟩
    let fInv : r'.dom → r.dom := fun w =>
      if hw : w.1 ∈ Mbd' then
        if hwd : w.1 = Sum.inr dΛ then ⟨Sum.inr dL, Or.inl hdL_mem⟩
        else ⟨(gBd.symm ⟨w.1, hw, hwd⟩).1, Or.inl (gBd.symm ⟨w.1, hw, hwd⟩).2.1⟩
      else if hwo : w.1 = Sum.inl o' then ⟨Sum.inl o, Or.inr ho_mem⟩
      else
        have hwM' : w.1 ∈ M' := w.2.resolve_left hw
        ⟨(gM.symm ⟨w.1, hwM', hwo⟩).1, Or.inr (gM.symm ⟨w.1, hwM', hwo⟩).2.1⟩
    let fDom : r.dom ≃ r'.dom :=
      { toFun := fFun
        invFun := fInv
        left_inv := fun ⟨z, hz⟩ => by
          apply Subtype.ext; dsimp only [fFun, fInv]
          by_cases hzB : z ∈ Mbd
          · by_cases hzd : z = Sum.inr dL
            · subst hzd; simp [hzB, hdΛ_mem]
            · have hne : (gBd ⟨z, hzB, hzd⟩).1 ≠ Sum.inr dΛ := (gBd ⟨z, hzB, hzd⟩).2.2
              simp [hzB, hzd, (gBd ⟨z, hzB, hzd⟩).2.1, hne]
          · by_cases hzo : z = Sum.inl o
            · subst hzo
              have ho'not : (Sum.inl o' : SpreadCompletion X) ∉ Mbd' :=
                fun h => Set.disjoint_left.mp hdisj' h ho'_mem
              simp [hzB, ho'not]
            · have hzM : z ∈ M := hz.resolve_left hzB
              have hnot : (gM ⟨z, hzM, hzo⟩).1 ∉ Mbd' :=
                fun h => Set.disjoint_left.mp hdisj' h (gM ⟨z, hzM, hzo⟩).2.1
              have hne : (gM ⟨z, hzM, hzo⟩).1 ≠ Sum.inl o' := (gM ⟨z, hzM, hzo⟩).2.2
              simp [hzB, hzo, hnot, hne]
        right_inv := fun ⟨w, hw⟩ => by
          apply Subtype.ext; dsimp only [fFun, fInv]
          by_cases hwB : w ∈ Mbd'
          · by_cases hwd : w = Sum.inr dΛ
            · subst hwd; simp [hwB, hdL_mem]
            · have hne : (gBd.symm ⟨w, hwB, hwd⟩).1 ≠ Sum.inr dL := (gBd.symm ⟨w, hwB, hwd⟩).2.2
              simp [hwB, hwd, (gBd.symm ⟨w, hwB, hwd⟩).2.1, hne]
          · by_cases hwo : w = Sum.inl o'
            · subst hwo
              have honot : (Sum.inl o : SpreadCompletion X) ∉ Mbd :=
                fun h => Set.disjoint_left.mp hdisj h ho_mem
              simp [hwB, honot]
            · have hwM' : w ∈ M' := hw.resolve_left hwB
              have hnot : (gM.symm ⟨w, hwM', hwo⟩).1 ∉ Mbd :=
                fun h => Set.disjoint_left.mp hdisj h (gM.symm ⟨w, hwM', hwo⟩).2.1
              have hne : (gM.symm ⟨w, hwM', hwo⟩).1 ≠ Sum.inl o := (gM.symm ⟨w, hwM', hwo⟩).2.2
              simp [hwB, hwo, hnot, hne] }
    have honot : (Sum.inl o : SpreadCompletion X) ∉ Mbd :=
      fun h => Set.disjoint_left.mp hdisj h ho_mem
    have hf_orig : (fDom ⟨r.origin, r.horigin⟩).1 = r'.origin := by
      simp [fDom, fFun, r, r', honot]
    obtain ⟨ψ, hψ_val, hψ_dom, hψ_comm⟩ := extendDomEquivToReper r r' fDom hf_orig
    obtain ⟨Φ, hΦ⟩ := exists_aut_of_reper_equiv h3sc hProj hrkSC hDesSC r r' ψ hψ_dom
      (fun x => (hψ_comm x).trans (congrArg r'.toFun (Subtype.ext (hψ_val x).symm)))
    have hMbd_span : flatHull Mbd = bd := by
      apply Set.Subset.antisymm (flatHull_minimal hbd_flat hMbd.1)
      have := subset_flatHull_union_of_isMaximalRelIndependent
        (hasKExchange_of_hasExchange hEx _) hMbd
      simpa only [Set.empty_union] using this
    have hMbd'_span : flatHull Mbd' = bd := by
      apply Set.Subset.antisymm (flatHull_minimal hbd_flat hMbd'.1)
      have := subset_flatHull_union_of_isMaximalRelIndependent
        (hasKExchange_of_hasExchange hEx _) hMbd'
      simpa only [Set.empty_union] using this
    have hΦ_Mbd : Φ '' Mbd = Mbd' := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        have h1 := (hΦ ⟨z, Or.inl (Or.inl hz)⟩).trans (hψ_val ⟨z, Or.inl hz⟩)
        rw [h1]
        dsimp only [fDom, fFun]
        by_cases hzd : z = Sum.inr dL
        · subst hzd; simp [hdL_mem, hdΛ_mem]
        · simp [hz, hzd, (gBd ⟨z, hz, hzd⟩).2.1]
      · intro hw
        by_cases hwd : w = Sum.inr dΛ
        · subst hwd
          refine ⟨Sum.inr dL, hdL_mem, ?_⟩
          have h1 := (hΦ ⟨Sum.inr dL, Or.inl (Or.inl hdL_mem)⟩).trans
            (hψ_val ⟨Sum.inr dL, Or.inl hdL_mem⟩)
          simpa [fDom, fFun, hdL_mem] using h1
        · set z := gBd.symm ⟨w, hw, hwd⟩
          refine ⟨z.1, z.2.1, ?_⟩
          have h1 := (hΦ ⟨z.1, Or.inl (Or.inl z.2.1)⟩).trans (hψ_val ⟨z.1, Or.inl z.2.1⟩)
          rw [h1]
          simp only [fDom, fFun, Equiv.coe_fn_mk, dite_eq_left z.2.1]
          have hzne : z.1 ≠ Sum.inr dL := z.2.2
          simp only [dite_eq_right hzne]
          exact congrArg Subtype.val (gBd.apply_symm_apply ⟨w, hw, hwd⟩)
    have hΦ_bd : Φ '' bd = bd := by
      rw [← hMbd_span, image_flatHull Φ, hΦ_Mbd, hMbd'_span, hMbd_span]
    refine ⟨restrictSpreadAut hCR.1 Φ hΦ_bd,
      Sum.inl.inj (β := Boundary X) ?_, Sum.inl.inj (β := Boundary X) ?_⟩
    · rw [restrictSpreadAut_inl]
      have h1 := (hΦ ⟨Sum.inl o, Or.inl (Or.inr ho_mem)⟩).trans
        (hψ_val ⟨Sum.inl o, Or.inr ho_mem⟩)
      simpa [fDom, fFun, honot] using h1
    · rw [restrictSpreadAut_inl]
      have hrdL : r.toFun ⟨Sum.inr dL, Or.inl hdL_mem⟩ = Sum.inl e := by
        simp [r, Sum.inr_ne_inl]
      have hr'dΛ : r'.toFun ⟨Sum.inr dΛ, Or.inl hdΛ_mem⟩ = Sum.inl e' := by
        simp [r', Sum.inr_ne_inl]
      have hfdL : fDom ⟨Sum.inr dL, Or.inl hdL_mem⟩ = ⟨Sum.inr dΛ, Or.inl hdΛ_mem⟩ := by
        apply Subtype.ext; simp [fDom, fFun, hdL_mem]
      have h1 := hΦ ⟨r.toFun ⟨Sum.inr dL, Or.inl hdL_mem⟩, Or.inr ⟨⟨Sum.inr dL, Or.inl hdL_mem⟩,
        rfl⟩⟩
      rw [hψ_comm ⟨Sum.inr dL, Or.inl hdL_mem⟩, hfdL, hr'dΛ] at h1
      dsimp only at h1
      rwa [hrdL] at h1
  · -- Case 1: both L and Λ are non-spreading
    have hΛnsp : ¬ IsSpreadingLine Λ := fun h => hLsp (hsp.mpr h)
    have hind_pair : ∀ {M : Set X} {a b : X}, IsLine M → ¬ IsSpreadingLine M →
        a ∈ M → b ∈ M → a ≠ b →
        IsRelIndependent bd ({Sum.inl a, Sum.inl b} : Set (SpreadCompletion X)) := by
      intro M a b hM hMnsp haM hbM hab
      have hbar : spreadBar M = Sum.inl '' M := by
        apply Set.Subset.antisymm _ Set.subset_union_left
        rintro _ (h | ⟨d, ⟨N, hNd, hNM⟩, rfl⟩)
        · exact h
        · exfalso
          have hNsp := d.isSpreadingLine_of_mem hNd
          obtain ⟨u, hu, v, hv, huv⟩ := hNsp.1.exists_two_ne
          have hEq : N = M :=
            (hNsp.1.line_eq hu hv huv).symm.trans (hM.line_eq (hNM hu) (hNM hv) huv)
          exact hMnsp (hEq ▸ hNsp)
      have hline_disj : line (Sum.inl a : SpreadCompletion X) (Sum.inl b) ∩ bd = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro _ ⟨hzL, d, rfl⟩
        have hsub : line (Sum.inl a : SpreadCompletion X) (Sum.inl b) ⊆
            flatHull (Sum.inl '' M : Set (SpreadCompletion X)) := by
          rw [← flatHull_pair]
          exact flatHull_mono (by rintro _ (rfl | rfl) <;>
            [exact ⟨a, haM, rfl⟩; exact ⟨b, hbM, rfl⟩])
        have hmem := hsub hzL
        rw [spreadCompletion_flatHull_inl_image hCR.1 (isFlat_of_isLine hM), hbar] at hmem
        rcases hmem with ⟨x, _, hx⟩
        exact Sum.inl_ne_inr hx
      have hSR : IsStronglyRegular (SpreadCompletion X) := isStronglyRegular_of_isProjective hProj
      rintro z (rfl | rfl) hmem
      · have hsdiff : ({Sum.inl a, Sum.inl b} : Set (SpreadCompletion X)) \ {Sum.inl a} =
            {Sum.inl b} := by
          ext w; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl, hne⟩
            · exact (hne rfl).elim
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, fun h => hab (Sum.inl.inj h).symm⟩
        rw [hsdiff, Set.union_singleton] at hmem
        by_cases hbd_ne : bd.Nonempty
        · have hb_not : (Sum.inl b : SpreadCompletion X) ∉ bd := by
            rintro ⟨d, hd⟩; exact Sum.inr_ne_inl hd
          rw [hSR bd hbd_flat hbd_ne _ hb_not] at hmem
          rcases mem_lineUnion.mp hmem with ⟨d, hd, _, rfl, had⟩
          have hd_mem : d ∈ line (Sum.inl a : SpreadCompletion X) (Sum.inl b) := by
            rw [line_comm]
            exact mem_line_left_of_mem had (fun h => hab (Sum.inl.inj h).symm)
          exact not_mem_of_inter_eq_empty hline_disj hd_mem hd
        · rw [Set.not_nonempty_iff_eq_empty] at hbd_ne
          rw [hbd_ne, show insert (Sum.inl b : SpreadCompletion X) ∅ =
            {Sum.inl b} from by ext; simp, flatHull_singleton] at hmem
          exact hab (Sum.inl.inj hmem)
      · have hsdiff : ({Sum.inl a, Sum.inl b} : Set (SpreadCompletion X)) \ {Sum.inl b} =
            {Sum.inl a} := by
          ext w; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl, hne⟩
            · rfl
            · exact (hne rfl).elim
          · rintro rfl; exact ⟨Or.inl rfl, fun h => hab (Sum.inl.inj h)⟩
        rw [hsdiff, Set.union_singleton] at hmem
        by_cases hbd_ne : bd.Nonempty
        · have ha_not : (Sum.inl a : SpreadCompletion X) ∉ bd := by
            rintro ⟨d, hd⟩; exact Sum.inr_ne_inl hd
          rw [hSR bd hbd_flat hbd_ne _ ha_not] at hmem
          rcases mem_lineUnion.mp hmem with ⟨d, hd, _, rfl, hbd⟩
          have hd_mem : d ∈ line (Sum.inl a : SpreadCompletion X) (Sum.inl b) :=
            mem_line_left_of_mem hbd (fun h => hab (Sum.inl.inj h))
          exact not_mem_of_inter_eq_empty hline_disj hd_mem hd
        · rw [Set.not_nonempty_iff_eq_empty] at hbd_ne
          rw [hbd_ne, show insert (Sum.inl a : SpreadCompletion X) ∅ =
            {Sum.inl a} from by ext; simp, flatHull_singleton] at hmem
          exact hab (Sum.inl.inj hmem).symm
    obtain ⟨Mbd, _, hMbd⟩ := exists_maximal_relIndependent (∅ : Set (SpreadCompletion X)) bd
      (Set.empty_subset _) (fun _ h => False.elim h)
    obtain ⟨M, hoeM, hM⟩ := exists_maximal_relIndependent bd Set.univ
      (Set.subset_univ {Sum.inl o, Sum.inl e}) (hind_pair hL hLsp ho he hoe)
    obtain ⟨M', hoe'M', hM'⟩ := exists_maximal_relIndependent bd Set.univ
      (Set.subset_univ {Sum.inl o', Sum.inl e'}) (hind_pair hΛ hΛnsp ho' he' hoe')
    have ho_mem : (Sum.inl o : SpreadCompletion X) ∈ M := hoeM (Set.mem_insert _ _)
    have he_mem : (Sum.inl e : SpreadCompletion X) ∈ M := hoeM (Set.mem_insert_of_mem _ rfl)
    have ho'_mem : (Sum.inl o' : SpreadCompletion X) ∈ M' := hoe'M' (Set.mem_insert _ _)
    have he'_mem : (Sum.inl e' : SpreadCompletion X) ∈ M' := hoe'M' (Set.mem_insert_of_mem _ rfl)
    have hU := union_isMaximalIndependent_of_rel hEx hbd_flat hMbd hM
    have hU' := union_isMaximalIndependent_of_rel hEx hbd_flat hMbd hM'
    have hdisj : Disjoint Mbd M :=
      ((disjoint_flatHull_of_isRelIndependent hM.2.1).symm).mono_left
        (hMbd.1.trans (subset_flatHull bd))
    have hdisj' : Disjoint Mbd M' :=
      ((disjoint_flatHull_of_isRelIndependent hM'.2.1).symm).mono_left
        (hMbd.1.trans (subset_flatHull bd))
    have hcard : #((M \ {Sum.inl o, Sum.inl e} : Set (SpreadCompletion X))) =
        #((M' \ {Sum.inl o', Sum.inl e'} : Set (SpreadCompletion X))) := by
      have h1 : M \ {Sum.inl o, Sum.inl e} = (M \ {Sum.inl o}) \ {Sum.inl e} := by
        ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have h2 : M' \ {Sum.inl o', Sum.inl e'} = (M' \ {Sum.inl o'}) \ {Sum.inl e'} := by
        ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have he_mem' : (Sum.inl e : SpreadCompletion X) ∈ M \ {Sum.inl o} :=
        ⟨he_mem, fun h => hoe (Sum.inl.inj h).symm⟩
      have he'_mem' : (Sum.inl e' : SpreadCompletion X) ∈ M' \ {Sum.inl o'} :=
        ⟨he'_mem, fun h => hoe' (Sum.inl.inj h).symm⟩
      rw [h1, h2,
        mk_sdiff_singleton_eq_sub_one he_mem',
        mk_sdiff_singleton_eq_sub_one he'_mem',
        mk_sdiff_singleton_eq_sub_one ho_mem, mk_sdiff_singleton_eq_sub_one ho'_mem,
        mk_eq_relRank_of_isMaximalRelIndependent (hasKExchange_of_hasExchange hEx _) hM,
        mk_eq_relRank_of_isMaximalRelIndependent (hasKExchange_of_hasExchange hEx _) hM']
    rcases Cardinal.eq.mp hcard with ⟨g⟩
    classical
    let φFun : ↑(Mbd ∪ M) → ↑(Mbd ∪ M') := fun z =>
      if hz : z.1 ∈ Mbd then ⟨z.1, Or.inl hz⟩
      else if hzo : z.1 = Sum.inl o then ⟨Sum.inl o', Or.inr ho'_mem⟩
      else if hze : z.1 = Sum.inl e then ⟨Sum.inl e', Or.inr he'_mem⟩
      else
        have hzM : z.1 ∈ M := z.2.resolve_left hz
        ⟨(g ⟨z.1, hzM, fun h => h.elim hzo hze⟩).1,
          Or.inr (g ⟨z.1, hzM, fun h => h.elim hzo hze⟩).2.1⟩
    let φInv : ↑(Mbd ∪ M') → ↑(Mbd ∪ M) := fun w =>
      if hw : w.1 ∈ Mbd then ⟨w.1, Or.inl hw⟩
      else if hwo : w.1 = Sum.inl o' then ⟨Sum.inl o, Or.inr ho_mem⟩
      else if hwe : w.1 = Sum.inl e' then ⟨Sum.inl e, Or.inr he_mem⟩
      else
        have hwM' : w.1 ∈ M' := w.2.resolve_left hw
        ⟨(g.symm ⟨w.1, hwM', fun h => h.elim hwo hwe⟩).1,
          Or.inr (g.symm ⟨w.1, hwM', fun h => h.elim hwo hwe⟩).2.1⟩
    have honot : (Sum.inl o : SpreadCompletion X) ∉ Mbd :=
      fun h => Set.disjoint_left.mp hdisj h ho_mem
    have henot : (Sum.inl e : SpreadCompletion X) ∉ Mbd :=
      fun h => Set.disjoint_left.mp hdisj h he_mem
    have ho'not : (Sum.inl o' : SpreadCompletion X) ∉ Mbd :=
      fun h => Set.disjoint_left.mp hdisj' h ho'_mem
    have he'not : (Sum.inl e' : SpreadCompletion X) ∉ Mbd :=
      fun h => Set.disjoint_left.mp hdisj' h he'_mem
    let φ : ↑(Mbd ∪ M) ≃ ↑(Mbd ∪ M') :=
      { toFun := φFun
        invFun := φInv
        left_inv := fun ⟨z, hz⟩ => by
          apply Subtype.ext; dsimp only [φFun, φInv]
          by_cases hzB : z ∈ Mbd
          · simp [hzB]
          · by_cases hzo : z = Sum.inl o
            · subst hzo; simp [hzB, ho'not]
            · by_cases hze : z = Sum.inl e
              · subst hze; simp [hzB, hzo, he'not, hoe'.symm]
              · have hzM : z ∈ M := hz.resolve_left hzB
                have hgm := (g ⟨z, hzM, fun h => h.elim hzo hze⟩).2
                have hnotB : (g ⟨z, hzM, fun h => h.elim hzo hze⟩).1 ∉ Mbd :=
                  fun h => Set.disjoint_left.mp hdisj' h hgm.1
                have hnoto' : (g ⟨z, hzM, fun h => h.elim hzo hze⟩).1 ≠ Sum.inl o' :=
                  fun h => hgm.2 (Or.inl h)
                have hnote' : (g ⟨z, hzM, fun h => h.elim hzo hze⟩).1 ≠ Sum.inl e' :=
                  fun h => hgm.2 (Or.inr h)
                simp [hzB, hzo, hze, hnotB, hnoto', hnote']
        right_inv := fun ⟨w, hw⟩ => by
          apply Subtype.ext; dsimp only [φFun, φInv]
          by_cases hwB : w ∈ Mbd
          · simp [hwB]
          · by_cases hwo : w = Sum.inl o'
            · subst hwo; simp [hwB, honot]
            · by_cases hwe : w = Sum.inl e'
              · subst hwe; simp [hwB, hwo, henot, hoe.symm]
              · have hwM' : w ∈ M' := hw.resolve_left hwB
                have hgm := (g.symm ⟨w, hwM', fun h => h.elim hwo hwe⟩).2
                have hnotB : (g.symm ⟨w, hwM', fun h => h.elim hwo hwe⟩).1 ∉ Mbd :=
                  fun h => Set.disjoint_left.mp hdisj h hgm.1
                have hnoto : (g.symm ⟨w, hwM', fun h => h.elim hwo hwe⟩).1 ≠ Sum.inl o :=
                  fun h => hgm.2 (Or.inl h)
                have hnote : (g.symm ⟨w, hwM', fun h => h.elim hwo hwe⟩).1 ≠ Sum.inl e :=
                  fun h => hgm.2 (Or.inr h)
                simp [hwB, hwo, hwe, hnotB, hnoto, hnote] }
    obtain ⟨Φ, hΦ⟩ := exists_aut_of_maximalIndependent_equiv
      h3sc hProj hrkSC hDesSC hU hU' φ
    have hMbd_span : flatHull Mbd = bd := by
      apply Set.Subset.antisymm (flatHull_minimal hbd_flat hMbd.1)
      have := subset_flatHull_union_of_isMaximalRelIndependent
        (hasKExchange_of_hasExchange hEx _) hMbd
      simpa only [Set.empty_union] using this
    have hΦ_Mbd : Φ '' Mbd = Mbd := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        have h1 := hΦ ⟨z, Or.inl hz⟩
        simp only [φ, φFun, Equiv.coe_fn_mk, dite_eq_left hz] at h1
        rwa [h1]
      · intro hw
        refine ⟨w, hw, ?_⟩
        have h1 := hΦ ⟨w, Or.inl hw⟩
        simpa only [φ, φFun, Equiv.coe_fn_mk, dite_eq_left hw] using h1
    have hΦ_bd : Φ '' bd = bd := by
      rw [← hMbd_span, image_flatHull Φ, hΦ_Mbd]
    refine ⟨restrictSpreadAut hCR.1 Φ hΦ_bd,
      Sum.inl.inj (β := Boundary X) ?_, Sum.inl.inj (β := Boundary X) ?_⟩
    · rw [restrictSpreadAut_inl]
      have h1 := hΦ ⟨Sum.inl o, Or.inr ho_mem⟩
      simpa only [φ, φFun, Equiv.coe_fn_mk, dite_eq_right honot, dite_eq_left rfl,
        ↓reduceDIte] using h1
    · rw [restrictSpreadAut_inl]
      have h1 := hΦ ⟨Sum.inl e, Or.inr he_mem⟩
      have heo : (Sum.inl e : SpreadCompletion X) ≠ Sum.inl o := fun h => hoe (Sum.inl.inj h).symm
      simpa only [φ, φFun, Equiv.coe_fn_mk, dite_eq_right henot, dite_eq_right heo,
        dite_eq_left rfl, ↓reduceDIte] using h1

/-- **Corollary 18.9.6.** A Desarguesian proaffine space `X` is line-homogeneous if and
only if `X` is affine or projective. -/
theorem isLineHomogeneous_iff_isAffine_or_isProjective
    (h3 : IsLong X 3) (hPA : IsProaffine X) (hReg : IsRegular X)
    (hrk : 3 ≤ rank (Set.univ : Set X)) (hDes : IsDesarguesian X) :
    IsLineHomogeneous X ↔ IsAffine X ∨ IsProjective X := by
  have hCR : IsCompletelyRegular X :=
    isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDes hPA hReg
  have hPP : IsParaPlayfair X := isParaPlayfair_of_isCompletelyRegular hCR
  constructor
  · intro hLH
    by_cases hProj : IsProjective X
    · exact Or.inr hProj
    · left
      have hnot3 : ¬ ∀ L Λ : Set X, IsLine L → IsLine Λ → Disjoint L Λ → rank (L ∪ Λ) = 4 :=
        fun h => hProj ((projective_tfae.out 3 4).mp h)
      push Not at hnot3
      rcases hnot3 with ⟨L, L', hL, hL', hdisj, hrk4⟩
      have hle4 : rank (L ∪ L') ≤ 4 := by
        rcases hL with ⟨a, b, _, rfl⟩
        rcases hL' with ⟨c, d, _, rfl⟩
        have hsub : line a b ∪ line c d ⊆ flatHull ({a, b, c, d} : Set X) :=
          Set.union_subset
            (isFlat_flatHull _ a (subset_flatHull _ (by simp)) b (subset_flatHull _ (by simp)))
            (isFlat_flatHull _ c (subset_flatHull _ (by simp)) d (subset_flatHull _ (by simp)))
        exact (rank_le_mk_of_subset_flatHull hsub).trans (mk_quad_le_four a b c d)
      have hcop : Coplanar L L' :=
        ⟨hL, hL', cardinal_le_nat_of_lt_succ (by norm_num; exact lt_of_le_of_ne hle4 hrk4)⟩
      have hBL : IsBolyaiLine L :=
        (isBolyaiLine_iff_exists_disjoint_coplanar_of_isRegular hPP hReg hrk hL).mpr
          ⟨L', hL', Set.disjoint_iff_inter_eq_empty.mp hdisj, hcop⟩
      have hallB : ∀ Λ : Set X, IsLine Λ → IsBolyaiLine Λ := by
        intro Λ hΛ
        obtain ⟨F, hFL⟩ := hLH L Λ hL hΛ
        refine ⟨hΛ, fun x hxΛ => ?_⟩
        have hxL : F.symm x ∉ L := fun h => hxΛ (hFL ▸ ⟨F.symm x, h, F.apply_symm_apply x⟩)
        obtain ⟨M, hM, hxM, hMsub⟩ := hBL.2 (F.symm x) hxL
        refine ⟨F '' M, (F.isLine_image_iff M).mpr hM, ⟨F.symm x, hxM, F.apply_symm_apply x⟩, ?_⟩
        rintro _ ⟨y, hyM, rfl⟩
        have hy := hMsub hyM
        refine ⟨?_, fun h => hy.2 (by
          rw [← hFL] at h; rcases h with ⟨z, hzL, hzy⟩; exact (F.injective hzy) ▸ hzL)⟩
        have h1 : F y ∈ F '' flatHull (insert (F.symm x) L) := ⟨y, hy.1, rfl⟩
        rwa [image_flatHull F, Set.image_insert_eq, F.apply_symm_apply, hFL] at h1
      have hPlay : IsPlayfair X :=
        (playfair_bolyai_tfae.out 3 1).mp (And.intro (isProclus_of_isParaPlayfair hPP) hallB)
      exact isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPlay)
  · rintro (hAff | hProj) L Λ hL hΛ
    · have hcard2 : (2 : Cardinal.{u}) < #X :=
        (by norm_num : (2 : Cardinal.{u}) < 3).trans_le
          (hrk.trans (by simpa only [Cardinal.mk_univ] using rank_le_mk (Set.univ : Set X)))
      have hPlay : IsPlayfair X :=
        ((playfair_tfae hcard2).out 2 1).mp
          (And.intro hAff (And.intro (isRegular_iff_forall_isKRegular.mp hReg 3) h3))
      have hallSp :=
        (isRegular_and_isPlayfair_iff_isKRanked_three_and_forall_isSpreadingLine.mp ⟨hReg, hPlay⟩).2
      obtain ⟨o, ho, e, he, hoe⟩ := hL.exists_two_ne
      obtain ⟨o', ho', e', he', hoe'⟩ := hΛ.exists_two_ne
      obtain ⟨A, _, _, hAL⟩ := exists_aut_map_pair_of_spreading_iff h3 hPA hReg hrk hDes hL hΛ
        ⟨fun _ => hallSp Λ hΛ, fun _ => hallSp L hL⟩ ho he hoe ho' he' hoe'
      exact ⟨A, hAL⟩
    · have hEmpty : IsEmpty (Boundary X) :=
        isEmpty_boundary_of_isProjective_of_rank_ne_two hProj
          (fun h => by rw [h] at hrk; norm_num at hrk)
      have hnoSp : ∀ M : Set X, ¬ IsSpreadingLine M :=
        fun M hM => hEmpty.false (Boundary.ofSpreading hM)
      obtain ⟨o, ho, e, he, hoe⟩ := hL.exists_two_ne
      obtain ⟨o', ho', e', he', hoe'⟩ := hΛ.exists_two_ne
      obtain ⟨A, _, _, hAL⟩ := exists_aut_map_pair_of_spreading_iff h3 hPA hReg hrk hDes hL hΛ
        ⟨fun h => (hnoSp L h).elim, fun h => (hnoSp Λ h).elim⟩ ho he hoe ho' he' hoe'
      exact ⟨A, hAL⟩

end HomogeneityTheorems

end Liner
