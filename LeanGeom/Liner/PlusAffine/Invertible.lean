import LeanGeom.Liner.TernarGeom
import LeanGeom.Liner.Loops
import LeanGeom.Liner.ParallelProjections

/-!
# Invertible-Plus Affine Spaces (Chapter 36, §36.1)

Formalizes Definition 36.1.1, Theorem 36.1.2, and Theorem 36.1.3:
* `IsInvertiblePlus X` (Def 36.1.1)
* `isInvertiblePlus_iff_forall_ternar_isInvertible` (Thm 36.1.2)
* `isInvertiblePlus_iff_forall_ternar_isIntAssoc` (Thm 36.1.3)
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- Definition 36.1.1: An affine liner `X` is *invertible-plus* if for every
`a, b, c, α, β, γ ∈ X` and `o ∈ line a α ∩ line b β ∩ line c γ`,
`((ac ∥ ob ∥ oβ ∥ αγ ∦ bγ ∥ oα ∥ oa ∥ cβ) ∧ (ab ∥ co ∥ oγ)) → co ∥ αβ`. -/
def IsInvertiblePlus (X : Type u) [Liner X] : Prop :=
  ∀ (a b c α β γ o : X),
    o ∈ line a α → o ∈ line b β → o ∈ line c γ →
    IsParallel (line a c) (line o b) →
    IsParallel (line o b) (line o β) →
    IsParallel (line o β) (line α γ) →
    ¬ IsParallel (line α γ) (line b γ) →
    IsParallel (line b γ) (line o α) →
    IsParallel (line o α) (line o a) →
    IsParallel (line o a) (line c β) →
    IsParallel (line a b) (line c o) →
    IsParallel (line c o) (line o γ) →
    IsParallel (line c o) (line α β)

/-! ### Plane-subliner helpers for `IsInvertiblePlus` -/

/-- A plane in an affine space is an affine plane. -/
lemma isAffinePlane_of_isAffineSpace_isPlane (hAffSp : IsAffineSpace X)
    {P : Set X} (hP : IsPlane P) : IsAffinePlane P := by
  have h3rk := hAffSp.isKRanked_three
  have hEx : HasKExchange X (rank P) := by
    rw [hP.2]; exact (isKRanked_iff_hasKExchange 3).mp h3rk
  have hPl : IsPlaneLiner P := by
    unfold IsPlaneLiner
    rw [rank_univ_subliner_of_isFlat hP.1 hEx, hP.2]
  have h3P : IsLong P 3 := by
    intro S hS
    rcases hS with ⟨x, y, hxy, rfl⟩
    rw [mk_line_subliner_of_isFlat hP.1 x y]
    exact hAffSp.isLong_three (line x.1 y.1) ⟨x.1, y.1, Subtype.coe_ne_coe.mpr hxy, rfl⟩
  have hAffP : IsAffine P := by
    intro o x y p hp
    have hp1 : p.1 ∈ line x.1 y.1 \ line o.1 x.1 := by
      refine ⟨?_, ?_⟩
      · exact hp.1
      · intro hmem
        apply hp.2
        change L o.1 p.1 x.1
        exact hmem
    rcases hAffSp.isAffine o.1 x.1 y.1 p.1 hp1 with ⟨u, hu, huniq⟩
    have huP : u ∈ P := hP.1 o.1 o.2 y.1 y.2 hu
    refine ⟨⟨u, huP⟩, hu, fun v hv => ?_⟩
    constructor
    · rintro rfl
      ext q
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      have hdisj := (huniq u hu).mp rfl
      exact not_mem_of_inter_eq_empty hdisj h1 h2
    · intro hdisj
      apply Subtype.ext
      exact (huniq v.1 hv).mpr (by
        ext q
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        have hqP : q ∈ P := hP.1 o.1 o.2 x.1 x.2 h2
        exact not_mem_of_inter_eq_empty hdisj (x := ⟨q, hqP⟩) h1 h2)
  have hRegP : IsKRegular P 3 := by
    rw [isKRegular_three_iff_axiom3Regular]
    intro o a b u v x y z ⟨h1, h2, h3, h4, h5⟩
    have hAR := isKRegular_three_iff_axiom3Regular.mp
      ((isRegular_iff_forall_isKRegular.mp hAffSp.isRegular) 3)
    rcases hAR o.1 a.1 b.1 u.1 v.1 x.1 y.1 z.1 ⟨h1, h2, h3, h4, h5⟩ with ⟨s, w, hs, hw, hszw⟩
    exact ⟨⟨s, hP.1 o.1 o.2 a.1 a.2 hs⟩, ⟨w, hP.1 o.1 o.2 u.1 u.2 hw⟩, hs, hw, hszw⟩
  have h2lt : (2 : Cardinal.{u}) < #P := by
    obtain ⟨L, hL, hLP, _⟩ := exists_line_and_point_not_mem_of_isPlane hP
    have h3 : (3 : Cardinal.{u}) ≤ #L := hAffSp.isLong_three L hL
    have hle : #L ≤ #P := Cardinal.mk_le_mk_of_subset hLP
    exact lt_of_lt_of_le (by norm_num : (2 : Cardinal.{u}) < 3) (h3.trans hle)
  have hPfP : IsPlayfair P :=
    ((playfair_tfae h2lt).out 2 1).mp (And.intro hAffP (And.intro hRegP h3P))
  exact ⟨hPfP, hPl⟩

/-- Parallelity of lines in a flat subliner `F` of an affine space matches ambient parallelity. -/
lemma isParallel_subliner_iff {F : Set X} (hF : IsFlat F) (a b c d : F) :
    IsParallel (line a b : Set F) (line c d : Set F) ↔
      IsParallel (line a.1 b.1 : Set X) (line c.1 d.1 : Set X) := by
  have hsub_iff : ∀ p q r s : F,
      IsSubparallel (line p q : Set F) (line r s : Set F) ↔
      IsSubparallel (line p.1 q.1 : Set X) (line r.1 s.1 : Set X) := by
    intro p q r s
    constructor
    · intro h x hx
      have hxF : x ∈ F := hF p.1 p.2 q.1 q.2 hx
      intro y hy
      have hyF : y ∈ F := hF p.1 p.2 q.1 q.2 hy
      have hy' : (⟨y, hyF⟩ : F) ∈ flatHull (insert (⟨x, hxF⟩ : F) (line r s : Set F)) :=
        h ⟨x, hxF⟩ hx hy
      have hsub : Subtype.val '' flatHull (insert (⟨x, hxF⟩ : F) (line r s : Set F)) ⊆
          flatHull (insert x (line r.1 s.1 : Set X)) := by
        intro z hz
        rcases hz with ⟨w, hw, rfl⟩
        have hpre : IsFlat ((Subtype.val : F → X) ⁻¹' flatHull (insert x (line r.1 s.1))) := by
          intro u hu v hv t ht
          exact isFlat_flatHull _ u.1 hu v.1 hv ht
        have hinc : insert (⟨x, hxF⟩ : F) (line r s : Set F) ⊆
            (Subtype.val : F → X) ⁻¹' flatHull (insert x (line r.1 s.1)) := by
          intro u hu
          rcases hu with rfl | hu
          · exact subset_flatHull _ (Set.mem_insert _ _)
          · exact subset_flatHull _ (Set.mem_insert_of_mem _ hu)
        exact flatHull_minimal hpre hinc hw
      exact hsub ⟨⟨y, hyF⟩, hy', rfl⟩
    · intro h x hx y hy
      have hy' : y.1 ∈ flatHull (insert x.1 (line r.1 s.1 : Set X)) := h x.1 hx hy
      have hFsub : flatHull (insert x.1 (line r.1 s.1 : Set X)) ⊆ F :=
        flatHull_minimal hF (Set.insert_subset x.2 (hF r.1 r.2 s.1 s.2))
      -- Show flatHull in F equals preimage of ambient flatHull
      have hflat : IsFlat (Subtype.val '' flatHull (insert x (line r s : Set F))) := by
        intro u hu v hv t ht
        rcases hu with ⟨u', hu', rfl⟩
        rcases hv with ⟨v', hv', rfl⟩
        have htF : t ∈ F := hF u'.1 u'.2 v'.1 v'.2 ht
        exact ⟨⟨t, htF⟩, isFlat_flatHull _ u' hu' v' hv' ht, rfl⟩
      have hinc : insert x.1 (line r.1 s.1 : Set X) ⊆
          Subtype.val '' flatHull (insert x (line r s : Set F)) := by
        intro u hu
        rcases hu with rfl | hu
        · exact ⟨x, subset_flatHull _ (Set.mem_insert _ _), rfl⟩
        · have huF : u ∈ F := hF r.1 r.2 s.1 s.2 hu
          exact ⟨⟨u, huF⟩, subset_flatHull _ (Set.mem_insert_of_mem _ hu), rfl⟩
      rcases flatHull_minimal hflat hinc hy' with ⟨w, hw, hwy⟩
      have : w = y := Subtype.ext hwy
      rwa [← this]
  exact ⟨fun ⟨h1, h2⟩ => ⟨(hsub_iff a b c d).mp h1, (hsub_iff c d a b).mp h2⟩,
    fun ⟨h1, h2⟩ => ⟨(hsub_iff a b c d).mpr h1, (hsub_iff c d a b).mpr h2⟩⟩

lemma IsInvertiblePlus.subliner_of_isFlat (hInv : IsInvertiblePlus X)
    {F : Set X} (hF : IsFlat F) : IsInvertiblePlus F := by
  intro a b c α β γ o ha hb hc h1 h2 h3 h4 h5 h6 h7 h8 h9
  have := hInv a.1 b.1 c.1 α.1 β.1 γ.1 o.1 ha hb hc
    ((isParallel_subliner_iff hF _ _ _ _).mp h1)
    ((isParallel_subliner_iff hF _ _ _ _).mp h2)
    ((isParallel_subliner_iff hF _ _ _ _).mp h3)
    (fun h => h4 ((isParallel_subliner_iff hF _ _ _ _).mpr h))
    ((isParallel_subliner_iff hF _ _ _ _).mp h5)
    ((isParallel_subliner_iff hF _ _ _ _).mp h6)
    ((isParallel_subliner_iff hF _ _ _ _).mp h7)
    ((isParallel_subliner_iff hF _ _ _ _).mp h8)
    ((isParallel_subliner_iff hF _ _ _ _).mp h9)
  exact (isParallel_subliner_iff hF _ _ _ _).mpr this

/-! ### Coordinate helpers on a based affine plane -/

private lemma line_pt_eq_vertLine {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) {x y₁ y₂ : B.diag hAP} (hy : y₁ ≠ y₂) :
    line ((B.coordChart hAP).symm (x, y₁)) ((B.coordChart hAP).symm (x, y₂)) =
      B.vertLine hAP x.1 := by
  have h1 : (B.coordChart hAP).symm (x, y₁) ∈ B.vertLine hAP x.1 :=
    (B.fromCoord_spec hAP (x, y₁)).1
  have h2 : (B.coordChart hAP).symm (x, y₂) ∈ B.vertLine hAP x.1 :=
    (B.fromCoord_spec hAP (x, y₂)).1
  have hne : (B.coordChart hAP).symm (x, y₁) ≠ (B.coordChart hAP).symm (x, y₂) := by
    intro h
    have := (B.coordChart hAP).symm.injective h
    exact hy (Prod.mk.inj this).2
  exact (B.vertLine_spec hAP x.1).1.line_eq h1 h2 hne

private lemma line_pt_eq_horizLine {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) {x₁ x₂ y : B.diag hAP} (hx : x₁ ≠ x₂) :
    line ((B.coordChart hAP).symm (x₁, y)) ((B.coordChart hAP).symm (x₂, y)) =
      B.horizLine hAP y.1 := by
  have h1 : (B.coordChart hAP).symm (x₁, y) ∈ B.horizLine hAP y.1 :=
    (B.fromCoord_spec hAP (x₁, y)).2
  have h2 : (B.coordChart hAP).symm (x₂, y) ∈ B.horizLine hAP y.1 :=
    (B.fromCoord_spec hAP (x₂, y)).2
  have hne : (B.coordChart hAP).symm (x₁, y) ≠ (B.coordChart hAP).symm (x₂, y) := by
    intro h
    have := (B.coordChart hAP).symm.injective h
    exact hx (Prod.mk.inj this).1
  exact (B.horizLine_spec hAP y.1).1.line_eq h1 h2 hne

private lemma isParallel_vertLine_vertLine {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) (p q : P) :
    IsParallel (B.vertLine hAP p) (B.vertLine hAP q) :=
  hAP.isParallel_trans (B.vertLine_spec hAP p).1 B.isLine_vertAxis (B.vertLine_spec hAP q).1
    (B.vertLine_spec hAP p).2.2 (isParallel_symm (B.vertLine_spec hAP q).2.2)

private lemma isParallel_horizLine_horizLine {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) (p q : P) :
    IsParallel (B.horizLine hAP p) (B.horizLine hAP q) :=
  hAP.isParallel_trans (B.horizLine_spec hAP p).1 B.isLine_horizAxis (B.horizLine_spec hAP q).1
    (B.horizLine_spec hAP p).2.2 (isParallel_symm (B.horizLine_spec hAP q).2.2)

private lemma isParallel_of_isSubparallel_line {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    {p q : P} (hpq : p ≠ q) {D : Set P} (hD : IsLine D)
    (hsub : IsSubparallel (line p q) D) : IsParallel (line p q) D := by
  have hL : IsLine (line p q) := ⟨p, q, hpq, rfl⟩
  have hrkL : rank (line p q) = 2 := (isLine_iff_isFlat_and_rank_eq_two _).mp hL |>.2
  have hrkD : rank D = 2 := (isLine_iff_isFlat_and_rank_eq_two _).mp hD |>.2
  refine ⟨hsub, ?_⟩
  exact (isSubparallel_comm_of_rank_eq hAP.isKRanked_three (by norm_num)
    (isFlat_line p q) (isFlat_of_isLine hD) (hrkL.trans hrkD.symm)
    (by rw [hrkD]; norm_num)).mp hsub

private lemma eq_of_isParallel_singleton {a b c : X} (h3rk : IsKRanked X 3)
    (hpar : IsParallel (line a a) (line b c)) : b = c := by
  by_contra hbc
  have hL : IsLine (line b c) := ⟨b, c, hbc, rfl⟩
  have hrk1 : rank (line a a) = 1 := by rw [line_self, rank_singleton]
  have hrk2 : rank (line b c) = 2 := (isLine_iff_isFlat_and_rank_eq_two _).mp hL |>.2
  have hmin : min (rank (line a a)) (rank (line b c)) = 1 := by rw [hrk1, hrk2]; simp
  have heq := rank_eq_of_isParallel h3rk (isFlat_line a a) (isFlat_line b c)
    (by rw [hmin]; norm_num) (by rw [hmin]; norm_num) hpar
  rw [hrk1, hrk2] at heq
  norm_num at heq

/-! ### Theorem 36.1.2 -/

/-- Theorem 36.1.2: An affine space `X` is invertible-plus if and only if for every plane `P`
and affine base `B` in `P`, the plus loop of `B.toTernar` is invertible. -/
theorem isInvertiblePlus_iff_forall_ternar_isInvertible (hAffSp : IsAffineSpace X) :
    IsInvertiblePlus X ↔
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        IsInvertibleOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus
          (B.oDiag (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)) := by
  constructor
  · intro hInv X_P hP B
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have hInvP : IsInvertiblePlus X_P := hInv.subliner_of_isFlat hP.1
    refine ((plus_isInvertible_tfae hAP B).out 1 2).mpr ?_
    intro x y hxy
    let o := B.oDiag hAP
    let pt : B.diag hAP × B.diag hAP → X_P := fun p => (B.coordChart hAP).symm p
    have hpt_diag : ∀ z : B.diag hAP, pt (z, z) = z.1 := fun z => by
      have := B.coordChart_diag hAP z
      exact (B.coordChart hAP).symm_apply_eq.mpr this.symm
    by_cases hxo : x = o
    · subst hxo
      have hyo : y = o := by
        have hmem : pt (y, o) ∈ B.diag hAP := by
          have h0 : pt (o, o) ∈ B.diag hAP := by rw [hpt_diag]; exact o.2
          have := (isSubparallel_iff_subset_of_inter_nonempty
            (isFlat_of_isLine (B.isLine_diag hAP)) ⟨pt (o, o), refl_left _ _, h0⟩).mp hxy
          exact this (refl_right _ _)
        have hxy' := B.coordChart_diag hAP ⟨pt (y, o), hmem⟩
        have hcc : B.coordChart hAP (pt (y, o)) = (y, o) := (B.coordChart hAP).apply_symm_apply _
        rw [hcc] at hxy'
        exact (Prod.mk.inj hxy').1.trans (Prod.mk.inj hxy').2.symm
      subst hyo
      rw [line_self]
      exact isSubparallel_of_subset (Set.singleton_subset_iff.mpr (by
        change pt (o, o) ∈ B.diag hAP; rw [hpt_diag]; exact o.2))
    by_cases hyo : y = o
    · subst hyo
      have hxo' : x = o := by
        have hmem : pt (o, x) ∈ B.diag hAP := by
          have h0 : pt (o, o) ∈ B.diag hAP := by rw [hpt_diag]; exact o.2
          have := (isSubparallel_iff_subset_of_inter_nonempty
            (isFlat_of_isLine (B.isLine_diag hAP)) ⟨pt (o, o), refl_right _ _, h0⟩).mp hxy
          exact this (refl_left _ _)
        have hxy' := B.coordChart_diag hAP ⟨pt (o, x), hmem⟩
        have hcc : B.coordChart hAP (pt (o, x)) = (o, x) := (B.coordChart hAP).apply_symm_apply _
        rw [hcc] at hxy'
        exact (Prod.mk.inj hxy').2.trans (Prod.mk.inj hxy').1.symm
      exact absurd hxo' hxo
    by_cases hxy_eq : x = y
    · subst hxy_eq
      rwa [line_comm]
    -- Main case: x ≠ o, y ≠ o, x ≠ y
    let a := pt (y, o)
    let b := pt (o, x)
    let c := pt (y, y)
    let α := pt (x, o)
    let β := pt (o, y)
    let γ := pt (x, x)
    have ho_eq : B.o = pt (o, o) := (hpt_diag o).symm
    have haα : line a α = B.horizLine hAP o.1 := line_pt_eq_horizLine hAP B (Ne.symm hxy_eq)
    have hbβ : line b β = B.vertLine hAP o.1 := line_pt_eq_vertLine hAP B hxy_eq
    have hcγ : line c γ = B.diag hAP := by
      have hc' : c = y.1 := hpt_diag y
      have hγ' : γ = x.1 := hpt_diag x
      rw [hc', hγ']
      exact (B.isLine_diag hAP).line_eq y.2 x.2 (Subtype.coe_ne_coe.mpr (Ne.symm hxy_eq))
    have ho_aα : B.o ∈ line a α := by rw [haα]; exact (B.horizLine_spec hAP o.1).2.1
    have ho_bβ : B.o ∈ line b β := by rw [hbβ]; exact (B.vertLine_spec hAP o.1).2.1
    have ho_cγ : B.o ∈ line c γ := by rw [hcγ]; exact B.o_mem_diag hAP
    have hac : line a c = B.vertLine hAP y.1 := line_pt_eq_vertLine hAP B (Ne.symm hyo)
    have hob : line B.o b = B.vertLine hAP o.1 := by
      rw [ho_eq]; exact line_pt_eq_vertLine hAP B (Ne.symm hxo)
    have hoβ : line B.o β = B.vertLine hAP o.1 := by
      rw [ho_eq]; exact line_pt_eq_vertLine hAP B (Ne.symm hyo)
    have hαγ : line α γ = B.vertLine hAP x.1 := line_pt_eq_vertLine hAP B (Ne.symm hxo)
    have hbγ : line b γ = B.horizLine hAP x.1 := line_pt_eq_horizLine hAP B (Ne.symm hxo)
    have hoα : line B.o α = B.horizLine hAP o.1 := by
      rw [ho_eq]; exact line_pt_eq_horizLine hAP B (Ne.symm hxo)
    have hoa : line B.o a = B.horizLine hAP o.1 := by
      rw [ho_eq]; exact line_pt_eq_horizLine hAP B (Ne.symm hyo)
    have hcβ : line c β = B.horizLine hAP y.1 := line_pt_eq_horizLine hAP B hyo
    have hco : line c B.o = B.diag hAP := by
      dsimp only [c]; rw [hpt_diag y]
      exact (B.isLine_diag hAP).line_eq y.2 (B.o_mem_diag hAP) (Subtype.coe_ne_coe.mpr hyo)
    have hoγ : line B.o γ = B.diag hAP := by
      dsimp only [γ]; rw [hpt_diag x]
      exact (B.isLine_diag hAP).line_eq (B.o_mem_diag hAP) x.2
        (Subtype.coe_ne_coe.mpr (Ne.symm hxo))
    have hab_ne : a ≠ b := by
      intro h
      have := (B.coordChart hAP).symm.injective h
      exact hyo (Prod.mk.inj this).1
    have hab : IsParallel (line a b) (line c B.o) := by
      rw [hco, line_comm]
      exact isParallel_of_isSubparallel_line hAP hab_ne.symm (B.isLine_diag hAP) hxy
    have hres := hInvP a b c α β γ B.o ho_aα ho_bβ ho_cγ
      (by rw [hac, hob]; exact isParallel_vertLine_vertLine hAP B y.1 o.1)
      (by rw [hob, hoβ]; exact isParallel_refl _)
      (by rw [hoβ, hαγ]; exact isParallel_vertLine_vertLine hAP B o.1 x.1)
      (by rw [hαγ, hbγ]; exact B.not_isParallel_vertLine_horizLine hAP x.1 x.1)
      (by rw [hbγ, hoα]; exact isParallel_horizLine_horizLine hAP B x.1 o.1)
      (by rw [hoα, hoa]; exact isParallel_refl _)
      (by rw [hoa, hcβ]; exact isParallel_horizLine_horizLine hAP B o.1 y.1)
      hab
      (by rw [hco, hoγ]; exact isParallel_refl _)
    rw [hco] at hres
    exact hres.2
  · intro hall a b c α β γ o ho_aα ho_bβ ho_cγ h1 h2 h3 h4 h5 h6 h7 h8 h9
    have h3rk := hAffSp.isKRanked_three
    have hPA := hAffSp.isProaffine
    have hReg := hAffSp.isRegular
    -- Degenerate case 1: a = c
    by_cases hac : a = c
    · subst hac
      have hob : o = b := eq_of_isParallel_singleton h3rk h1
      have hoβ : o = β := eq_of_isParallel_singleton h3rk
        (isParallel_trans_of_isProaffine_of_isRegular
        hPA hReg (isFlat_line a a) (isFlat_line o b) (isFlat_line o β) h1 h2)
      have hαγ : α = γ := eq_of_isParallel_singleton h3rk
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg (isFlat_line a a) (isFlat_line o β)
          (isFlat_line α γ) (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line a a) (isFlat_line o b) (isFlat_line o β) h1 h2) h3)
      subst hob hoβ hαγ
      have hne_oα : o ≠ α := by
        intro h; subst h; exact h4 (isParallel_refl (line o o))
      have hne_oa : o ≠ a := by
        intro h; subst h
        have := eq_of_isParallel_singleton h3rk (isParallel_symm h6)
        exact hne_oα this
      have hline_eq : line o α = line o a :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line o α) (isFlat_line o a)
          ⟨o, refl_left _ _, refl_left _ _⟩).mp h6
      rw [line_comm α o, hline_eq, line_comm o a]
      exact isParallel_refl _
    -- Degenerate case 2: c = β
    by_cases hcβ : c = β
    · subst hcβ
      have hoa : o = a := eq_of_isParallel_singleton h3rk (isParallel_symm h7)
      have hoα : o = α := eq_of_isParallel_singleton h3rk
        (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line o α) (isFlat_line o a) (isFlat_line c c) h6 h7))
      subst hoa hoα
      rw [line_comm c o]
      exact isParallel_refl _
    -- Main case: a ≠ c and c ≠ β
    have hob_ne : o ≠ b := fun h => hac (eq_of_isParallel_singleton h3rk (h ▸ isParallel_symm h1))
    have hoβ_ne : o ≠ β := by
      rintro rfl; exact hob_ne (eq_of_isParallel_singleton h3rk (isParallel_symm h2))
    have hαγ_ne : α ≠ γ :=
      fun h => hoβ_ne (eq_of_isParallel_singleton h3rk (h ▸ isParallel_symm h3))
    have hoa_ne : o ≠ a := fun h => hcβ (eq_of_isParallel_singleton h3rk (h ▸ h7))
    have hoα_ne : o ≠ α := by
      rintro rfl; exact hoa_ne (eq_of_isParallel_singleton h3rk h6)
    have hbγ_ne : b ≠ γ := fun h => hoα_ne (eq_of_isParallel_singleton h3rk (h ▸ h5))
    have hline_oa : line o α = line o a :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line o α) (isFlat_line o a)
        ⟨o, refl_left _ _, refl_left _ _⟩).mp h6
    have hline_ob : line o b = line o β :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line o b) (isFlat_line o β)
        ⟨o, refl_left _ _, refl_left _ _⟩).mp h2
    have hnot_par_axes : ¬ IsParallel (line o b) (line o α) := by
      intro hpar
      apply h4
      have h_αγ_ob : IsParallel (line α γ) (line o b) :=
        isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line o b) (isFlat_line o β) (isFlat_line α γ) h2 h3)
      have h_αγ_oα := isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line α γ) (isFlat_line o b) (isFlat_line o α) h_αγ_ob hpar
      exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line α γ) (isFlat_line o α) (isFlat_line b γ) h_αγ_oα (isParallel_symm h5)
    have hb_not_oα : b ∉ line o α := by
      intro hb_mem
      have heq : line o b = line o α := line_eq_of_mem (refl_left o α) hb_mem hob_ne
      exact hnot_par_axes (heq ▸ isParallel_refl _)
    have htri : IsTriangle α o b := by
      have hP : IsPlane (flatHull (insert b (line o α))) :=
        isPlane_flatHull_insert ⟨o, α, hoα_ne, rfl⟩ hb_not_oα
      have hset : flatHull ({α, o, b} : Set X) = flatHull (insert b (line o α)) := by
        rw [← flatHull_pair o α, flatHull_insert_flatHull]
        congr 1; ext z; simp [or_comm, or_left_comm]
      unfold IsTriangle
      rw [← rank_flatHull, hset]
      exact hP.2
    let P : Set X := flatHull ({α, o, b} : Set X)
    have hP : IsPlane P := ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact htri⟩
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have hαP : α ∈ P := subset_flatHull _ (by simp)
    have hoP : o ∈ P := subset_flatHull _ (by simp)
    have hbP : b ∈ P := subset_flatHull _ (by simp)
    have h_ob_P : line o b ⊆ P := hP.1 o hoP b hbP
    have h_oα_P : line o α ⊆ P := hP.1 o hoP α hαP
    have hγP : γ ∈ P := by
      have hsub : line α γ ⊆ flatHull (insert α (line o b)) :=
        (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line o b) (isFlat_line o β) (isFlat_line α γ) h2 h3)).1 α (refl_left _ _)
      have hsub2 : flatHull (insert α (line o b)) ⊆ P :=
        flatHull_minimal hP.1 (Set.insert_subset hαP h_ob_P)
      exact hsub2 (hsub (refl_right _ _))
    have haP : a ∈ P := h_oα_P (hline_oa ▸ refl_right o a)
    have hβP : β ∈ P := h_ob_P (hline_ob ▸ refl_right o β)
    have hcP : c ∈ P := by
      have hsub : line a c ⊆ flatHull (insert a (line o b)) := h1.1 a (refl_left _ _)
      have hsub2 : flatHull (insert a (line o b)) ⊆ P :=
        flatHull_minimal hP.1 (Set.insert_subset haP h_ob_P)
      exact hsub2 (hsub (refl_right _ _))
    -- Construct affine base B = αob in P
    have htriP : IsTriangle (⟨α, hαP⟩ : P) ⟨o, hoP⟩ ⟨b, hbP⟩ := by
      have hEx : HasKExchange X (rank P) := by
        rw [hP.2]; exact (isKRanked_iff_hasKExchange 3).mp h3rk
      have hPl : rank (Set.univ : Set P) = 3 := by
        rw [rank_univ_subliner_of_isFlat hP.1 hEx, hP.2]
      have hgen : flatHull ({⟨α, hαP⟩, ⟨o, hoP⟩, ⟨b, hbP⟩} : Set P) = Set.univ := by
        ext ⟨z, hz⟩
        simp only [Set.mem_univ, iff_true]
        have hflat : IsFlat (Subtype.val '' flatHull ({⟨α, hαP⟩, ⟨o, hoP⟩, ⟨b, hbP⟩} : Set P)) := by
          intro u hu v hv t ht
          rcases hu with ⟨u', hu', rfl⟩
          rcases hv with ⟨v', hv', rfl⟩
          exact ⟨⟨t, hP.1 u'.1 u'.2 v'.1 v'.2 ht⟩, isFlat_flatHull _ u' hu' v' hv' ht, rfl⟩
        have hsub : ({α, o, b} : Set X) ⊆
            Subtype.val '' flatHull ({⟨α, hαP⟩, ⟨o, hoP⟩, ⟨b, hbP⟩} : Set P) := by
          intro w hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨⟨w, hαP⟩, subset_flatHull _ (by simp), rfl⟩
          · exact ⟨⟨w, hoP⟩, subset_flatHull _ (by simp), rfl⟩
          · exact ⟨⟨w, hbP⟩, subset_flatHull _ (by simp), rfl⟩
        rcases flatHull_minimal hflat hsub hz with ⟨w, hw, hwz⟩
        have : w = ⟨z, hz⟩ := Subtype.ext hwz
        rwa [← this]
      unfold IsTriangle
      rw [← rank_flatHull, hgen, hPl]
    let B : AffineBase P := ⟨⟨α, hαP⟩, ⟨o, hoP⟩, ⟨b, hbP⟩, htriP⟩
    -- Identify γ as the diunit of B = αob
    have hγ_diunit : (⟨γ, hγP⟩ : P) = B.diunit hAP := by
      refine (B.existsUnique_diunit hAP).unique ?_ (B.isParallelogram_diunit hAP)
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (isParallel_subliner_iff hP.1 B.u B.o B.w ⟨γ, hγP⟩).mpr
          (by rw [line_comm α o]; exact isParallel_symm h5)
      · intro heq
        have hb_mem : b ∈ line α o := by
          have : (⟨b, hbP⟩ : P) ∈ line B.u B.o := heq ▸ refl_left _ _
          exact this
        exact hb_not_oα (line_comm α o ▸ hb_mem)
      · refine (isParallel_subliner_iff hP.1 B.o B.w B.u ⟨γ, hγP⟩).mpr ?_
        exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line o b) (isFlat_line o β) (isFlat_line α γ) h2 h3
      · intro heq
        have hα_mem : α ∈ line o b := by
          have : (⟨α, hαP⟩ : P) ∈ line B.o B.w := heq ▸ refl_left _ _
          exact this
        exact hb_not_oα (line_eq_of_mem (refl_left o b) hα_mem hoα_ne ▸ refl_right o b)
    -- Show c ∈ B.diag hAP and c ≠ o
    have hab_ne : a ≠ b := by
      intro hab_eq
      subst hab_eq
      exact hb_not_oα (hline_oa ▸ refl_right o a)
    have hco_ne : c ≠ o :=
      fun h => hab_ne (eq_of_isParallel_singleton h3rk (h ▸ isParallel_symm h8))
    have hoγ_ne : o ≠ γ := by
      rintro rfl; exact hco_ne (eq_of_isParallel_singleton h3rk (isParallel_symm h9))
    have hco_eq_oγ : line c o = line o γ :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line c o) (isFlat_line o γ)
        ⟨o, refl_right _ _, refl_left _ _⟩).mp h9
    have hc_diag : (⟨c, hcP⟩ : P) ∈ B.diag hAP := by
      change c ∈ line o (B.diunit hAP).1
      rw [← hγ_diunit]
      exact hco_eq_oγ ▸ refl_left c o
    let cD : B.diag hAP := ⟨⟨c, hcP⟩, hc_diag⟩
    -- Identify coordinates of a, b, α, β in B
    have ha_coord : (⟨a, haP⟩ : P) = (B.coordChart hAP).symm (cD, B.oDiag hAP) := by
      apply (B.coordChart hAP).injective
      rw [(B.coordChart hAP).apply_symm_apply]
      ext
      · change (B.coordX hAP ⟨a, haP⟩).1.1 = c
        have h1' : (B.coordX hAP ⟨a, haP⟩) = cD := by
          rw [B.coordX_eq_iff]
          have hpar_ac : IsParallel (line (⟨a, haP⟩ : P) ⟨c, hcP⟩) (line B.o B.w) :=
            (isParallel_subliner_iff hP.1 _ _ _ _).mpr h1
          have hvl : line (⟨a, haP⟩ : P) ⟨c, hcP⟩ = B.vertLine hAP ⟨a, haP⟩ :=
            parallelThrough_unique hAP B.isLine_vertAxis
              ⟨⟨a, haP⟩, ⟨c, hcP⟩, Subtype.coe_ne_coe.mp hac, rfl⟩ (refl_left _ _) hpar_ac
          rw [← hvl]; exact refl_right _ _
        exact congrArg (fun z : B.diag hAP => z.1.1) h1'
      · change (B.coordY hAP ⟨a, haP⟩).1.1 = o
        have h2' : B.coordY hAP ⟨a, haP⟩ = B.oDiag hAP := by
          rw [B.coordY_eq_iff]
          have hhl : B.horizLine hAP ⟨a, haP⟩ = line B.o B.u := by
            refine (parallelThrough_unique hAP B.isLine_horizAxis B.isLine_horizAxis ?_
              (isParallel_refl _)).symm
            change a ∈ line o α
            exact hline_oa ▸ refl_right o a
          rw [hhl]; exact refl_left _ _
        exact congrArg (fun z : B.diag hAP => z.1.1) h2'
    have hβ_coord : (⟨β, hβP⟩ : P) = (B.coordChart hAP).symm (B.oDiag hAP, cD) := by
      apply (B.coordChart hAP).injective
      rw [(B.coordChart hAP).apply_symm_apply]
      ext
      · change (B.coordX hAP ⟨β, hβP⟩).1.1 = o
        have h1' : B.coordX hAP ⟨β, hβP⟩ = B.oDiag hAP := by
          rw [B.coordX_eq_iff]
          have hvl : B.vertLine hAP ⟨β, hβP⟩ = line B.o B.w := by
            refine (parallelThrough_unique hAP B.isLine_vertAxis B.isLine_vertAxis ?_
              (isParallel_refl _)).symm
            change β ∈ line o b
            exact hline_ob ▸ refl_right o β
          rw [hvl]; exact refl_left _ _
        exact congrArg (fun z : B.diag hAP => z.1.1) h1'
      · change (B.coordY hAP ⟨β, hβP⟩).1.1 = c
        have h2' : B.coordY hAP ⟨β, hβP⟩ = cD := by
          rw [B.coordY_eq_iff]
          have hpar_cβ : IsParallel (line (⟨c, hcP⟩ : P) ⟨β, hβP⟩) (line B.o B.u) :=
            (isParallel_subliner_iff hP.1 _ _ _ _).mpr
              (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                (isFlat_line o α) (isFlat_line o a) (isFlat_line c β) h6 h7))
          have hhl : line (⟨c, hcP⟩ : P) ⟨β, hβP⟩ = B.horizLine hAP ⟨β, hβP⟩ :=
            parallelThrough_unique hAP B.isLine_horizAxis
              ⟨⟨c, hcP⟩, ⟨β, hβP⟩, Subtype.coe_ne_coe.mp hcβ, rfl⟩ (refl_right _ _) hpar_cβ
          rw [← hhl]; exact refl_left _ _
        exact congrArg (fun z : B.diag hAP => z.1.1) h2'
    have hα_coord : (⟨α, hαP⟩ : P) = (B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP) :=
      ((B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_u hAP).symm).symm
    have hb_coord : (⟨b, hbP⟩ : P) = (B.coordChart hAP).symm (B.oDiag hAP, B.eDiag hAP) :=
      ((B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_w hAP).symm).symm
    -- Apply Prop 35.1.1 to B
    have hInvB := hall P hP B
    have hprop_all : ∀ x y : B.diag hAP,
        IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, x))
          ((B.coordChart hAP).symm (y, B.oDiag hAP))) (B.diag hAP) →
        IsSubparallel (line ((B.coordChart hAP).symm (x, B.oDiag hAP))
          ((B.coordChart hAP).symm (B.oDiag hAP, y))) (B.diag hAP) :=
      ((plus_isInvertible_tfae hAP B).out 1 2).mp hInvB
    have hprop := hprop_all (B.eDiag hAP) cD
    have hprem : IsSubparallel
        (line ((B.coordChart hAP).symm (B.oDiag hAP, B.eDiag hAP))
          ((B.coordChart hAP).symm (cD, B.oDiag hAP))) (B.diag hAP) := by
      rw [← hb_coord, ← ha_coord]
      have hpar_ba : IsParallel (line (⟨b, hbP⟩ : P) ⟨a, haP⟩) (line B.o (B.diunit hAP)) := by
        refine (isParallel_subliner_iff hP.1 _ _ _ _).mpr ?_
        rw [line_comm b a, ← hγ_diunit, ← hco_eq_oγ]
        exact h8
      exact hpar_ba.1
    have hconc : IsSubparallel (line (⟨α, hαP⟩ : P) ⟨β, hβP⟩) (B.diag hAP) := by
      rw [hα_coord, hβ_coord]; exact hprop hprem
    have hαβ_ne : α ≠ β := by
      intro h; subst h
      exact hb_not_oα (line_eq_of_mem (refl_left o b) (hline_ob ▸ refl_right o α) hoα_ne ▸
        refl_right o b)
    have hparP : IsParallel (line (⟨α, hαP⟩ : P) ⟨β, hβP⟩) (line B.o (B.diunit hAP)) :=
      isParallel_of_isSubparallel_line hAP (Subtype.coe_ne_coe.mp hαβ_ne) (B.isLine_diag hAP) hconc
    have hparX := (isParallel_subliner_iff hP.1 _ _ _ _).mp hparP
    rw [← hγ_diunit, ← hco_eq_oγ] at hparX
    exact isParallel_symm hparX

/-! ### Theorem 36.1.3 -/

/-- Key grid-step lemma for Theorem 36.1.3: in an invertible-plus affine plane,
if three consecutive grid points `(u₁, v₁), (u₂, v₂), (u₃, v₃)` lie on a line parallel to `Δ`,
and `(u₂, v₁), (u₃, v₂)` lie on a line parallel to `Δ`, then `(u₁, v₂), (u₂, v₃)` also lie
on a line parallel to `Δ`. -/
private lemma isSubparallel_grid_step {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (hInv : IsInvertiblePlus P) (B : AffineBase P)
    {u₁ u₂ u₃ v₁ v₂ v₃ : B.diag hAP}
    (hu₁₂ : u₁ ≠ u₂) (hu₂₃ : u₂ ≠ u₃) (hv₁₂ : v₁ ≠ v₂) (hv₂₃ : v₂ ≠ v₃)
    (h12 : IsSubparallel (line ((B.coordChart hAP).symm (u₁, v₁))
      ((B.coordChart hAP).symm (u₂, v₂))) (B.diag hAP))
    (h23 : IsSubparallel (line ((B.coordChart hAP).symm (u₂, v₂))
      ((B.coordChart hAP).symm (u₃, v₃))) (B.diag hAP))
    (hdiag : IsSubparallel (line ((B.coordChart hAP).symm (u₂, v₁))
      ((B.coordChart hAP).symm (u₃, v₂))) (B.diag hAP)) :
    IsSubparallel (line ((B.coordChart hAP).symm (u₁, v₂))
      ((B.coordChart hAP).symm (u₂, v₃))) (B.diag hAP) := by
  let pt : B.diag hAP × B.diag hAP → P := fun p => (B.coordChart hAP).symm p
  have hL : parallelThrough hAP (B.isLine_diag hAP) (pt (u₁, v₁)) =
      parallelThrough hAP (B.isLine_diag hAP) (pt (u₃, v₃)) :=
    ((isSubparallel_line_diag_iff hAP B _ _).mp h12).trans
      ((isSubparallel_line_diag_iff hAP B _ _).mp h23)
  by_cases hu₁₃ : u₁ = u₃
  · -- Periodic case u₁ = u₃: then v₁ = v₃, so the goal is literally hdiag!
    have hv₁₃ : v₁ = v₃ := by
      let L := parallelThrough hAP (B.isLine_diag hAP) (pt (u₁, v₁))
      have hLspec := parallelThrough_spec hAP (B.isLine_diag hAP) (pt (u₁, v₁))
      have h1L : pt (u₁, v₁) ∈ L := hLspec.2.1
      have h3L : pt (u₃, v₃) ∈ L := by
        dsimp only [L]; rw [hL]; exact (parallelThrough_spec hAP (B.isLine_diag hAP) _).2.1
      have hnot : ¬ IsParallel L (B.vertLine hAP u₁.1) := fun hp =>
        B.not_isParallel_diag_vertLine hAP u₁.1
          (hAP.isParallel_trans (B.isLine_diag hAP) hLspec.1 (B.vertLine_spec hAP u₁.1).1
            (isParallel_symm hLspec.2.2) hp)
      have h1V : pt (u₁, v₁) ∈ B.vertLine hAP u₁.1 := (B.fromCoord_spec hAP (u₁, v₁)).1
      have h3V : pt (u₃, v₃) ∈ B.vertLine hAP u₁.1 := hu₁₃ ▸ (B.fromCoord_spec hAP (u₃, v₃)).1
      have heq := (hAP.existsUnique_inter_of_not_isParallel hLspec.1
        (B.vertLine_spec hAP u₁.1).1 hnot).unique ⟨h1L, h1V⟩ ⟨h3L, h3V⟩
      exact (Prod.mk.inj ((B.coordChart hAP).symm.injective heq)).2
    subst hu₁₃ hv₁₃
    rwa [line_comm]
  · -- Main case u₁ ≠ u₃
    have hv₁₃ : v₁ ≠ v₃ := by
      intro hv_eq; subst hv_eq
      have h13 : IsSubparallel (line (pt (u₁, v₁)) (pt (u₃, v₁))) (B.diag hAP) :=
        (isSubparallel_line_diag_iff hAP B _ _).mpr hL
      rw [line_pt_eq_horizLine hAP B hu₁₃] at h13
      have hpar := isParallel_of_isSubparallel_line hAP
        (by intro h; exact hu₁₃ (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1)
        (B.isLine_diag hAP) ((line_pt_eq_horizLine hAP B hu₁₃).symm ▸ h13)
      rw [line_pt_eq_horizLine hAP B hu₁₃] at hpar
      exact B.not_isParallel_diag_horizLine hAP v₁.1 (isParallel_symm hpar)
    let o' := pt (u₂, v₂)
    let c := pt (u₃, v₃)
    let γ := pt (u₁, v₁)
    let a := pt (u₃, v₂)
    let b := pt (u₂, v₁)
    let α := pt (u₁, v₂)
    let β := pt (u₂, v₃)
    have haα : line a α = B.horizLine hAP v₂.1 := line_pt_eq_horizLine hAP B (Ne.symm hu₁₃)
    have hbβ : line b β = B.vertLine hAP u₂.1 := line_pt_eq_vertLine hAP B hv₁₃
    have ho'_aα : o' ∈ line a α := by rw [haα]; exact (B.fromCoord_spec hAP (u₂, v₂)).2
    have ho'_bβ : o' ∈ line b β := by rw [hbβ]; exact (B.fromCoord_spec hAP (u₂, v₂)).1
    let L := parallelThrough hAP (B.isLine_diag hAP) o'
    have hLspec := parallelThrough_spec hAP (B.isLine_diag hAP) o'
    have hcL : c ∈ L := by
      dsimp only [L, o', c]
      rw [(isSubparallel_line_diag_iff hAP B _ _).mp h23]
      exact (parallelThrough_spec hAP (B.isLine_diag hAP) c).2.1
    have hγL : γ ∈ L := by
      dsimp only [L, o', γ]
      rw [← (isSubparallel_line_diag_iff hAP B _ _).mp h12]
      exact (parallelThrough_spec hAP (B.isLine_diag hAP) γ).2.1
    have hcγ_ne : c ≠ γ := fun h =>
      hu₁₃ (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1.symm
    have hcγ : line c γ = L := hLspec.1.line_eq hcL hγL hcγ_ne
    have ho'_cγ : o' ∈ line c γ := hcγ ▸ hLspec.2.1
    have hco'_ne : c ≠ o' := fun h =>
      hu₂₃ (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1.symm
    have ho'γ_ne : o' ≠ γ := fun h =>
      hu₁₂ (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1.symm
    have hco' : line c o' = L := hLspec.1.line_eq hcL hLspec.2.1 hco'_ne
    have ho'γ : line o' γ = L := hLspec.1.line_eq hLspec.2.1 hγL ho'γ_ne
    have hac : line a c = B.vertLine hAP u₃.1 := line_pt_eq_vertLine hAP B hv₂₃
    have ho'b : line o' b = B.vertLine hAP u₂.1 := line_pt_eq_vertLine hAP B (Ne.symm hv₁₂)
    have ho'β : line o' β = B.vertLine hAP u₂.1 := line_pt_eq_vertLine hAP B hv₂₃
    have hαγ : line α γ = B.vertLine hAP u₁.1 := line_pt_eq_vertLine hAP B (Ne.symm hv₁₂)
    have hbγ : line b γ = B.horizLine hAP v₁.1 := line_pt_eq_horizLine hAP B (Ne.symm hu₁₂)
    have ho'α : line o' α = B.horizLine hAP v₂.1 := line_pt_eq_horizLine hAP B (Ne.symm hu₁₂)
    have ho'a : line o' a = B.horizLine hAP v₂.1 := line_pt_eq_horizLine hAP B hu₂₃
    have hcβ : line c β = B.horizLine hAP v₃.1 := line_pt_eq_horizLine hAP B (Ne.symm hu₂₃)
    have hab_ne : a ≠ b := fun h =>
      hu₂₃ (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1.symm
    have hab_par_diag : IsParallel (line a b) (B.diag hAP) := by
      rw [line_comm]
      exact isParallel_of_isSubparallel_line hAP hab_ne.symm (B.isLine_diag hAP) hdiag
    have hab_par_co' : IsParallel (line a b) (line c o') := by
      rw [hco']
      exact hAP.isParallel_trans ⟨a, b, hab_ne, rfl⟩ (B.isLine_diag hAP) hLspec.1
        hab_par_diag (isParallel_symm hLspec.2.2)
    have hres := hInv a b c α β γ o' ho'_aα ho'_bβ ho'_cγ
      (by rw [hac, ho'b]; exact isParallel_vertLine_vertLine hAP B u₃.1 u₂.1)
      (by rw [ho'b, ho'β]; exact isParallel_refl _)
      (by rw [ho'β, hαγ]; exact isParallel_vertLine_vertLine hAP B u₂.1 u₁.1)
      (by rw [hαγ, hbγ]; exact B.not_isParallel_vertLine_horizLine hAP u₁.1 v₁.1)
      (by rw [hbγ, ho'α]; exact isParallel_horizLine_horizLine hAP B v₁.1 v₂.1)
      (by rw [ho'α, ho'a]; exact isParallel_refl _)
      (by rw [ho'a, hcβ]; exact isParallel_horizLine_horizLine hAP B v₂.1 v₃.1)
      hab_par_co'
      (by rw [hco', ho'γ]; exact isParallel_refl _)
    rw [hco'] at hres
    have hαβ_ne : α ≠ β := fun h =>
      hu₁₂ (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1
    have hpar_diag := hAP.isParallel_trans ⟨α, β, hαβ_ne, rfl⟩ hLspec.1 (B.isLine_diag hAP)
      (isParallel_symm hres) hLspec.2.2
    exact hpar_diag.1

private lemma isIntAssoc_plus_of_isInvertiblePlus {P : Type u} [Liner P]
    (hAP : IsAffinePlane P) (hInvP : IsInvertiblePlus P) (B : AffineBase P)
    (hInvB : IsInvertibleOp (B.toTernar hAP).plus (B.oDiag hAP)) :
    IsIntAssocOp (B.toTernar hAP).plus := by
  let M := B.toTernar hAP
  let o := B.oDiag hAP
  have hLoop : IsLoop M.plus o := M.operations_properties.1
  intro x
  by_cases hxo : x = o
  · refine ⟨fun _ => o, hxo.symm, fun _ _ => (hLoop.1 o).1⟩
  rcases hInvB x with ⟨y, hxy, hyx⟩
  have hyo : y ≠ o := by
    intro h; subst h
    rw [(hLoop.1 x).2] at hxy
    exact hxo hxy
  obtain ⟨pow, hpow0, hpow1, hpow_m1, hpow_pos, hpow_neg⟩ :
      ∃ pow : ℤ → B.diag hAP,
        pow 0 = o ∧ pow 1 = x ∧ pow (-1) = y ∧
        (∀ n : ℕ, pow ((n + 1 : ℕ) : ℤ) = M.plus (pow (n : ℤ)) x) ∧
        (∀ n : ℕ, pow (-((n + 1 : ℕ) : ℤ)) = M.plus (pow (-(n : ℤ))) y) := by
    let posPow : ℕ → B.diag hAP := Nat.rec o (fun _ acc => M.plus acc x)
    let negPow : ℕ → B.diag hAP := Nat.rec o (fun _ acc => M.plus acc y)
    let f : ℤ → B.diag hAP
      | Int.ofNat n => posPow n
      | Int.negSucc n => negPow (n + 1)
    refine ⟨f, rfl, (hLoop.1 x).1, (hLoop.1 y).1, fun _ => rfl, fun n => ?_⟩
    cases n with
    | zero => rfl
    | succ k => rfl
  have hpow_ne_succ : ∀ n : ℤ, pow n ≠ pow (n + 1) := by
    intro n heq
    cases n with
    | ofNat k =>
      have hstep : pow (Int.ofNat k + 1) = M.plus (pow (Int.ofNat k)) x := hpow_pos k
      rw [hstep] at heq
      exact hxo ((hLoop.2.2 (pow (Int.ofNat k)) (pow (Int.ofNat k))).unique heq.symm
        ((hLoop.1 _).2))
    | negSucc k =>
      have hstep : pow (Int.negSucc k) = M.plus (pow (Int.negSucc k + 1)) y := by
        have h1 : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
        have h2 : Int.negSucc k + 1 = -(k : ℤ) := by omega
        rw [h2, h1]; exact hpow_neg k
      rw [hstep] at heq
      exact hyo ((hLoop.2.2 (pow (Int.negSucc k + 1)) (pow (Int.negSucc k + 1))).unique heq
        ((hLoop.1 _).2))
  let pt : ℤ → ℤ → P := fun i j => (B.coordChart hAP).symm (pow i, pow j)
  have hplus_pt : ∀ i j k : ℤ, M.plus (pow i) (pow j) = pow k →
      IsSubparallel (line (pt i k) (pt 0 j)) (B.diag hAP) := by
    intro i j k h
    have := (plus_eq_iff_isSubparallel hAP B (pow i) (pow j) (pow k)).mp h
    change IsSubparallel (line (pt i k) ((B.coordChart hAP).symm (o, pow j))) (B.diag hAP) at this
    rwa [← hpow0] at this
  have hL1_ge : ∀ n : ℤ, -1 ≤ n → IsSubparallel (line (pt n (n + 1)) (pt 0 1)) (B.diag hAP) := by
    intro n hn
    by_cases hn1 : n = -1
    · subst hn1
      have h0 : (-1 : ℤ) + 1 = 0 := by omega
      rw [h0]
      exact hplus_pt (-1) 1 0 (by rw [hpow_m1, hpow1, hpow0]; exact hyx)
    · lift n to ℕ using (by omega)
      have h1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by omega
      rw [h1]
      exact hplus_pt (n : ℤ) 1 ((n + 1 : ℕ) : ℤ) (by rw [hpow1]; exact (hpow_pos n).symm)
  have hLm1_le : ∀ n : ℤ, n ≤ 1 →
      IsSubparallel (line (pt n (n - 1)) (pt 0 (-1))) (B.diag hAP) := by
    intro n hn
    by_cases hn1 : n = 1
    · subst hn1
      have h0 : (1 : ℤ) - 1 = 0 := by omega
      rw [h0]
      exact hplus_pt 1 (-1) 0 (by rw [hpow1, hpow_m1, hpow0]; exact hxy)
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
      subst hk
      refine hplus_pt (-(k : ℤ)) (-1) (-(k : ℤ) - 1) ?_
      rw [hpow_m1]
      have h1 : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by omega
      rw [h1]; exact (hpow_neg k).symm
  have hstep1_ge : ∀ n : ℤ, -1 ≤ n →
      IsSubparallel (line (pt n (n + 1)) (pt (n + 1) (n + 2))) (B.diag hAP) := by
    intro n hn
    rw [isSubparallel_line_diag_iff]
    have h1 := (isSubparallel_line_diag_iff hAP B _ _).mp (hL1_ge n hn)
    have h2 := (isSubparallel_line_diag_iff hAP B _ _).mp (hL1_ge (n + 1) (by omega))
    have hadd : (n + 1 : ℤ) + 1 = n + 2 := by omega
    rw [hadd] at h2
    exact h1.trans h2.symm
  have hstepm1_le : ∀ n : ℤ, n ≤ 0 →
      IsSubparallel (line (pt n (n - 1)) (pt (n + 1) n)) (B.diag hAP) := by
    intro n hn
    rw [isSubparallel_line_diag_iff]
    have h1 := (isSubparallel_line_diag_iff hAP B _ _).mp (hLm1_le n (by omega))
    have h2 := (isSubparallel_line_diag_iff hAP B _ _).mp (hLm1_le (n + 1) (by omega))
    have hsub : (n + 1 : ℤ) - 1 = n := by omega
    rw [hsub] at h2
    exact h1.trans h2.symm
  have hL0 : ∀ n : ℤ, IsSubparallel (line (pt n n) (pt (n + 1) (n + 1))) (B.diag hAP) := by
    intro n
    have hpt_diag : ∀ z : B.diag hAP, (B.coordChart hAP).symm (z, z) = z.1 := fun z =>
      (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP z).symm
    change IsSubparallel (line ((B.coordChart hAP).symm (pow n, pow n))
      ((B.coordChart hAP).symm (pow (n + 1), pow (n + 1)))) (B.diag hAP)
    rw [hpt_diag, hpt_diag]
    exact isSubparallel_of_subset (isFlat_of_isLine (B.isLine_diag hAP)
      (pow n).1 (pow n).2 (pow (n + 1)).1 (pow (n + 1)).2)
  have hstep1 : ∀ n : ℤ,
      IsSubparallel (line (pt n (n + 1)) (pt (n + 1) (n + 2))) (B.diag hAP) := by
    intro n
    by_cases hn : -1 ≤ n
    · exact hstep1_ge n hn
    · have h_m1 := hstepm1_le (n + 1) (by omega)
      have hsub : (n + 1 : ℤ) - 1 = n := by omega
      have hadd : (n + 1 : ℤ) + 1 = n + 2 := by omega
      rw [hsub, hadd] at h_m1
      have hne_next : pow (n + 1) ≠ pow (n + 2) := by
        have h := hpow_ne_succ (n + 1); rwa [hadd] at h
      have hL0_next : IsSubparallel (line (pt (n + 1) (n + 1))
        (pt (n + 2) (n + 2))) (B.diag hAP) := by
        have h := hL0 (n + 1); rwa [hadd] at h
      exact isSubparallel_grid_step hAP hInvP B
        (hpow_ne_succ n) hne_next
        (hpow_ne_succ n) hne_next
        (hL0 n) hL0_next h_m1
  have hstepm1 : ∀ n : ℤ,
      IsSubparallel (line (pt n (n - 1)) (pt (n + 1) n)) (B.diag hAP) := by
    intro n
    by_cases hn : n ≤ 0
    · exact hstepm1_le n hn
    · have h1 := hstep1 (n - 1)
      have hs1 : (n - 1 : ℤ) + 1 = n := by omega
      have hs2 : (n - 1 : ℤ) + 2 = n + 1 := by omega
      rw [hs1, hs2] at h1
      have hne_prev : pow n ≠ pow (n - 1) := by
        have h := (hpow_ne_succ (n - 1)).symm
        rwa [hs1] at h
      have hL0_prev : IsSubparallel (line (pt n n) (pt (n - 1) (n - 1))) (B.diag hAP) := by
        have h := hL0 (n - 1)
        rw [hs1, line_comm] at h
        exact h
      have hres := isSubparallel_grid_step hAP hInvP B
        (hpow_ne_succ n).symm hne_prev
        (hpow_ne_succ n).symm hne_prev
        (by rw [line_comm]; exact hL0 n)
        hL0_prev
        (by rw [line_comm]; exact h1)
      rwa [line_comm] at hres
  have hstep_pos : ∀ k : ℕ, ∀ n : ℤ,
      IsSubparallel (line (pt n (n + k)) (pt (n + 1) (n + 1 + k))) (B.diag hAP) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 => intro n; simpa using hL0 n
      | 1 =>
        intro n
        rw [Nat.cast_one, show (n + 1 : ℤ) + 1 = n + 2 by omega]
        exact hstep1 n
      | k + 2 =>
        intro n
        have hk1 := ih (k + 1) (by omega)
        have hk0 := ih k (by omega)
        have h12 := hk1 n
        have h23 := hk1 (n + 1)
        have hd := hk0 (n + 1)
        have he1 : (n + 1 : ℤ) + (k + 1 : ℕ) = n + (k + 2 : ℕ) := by omega
        have he2 : (n + 1 : ℤ) + 1 + (k + 1 : ℕ) = n + 1 + (k + 2 : ℕ) := by omega
        have he3 : (n + 1 : ℤ) + (k : ℕ) = n + (k + 1 : ℕ) := by omega
        have he4 : (n + 1 : ℤ) + 1 + (k : ℕ) = n + 1 + (k + 1 : ℕ) := by omega
        rw [he3, he4] at hd
        have hv12 : pow (n + (k + 1 : ℕ)) ≠ pow (n + 1 + (k + 1 : ℕ)) := by
          have h := hpow_ne_succ (n + (k + 1 : ℕ))
          rwa [show n + (k + 1 : ℕ) + 1 = n + 1 + (k + 1 : ℕ) by omega] at h
        have hv23 : pow (n + 1 + (k + 1 : ℕ)) ≠ pow (n + 1 + 1 + (k + 1 : ℕ)) := by
          have h := hpow_ne_succ (n + 1 + (k + 1 : ℕ))
          rwa [show n + 1 + (k + 1 : ℕ) + 1 = n + 1 + 1 + (k + 1 : ℕ) by omega] at h
        have hres := isSubparallel_grid_step hAP hInvP B
          (hpow_ne_succ n) (hpow_ne_succ (n + 1)) hv12 hv23 h12 h23 hd
        rwa [he1, he2] at hres
  have hstep_neg : ∀ k : ℕ, ∀ n : ℤ,
      IsSubparallel (line (pt n (n - k)) (pt (n + 1) (n + 1 - k))) (B.diag hAP) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 => intro n; simpa using hL0 n
      | 1 =>
        intro n
        have hs : n + 1 - (1 : ℕ) = n := by omega
        simpa [hs] using hstepm1 n
      | k + 2 =>
        intro n
        have hk1 := ih (k + 1) (by omega)
        have hk0 := ih k (by omega)
        have h12 := hk1 n
        have h23 := hk1 (n - 1)
        have hd := hk0 (n - 1)
        have hsub1 : (n - 1 : ℤ) + 1 = n := by omega
        have he1 : (n - 1 : ℤ) + 1 - (k + 1 : ℕ) = n - (k + 1 : ℕ) := by omega
        have he2 : (n - 1 : ℤ) - (k + 1 : ℕ) = n - (k + 2 : ℕ) := by omega
        have he3 : (n - 1 : ℤ) - (k : ℕ) = n - (k + 1 : ℕ) := by omega
        have he4 : (n - 1 : ℤ) + 1 - (k : ℕ) = n + 1 - (k + 1 : ℕ) := by omega
        rw [he1, he2, hsub1] at h23
        rw [he3, he4, hsub1] at hd
        have hne_prev : pow n ≠ pow (n - 1) := by
          have h := (hpow_ne_succ (n - 1)).symm; rwa [hsub1] at h
        have hv12 : pow (n + 1 - (k + 1 : ℕ)) ≠ pow (n - (k + 1 : ℕ)) := by
          have h := (hpow_ne_succ (n - (k + 1 : ℕ))).symm
          rwa [show n - (k + 1 : ℕ) + 1 = n + 1 - (k + 1 : ℕ) by omega] at h
        have hv23 : pow (n - (k + 1 : ℕ)) ≠ pow (n - (k + 2 : ℕ)) := by
          have h := (hpow_ne_succ (n - (k + 2 : ℕ))).symm
          rwa [show n - (k + 2 : ℕ) + 1 = n - (k + 1 : ℕ) by omega] at h
        have hres := isSubparallel_grid_step hAP hInvP B
          (hpow_ne_succ n).symm hne_prev hv12 hv23
          (by rw [line_comm]; exact h12)
          (by rw [line_comm]; exact h23)
          (by rw [line_comm]; exact hd)
        rw [line_comm] at hres
        have hfin : n + 1 - (k + 2 : ℕ) = n - (k + 1 : ℕ) := by omega
        rwa [hfin]
  have hstep_all : ∀ d n : ℤ,
      IsSubparallel (line (pt n (n + d)) (pt (n + 1) (n + 1 + d))) (B.diag hAP) := by
    intro d n
    cases d with
    | ofNat k => exact hstep_pos k n
    | negSucc k =>
      have h := hstep_neg (k + 1) n
      have h1 : n - ((k + 1 : ℕ) : ℤ) = n + Int.negSucc k := by omega
      have h2 : n + 1 - ((k + 1 : ℕ) : ℤ) = n + 1 + Int.negSucc k := by omega
      rwa [h1, h2] at h
  have htelescope : ∀ d n : ℤ,
      IsSubparallel (line (pt n (n + d)) (pt 0 d)) (B.diag hAP) := by
    intro d n
    rw [isSubparallel_line_diag_iff]
    cases n with
    | ofNat k =>
      induction k with
      | zero => simp
      | succ k ih =>
        have hs := (isSubparallel_line_diag_iff hAP B _ _).mp (hstep_all d k)
        have h1 : Int.ofNat (k + 1) = (k : ℤ) + 1 := by
          change ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1; omega
        rw [h1]
        exact hs.symm.trans ih
    | negSucc k =>
      induction k with
      | zero =>
        have hs := (isSubparallel_line_diag_iff hAP B _ _).mp (hstep_all d (-1))
        have h1 : (-1 : ℤ) + 1 = 0 := by omega
        rw [h1, zero_add] at hs
        exact hs
      | succ k ih =>
        have hs := (isSubparallel_line_diag_iff hAP B _ _).mp (hstep_all d (Int.negSucc (k + 1)))
        have h1 : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
        rw [h1] at hs
        exact hs.trans ih
  refine ⟨pow, hpow1, fun n m => ?_⟩
  have h := htelescope m n
  change IsSubparallel (line ((B.coordChart hAP).symm (pow n, pow (n + m)))
    ((B.coordChart hAP).symm (pow 0, pow m))) (B.diag hAP) at h
  rw [hpow0] at h
  exact (plus_eq_iff_isSubparallel hAP B (pow n) (pow m) (pow (n + m))).mpr h

/-- Theorem 36.1.3: An affine space `X` is invertible-plus if and only if for every plane `P`
and affine base `B` in `P`, the plus loop of `B.toTernar` is power-associative (`IsIntAssocOp`). -/
theorem isInvertiblePlus_iff_forall_ternar_isIntAssoc (hAffSp : IsAffineSpace X) :
    IsInvertiblePlus X ↔
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        IsIntAssocOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus := by
  rw [isInvertiblePlus_iff_forall_ternar_isInvertible hAffSp]
  constructor
  · intro hall P hP B
    have hAP : IsAffinePlane P := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have hInvX : IsInvertiblePlus X :=
      (isInvertiblePlus_iff_forall_ternar_isInvertible hAffSp).mpr hall
    exact isIntAssoc_plus_of_isInvertiblePlus hAP (hInvX.subliner_of_isFlat hP.1) B (hall P hP B)
  · intro hall P hP B
    have hAP : IsAffinePlane P := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    let M := B.toTernar hAP
    have hL : IsLoopOp M.plus (B.oDiag hAP) := by
      have h := M.operations_properties.1
      exact ⟨fun x => (h.1 x).symm, fun a b => ⟨h.2.2 a b, h.2.1 a b⟩⟩
    intro x
    rcases hall P hP B x with ⟨p, hp1, hpm⟩
    have hp0 : p 0 = B.oDiag hAP := intPower_zero_eq_e hL hpm
    refine ⟨p (-1), ?_, ?_⟩
    · rw [← hp1, hpm 1 (-1)]; simpa using hp0
    · rw [← hp1, hpm (-1) 1]; simpa using hp0

end Liner
