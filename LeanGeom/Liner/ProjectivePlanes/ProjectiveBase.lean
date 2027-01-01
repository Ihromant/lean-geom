import LeanGeom.Liner.ProjectivePlanes.Duality
import LeanGeom.Liner.Ternar

/-!
# Projective Bases in Projective Planes (Chapter 34, §34.2)

Formalizes projective bases in projective planes (Definition 34.2.1), their infinity points,
infinite line, affine plane, affine base, and ternar; isomorphisms of based projective planes
(Definition 34.2.2); and Theorems 34.2.3 and 34.2.4 characterizing isomorphism and isotopy of
ternars of based projective planes.
-/

namespace Liner

open scoped Cardinal

universe u

section ProjectiveBase

/-- Definition 34.2.1: A projective base in a projective plane `P` is a quadruple `u, o, w, e`
such that `u, o, w` is a triangle and `e ∉ line u o ∪ line o w ∪ line u w`. -/
structure ProjectiveBase (P : Type u) [Liner P] where
  u : P
  o : P
  w : P
  e : P
  isTriangle : IsTriangle u o w
  e_not_mem_uo : e ∉ line u o
  e_not_mem_ow : e ∉ line o w
  e_not_mem_uw : e ∉ line u w

variable {P : Type u} [Liner P]

lemma ProjectiveBase.u_ne_o (B : ProjectiveBase P) : B.u ≠ B.o := B.isTriangle.ne_ab
lemma ProjectiveBase.o_ne_u (B : ProjectiveBase P) : B.o ≠ B.u := B.isTriangle.ne_ab.symm
lemma ProjectiveBase.o_ne_w (B : ProjectiveBase P) : B.o ≠ B.w := B.isTriangle.ne_bc
lemma ProjectiveBase.w_ne_o (B : ProjectiveBase P) : B.w ≠ B.o := B.isTriangle.ne_bc.symm
lemma ProjectiveBase.u_ne_w (B : ProjectiveBase P) : B.u ≠ B.w := B.isTriangle.ne_ac
lemma ProjectiveBase.w_ne_u (B : ProjectiveBase P) : B.w ≠ B.u := B.isTriangle.ne_ac.symm

lemma ProjectiveBase.e_ne_u (B : ProjectiveBase P) : B.e ≠ B.u :=
  fun h => B.e_not_mem_uo (h ▸ refl_left B.u B.o)

lemma ProjectiveBase.e_ne_o (B : ProjectiveBase P) : B.e ≠ B.o :=
  fun h => B.e_not_mem_uo (h ▸ refl_right B.u B.o)

lemma ProjectiveBase.e_ne_w (B : ProjectiveBase P) : B.e ≠ B.w :=
  fun h => B.e_not_mem_ow (h ▸ refl_right B.o B.w)

lemma ProjectiveBase.line_ou_ne_line_we (B : ProjectiveBase P) :
    line B.o B.u ≠ line B.w B.e := by
  intro h
  have hw : B.w ∈ line B.o B.u := h ▸ refl_left B.w B.e
  rw [line_comm] at hw
  exact B.isTriangle.not_mem_line_ab hw

lemma ProjectiveBase.line_ow_ne_line_ue (B : ProjectiveBase P) :
    line B.o B.w ≠ line B.u B.e := by
  intro h
  have hu : B.u ∈ line B.o B.w := h ▸ refl_left B.u B.e
  exact B.isTriangle.not_mem_line_bc hu

/-- The horizontal infinity point `h ∈ line o u ∩ line w e` of a projective base. -/
noncomputable def ProjectiveBase.horizInf (B : ProjectiveBase P)
    (hPP : IsProjectivePlane P) : P :=
  Classical.choose (hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩
    ⟨B.w, B.e, B.e_ne_w.symm, rfl⟩ B.line_ou_ne_line_we).exists

lemma ProjectiveBase.horizInf_spec (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    B.horizInf hPP ∈ line B.o B.u ∧ B.horizInf hPP ∈ line B.w B.e :=
  Classical.choose_spec (hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩
    ⟨B.w, B.e, B.e_ne_w.symm, rfl⟩ B.line_ou_ne_line_we).exists

lemma ProjectiveBase.horizInf_unique (B : ProjectiveBase P) (hPP : IsProjectivePlane P)
    {x : P} (h1 : x ∈ line B.o B.u) (h2 : x ∈ line B.w B.e) : x = B.horizInf hPP :=
  (hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩
    ⟨B.w, B.e, B.e_ne_w.symm, rfl⟩ B.line_ou_ne_line_we).unique ⟨h1, h2⟩ (B.horizInf_spec hPP)

/-- The vertical infinity point `v ∈ line o w ∩ line u e` of a projective base. -/
noncomputable def ProjectiveBase.vertInf (B : ProjectiveBase P)
    (hPP : IsProjectivePlane P) : P :=
  Classical.choose (hPP.existsUnique_inter ⟨B.o, B.w, B.o_ne_w, rfl⟩
    ⟨B.u, B.e, B.e_ne_u.symm, rfl⟩ B.line_ow_ne_line_ue).exists

lemma ProjectiveBase.vertInf_spec (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    B.vertInf hPP ∈ line B.o B.w ∧ B.vertInf hPP ∈ line B.u B.e :=
  Classical.choose_spec (hPP.existsUnique_inter ⟨B.o, B.w, B.o_ne_w, rfl⟩
    ⟨B.u, B.e, B.e_ne_u.symm, rfl⟩ B.line_ow_ne_line_ue).exists

lemma ProjectiveBase.vertInf_unique (B : ProjectiveBase P) (hPP : IsProjectivePlane P)
    {x : P} (h1 : x ∈ line B.o B.w) (h2 : x ∈ line B.u B.e) : x = B.vertInf hPP :=
  (hPP.existsUnique_inter ⟨B.o, B.w, B.o_ne_w, rfl⟩
    ⟨B.u, B.e, B.e_ne_u.symm, rfl⟩ B.line_ow_ne_line_ue).unique ⟨h1, h2⟩ (B.vertInf_spec hPP)

lemma ProjectiveBase.horizInf_ne_o (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    B.horizInf hPP ≠ B.o := by
  intro heq
  have ho : B.o ∈ line B.w B.e := heq ▸ (B.horizInf_spec hPP).2
  have he : B.e ∈ line B.o B.w := by
    rw [line_comm]; exact mem_line_right_of_mem ho B.w_ne_o
  exact B.e_not_mem_ow he

lemma ProjectiveBase.vertInf_ne_o (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    B.vertInf hPP ≠ B.o := by
  intro heq
  have ho : B.o ∈ line B.u B.e := heq ▸ (B.vertInf_spec hPP).2
  have he : B.e ∈ line B.u B.o := mem_line_right_of_mem ho B.u_ne_o
  exact B.e_not_mem_uo he

lemma ProjectiveBase.horizInf_ne_u (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    B.horizInf hPP ≠ B.u := by
  intro heq
  have hu : B.u ∈ line B.w B.e := heq ▸ (B.horizInf_spec hPP).2
  have he : B.e ∈ line B.u B.w := by
    rw [line_comm]; exact mem_line_right_of_mem hu B.w_ne_u
  exact B.e_not_mem_uw he

lemma ProjectiveBase.vertInf_ne_w (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    B.vertInf hPP ≠ B.w := by
  intro heq
  have hw : B.w ∈ line B.u B.e := heq ▸ (B.vertInf_spec hPP).2
  exact B.e_not_mem_uw (mem_line_right_of_mem hw B.u_ne_w)

lemma ProjectiveBase.horizInf_ne_vertInf (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    B.horizInf hPP ≠ B.vertInf hPP := by
  intro heq
  have h1 : B.horizInf hPP ∈ line B.o B.u := (B.horizInf_spec hPP).1
  have h2 : B.horizInf hPP ∈ line B.o B.w := heq ▸ (B.vertInf_spec hPP).1
  have hne : line B.o B.u ≠ line B.o B.w := by
    intro h
    have hw : B.w ∈ line B.o B.u := h ▸ refl_right B.o B.w
    rw [line_comm] at hw
    exact B.isTriangle.not_mem_line_ab hw
  have ho := (hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩ ⟨B.o, B.w, B.o_ne_w, rfl⟩
    hne).unique ⟨h1, h2⟩ ⟨refl_left B.o B.u, refl_left B.o B.w⟩
  exact B.horizInf_ne_o hPP ho

/-- The infinite line `line h v` of a projective base. -/
noncomputable def ProjectiveBase.infLine (B : ProjectiveBase P)
    (hPP : IsProjectivePlane P) : Set P :=
  line (B.horizInf hPP) (B.vertInf hPP)

lemma ProjectiveBase.isLine_infLine (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    IsLine (B.infLine hPP) :=
  ⟨B.horizInf hPP, B.vertInf hPP, B.horizInf_ne_vertInf hPP, rfl⟩

lemma ProjectiveBase.isHyperplane_infLine (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    IsHyperplane (B.infLine hPP) Set.univ :=
  (hPP.isHyperplane_iff_isLine _).mpr (B.isLine_infLine hPP)

lemma ProjectiveBase.o_not_mem_infLine (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    B.o ∉ B.infLine hPP := by
  intro ho
  have hline : line B.o (B.horizInf hPP) = line B.o B.u :=
    line_eq_of_mem (refl_left B.o B.u) (B.horizInf_spec hPP).1 (B.horizInf_ne_o hPP).symm
  have hv : B.vertInf hPP ∈ line B.o (B.horizInf hPP) := by
    rw [line_comm]; exact mem_line_right_of_mem ho (B.horizInf_ne_o hPP)
  rw [hline] at hv
  have hne : line B.o B.u ≠ line B.o B.w := by
    intro h; have hw : B.w ∈ line B.o B.u := h ▸ refl_right B.o B.w
    rw [line_comm] at hw; exact B.isTriangle.not_mem_line_ab hw
  have hvo := (hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩ ⟨B.o, B.w, B.o_ne_w, rfl⟩
    hne).unique ⟨hv, (B.vertInf_spec hPP).1⟩ ⟨refl_left B.o B.u, refl_left B.o B.w⟩
  exact B.vertInf_ne_o hPP hvo

lemma ProjectiveBase.u_not_mem_infLine (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    B.u ∉ B.infLine hPP := by
  intro hu
  have hline : line (B.horizInf hPP) B.u = line B.o B.u :=
    line_eq_of_mem (B.horizInf_spec hPP).1 (refl_right B.o B.u) (B.horizInf_ne_u hPP)
  have hinf : B.infLine hPP = line (B.horizInf hPP) B.u :=
    (B.isLine_infLine hPP).line_eq (refl_left _ _) hu (B.horizInf_ne_u hPP) |>.symm
  rw [hline] at hinf
  exact B.o_not_mem_infLine hPP (hinf ▸ refl_left B.o B.u)

lemma ProjectiveBase.w_not_mem_infLine (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    B.w ∉ B.infLine hPP := by
  intro hw
  have hline : line (B.vertInf hPP) B.w = line B.o B.w :=
    line_eq_of_mem (B.vertInf_spec hPP).1 (refl_right B.o B.w) (B.vertInf_ne_w hPP)
  have hinf : B.infLine hPP = line (B.vertInf hPP) B.w :=
    (B.isLine_infLine hPP).line_eq (refl_right _ _) hw (B.vertInf_ne_w hPP) |>.symm
  rw [hline] at hinf
  exact B.o_not_mem_infLine hPP (hinf ▸ refl_left B.o B.w)

lemma ProjectiveBase.e_not_mem_infLine (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    B.e ∉ B.infLine hPP := by
  intro he
  have hhe : B.horizInf hPP ≠ B.e := fun h => B.e_not_mem_uo (by
    rw [line_comm, ← h]; exact (B.horizInf_spec hPP).1)
  have hinf : B.infLine hPP = line (B.horizInf hPP) B.e :=
    (B.isLine_infLine hPP).line_eq (refl_left _ _) he hhe |>.symm
  have hwe : line (B.horizInf hPP) B.e = line B.w B.e :=
    line_eq_of_mem (B.horizInf_spec hPP).2 (refl_right B.w B.e) hhe
  rw [hwe] at hinf
  exact B.w_not_mem_infLine hPP (hinf ▸ refl_left B.w B.e)

/-- The affine plane `P \ infLine` associated to a projective base. -/
noncomputable def ProjectiveBase.affPlane (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
  Set P :=
  Set.univ \ B.infLine hPP

lemma ProjectiveBase.sdiff_affPlane (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    Set.univ \ B.affPlane hPP = B.infLine hPP := by
  ext x; simp [ProjectiveBase.affPlane]

lemma ProjectiveBase.isProjectiveCompletion_affPlane (B : ProjectiveBase P)
    (hPP : IsProjectivePlane P) : IsProjectiveCompletion (B.affPlane hPP) := by
  refine ⟨⟨hPP.isLong_three, ?_⟩, hPP.isProjective, fun _ => ?_⟩
  · rw [B.sdiff_affPlane hPP, flatHull_eq_self (isFlat_of_isLine (B.isLine_infLine hPP))]
    intro heq
    exact B.o_not_mem_infLine hPP (heq ▸ Set.mem_univ B.o)
  · rw [B.sdiff_affPlane hPP]
    exact ⟨B.horizInf hPP, refl_left _ _⟩

lemma ProjectiveBase.affPlane_isLong_three (B : ProjectiveBase P) (hPP : IsProjectivePlane P)
    (h4 : IsLong P 4) : IsLong (B.affPlane hPP) 3 := by
  intro S hS
  obtain ⟨a, b, hab, rfl⟩ := hS
  have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  have hne : line a.1 b.1 ≠ B.infLine hPP := fun h => a.2.2 (h ▸ refl_left a.1 b.1)
  obtain ⟨p, ⟨hpL, hpI⟩, hp_uniq⟩ := hPP.existsUnique_inter ⟨a.1, b.1, hab', rfl⟩
    (B.isLine_infLine hPP) hne
  have himg : Subtype.val '' (line a b : Set (B.affPlane hPP)) = line a.1 b.1 \ {p} := by
    ext x
    simp only [Set.mem_image, line_subliner_eq_preimage, Set.mem_preimage, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨y, hy⟩, hyL, rfl⟩
      exact ⟨hyL, fun h => hy.2 (by rw [show y = p from h]; exact hpI)⟩
    · rintro ⟨hxL, hxp⟩
      have hxI : x ∉ B.infLine hPP := fun hxI => hxp (hp_uniq x ⟨hxL, hxI⟩)
      exact ⟨⟨x, Set.mem_univ x, hxI⟩, hxL, rfl⟩
  have hmk : #(line a b : Set (B.affPlane hPP)) = #(line a.1 b.1 \ {p} : Set P) := by
    rw [← himg, Cardinal.mk_image_eq Subtype.val_injective]
  rw [hmk, mk_sdiff_singleton_eq_sub_one hpL]
  have h4L : (4 : Cardinal.{u}) ≤ #(line a.1 b.1) := h4 _ ⟨a.1, b.1, hab', rfl⟩
  have h1 : (1 : Cardinal.{u}) ≤ #(line a.1 b.1) := le_trans (by norm_num) h4L
  have hadd : cardSubOne #(line a.1 b.1) + 1 = #(line a.1 b.1) := cardSubOne_add_one h1
  by_contra hlt
  push Not at hlt
  have hlt4 : cardSubOne #(line a.1 b.1) + 1 < 4 := by
    have hlt' : cardSubOne #(line a.1 b.1) < (3 : ℕ) := by simpa using hlt
    have hle2 : cardSubOne #(line a.1 b.1) ≤ (2 : ℕ) := cardinal_le_nat_of_lt_succ hlt'
    calc cardSubOne #(line a.1 b.1) + 1 ≤ (2 : ℕ) + 1 := add_le_add hle2 le_rfl
      _ < 4 := by norm_num
  rw [hadd] at hlt4
  exact not_lt_of_ge h4L hlt4

lemma ProjectiveBase.affPlane_isAffinePlane (B : ProjectiveBase P) (hPP : IsProjectivePlane P)
    (h4 : IsLong P 4) : IsAffinePlane (B.affPlane hPP) := by
  have hAffReg := isAffine_and_isRegular_sdiff_of_isHyperplane hPP.isProjective
    (B.isHyperplane_infLine hPP)
  have h3long := B.affPlane_isLong_three hPP h4
  have hrk : rank (Set.univ : Set (B.affPlane hPP)) = 3 := by
    rw [rank_eq_of_isProjectiveCompletion (B.isProjectiveCompletion_affPlane hPP) h3long]
    exact hPP.isPlaneLiner
  have hcard : (2 : Cardinal.{u}) < #(B.affPlane hPP) := by
    have h3 : (3 : Cardinal.{u}) ≤ #(line (⟨B.o, Set.mem_univ _, B.o_not_mem_infLine hPP⟩ :
        B.affPlane hPP) ⟨B.u, Set.mem_univ _, B.u_not_mem_infLine hPP⟩) :=
      h3long _ ⟨_, _, fun h => B.o_ne_u (congrArg Subtype.val h), rfl⟩
    have hle : #(line (⟨B.o, Set.mem_univ _, B.o_not_mem_infLine hPP⟩ : B.affPlane hPP)
        ⟨B.u, Set.mem_univ _, B.u_not_mem_infLine hPP⟩) ≤ #(B.affPlane hPP) :=
      Cardinal.mk_set_le _
    exact lt_of_lt_of_le (by norm_num) (le_trans h3 hle)
  have hPf : IsPlayfair (B.affPlane hPP) :=
    ((playfair_tfae hcard).out 2 1).mp
      (And.intro hAffReg.1 (And.intro (isRegular_iff_forall_isKRegular.mp hAffReg.2 3) h3long))
  exact ⟨hPf, hrk⟩

/-- The affine base `(u, o, w)` in `B.affPlane hPP` induced by a projective base `B`. -/
def ProjectiveBase.toAffineBase (B : ProjectiveBase P) (hPP : IsProjectivePlane P)
    (h4 : IsLong P 4) : AffineBase (B.affPlane hPP) where
  u := ⟨B.u, Set.mem_univ _, B.u_not_mem_infLine hPP⟩
  o := ⟨B.o, Set.mem_univ _, B.o_not_mem_infLine hPP⟩
  w := ⟨B.w, Set.mem_univ _, B.w_not_mem_infLine hPP⟩
  isTriangle := by
    have hAP := B.affPlane_isAffinePlane hPP h4
    let u' : B.affPlane hPP := ⟨B.u, Set.mem_univ _, B.u_not_mem_infLine hPP⟩
    let o' : B.affPlane hPP := ⟨B.o, Set.mem_univ _, B.o_not_mem_infLine hPP⟩
    let w' : B.affPlane hPP := ⟨B.w, Set.mem_univ _, B.w_not_mem_infLine hPP⟩
    have huo : u' ≠ o' := fun h => B.u_ne_o (congrArg Subtype.val h)
    have hw : w' ∉ line u' o' := by
      rw [line_subliner_eq_preimage]; exact B.isTriangle.not_mem_line_ab
    have hP : IsPlane (flatHull (insert w' (line u' o'))) :=
      isPlane_flatHull_insert ⟨u', o', huo, rfl⟩ hw
    have heq : flatHull (insert w' (line u' o')) = flatHull ({u', o', w'} :
      Set (B.affPlane hPP)) := by
      rw [← flatHull_pair u' o', flatHull_insert_flatHull]
      congr 1; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hrk : rank (flatHull ({u', o', w'} : Set (B.affPlane hPP))) = 3 := heq ▸ hP.2
    rw [rank_flatHull] at hrk
    exact hrk

lemma ProjectiveBase.toAffineBase_diunit (B : ProjectiveBase P) (hPP : IsProjectivePlane P)
    (h4 : IsLong P 4) :
    (B.toAffineBase hPP h4).diunit (B.affPlane_isAffinePlane hPP h4) =
      ⟨B.e, Set.mem_univ _, B.e_not_mem_infLine hPP⟩ := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  let B' := B.toAffineBase hPP h4
  let e' : B.affPlane hPP := ⟨B.e, Set.mem_univ _, B.e_not_mem_infLine hPP⟩
  symm
  refine (B'.existsUnique_diunit hAP).unique ?_ (B'.isParallelogram_diunit hAP)
  rw [isParallelogram_iff_of_isKRanked_three hAP.isKRanked_three]
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨x, hx⟩
    simp only [Set.mem_inter_iff, line_subliner_eq_preimage, Set.mem_preimage,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    rw [line_comm] at h1
    have hxh : x = B.horizInf hPP := B.horizInf_unique hPP h1 h2
    exact hx.2 (hxh ▸ refl_left _ _)
  · ext ⟨x, hx⟩
    simp only [Set.mem_inter_iff, line_subliner_eq_preimage, Set.mem_preimage,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    have hxv : x = B.vertInf hPP := B.vertInf_unique hPP h1 h2
    exact hx.2 (hxv ▸ refl_right _ _)
  · exact le_trans (rank_mono (Set.subset_univ _)) hAP.isPlaneLiner.le

/-- The ternar of a based 4-long projective plane. -/
noncomputable abbrev ProjectiveBase.toTernar (B : ProjectiveBase P) (hPP : IsProjectivePlane P)
    (h4 : IsLong P 4) :=
  (B.toAffineBase hPP h4).toTernar (B.affPlane_isAffinePlane hPP h4)

/-- Definition 34.2.2: An isomorphism of based projective planes. -/
structure BasedProjectivePlaneEquiv {P₁ P₂ : Type u} [Liner P₁] [Liner P₂]
    (B₁ : ProjectiveBase P₁) (B₂ : ProjectiveBase P₂) extends LinerEquiv P₁ P₂ where
  map_u : toFun B₁.u = B₂.u
  map_o : toFun B₁.o = B₂.o
  map_w : toFun B₁.w = B₂.w
  map_e : toFun B₁.e = B₂.e

lemma BasedProjectivePlaneEquiv.map_horizInf {P₁ P₂ : Type u} [Liner P₁] [Liner P₂]
    {B₁ : ProjectiveBase P₁} {B₂ : ProjectiveBase P₂}
    (I : BasedProjectivePlaneEquiv B₁ B₂)
    (hPP₁ : IsProjectivePlane P₁) (hPP₂ : IsProjectivePlane P₂) :
    I.toLinerEquiv (B₁.horizInf hPP₁) = B₂.horizInf hPP₂ := by
  apply B₂.horizInf_unique hPP₂
  · have h1 := (B₁.horizInf_spec hPP₁).1
    have := I.toLinerEquiv.mem_line_iff.mpr h1
    rwa [I.map_o, I.map_u] at this
  · have h2 := (B₁.horizInf_spec hPP₁).2
    have := I.toLinerEquiv.mem_line_iff.mpr h2
    rwa [I.map_w, I.map_e] at this

lemma BasedProjectivePlaneEquiv.map_vertInf {P₁ P₂ : Type u} [Liner P₁] [Liner P₂]
    {B₁ : ProjectiveBase P₁} {B₂ : ProjectiveBase P₂}
    (I : BasedProjectivePlaneEquiv B₁ B₂)
    (hPP₁ : IsProjectivePlane P₁) (hPP₂ : IsProjectivePlane P₂) :
    I.toLinerEquiv (B₁.vertInf hPP₁) = B₂.vertInf hPP₂ := by
  apply B₂.vertInf_unique hPP₂
  · have h1 := (B₁.vertInf_spec hPP₁).1
    have := I.toLinerEquiv.mem_line_iff.mpr h1
    rwa [I.map_o, I.map_w] at this
  · have h2 := (B₁.vertInf_spec hPP₁).2
    have := I.toLinerEquiv.mem_line_iff.mpr h2
    rwa [I.map_u, I.map_e] at this

/-- Restrict a `LinerEquiv P₁ P₂` mapping `S₁` onto `S₂` to a `LinerEquiv S₁ S₂`. -/
def LinerEquiv.restrictSets {P₁ P₂ : Type u} [Liner P₁] [Liner P₂]
    (Φ : LinerEquiv P₁ P₂) {S₁ : Set P₁} {S₂ : Set P₂} (himg : Φ '' S₁ = S₂) :
    LinerEquiv S₁ S₂ where
  toFun x := ⟨Φ x.1, himg ▸ ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨Φ.symm y.1, by
    have hy : y.1 ∈ Φ '' S₁ := himg.symm ▸ y.2
    obtain ⟨x, hx, hxy⟩ := hy
    have hEq : Φ.symm y.1 = x := by rw [← hxy]; exact Φ.symm_apply_apply x
    rwa [hEq]⟩
  left_inv x := Subtype.ext (Φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (Φ.apply_symm_apply y.1)
  map_L_iff := fun {a b c} => Φ.map_L_iff

/-- Theorem 34.2.3: Two based (4-long) projective planes are isomorphic if and only if their
ternars are isomorphic. -/
theorem basedProjectivePlaneEquiv_iff_ternarEquiv {P₁ P₂ : Type u} [Liner P₁] [Liner P₂]
    (hPP₁ : IsProjectivePlane P₁) (hPP₂ : IsProjectivePlane P₂)
    (h4₁ : IsLong P₁ 4) (h4₂ : IsLong P₂ 4)
    (B₁ : ProjectiveBase P₁) (B₂ : ProjectiveBase P₂) :
    Nonempty (BasedProjectivePlaneEquiv B₁ B₂) ↔
      Nonempty (TernarEquiv (B₁.toTernar hPP₁ h4₁) (B₂.toTernar hPP₂ h4₂)) := by
  have hAP₁ := B₁.affPlane_isAffinePlane hPP₁ h4₁
  have hAP₂ := B₂.affPlane_isAffinePlane hPP₂ h4₂
  unfold ProjectiveBase.toTernar
  rw [← basedAffinePlaneEquiv_iff_ternarEquiv hAP₁ hAP₂ (B₁.toAffineBase hPP₁ h4₁)
    (B₂.toAffineBase hPP₂ h4₂)]
  constructor
  · rintro ⟨I⟩
    have hinf : I.toLinerEquiv '' B₁.infLine hPP₁ = B₂.infLine hPP₂ := by
      unfold ProjectiveBase.infLine
      rw [I.toLinerEquiv.image_line, I.map_horizInf hPP₁ hPP₂, I.map_vertInf hPP₁ hPP₂]
    have haff : I.toLinerEquiv '' B₁.affPlane hPP₁ = B₂.affPlane hPP₂ := by
      unfold ProjectiveBase.affPlane
      ext y
      simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩ hy
        have hx' : I.toLinerEquiv x ∈ I.toLinerEquiv '' B₁.infLine hPP₁ := hinf.symm ▸ hy
        obtain ⟨z, hz, hzx⟩ := hx'
        exact hx (I.toLinerEquiv.injective hzx ▸ hz)
      · intro hy
        refine ⟨I.toLinerEquiv.symm y, fun hx => hy ?_, I.toLinerEquiv.apply_symm_apply y⟩
        rw [← hinf]
        exact ⟨I.toLinerEquiv.symm y, hx, I.toLinerEquiv.apply_symm_apply y⟩
    exact ⟨{ I.toLinerEquiv.restrictSets haff with
      map_u := Subtype.ext I.map_u
      map_o := Subtype.ext I.map_o
      map_w := Subtype.ext I.map_w }⟩
  · rintro ⟨I⟩
    have hPC₁ := B₁.isProjectiveCompletion_affPlane hPP₁
    have hPC₂ := B₂.isProjectiveCompletion_affPlane hPP₂
    have h3₁ := B₁.affPlane_isLong_three hPP₁ h4₁
    obtain ⟨Ibar, hIbar, -⟩ :=
      existsUnique_linerEquiv_of_isProjectiveCompletion hPC₁ hPC₂ h3₁ I.toLinerEquiv
    have hmap_e : I.toLinerEquiv ⟨B₁.e, Set.mem_univ _, B₁.e_not_mem_infLine hPP₁⟩ =
        ⟨B₂.e, Set.mem_univ _, B₂.e_not_mem_infLine hPP₂⟩ := by
      rw [← B₁.toAffineBase_diunit hPP₁ h4₁, ← B₂.toAffineBase_diunit hPP₂ h4₂]
      exact I.map_diunit hAP₁ hAP₂
    refine ⟨{ Ibar with
      map_u := by
        have := hIbar ⟨B₁.u, Set.mem_univ _, B₁.u_not_mem_infLine hPP₁⟩
        exact this.trans (congrArg Subtype.val I.map_u)
      map_o := by
        have := hIbar ⟨B₁.o, Set.mem_univ _, B₁.o_not_mem_infLine hPP₁⟩
        exact this.trans (congrArg Subtype.val I.map_o)
      map_w := by
        have := hIbar ⟨B₁.w, Set.mem_univ _, B₁.w_not_mem_infLine hPP₁⟩
        exact this.trans (congrArg Subtype.val I.map_w)
      map_e := by
        have := hIbar ⟨B₁.e, Set.mem_univ _, B₁.e_not_mem_infLine hPP₁⟩
        exact this.trans (congrArg Subtype.val hmap_e) }⟩

/-- Theorem 34.2.4: The ternars of two based (4-long) projective planes are isotopic if and only if
there exists a liner isomorphism `Φ : P₁ ≃ P₂` such that `Φ h₁ = h₂`, `Φ v₁ = v₂`, and
`Φ o₁ ∈ line o₂ v₂`. -/
theorem ternarIsotopism_iff_exists_linerEquiv {P₁ P₂ : Type u} [Liner P₁] [Liner P₂]
    (hPP₁ : IsProjectivePlane P₁) (hPP₂ : IsProjectivePlane P₂)
    (h4₁ : IsLong P₁ 4) (h4₂ : IsLong P₂ 4)
    (B₁ : ProjectiveBase P₁) (B₂ : ProjectiveBase P₂) :
    Nonempty (TernarIsotopism (B₁.toTernar hPP₁ h4₁) (B₂.toTernar hPP₂ h4₂)) ↔
      ∃ Φ : LinerEquiv P₁ P₂,
        Φ (B₁.horizInf hPP₁) = B₂.horizInf hPP₂ ∧
        Φ (B₁.vertInf hPP₁) = B₂.vertInf hPP₂ ∧
        Φ B₁.o ∈ line B₂.o (B₂.vertInf hPP₂) := by
  have hAP₁ := B₁.affPlane_isAffinePlane hPP₁ h4₁
  have hAP₂ := B₂.affPlane_isAffinePlane hPP₂ h4₂
  let A₁ := B₁.toAffineBase hPP₁ h4₁
  let A₂ := B₂.toAffineBase hPP₂ h4₂
  let C₁ := A₁.coordChartEquiv hAP₁
  let C₂ := A₂.coordChartEquiv hAP₂
  have hPC₁ := B₁.isProjectiveCompletion_affPlane hPP₁
  have hPC₂ := B₂.isProjectiveCompletion_affPlane hPP₂
  have h3₁ := B₁.affPlane_isLong_three hPP₁ h4₁
  -- Helper: horizontal/vertical lines in `P` through `o`
  have hline_ov₂ : line B₂.o (B₂.vertInf hPP₂) = line B₂.o B₂.w :=
    line_eq_of_mem (refl_left B₂.o B₂.w) (B₂.vertInf_spec hPP₂).1 (B₂.vertInf_ne_o hPP₂).symm
  constructor
  · rintro ⟨iso⟩
    let Ψ := iso.toLinerEquiv
    let Φ_aff : LinerEquiv (B₁.affPlane hPP₁) (B₂.affPlane hPP₂) :=
      { toEquiv := (C₁.toEquiv.trans Ψ.toEquiv).trans C₂.toEquiv.symm
        map_L_iff := fun {x y z} => by
          change L (C₂.symm (Ψ (C₁ x))) (C₂.symm (Ψ (C₁ y))) (C₂.symm (Ψ (C₁ z))) ↔ L x y z
          rw [C₂.symm.map_L_iff, Ψ.map_L_iff, C₁.map_L_iff] }
    obtain ⟨Φ, hΦ, -⟩ :=
      existsUnique_linerEquiv_of_isProjectiveCompletion hPC₁ hPC₂ h3₁ Φ_aff
    have hΦ_inf : Φ '' B₁.infLine hPP₁ = B₂.infLine hPP₂ := by
      ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_contra hy
        let y' : B₂.affPlane hPP₂ := ⟨Φ x, Set.mem_univ _, hy⟩
        have hpre := hΦ (Φ_aff.symm y')
        have heq : Φ (Φ_aff.symm y').1 = Φ x := by
          rw [hpre]; exact congrArg Subtype.val (Φ_aff.apply_symm_apply y')
        exact (Φ_aff.symm y').2.2 (Φ.injective heq ▸ hx)
      · intro hy
        refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
        by_contra hx
        let x' : B₁.affPlane hPP₁ := ⟨Φ.symm y, Set.mem_univ _, hx⟩
        have hpre := hΦ x'
        rw [Φ.apply_symm_apply] at hpre
        exact (Φ_aff x').2.2 (hpre.symm ▸ hy)
    -- `Φ` maps `line o u` to a line parallel to `line o u` in `B₂.affPlane`, hence `Φ h₁ = h₂`
    have hΦ_h : Φ (B₁.horizInf hPP₁) = B₂.horizInf hPP₂ := by
      let p₁ := A₁.o
      let q₁ := A₁.u
      have hpq : p₁ ≠ q₁ := fun h => B₁.o_ne_u (congrArg Subtype.val h)
      have hline₁ : line B₁.o B₁.u = line p₁.1 q₁.1 := rfl
      have hmem_h : B₁.horizInf hPP₁ ∈ line p₁.1 q₁.1 := (B₁.horizInf_spec hPP₁).1
      have hΦh_inf : Φ (B₁.horizInf hPP₁) ∈ B₂.infLine hPP₂ :=
        hΦ_inf ▸ ⟨B₁.horizInf hPP₁, refl_left _ _, rfl⟩
      have hΦh_line : Φ (B₁.horizInf hPP₁) ∈ line (Φ_aff p₁).1 (Φ_aff q₁).1 := by
        rw [← hΦ p₁, ← hΦ q₁]; exact Φ.mem_line_iff.mpr hmem_h
      -- In `B₂.affPlane`, `line (Φ_aff p₁) (Φ_aff q₁)` is a horizontal line `horizLine (H 0)`
      have hpar : IsParallel (line (Φ_aff p₁) (Φ_aff q₁)) (line A₂.o A₂.u) := by
        have hC₁p : C₁ p₁ = (A₁.oDiag hAP₁, A₁.oDiag hAP₁) := A₁.coordChart_o hAP₁
        have hC₁q : C₁ q₁ = (A₁.eDiag hAP₁, A₁.oDiag hAP₁) := A₁.coordChart_u hAP₁
        have hΨp : Ψ (C₁ p₁) = (iso.F (A₁.oDiag hAP₁), iso.H (A₁.oDiag hAP₁)) := by
          rw [hC₁p]; rfl
        have hΨq : Ψ (C₁ q₁) = (iso.F (A₁.eDiag hAP₁), iso.H (A₁.oDiag hAP₁)) := by
          rw [hC₁q]; rfl
        have hp_y : A₂.coordY hAP₂ (Φ_aff p₁) = iso.H (A₁.oDiag hAP₁) := by
          have : C₂ (Φ_aff p₁) = Ψ (C₁ p₁) := C₂.apply_symm_apply _
          exact congrArg Prod.snd (this.trans hΨp)
        have hq_y : A₂.coordY hAP₂ (Φ_aff q₁) = iso.H (A₁.oDiag hAP₁) := by
          have : C₂ (Φ_aff q₁) = Ψ (C₁ q₁) := C₂.apply_symm_apply _
          exact congrArg Prod.snd (this.trans hΨq)
        have hspec := A₂.horizLine_spec hAP₂ (iso.H (A₁.oDiag hAP₁)).1
        have hp_mem : Φ_aff p₁ ∈ A₂.horizLine hAP₂ (iso.H (A₁.oDiag hAP₁)).1 := by
          rw [A₂.horizLine_eq_setOf_snd hAP₂]; exact hp_y
        have hq_mem : Φ_aff q₁ ∈ A₂.horizLine hAP₂ (iso.H (A₁.oDiag hAP₁)).1 := by
          rw [A₂.horizLine_eq_setOf_snd hAP₂]; exact hq_y
        have hne_pq : Φ_aff p₁ ≠ Φ_aff q₁ := fun h => hpq (Φ_aff.injective h)
        rw [hspec.1.line_eq hp_mem hq_mem hne_pq]
        exact hspec.2.2
      -- Now `line (Φ_aff p₁).1 (Φ_aff q₁).1` and `line B₂.o B₂.u` meet at `B₂.horizInf hPP₂`
      have hne_pq' : (Φ_aff p₁).1 ≠ (Φ_aff q₁).1 :=
        fun h => hpq (Φ_aff.injective (Subtype.ext h))
      by_cases heqL : line (Φ_aff p₁) (Φ_aff q₁) = line A₂.o A₂.u
      · have hline_eq : line (Φ_aff p₁).1 (Φ_aff q₁).1 = line B₂.o B₂.u := by
          have h1 : (Φ_aff p₁).1 ∈ line B₂.o B₂.u := by
            have : Φ_aff p₁ ∈ line A₂.o A₂.u := heqL ▸ refl_left _ _
            exact this
          have h2 : (Φ_aff q₁).1 ∈ line B₂.o B₂.u := by
            have : Φ_aff q₁ ∈ line A₂.o A₂.u := heqL ▸ refl_right _ _
            exact this
          exact line_eq_of_mem h1 h2 hne_pq'
        rw [hline_eq] at hΦh_line
        have hne_inf : line B₂.o B₂.u ≠ B₂.infLine hPP₂ :=
          fun h => B₂.o_not_mem_infLine hPP₂ (h ▸ refl_left B₂.o B₂.u)
        exact (hPP₂.existsUnique_inter ⟨B₂.o, B₂.u, B₂.o_ne_u, rfl⟩ (B₂.isLine_infLine hPP₂)
          hne_inf).unique ⟨hΦh_line, hΦh_inf⟩ ⟨(B₂.horizInf_spec hPP₂).1, refl_left _ _⟩
      · have hdisj : line (Φ_aff p₁) (Φ_aff q₁) ∩ line A₂.o A₂.u = ∅ :=
          ((hAP₂.isParallel_iff ⟨_, _, fun h => hpq (Φ_aff.injective h), rfl⟩
            A₂.isLine_horizAxis).mp hpar).resolve_left heqL
        have hne_L : line (Φ_aff p₁).1 (Φ_aff q₁).1 ≠ line B₂.o B₂.u := by
          intro h
          have : Φ_aff p₁ ∈ line (Φ_aff p₁) (Φ_aff q₁) ∩ line A₂.o A₂.u :=
            ⟨refl_left _ _, by
              change (Φ_aff p₁).1 ∈ line B₂.o B₂.u
              rw [← h]; exact refl_left _ _⟩
          rw [hdisj] at this; exact this
        obtain ⟨z, ⟨hz1, hz2⟩, -⟩ := hPP₂.existsUnique_inter
          ⟨_, _, hne_pq', rfl⟩ ⟨B₂.o, B₂.u, B₂.o_ne_u, rfl⟩ hne_L
        have hz_inf : z ∈ B₂.infLine hPP₂ := by
          by_contra hz
          have : (⟨z, Set.mem_univ _, hz⟩ : B₂.affPlane hPP₂) ∈
              line (Φ_aff p₁) (Φ_aff q₁) ∩ line A₂.o A₂.u := ⟨hz1, hz2⟩
          rw [hdisj] at this; exact this
        have hz_eq_h : z = B₂.horizInf hPP₂ := by
          have hne_inf : line B₂.o B₂.u ≠ B₂.infLine hPP₂ :=
            fun h => B₂.o_not_mem_infLine hPP₂ (h ▸ refl_left B₂.o B₂.u)
          exact (hPP₂.existsUnique_inter ⟨B₂.o, B₂.u, B₂.o_ne_u, rfl⟩ (B₂.isLine_infLine hPP₂)
            hne_inf).unique ⟨hz2, hz_inf⟩ ⟨(B₂.horizInf_spec hPP₂).1, refl_left _ _⟩
        have hne_inf1 : line (Φ_aff p₁).1 (Φ_aff q₁).1 ≠ B₂.infLine hPP₂ :=
          fun h => (Φ_aff p₁).2.2 (h ▸ refl_left _ _)
        exact (hPP₂.existsUnique_inter ⟨_, _, hne_pq', rfl⟩ (B₂.isLine_infLine hPP₂)
          hne_inf1).unique ⟨hΦh_line, hΦh_inf⟩ ⟨hz_eq_h ▸ hz1, refl_left _ _⟩
    -- Similarly `Φ v₁ = v₂`
    have hΦ_v : Φ (B₁.vertInf hPP₁) = B₂.vertInf hPP₂ := by
      let p₁ := A₁.o
      let q₁ := A₁.w
      have hpq : p₁ ≠ q₁ := fun h => B₁.o_ne_w (congrArg Subtype.val h)
      have hmem_v : B₁.vertInf hPP₁ ∈ line p₁.1 q₁.1 := (B₁.vertInf_spec hPP₁).1
      have hΦv_inf : Φ (B₁.vertInf hPP₁) ∈ B₂.infLine hPP₂ :=
        hΦ_inf ▸ ⟨B₁.vertInf hPP₁, refl_right _ _, rfl⟩
      have hΦv_line : Φ (B₁.vertInf hPP₁) ∈ line (Φ_aff p₁).1 (Φ_aff q₁).1 := by
        rw [← hΦ p₁, ← hΦ q₁]; exact Φ.mem_line_iff.mpr hmem_v
      have hC₁p : C₁ p₁ = (A₁.oDiag hAP₁, A₁.oDiag hAP₁) := A₁.coordChart_o hAP₁
      have hC₁q : C₁ q₁ = (A₁.oDiag hAP₁, A₁.eDiag hAP₁) := A₁.coordChart_w hAP₁
      have hΨp : Ψ (C₁ p₁) = (iso.F (A₁.oDiag hAP₁), iso.H (A₁.oDiag hAP₁)) := by
        rw [hC₁p]; rfl
      have hΨq : Ψ (C₁ q₁) = (iso.F (A₁.oDiag hAP₁), iso.H (A₁.eDiag hAP₁)) := by
        rw [hC₁q]; rfl
      have hp_x : A₂.coordX hAP₂ (Φ_aff p₁) = A₂.oDiag hAP₂ := by
        have : C₂ (Φ_aff p₁) = Ψ (C₁ p₁) := C₂.apply_symm_apply _
        have hx := congrArg Prod.fst (this.trans hΨp)
        exact hx.trans iso.map_zero.1
      have hq_x : A₂.coordX hAP₂ (Φ_aff q₁) = A₂.oDiag hAP₂ := by
        have : C₂ (Φ_aff q₁) = Ψ (C₁ q₁) := C₂.apply_symm_apply _
        have hx := congrArg Prod.fst (this.trans hΨq)
        exact hx.trans iso.map_zero.1
      have hspec := A₂.vertLine_spec hAP₂ (A₂.oDiag hAP₂).1
      have hv_eq : A₂.vertLine hAP₂ (A₂.oDiag hAP₂).1 = line A₂.o A₂.w :=
        parallelThrough_eq_self hAP₂ A₂.isLine_vertAxis (refl_left A₂.o A₂.w)
      have hp_mem : Φ_aff p₁ ∈ line A₂.o A₂.w := by
        rw [← hv_eq, A₂.vertLine_eq_setOf_fst hAP₂]; exact hp_x
      have hq_mem : Φ_aff q₁ ∈ line A₂.o A₂.w := by
        rw [← hv_eq, A₂.vertLine_eq_setOf_fst hAP₂]; exact hq_x
      have hne_pq' : (Φ_aff p₁).1 ≠ (Φ_aff q₁).1 :=
        fun h => hpq (Φ_aff.injective (Subtype.ext h))
      have hline_eq : line (Φ_aff p₁).1 (Φ_aff q₁).1 = line B₂.o B₂.w :=
        line_eq_of_mem hp_mem hq_mem hne_pq'
      rw [hline_eq] at hΦv_line
      have hne_inf : line B₂.o B₂.w ≠ B₂.infLine hPP₂ :=
        fun h => B₂.o_not_mem_infLine hPP₂ (h ▸ refl_left B₂.o B₂.w)
      exact (hPP₂.existsUnique_inter ⟨B₂.o, B₂.w, B₂.o_ne_w, rfl⟩ (B₂.isLine_infLine hPP₂)
        hne_inf).unique ⟨hΦv_line, hΦv_inf⟩ ⟨(B₂.vertInf_spec hPP₂).1, refl_right _ _⟩
    -- And `Φ B₁.o ∈ line B₂.o (B₂.vertInf hPP₂)`
    have hΦ_o : Φ B₁.o ∈ line B₂.o (B₂.vertInf hPP₂) := by
      rw [hline_ov₂]
      have hpre := hΦ A₁.o
      change Φ B₁.o = (Φ_aff A₁.o).1 at hpre
      rw [hpre]
      have hC₁o : C₁ A₁.o = (A₁.oDiag hAP₁, A₁.oDiag hAP₁) := A₁.coordChart_o hAP₁
      have hΨo : Ψ (C₁ A₁.o) = (iso.F (A₁.oDiag hAP₁), iso.H (A₁.oDiag hAP₁)) := by
        rw [hC₁o]; rfl
      have hx : A₂.coordX hAP₂ (Φ_aff A₁.o) = A₂.oDiag hAP₂ := by
        have : C₂ (Φ_aff A₁.o) = Ψ (C₁ A₁.o) := C₂.apply_symm_apply _
        exact (congrArg Prod.fst (this.trans hΨo)).trans iso.map_zero.1
      have hv_eq : A₂.vertLine hAP₂ (A₂.oDiag hAP₂).1 = line A₂.o A₂.w :=
        parallelThrough_eq_self hAP₂ A₂.isLine_vertAxis (refl_left A₂.o A₂.w)
      have hmem : Φ_aff A₁.o ∈ line A₂.o A₂.w := by
        rw [← hv_eq, A₂.vertLine_eq_setOf_fst hAP₂]; exact hx
      exact hmem
    exact ⟨Φ, hΦ_h, hΦ_v, hΦ_o⟩
  · rintro ⟨Φ, hΦ_h, hΦ_v, hΦ_o⟩
    have hinf : Φ '' B₁.infLine hPP₁ = B₂.infLine hPP₂ := by
      unfold ProjectiveBase.infLine
      rw [Φ.image_line, hΦ_h, hΦ_v]
    have haff : Φ '' B₁.affPlane hPP₁ = B₂.affPlane hPP₂ := by
      unfold ProjectiveBase.affPlane
      ext y
      simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩ hy
        have hx' : Φ x ∈ Φ '' B₁.infLine hPP₁ := hinf.symm ▸ hy
        obtain ⟨z, hz, hzx⟩ := hx'
        exact hx (Φ.injective hzx ▸ hz)
      · intro hy
        refine ⟨Φ.symm y, fun hx => hy ?_, Φ.apply_symm_apply y⟩
        rw [← hinf]
        exact ⟨Φ.symm y, hx, Φ.apply_symm_apply y⟩
    let Φ_aff : LinerEquiv (B₁.affPlane hPP₁) (B₂.affPlane hPP₂) := Φ.restrictSets haff
    let Ψ : LinerEquiv (TernarPlane (B₁.toTernar hPP₁ h4₁))
        (TernarPlane (B₂.toTernar hPP₂ h4₂)) :=
      { toEquiv := (C₁.toEquiv.symm.trans Φ_aff.toEquiv).trans C₂.toEquiv
        map_L_iff := fun {x y z} => by
          change L (C₂ (Φ_aff (C₁.symm x))) (C₂ (Φ_aff (C₁.symm y)))
            (C₂ (Φ_aff (C₁.symm z))) ↔ L x y z
          rw [C₂.map_L_iff, Φ_aff.map_L_iff, C₁.symm.map_L_iff] }
    -- Helper: `Φ_aff` preserves horizontal and vertical directions
    have hΦ_horiz : ∀ y : A₁.diag hAP₁,
        IsParallel (Φ_aff '' A₁.horizLine hAP₁ y.1) (line A₂.o A₂.u) := by
      intro y
      have hspec := A₁.horizLine_spec hAP₁ y.1
      have himg_line : IsLine (Φ_aff '' A₁.horizLine hAP₁ y.1) :=
        (Φ_aff.isLine_image_iff _).mpr hspec.1
      -- Show `B₁.horizInf hPP₁` lies on the projective closure of `A₁.horizLine y.1`
      obtain ⟨p, hp, q, hq, hpq⟩ := hspec.1.exists_two_ne
      have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
      have hline_eq : A₁.horizLine hAP₁ y.1 = line p q := (hspec.1.line_eq hp hq hpq).symm
      have hh_mem : B₁.horizInf hPP₁ ∈ line p.1 q.1 := by
        by_cases heqL : line p q = line A₁.o A₁.u
        · have hp' : p.1 ∈ line B₁.o B₁.u := by
            have : p ∈ line A₁.o A₁.u := heqL ▸ refl_left p q; exact this
          have hq' : q.1 ∈ line B₁.o B₁.u := by
            have : q ∈ line A₁.o A₁.u := heqL ▸ refl_right p q; exact this
          rw [line_eq_of_mem hp' hq' hpq']
          exact (B₁.horizInf_spec hPP₁).1
        · have hdisj : line p q ∩ line A₁.o A₁.u = ∅ :=
            ((hAP₁.isParallel_iff ⟨p, q, hpq, rfl⟩ A₁.isLine_horizAxis).mp
              (hline_eq ▸ hspec.2.2)).resolve_left heqL
          have hne_L : line p.1 q.1 ≠ line B₁.o B₁.u := by
            intro h
            have : p ∈ line p q ∩ line A₁.o A₁.u :=
              ⟨refl_left p q, by change p.1 ∈ line B₁.o B₁.u; rw [← h]; exact refl_left p.1 q.1⟩
            rw [hdisj] at this; exact this
          obtain ⟨z, ⟨hz1, hz2⟩, -⟩ := hPP₁.existsUnique_inter
            ⟨p.1, q.1, hpq', rfl⟩ ⟨B₁.o, B₁.u, B₁.o_ne_u, rfl⟩ hne_L
          have hz_inf : z ∈ B₁.infLine hPP₁ := by
            by_contra hz
            have : (⟨z, Set.mem_univ _, hz⟩ : B₁.affPlane hPP₁) ∈ line p q ∩ line A₁.o A₁.u :=
              ⟨hz1, hz2⟩
            rw [hdisj] at this; exact this
          have hne_inf : line B₁.o B₁.u ≠ B₁.infLine hPP₁ :=
            fun h => B₁.o_not_mem_infLine hPP₁ (h ▸ refl_left B₁.o B₁.u)
          have hzh := (hPP₁.existsUnique_inter ⟨B₁.o, B₁.u, B₁.o_ne_u, rfl⟩
            (B₁.isLine_infLine hPP₁) hne_inf).unique ⟨hz2, hz_inf⟩
            ⟨(B₁.horizInf_spec hPP₁).1, refl_left _ _⟩
          exact hzh ▸ hz1
      -- Hence `B₂.horizInf hPP₂ ∈ line (Φ p.1) (Φ q.1)`
      have hh₂_mem : B₂.horizInf hPP₂ ∈ line (Φ p.1) (Φ q.1) :=
        hΦ_h ▸ Φ.mem_line_iff.mpr hh_mem
      rw [hline_eq, Φ_aff.image_line, hAP₂.isParallel_iff
        ⟨Φ_aff p, Φ_aff q, fun h => hpq (Φ_aff.injective h), rfl⟩ A₂.isLine_horizAxis]
      by_cases heq : line (Φ_aff p) (Φ_aff q) = line A₂.o A₂.u
      · exact Or.inl heq
      · right
        ext ⟨z, hz⟩
        simp only [Set.mem_inter_iff, line_subliner_eq_preimage, Set.mem_preimage,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hz1 hz2
        have hne_L : line (Φ p.1) (Φ q.1) ≠ line B₂.o B₂.u := by
          intro h
          apply heq
          ext ⟨w, hw⟩
          simp only [line_subliner_eq_preimage, Set.mem_preimage]
          exact Set.ext_iff.mp h w
        have hzh := (hPP₂.existsUnique_inter ⟨Φ p.1, Φ q.1, fun h => hpq' (Φ.injective h), rfl⟩
          ⟨B₂.o, B₂.u, B₂.o_ne_u, rfl⟩ hne_L).unique ⟨hz1, hz2⟩
          ⟨hh₂_mem, (B₂.horizInf_spec hPP₂).1⟩
        exact hz.2 (hzh ▸ refl_left _ _)
    have hΦ_vert : ∀ x : A₁.diag hAP₁,
        IsParallel (Φ_aff '' A₁.vertLine hAP₁ x.1) (line A₂.o A₂.w) := by
      intro x
      have hspec := A₁.vertLine_spec hAP₁ x.1
      obtain ⟨p, hp, q, hq, hpq⟩ := hspec.1.exists_two_ne
      have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
      have hline_eq : A₁.vertLine hAP₁ x.1 = line p q := (hspec.1.line_eq hp hq hpq).symm
      have hv_mem : B₁.vertInf hPP₁ ∈ line p.1 q.1 := by
        by_cases heqL : line p q = line A₁.o A₁.w
        · have hp' : p.1 ∈ line B₁.o B₁.w := by
            have : p ∈ line A₁.o A₁.w := heqL ▸ refl_left p q; exact this
          have hq' : q.1 ∈ line B₁.o B₁.w := by
            have : q ∈ line A₁.o A₁.w := heqL ▸ refl_right p q; exact this
          rw [line_eq_of_mem hp' hq' hpq']
          exact (B₁.vertInf_spec hPP₁).1
        · have hdisj : line p q ∩ line A₁.o A₁.w = ∅ :=
            ((hAP₁.isParallel_iff ⟨p, q, hpq, rfl⟩ A₁.isLine_vertAxis).mp
              (hline_eq ▸ hspec.2.2)).resolve_left heqL
          have hne_L : line p.1 q.1 ≠ line B₁.o B₁.w := by
            intro h
            have : p ∈ line p q ∩ line A₁.o A₁.w :=
              ⟨refl_left p q, by change p.1 ∈ line B₁.o B₁.w; rw [← h]; exact refl_left p.1 q.1⟩
            rw [hdisj] at this; exact this
          obtain ⟨z, ⟨hz1, hz2⟩, -⟩ := hPP₁.existsUnique_inter
            ⟨p.1, q.1, hpq', rfl⟩ ⟨B₁.o, B₁.w, B₁.o_ne_w, rfl⟩ hne_L
          have hz_inf : z ∈ B₁.infLine hPP₁ := by
            by_contra hz
            have : (⟨z, Set.mem_univ _, hz⟩ : B₁.affPlane hPP₁) ∈ line p q ∩ line A₁.o A₁.w :=
              ⟨hz1, hz2⟩
            rw [hdisj] at this; exact this
          have hne_inf : line B₁.o B₁.w ≠ B₁.infLine hPP₁ :=
            fun h => B₁.o_not_mem_infLine hPP₁ (h ▸ refl_left B₁.o B₁.w)
          have hzv := (hPP₁.existsUnique_inter ⟨B₁.o, B₁.w, B₁.o_ne_w, rfl⟩
            (B₁.isLine_infLine hPP₁) hne_inf).unique ⟨hz2, hz_inf⟩
            ⟨(B₁.vertInf_spec hPP₁).1, refl_right _ _⟩
          exact hzv ▸ hz1
      have hv₂_mem : B₂.vertInf hPP₂ ∈ line (Φ p.1) (Φ q.1) :=
        hΦ_v ▸ Φ.mem_line_iff.mpr hv_mem
      rw [hline_eq, Φ_aff.image_line, hAP₂.isParallel_iff
        ⟨Φ_aff p, Φ_aff q, fun h => hpq (Φ_aff.injective h), rfl⟩ A₂.isLine_vertAxis]
      by_cases heq : line (Φ_aff p) (Φ_aff q) = line A₂.o A₂.w
      · exact Or.inl heq
      · right
        ext ⟨z, hz⟩
        simp only [Set.mem_inter_iff, line_subliner_eq_preimage, Set.mem_preimage,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hz1 hz2
        have hne_L : line (Φ p.1) (Φ q.1) ≠ line B₂.o B₂.w := by
          intro h
          apply heq
          ext ⟨w, hw⟩
          simp only [line_subliner_eq_preimage, Set.mem_preimage]
          exact Set.ext_iff.mp h w
        have hzv := (hPP₂.existsUnique_inter ⟨Φ p.1, Φ q.1, fun h => hpq' (Φ.injective h), rfl⟩
          ⟨B₂.o, B₂.w, B₂.o_ne_w, rfl⟩ hne_L).unique ⟨hz1, hz2⟩
          ⟨hv₂_mem, (B₂.vertInf_spec hPP₂).1⟩
        exact hz.2 (hzv ▸ refl_right _ _)
    -- Extract `F` and `H` from `Ψ`
    have hΨ_fst : ∀ x y₁ y₂ : A₁.diag hAP₁, (Ψ (x, y₁)).1 = (Ψ (x, y₂)).1 := by
      intro x y₁ y₂
      have hpar := hΦ_vert x
      have hp₁ : C₁.symm (x, y₁) ∈ A₁.vertLine hAP₁ x.1 := by
        rw [A₁.vertLine_eq_setOf_fst hAP₁]
        exact congrArg Prod.fst (C₁.apply_symm_apply (x, y₁))
      have hp₂ : C₁.symm (x, y₂) ∈ A₁.vertLine hAP₁ x.1 := by
        rw [A₁.vertLine_eq_setOf_fst hAP₁]
        exact congrArg Prod.fst (C₁.apply_symm_apply (x, y₂))
      have hL : IsLine (Φ_aff '' A₁.vertLine hAP₁ x.1) :=
        (Φ_aff.isLine_image_iff _).mpr (A₁.vertLine_spec hAP₁ x.1).1
      have hpar_eq : Φ_aff '' A₁.vertLine hAP₁ x.1 = A₂.vertLine hAP₂ (Φ_aff (C₁.symm (x, y₁))) :=
        parallelThrough_unique hAP₂ A₂.isLine_vertAxis hL ⟨_, hp₁, rfl⟩ hpar
      have hmem₂ : Φ_aff (C₁.symm (x, y₂)) ∈ A₂.vertLine hAP₂ (Φ_aff (C₁.symm (x, y₁))) :=
        hpar_eq ▸ ⟨_, hp₂, rfl⟩
      have hv_eq := A₂.vertLine_eq_of_mem hAP₂ hmem₂
      symm
      exact (A₂.coordX_eq_iff hAP₂ _ _).mpr (hv_eq ▸ A₂.coordX_mem_vertLine hAP₂ _)
    have hΨ_snd : ∀ x₁ x₂ y : A₁.diag hAP₁, (Ψ (x₁, y)).2 = (Ψ (x₂, y)).2 := by
      intro x₁ x₂ y
      have hpar := hΦ_horiz y
      have hp₁ : C₁.symm (x₁, y) ∈ A₁.horizLine hAP₁ y.1 := by
        rw [A₁.horizLine_eq_setOf_snd hAP₁]
        exact congrArg Prod.snd (C₁.apply_symm_apply (x₁, y))
      have hp₂ : C₁.symm (x₂, y) ∈ A₁.horizLine hAP₁ y.1 := by
        rw [A₁.horizLine_eq_setOf_snd hAP₁]
        exact congrArg Prod.snd (C₁.apply_symm_apply (x₂, y))
      have hL : IsLine (Φ_aff '' A₁.horizLine hAP₁ y.1) :=
        (Φ_aff.isLine_image_iff _).mpr (A₁.horizLine_spec hAP₁ y.1).1
      have hpar_eq : Φ_aff '' A₁.horizLine hAP₁ y.1 =
          A₂.horizLine hAP₂ (Φ_aff (C₁.symm (x₁, y))) :=
        parallelThrough_unique hAP₂ A₂.isLine_horizAxis hL ⟨_, hp₁, rfl⟩ hpar
      have hmem₂ : Φ_aff (C₁.symm (x₂, y)) ∈ A₂.horizLine hAP₂ (Φ_aff (C₁.symm (x₁, y))) :=
        hpar_eq ▸ ⟨_, hp₂, rfl⟩
      have hh_eq := A₂.horizLine_eq_of_mem hAP₂ hmem₂
      symm
      exact (A₂.coordY_eq_iff hAP₂ _ _).mpr (hh_eq ▸ A₂.coordY_mem_horizLine hAP₂ _)
    let Ffun : A₁.diag hAP₁ → A₂.diag hAP₂ := fun x => (Ψ (x, A₁.oDiag hAP₁)).1
    let Hfun : A₁.diag hAP₁ → A₂.diag hAP₂ := fun y => (Ψ (A₁.oDiag hAP₁, y)).2
    have hΨ_eq : ∀ p : TernarPlane (B₁.toTernar hPP₁ h4₁), Ψ p = (Ffun p.1, Hfun p.2) := by
      rintro ⟨x, y⟩
      exact Prod.ext (hΨ_fst x y (A₁.oDiag hAP₁)) (hΨ_snd x (A₁.oDiag hAP₁) y)
    have hF_bij : Function.Bijective Ffun := by
      refine ⟨fun x₁ x₂ h => ?_, fun x' => ?_⟩
      · have h1 := hΨ_eq (x₁, A₁.oDiag hAP₁)
        have h2 := hΨ_eq (x₂, A₁.oDiag hAP₁)
        have heq : Ψ (x₁, A₁.oDiag hAP₁) = Ψ (x₂, A₁.oDiag hAP₁) := by
          rw [h1, h2, h]
        exact congrArg Prod.fst (Ψ.injective heq)
      · obtain ⟨p, hp⟩ := Ψ.surjective (x', A₂.oDiag hAP₂)
        have h1 := hΨ_eq p
        rw [h1] at hp
        exact ⟨p.1, congrArg Prod.fst hp⟩
    have hH_bij : Function.Bijective Hfun := by
      refine ⟨fun y₁ y₂ h => ?_, fun y' => ?_⟩
      · have h1 := hΨ_eq (A₁.oDiag hAP₁, y₁)
        have h2 := hΨ_eq (A₁.oDiag hAP₁, y₂)
        have heq : Ψ (A₁.oDiag hAP₁, y₁) = Ψ (A₁.oDiag hAP₁, y₂) := by
          rw [h1, h2, h]
        exact congrArg Prod.snd (Ψ.injective heq)
      · obtain ⟨p, hp⟩ := Ψ.surjective (A₂.oDiag hAP₂, y')
        have h1 := hΨ_eq p
        rw [h1] at hp
        exact ⟨p.2, congrArg Prod.snd hp⟩
    let F : A₁.diag hAP₁ ≃ A₂.diag hAP₂ := Equiv.ofBijective Ffun hF_bij
    let H : A₁.diag hAP₁ ≃ A₂.diag hAP₂ := Equiv.ofBijective Hfun hH_bij
    have hF0 : F (B₁.toTernar hPP₁ h4₁).zero = (B₂.toTernar hPP₂ h4₂).zero := by
      change (C₂ (Φ_aff (C₁.symm (A₁.oDiag hAP₁, A₁.oDiag hAP₁)))).1 = A₂.oDiag hAP₂
      have hC₁o : C₁.symm (A₁.oDiag hAP₁, A₁.oDiag hAP₁) = A₁.o := by
        rw [← A₁.coordChart_o hAP₁]; exact C₁.symm_apply_apply A₁.o
      rw [hC₁o]
      have hmem : Φ_aff A₁.o ∈ line A₂.o A₂.w := by
        rw [hline_ov₂] at hΦ_o; exact hΦ_o
      have hv_eq : A₂.vertLine hAP₂ (A₂.oDiag hAP₂).1 = line A₂.o A₂.w :=
        parallelThrough_eq_self hAP₂ A₂.isLine_vertAxis (refl_left A₂.o A₂.w)
      rw [← hv_eq, A₂.vertLine_eq_setOf_fst hAP₂] at hmem
      exact hmem
    obtain ⟨G, hG, -⟩ := TernarIsotopism.ofLinerEquiv F H hF0 Ψ hΨ_eq
    exact ⟨⟨F, G, H, hG⟩⟩

end ProjectiveBase

end Liner
