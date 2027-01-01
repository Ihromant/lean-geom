import LeanGeom.Liner.ProjectivePlanes.ProjectiveBase

/-!
# Duality Between Plus and Puls Operations (Chapter 34, §34.3)

Formalizes Theorem 34.3.1 (for every projective base in a 4-long projective plane, there exists
a projective base in the dual projective plane whose plus loop is isomorphic to the puls loop),
Definition 34.3.2 (`IsPPlus` / `IsPPuls` projective planes), and Theorem 34.3.3 (a projective
plane is `P`-puls iff its dual is `P`-plus).
-/

namespace Liner

open scoped Cardinal

universe u

section DualLong

/-- The dual of a `κ`-long projective plane is `κ`-long. -/
lemma dualLiner_isLong {P : Type u} [Liner P] (hPP : IsProjectivePlane P) {κ : Cardinal.{u}}
    (hκ : IsLong P κ) :
    letI := dualLiner hPP
    IsLong (DualPlane P) κ := by
  let := dualLiner hPP
  intro S hS
  obtain ⟨p, rfl⟩ := (dualLiner_isLine_iff hPP S).mp hS
  obtain ⟨M, hM, hpM⟩ := hPP.exists_line_not_mem p
  have hMκ : κ ≤ #M := hκ M hM
  let f : M → dualPencil p := fun x =>
    ⟨⟨line p x.1, ⟨p, x.1, fun h => hpM (h ▸ x.2), rfl⟩⟩, refl_left p x.1⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hline : line p x.1 = line p y.1 := congrArg (fun z => z.1.1) hxy
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hy_px : y.1 ∈ line p x.1 := hline ▸ refl_right p y.1
    have hp_xy : p ∈ line x.1 y.1 := mem_line_left_of_mem hy_px hne'
    rw [hM.line_eq x.2 y.2 hne'] at hp_xy
    exact hpM hp_xy
  exact le_trans hMκ (Cardinal.mk_le_of_injective hf)

end DualLong

section PlusPulsDuality

variable {P : Type u} [Liner P]

/-- The diagonal infinity point `d ∈ line o e ∩ infLine` of a projective base. -/
noncomputable def ProjectiveBase.diagInf (B : ProjectiveBase P) (hPP : IsProjectivePlane P) : P :=
  Classical.choose (hPP.existsUnique_inter ⟨B.o, B.e, B.e_ne_o.symm, rfl⟩
    (B.isLine_infLine hPP) (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left B.o B.e))).exists

lemma ProjectiveBase.diagInf_spec (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    B.diagInf hPP ∈ line B.o B.e ∧ B.diagInf hPP ∈ B.infLine hPP :=
  Classical.choose_spec (hPP.existsUnique_inter ⟨B.o, B.e, B.e_ne_o.symm, rfl⟩
    (B.isLine_infLine hPP) (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left B.o B.e))).exists

lemma ProjectiveBase.diagInf_unique (B : ProjectiveBase P) (hPP : IsProjectivePlane P)
    {x : P} (h1 : x ∈ line B.o B.e) (h2 : x ∈ B.infLine hPP) : x = B.diagInf hPP :=
  (hPP.existsUnique_inter ⟨B.o, B.e, B.e_ne_o.symm, rfl⟩
    (B.isLine_infLine hPP) (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left B.o B.e))).unique
    ⟨h1, h2⟩ (B.diagInf_spec hPP)

lemma ProjectiveBase.diagInf_ne_horizInf (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    B.diagInf hPP ≠ B.horizInf hPP := by
  intro heq
  have hh : B.horizInf hPP ∈ line B.o B.e := heq ▸ (B.diagInf_spec hPP).1
  have hline : line B.o (B.horizInf hPP) = line B.o B.u :=
    line_eq_of_mem (refl_left B.o B.u) (B.horizInf_spec hPP).1 (B.horizInf_ne_o hPP).symm
  have he : B.e ∈ line B.o B.u := by
    rw [← hline]; exact mem_line_right_of_mem hh (B.horizInf_ne_o hPP).symm
  rw [line_comm] at he
  exact B.e_not_mem_uo he

lemma ProjectiveBase.diagInf_ne_vertInf (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    B.diagInf hPP ≠ B.vertInf hPP := by
  intro heq
  have hv : B.vertInf hPP ∈ line B.o B.e := heq ▸ (B.diagInf_spec hPP).1
  have hline : line B.o (B.vertInf hPP) = line B.o B.w :=
    line_eq_of_mem (refl_left B.o B.w) (B.vertInf_spec hPP).1 (B.vertInf_ne_o hPP).symm
  have he : B.e ∈ line B.o B.w := by
    rw [← hline]; exact mem_line_right_of_mem hv (B.vertInf_ne_o hPP).symm
  exact B.e_not_mem_ow he

lemma ProjectiveBase.diagInf_ne_u (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    B.diagInf hPP ≠ B.u :=
  fun h => B.u_not_mem_infLine hPP (h ▸ (B.diagInf_spec hPP).2)

lemma ProjectiveBase.e_ne_horizInf (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    B.e ≠ B.horizInf hPP :=
  fun h => B.e_not_mem_infLine hPP (h ▸ refl_left _ _)

/-- The dual projective base `U O W E` in `DualPlane P` associated to `B` in Theorem 34.3.1:
`U = line d u`, `O = line o u`, `W = line e h`, `E = line o e`. -/
noncomputable def ProjectiveBase.dualBase (B : ProjectiveBase P) (hPP : IsProjectivePlane P) :
    letI := dualLiner hPP
    ProjectiveBase (DualPlane P) := by
  let := dualLiner hPP
  let hPP' := dualLiner_isProjectivePlane hPP
  let d := B.diagInf hPP
  let h := B.horizInf hPP
  let U : DualPlane P := ⟨line d B.u, ⟨d, B.u, B.diagInf_ne_u hPP, rfl⟩⟩
  let O : DualPlane P := ⟨line B.o B.u, ⟨B.o, B.u, B.o_ne_u, rfl⟩⟩
  let W : DualPlane P := ⟨line B.e h, ⟨B.e, h, B.e_ne_horizInf hPP, rfl⟩⟩
  let E : DualPlane P := ⟨line B.o B.e, ⟨B.o, B.e, B.e_ne_o.symm, rfl⟩⟩
  have hUO : U ≠ O := fun heq => by
    have hd : d ∈ line B.o B.u :=
      (show line d B.u = line B.o B.u from congrArg Subtype.val heq) ▸ refl_left d B.u
    have hdh := (hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩ (B.isLine_infLine hPP)
      (fun h1 => B.o_not_mem_infLine hPP (h1 ▸ refl_left B.o B.u))).unique
      ⟨hd, (B.diagInf_spec hPP).2⟩ ⟨(B.horizInf_spec hPP).1, refl_left _ _⟩
    exact B.diagInf_ne_horizInf hPP hdh
  have hline_UO : line U O = dualPencil B.u :=
    dualLiner_line_eq hPP (refl_right d B.u) (refl_right B.o B.u) hUO
  have hOW : O ≠ W := fun heq =>
    B.e_not_mem_uo (by
      rw [line_comm]
      exact (show line B.e h = line B.o B.u from (congrArg Subtype.val heq).symm) ▸ refl_left B.e h)
  have hline_OW : line O W = dualPencil h :=
    dualLiner_line_eq hPP (B.horizInf_spec hPP).1 (refl_right B.e h) hOW
  have hUW : U ≠ W := fun heq =>
    B.u_not_mem_infLine hPP (by
      have hu : B.u ∈ line B.e h :=
        (show line d B.u = line B.e h from congrArg Subtype.val heq) ▸ refl_right d B.u
      have hwe : line B.e h = line B.w B.e :=
        line_eq_of_mem (refl_right B.w B.e) (B.horizInf_spec hPP).2 (B.e_ne_horizInf hPP)
      rw [hwe] at hu
      exact False.elim (B.e_not_mem_uw
        (by rw [line_comm]; exact mem_line_right_of_mem hu B.w_ne_u)))
  have hW_not_UO : W ∉ line U O := by
    rw [hline_UO]; intro huW
    have hwe : line B.e h = line B.w B.e :=
      line_eq_of_mem (refl_right B.w B.e) (B.horizInf_spec hPP).2 (B.e_ne_horizInf hPP)
    have hu' : B.u ∈ line B.w B.e := hwe ▸ huW
    exact B.e_not_mem_uw (by rw [line_comm]; exact mem_line_right_of_mem hu' B.w_ne_u)
  have hE_not_UO : E ∉ line U O := by
    rw [hline_UO]; intro huE
    exact B.e_not_mem_uo (by rw [line_comm]; exact mem_line_right_of_mem huE B.o_ne_u)
  have hE_not_OW : E ∉ line O W := by
    rw [hline_OW]; intro hhE
    exact B.diagInf_ne_horizInf hPP (B.diagInf_unique hPP hhE (refl_left _ _)).symm
  have hE_not_UW : E ∉ line U W := by
    intro hEUW
    obtain ⟨q, hq⟩ := (dualLiner_isLine_iff hPP (line U W)).mp ⟨U, W, hUW, rfl⟩
    have hqU : q ∈ line d B.u := by
      have : U ∈ dualPencil q := hq ▸ refl_left U W; exact this
    have hqW : q ∈ line B.e h := by
      have : W ∈ dualPencil q := hq ▸ refl_right U W; exact this
    have hqE : q ∈ line B.o B.e := by
      have : E ∈ dualPencil q := hq ▸ hEUW; exact this
    -- `q ∈ line B.e h ∩ line B.o B.e = {B.e}`
    have hne_eh_oe : line B.e h ≠ line B.o B.e := fun heq =>
      B.diagInf_ne_horizInf hPP (B.diagInf_unique hPP (heq ▸ refl_right B.e h) (refl_left _ _)).symm
    have hqe : q = B.e := (hPP.existsUnique_inter ⟨B.e, h, B.e_ne_horizInf hPP, rfl⟩
      ⟨B.o, B.e, B.e_ne_o.symm, rfl⟩ hne_eh_oe).unique ⟨hqW, hqE⟩
      ⟨refl_left B.e h, refl_right B.o B.e⟩
    have he_du : B.e ∈ line d B.u := hqe ▸ hqU
    -- Then `line d B.u = line d B.e = line B.o B.e`, so `B.u ∈ line B.o B.e`, contradiction
    have hde : d ≠ B.e := fun heq => B.e_not_mem_infLine hPP (heq ▸ (B.diagInf_spec hPP).2)
    have hline_du : line d B.u = line d B.e := line_eq_of_mem (refl_left d B.u) he_du hde |>.symm
    have hline_de : line d B.e = line B.o B.e :=
      line_eq_of_mem (B.diagInf_spec hPP).1 (refl_right B.o B.e) hde
    have hu_oe : B.u ∈ line B.o B.e := by
      rw [← hline_de, ← hline_du]; exact refl_right d B.u
    exact B.e_not_mem_uo (by rw [line_comm]; exact mem_line_right_of_mem hu_oe B.o_ne_u)
  refine ⟨U, O, W, E, ?_, hE_not_UO, hE_not_OW, hE_not_UW⟩
  have hP : IsPlane (flatHull (insert W (line U O))) :=
    isPlane_flatHull_insert ⟨U, O, hUO, rfl⟩ hW_not_UO
  have heq : flatHull (insert W (line U O)) = flatHull ({U, O, W} : Set (DualPlane P)) := by
    rw [← flatHull_pair U O, flatHull_insert_flatHull]
    congr 1; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hrk : rank (flatHull ({U, O, W} : Set (DualPlane P))) = 3 := heq ▸ hP.2
  rw [rank_flatHull] at hrk
  exact hrk

/-- Theorem 34.3.1: For every projective base `B` in a 4-long projective plane `P`, the plus
loop of `B.dualBase hPP` in `DualPlane P` is isomorphic to the puls loop of `B` in `P`. -/
theorem ProjectiveBase.dualBase_plus_equiv_puls (B : ProjectiveBase P)
    (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :
    letI := dualLiner hPP
    let hPP' := dualLiner_isProjectivePlane hPP
    let h4' := dualLiner_isLong hPP h4
    let M := B.toTernar hPP h4
    let M' := (B.dualBase hPP).toTernar hPP' h4'
    ∃ φ : ((B.dualBase hPP).toAffineBase hPP' h4').diag
        ((B.dualBase hPP).affPlane_isAffinePlane hPP' h4') ≃
        (B.toAffineBase hPP h4).diag (B.affPlane_isAffinePlane hPP h4),
      φ M'.zero = M.zero ∧ φ M'.one = M.one ∧
      ∀ X Y, φ (M'.plus X Y) = M.puls (φ X) (φ Y) := by
  let := dualLiner hPP
  let hPP' := dualLiner_isProjectivePlane hPP
  let h4' := dualLiner_isLong hPP h4
  let B' := B.dualBase hPP
  let hAP := B.affPlane_isAffinePlane hPP h4
  let hAP' := B'.affPlane_isAffinePlane hPP' h4'
  let A := B.toAffineBase hPP h4
  let A' := B'.toAffineBase hPP' h4'
  let d := B.diagInf hPP
  let h := B.horizInf hPP
  let v := B.vertInf hPP
  let H : DualPlane P := ⟨line B.u B.e, ⟨B.u, B.e, B.e_ne_u.symm, rfl⟩⟩
  let V : DualPlane P := ⟨B.infLine hPP, B.isLine_infLine hPP⟩
  let D : DualPlane P := ⟨line B.o B.w, ⟨B.o, B.w, B.o_ne_w, rfl⟩⟩
  -- Identify `B'.horizInf hPP' = H` and `B'.vertInf hPP' = V`
  have hB'_h : B'.horizInf hPP' = H := by
    symm; apply B'.horizInf_unique hPP'
    · have h1 : B'.o ≠ B'.u := B'.o_ne_u
      rw [dualLiner_line_eq hPP (refl_right B.o B.u) (refl_right d B.u) h1]
      exact refl_left B.u B.e
    · have h2 : B'.w ≠ B'.e := B'.e_ne_w.symm
      rw [dualLiner_line_eq hPP (refl_left B.e h) (refl_right B.o B.e) h2]
      exact refl_right B.u B.e
  have hB'_v : B'.vertInf hPP' = V := by
    symm; apply B'.vertInf_unique hPP'
    · have h1 : B'.o ≠ B'.w := B'.o_ne_w
      rw [dualLiner_line_eq hPP (B.horizInf_spec hPP).1 (refl_right B.e h) h1]
      exact refl_left h v
    · have h2 : B'.u ≠ B'.e := B'.e_ne_u.symm
      rw [dualLiner_line_eq hPP (refl_left d B.u) (B.diagInf_spec hPP).1 h2]
      exact (B.diagInf_spec hPP).2
  have hB'_inf : B'.infLine hPP' = dualPencil v := by
    unfold ProjectiveBase.infLine
    rw [hB'_h, hB'_v]
    have hHV : H ≠ V := fun heq => B.u_not_mem_infLine hPP
      ((show line B.u B.e = B.infLine hPP from congrArg Subtype.val heq) ▸ refl_left B.u B.e)
    exact dualLiner_line_eq hPP (B.vertInf_spec hPP).2 (refl_right h v) hHV
  -- Characterize elements of `A'.diag hAP'`: lines through `o` not passing through `v`
  have hdiag'_mem : ∀ X : A'.diag hAP', B.o ∈ X.1.1.1 ∧ v ∉ X.1.1.1 := by
    intro X
    have hX_line : X.1.1 ∈ line B'.o B'.e := by
      have h1 : X.1 ∈ line A'.o (A'.diunit hAP') := X.2
      rw [B'.toAffineBase_diunit hPP' h4'] at h1
      exact h1
    have hOE : line B'.o B'.e = dualPencil B.o :=
      dualLiner_line_eq hPP (refl_left B.o B.u) (refl_left B.o B.e) B'.e_ne_o.symm
    rw [hOE] at hX_line
    have hnotv : v ∉ X.1.1.1 := by
      have hnot : X.1.1 ∉ B'.infLine hPP' := X.1.2.2
      rwa [hB'_inf] at hnot
    exact ⟨hX_line, hnotv⟩
  -- Characterize elements of `A.diag hAP`: points on `line o e` not on `infLine`
  have hdiag_mem : ∀ x : A.diag hAP, x.1.1 ∈ line B.o B.e ∧ x.1.1 ∉ B.infLine hPP := by
    intro x
    have hx_line : x.1.1 ∈ line B.o B.e := by
      have h1 : x.1 ∈ line A.o (A.diunit hAP) := x.2
      rw [B.toAffineBase_diunit hPP h4] at h1
      exact h1
    exact ⟨hx_line, x.1.2.2⟩
  -- For `X : A'.diag hAP'`, `X ≠ H` (since `o ∈ X` and `o ∉ H`)
  have hX_ne_H : ∀ X : A'.diag hAP', X.1.1.1 ≠ H.1 := by
    intro X heq
    have hoH : B.o ∈ line B.u B.e := (show X.1.1.1 = line B.u B.e from heq) ▸ (hdiag'_mem X).1
    exact B.e_not_mem_uo (mem_line_right_of_mem hoH B.u_ne_o)
  -- Define `xbar(X) ∈ X ∩ H`
  let xbar : A'.diag hAP' → P := fun X =>
    Classical.choose (hPP.existsUnique_inter X.1.1.2 H.2 (hX_ne_H X)).exists
  have hxbar_spec : ∀ X : A'.diag hAP', xbar X ∈ X.1.1.1 ∧ xbar X ∈ line B.u B.e := fun X =>
    Classical.choose_spec (hPP.existsUnique_inter X.1.1.2 H.2 (hX_ne_H X)).exists
  have hxbar_unique : ∀ (X : A'.diag hAP') {p : P}, p ∈ X.1.1.1 → p ∈ line B.u B.e → p = xbar X :=
    fun X p h1 h2 =>
      (hPP.existsUnique_inter X.1.1.2 H.2 (hX_ne_H X)).unique ⟨h1, h2⟩ (hxbar_spec X)
  have hxbar_not_inf : ∀ X : A'.diag hAP', xbar X ∉ B.infLine hPP := by
    intro X hinf
    have hH_ne_V : line B.u B.e ≠ B.infLine hPP :=
      fun heq => B.u_not_mem_infLine hPP (heq ▸ refl_left B.u B.e)
    have hxv := (hPP.existsUnique_inter H.2 (B.isLine_infLine hPP) hH_ne_V).unique
      ⟨(hxbar_spec X).2, hinf⟩ ⟨(B.vertInf_spec hPP).2, refl_right h v⟩
    exact (hdiag'_mem X).2 (by rw [← show xbar X = v from hxv]; exact (hxbar_spec X).1)
  have hxbar_ne_h : ∀ X : A'.diag hAP', xbar X ≠ h :=
    fun X heq => hxbar_not_inf X (heq ▸ refl_left h v)
  have hxbar_line_ne_oe : ∀ X : A'.diag hAP', line (xbar X) h ≠ line B.o B.e := by
    intro X heq
    have hh_oe : h ∈ line B.o B.e := heq ▸ refl_right (xbar X) h
    exact B.diagInf_ne_horizInf hPP (B.diagInf_unique hPP hh_oe (refl_left h v)).symm
  -- Define `φfun X ∈ line (xbar X) h ∩ line o e`
  let φpt : A'.diag hAP' → P := fun X =>
    Classical.choose (hPP.existsUnique_inter ⟨xbar X, h, hxbar_ne_h X, rfl⟩
      ⟨B.o, B.e, B.e_ne_o.symm, rfl⟩ (hxbar_line_ne_oe X)).exists
  have hφpt_spec : ∀ X : A'.diag hAP', φpt X ∈ line (xbar X) h ∧ φpt X ∈ line B.o B.e := fun X =>
    Classical.choose_spec (hPP.existsUnique_inter ⟨xbar X, h, hxbar_ne_h X, rfl⟩
      ⟨B.o, B.e, B.e_ne_o.symm, rfl⟩ (hxbar_line_ne_oe X)).exists
  have hφpt_unique : ∀ (X : A'.diag hAP') {p : P},
      p ∈ line (xbar X) h → p ∈ line B.o B.e → p = φpt X :=
    fun X p h1 h2 =>
      (hPP.existsUnique_inter ⟨xbar X, h, hxbar_ne_h X, rfl⟩
        ⟨B.o, B.e, B.e_ne_o.symm, rfl⟩ (hxbar_line_ne_oe X)).unique ⟨h1, h2⟩ (hφpt_spec X)
  have hφpt_not_inf : ∀ X : A'.diag hAP', φpt X ∉ B.infLine hPP := by
    intro X hinf
    have hne : line (xbar X) h ≠ B.infLine hPP :=
      fun heq => hxbar_not_inf X (heq ▸ refl_left (xbar X) h)
    have hph := (hPP.existsUnique_inter ⟨xbar X, h, hxbar_ne_h X, rfl⟩
      (B.isLine_infLine hPP) hne).unique ⟨(hφpt_spec X).1, hinf⟩
      ⟨refl_right (xbar X) h, refl_left h v⟩
    exact B.diagInf_ne_horizInf hPP
      (B.diagInf_unique hPP (hph ▸ (hφpt_spec X).2) (refl_left h v)).symm
  let φfun : A'.diag hAP' → A.diag hAP := fun X =>
    ⟨⟨φpt X, Set.mem_univ _, hφpt_not_inf X⟩, by
      change (⟨φpt X, Set.mem_univ _, hφpt_not_inf X⟩ : B.affPlane hPP) ∈ line A.o (A.diunit hAP)
      rw [B.toAffineBase_diunit hPP h4]
      exact (hφpt_spec X).2⟩
  -- Key geometric relation: `xbar X` is `fromCoord (e, φfun X)` in `A`!
  have hxbar_eq_fromCoord : ∀ X : A'.diag hAP',
      (A.coordChart hAP).symm (A.eDiag hAP, φfun X) =
        ⟨xbar X, Set.mem_univ _, hxbar_not_inf X⟩ := by
    intro X
    apply (A.coordChart hAP).injective
    rw [(A.coordChart hAP).apply_symm_apply]
    apply Prod.ext
    · symm
      change A.coordX hAP ⟨xbar X, Set.mem_univ _, hxbar_not_inf X⟩ = A.eDiag hAP
      rw [A.coordX_eq_iff hAP]
      have hspec := A.vertLine_spec hAP (⟨xbar X, Set.mem_univ _, hxbar_not_inf X⟩ : B.affPlane hPP)
      -- Show `line A.u (A.diunit hAP) = A.vertLine hAP (A.eDiag hAP).1`
      have hpar_ue : IsParallel (line A.u (A.diunit hAP)) (line A.o A.w) :=
        (A.isParallelogram_diunit hAP).2.2.1.symm
      have hveq : line A.u (A.diunit hAP) = A.vertLine hAP (A.eDiag hAP).1 :=
        parallelThrough_unique hAP A.isLine_vertAxis
          ⟨A.u, A.diunit hAP, fun h1 => B.e_ne_u (by
            have := congrArg Subtype.val h1; rw [B.toAffineBase_diunit
              hPP h4] at this; exact this.symm), rfl⟩
          (refl_right _ _) hpar_ue
      have hxbar_mem : (⟨xbar X, Set.mem_univ _, hxbar_not_inf X⟩ : B.affPlane hPP) ∈
          A.vertLine hAP (A.eDiag hAP).1 := by
        rw [← hveq, B.toAffineBase_diunit hPP h4]
        exact (hxbar_spec X).2
      rw [A.vertLine_eq_of_mem hAP hxbar_mem]
      exact (A.vertLine_spec hAP _).2.1
    · symm
      change A.coordY hAP ⟨xbar X, Set.mem_univ _, hxbar_not_inf X⟩ = φfun X
      rw [A.coordY_eq_iff hAP]
      by_cases hxe : xbar X = φpt X
      · have hmem : (φfun X).1 = ⟨xbar X, Set.mem_univ _, hxbar_not_inf X⟩ := Subtype.ext hxe.symm
        rw [hmem]; exact (A.horizLine_spec hAP _).2.1
      · have hpar : IsParallel (line (⟨xbar X, Set.mem_univ _, hxbar_not_inf X⟩ : B.affPlane hPP)
            (φfun X).1) (line A.o A.u) := by
          rw [hAP.isParallel_iff ⟨_, _, fun h1 => hxe (congrArg Subtype.val h1), rfl⟩
            A.isLine_horizAxis]
          by_cases heq : line (⟨xbar X, Set.mem_univ _, hxbar_not_inf X⟩ : B.affPlane hPP)
              (φfun X).1 = line A.o A.u
          · exact Or.inl heq
          · right
            ext ⟨z, hz⟩
            simp only [Set.mem_inter_iff, line_subliner_eq_preimage, Set.mem_preimage,
              Set.mem_empty_iff_false, iff_false, not_and]
            intro hz1 hz2
            have hline_eq : line (xbar X) (φpt X) = line (xbar X) h :=
              line_eq_of_mem (refl_left (xbar X) h) (hφpt_spec X).1 hxe
            have hne_L : line (xbar X) h ≠ line B.o B.u := by
              intro h1
              apply heq
              ext ⟨w, hw⟩
              simp only [line_subliner_eq_preimage, Set.mem_preimage]
              change w ∈ line (xbar X) (φpt X) ↔ w ∈ line B.o B.u
              rw [hline_eq, h1]
            rw [hline_eq] at hz1
            have hzh := (hPP.existsUnique_inter ⟨xbar X, h, hxbar_ne_h X, rfl⟩
              ⟨B.o, B.u, B.o_ne_u, rfl⟩ hne_L).unique ⟨hz1, hz2⟩
              ⟨refl_right (xbar X) h, (B.horizInf_spec hPP).1⟩
            exact hz.2 (hzh ▸ refl_left h v)
        have hheq := parallelThrough_unique hAP A.isLine_horizAxis
          ⟨_, _, fun h1 => hxe (congrArg Subtype.val h1), rfl⟩ (refl_left _ _) hpar
        unfold AffineBase.horizLine
        rw [← hheq]
        exact refl_right _ _
  -- Bijectivity of `φfun`
  have hφ_bij : Function.Bijective φfun := by
    refine ⟨?_, ?_⟩
    · intro X Y hXY
      have hxbar_eq : xbar X = xbar Y := by
        have h1 := hxbar_eq_fromCoord X
        have h2 := hxbar_eq_fromCoord Y
        rw [hXY] at h1
        exact congrArg Subtype.val (h1.symm.trans h2)
      have ho_ne : B.o ≠ xbar X := fun h1 =>
        B.e_not_mem_uo (mem_line_right_of_mem (h1 ▸ (hxbar_spec X).2) B.u_ne_o)
      have hX_eq : X.1.1.1 = line B.o (xbar X) :=
        (X.1.1.2.line_eq (hdiag'_mem X).1 (hxbar_spec X).1 ho_ne).symm
      have hY_eq : Y.1.1.1 = line B.o (xbar X) :=
        (Y.1.1.2.line_eq (hdiag'_mem Y).1 (hxbar_eq ▸ (hxbar_spec Y).1) ho_ne).symm
      exact Subtype.ext (Subtype.ext (Subtype.ext (hX_eq.trans hY_eq.symm)))
    · intro x
      let xb := (A.coordChart hAP).symm (A.eDiag hAP, x)
      have hxb_mem_H : xb.1 ∈ line B.u B.e := by
        have hpar_ue : IsParallel (line A.u (A.diunit hAP)) (line A.o A.w) :=
          (A.isParallelogram_diunit hAP).2.2.1.symm
        have hveq : line A.u (A.diunit hAP) = A.vertLine hAP (A.eDiag hAP).1 :=
          parallelThrough_unique hAP A.isLine_vertAxis
            ⟨A.u, A.diunit hAP, fun h1 => B.e_ne_u (by
              have := congrArg Subtype.val h1; rw [B.toAffineBase_diunit
                hPP h4] at this; exact this.symm), rfl⟩
            (refl_right _ _) hpar_ue
        have hmem : xb ∈ A.vertLine hAP (A.eDiag hAP).1 :=
          (A.fromCoord_spec hAP (A.eDiag hAP, x)).1
        rw [← hveq, B.toAffineBase_diunit hPP h4] at hmem
        exact hmem
      have ho_ne : B.o ≠ xb.1 := fun h1 =>
        B.e_not_mem_uo (mem_line_right_of_mem (h1 ▸ hxb_mem_H) B.u_ne_o)
      let Xline : DualPlane P := ⟨line B.o xb.1, ⟨B.o, xb.1, ho_ne, rfl⟩⟩
      have hX_not_inf : Xline ∉ B'.infLine hPP' := by
        rw [hB'_inf]; intro hvX
        have hline_eq : line B.o xb.1 = line B.o B.w := by
          have h1 : line B.o v = line B.o B.w :=
            line_eq_of_mem (refl_left B.o B.w) (B.vertInf_spec hPP).1 (B.vertInf_ne_o hPP).symm
          rw [← h1]
          exact (line_eq_of_mem (refl_left B.o xb.1) hvX (B.vertInf_ne_o hPP).symm).symm
        have hxb_ow : xb.1 ∈ line B.o B.w := hline_eq ▸ refl_right B.o xb.1
        have hxb_v := B.vertInf_unique hPP hxb_ow hxb_mem_H
        exact xb.2.2 (hxb_v ▸ refl_right h v)
      let X : A'.diag hAP' := ⟨⟨Xline, Set.mem_univ _, hX_not_inf⟩, by
        change (⟨Xline, Set.mem_univ _, hX_not_inf⟩ : B'.affPlane hPP') ∈ line A'.o (A'.diunit hAP')
        rw [B'.toAffineBase_diunit hPP' h4']
        have hOE : line B'.o B'.e = dualPencil B.o :=
          dualLiner_line_eq hPP (refl_left B.o B.u) (refl_left B.o B.e) B'.e_ne_o.symm
        change Xline ∈ line B'.o B'.e
        rw [hOE]; exact refl_left B.o xb.1⟩
      have hxbarX : xbar X = xb.1 := (hxbar_unique X (refl_right B.o xb.1) hxb_mem_H).symm
      refine ⟨X, ?_⟩
      have h1 := hxbar_eq_fromCoord X
      have h2 : (⟨xbar X, Set.mem_univ _, hxbar_not_inf X⟩ : B.affPlane hPP) = xb :=
        Subtype.ext hxbarX
      rw [h2] at h1
      exact congrArg Prod.snd ((A.coordChart hAP).symm.injective h1)
  let φ := Equiv.ofBijective φfun hφ_bij
  -- Check `φ M'.zero = M.zero`, `φ M'.one = M.one`, and `φ (M'.plus X Y) = M.puls (φ X) (φ Y)`
  have hφ0 : φ (B'.toTernar hPP' h4').zero = (B.toTernar hPP h4).zero := by
    apply Subtype.ext; apply Subtype.ext
    change φpt (A'.oDiag hAP') = B.o
    have hxbar0 : xbar (A'.oDiag hAP') = B.u :=
      (hxbar_unique (A'.oDiag hAP') (refl_right B.o B.u) (refl_left B.u B.e)).symm
    symm; apply hφpt_unique (A'.oDiag hAP')
    · rw [hxbar0]
      have : line B.u h = line B.o B.u :=
        line_eq_of_mem (refl_right B.o B.u) (B.horizInf_spec hPP).1 (B.horizInf_ne_u hPP).symm
      rw [this]; exact refl_left B.o B.u
    · exact refl_left B.o B.e
  have hφ1 : φ (B'.toTernar hPP' h4').one = (B.toTernar hPP h4).one := by
    apply Subtype.ext; apply Subtype.ext
    change φpt (A'.eDiag hAP') = (A.eDiag hAP).1.1
    have hE_eq : (A'.eDiag hAP').1.1 = B'.e :=
      congrArg Subtype.val (B'.toAffineBase_diunit hPP' h4')
    have hxbar1 : xbar (A'.eDiag hAP') = B.e :=
      (hxbar_unique (A'.eDiag hAP') (by rw [hE_eq]; exact refl_right B.o B.e)
        (refl_right B.u B.e)).symm
    have he1 : (A.eDiag hAP).1.1 = B.e := congrArg Subtype.val (B.toAffineBase_diunit hPP h4)
    rw [he1]
    symm; apply hφpt_unique (A'.eDiag hAP')
    · rw [hxbar1]; exact refl_left B.e h
    · exact refl_right B.o B.e
  refine ⟨φ, hφ0, hφ1, fun X Y => ?_⟩
  -- Now prove `φ (M'.plus X Y) = M.puls (φ X) (φ Y)`
  let Z := (B'.toTernar hPP' h4').plus X Y
  -- Step 1: Identify `S := (A'.coordChart hAP').symm (A'.oDiag hAP', Y)` as `line (xbar Y) h`
  let S_line : DualPlane P := ⟨line (xbar Y) h, ⟨xbar Y, h, hxbar_ne_h Y, rfl⟩⟩
  have hS_not_inf : S_line ∉ B'.infLine hPP' := by
    rw [hB'_inf]; intro hvS
    have hline_eq : line (xbar Y) h = B.infLine hPP :=
      (B.isLine_infLine hPP).line_eq (refl_left h v) (refl_right h v) (B.horizInf_ne_vertInf hPP)
        |>.symm ▸ (line_eq_of_mem (refl_right (xbar Y) h) hvS (B.horizInf_ne_vertInf hPP)).symm
    exact hxbar_not_inf Y (hline_eq ▸ refl_left (xbar Y) h)
  let S : B'.affPlane hPP' := ⟨S_line, Set.mem_univ _, hS_not_inf⟩
  have hS_eq : (A'.coordChart hAP').symm (A'.oDiag hAP', Y) = S := by
    apply (A'.coordChart hAP').injective
    rw [(A'.coordChart hAP').apply_symm_apply]
    apply Prod.ext
    · symm
      change A'.coordX hAP' S = A'.oDiag hAP'
      rw [A'.coordX_eq_iff hAP']
      have hveq : A'.vertLine hAP' (A'.oDiag hAP').1 = line A'.o A'.w :=
        parallelThrough_unique hAP' A'.isLine_vertAxis A'.isLine_vertAxis (refl_left A'.o A'.w)
          (isParallel_refl _) |>.symm
      have hS_mem : S ∈ A'.vertLine hAP' (A'.oDiag hAP').1 := by
        rw [hveq]
        change S_line ∈ line B'.o B'.w
        rw [dualLiner_line_eq hPP (B.horizInf_spec hPP).1 (refl_right B.e h) B'.o_ne_w]
        exact refl_right (xbar Y) h
      rw [A'.vertLine_eq_of_mem hAP' hS_mem]
      exact (A'.vertLine_spec hAP' _).2.1
    · symm
      change A'.coordY hAP' S = Y
      rw [A'.coordY_eq_iff hAP']
      by_cases hSY : S = Y.1
      · rw [hSY]; exact (A'.horizLine_spec hAP' _).2.1
      · have hpar : IsParallel (line S Y.1) (line A'.o A'.u) := by
          rw [hAP'.isParallel_iff ⟨S, Y.1, hSY, rfl⟩ A'.isLine_horizAxis]
          by_cases heq : line S Y.1 = line A'.o A'.u
          · exact Or.inl heq
          · right
            ext ⟨M, hM⟩
            simp only [Set.mem_inter_iff, line_subliner_eq_preimage, Set.mem_preimage,
              Set.mem_empty_iff_false, iff_false, not_and]
            intro hM1 hM2
            have hSY' : S_line ≠ Y.1.1 := fun h1 => hSY (Subtype.ext h1)
            have h1 : line S_line Y.1.1 = dualPencil (xbar Y) :=
              dualLiner_line_eq hPP (refl_left (xbar Y) h) (hxbar_spec Y).1 hSY'
            have h2 : line B'.o B'.u = dualPencil B.u :=
              dualLiner_line_eq hPP (refl_right B.o B.u) (refl_right d B.u) B'.o_ne_u
            change M ∈ line B'.o B'.u at hM2
            rw [h1] at hM1; rw [h2] at hM2
            have hne_u : xbar Y ≠ B.u := by
              intro hxu
              apply heq
              ext ⟨K, hK⟩
              simp only [line_subliner_eq_preimage, Set.mem_preimage]
              change K ∈ line S_line Y.1.1 ↔ K ∈ line B'.o B'.u
              rw [h1, h2, hxu]
            have hM_eq : M = H := Subtype.ext (M.2.line_eq hM2 hM1 hne_u.symm |>.symm.trans
              (H.2.line_eq (refl_left B.u B.e) (hxbar_spec Y).2 hne_u.symm))
            exact hM.2 (by
              unfold ProjectiveBase.infLine
              rw [hM_eq, ← hB'_h]
              exact refl_left (B'.horizInf hPP') (B'.vertInf hPP'))
        have hheq := parallelThrough_unique hAP' A'.isLine_horizAxis
          ⟨S, Y.1, hSY, rfl⟩ (refl_left S Y.1) hpar
        unfold AffineBase.horizLine
        rw [← hheq]; exact refl_right S Y.1
  -- Step 2: Identify `s ∈ S_line ∩ D` as `(A.coordChart hAP).symm (A.oDiag hAP, φfun Y)`
  have hS_ne_D : S_line.1 ≠ D.1 := fun heq =>
    B.o_not_mem_infLine hPP (by
      have hh_ow : h ∈ line B.o B.w :=
        (show line (xbar Y) h = line B.o B.w from heq) ▸ refl_right (xbar Y) h
      have hne : line B.o B.u ≠ line B.o B.w := fun h1 =>
        B.isTriangle.not_mem_line_ab (by rw [line_comm]; exact h1 ▸ refl_right B.o B.w)
      have hho := (hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩ ⟨B.o, B.w, B.o_ne_w, rfl⟩
        hne).unique ⟨(B.horizInf_spec hPP).1, hh_ow⟩ ⟨refl_left B.o B.u, refl_left B.o B.w⟩
      exact False.elim (B.horizInf_ne_o hPP hho))
  obtain ⟨s, ⟨hsS, hsD⟩, hs_uniq⟩ := hPP.existsUnique_inter S_line.2 D.2 hS_ne_D
  have hs_not_inf : s ∉ B.infLine hPP := fun hinf => by
    have hD_ne_V : D.1 ≠ B.infLine hPP := fun h1 => B.o_not_mem_infLine hPP (h1 ▸ refl_left B.o B.w)
    have hsv := (hPP.existsUnique_inter D.2 (B.isLine_infLine hPP) hD_ne_V).unique
      ⟨hsD, hinf⟩ ⟨(B.vertInf_spec hPP).1, refl_right h v⟩
    exact hS_not_inf (by rw [hB'_inf]; change B.vertInf hPP ∈ S_line.1; rw [← hsv]; exact hsS)
  have hs_eq_fromCoord : (A.coordChart hAP).symm (A.oDiag hAP, φfun Y) =
      ⟨s, Set.mem_univ _, hs_not_inf⟩ := by
    apply (A.coordChart hAP).injective
    rw [(A.coordChart hAP).apply_symm_apply]
    apply Prod.ext
    · symm
      change A.coordX hAP ⟨s, Set.mem_univ _, hs_not_inf⟩ = A.oDiag hAP
      rw [A.coordX_eq_iff hAP]
      have hveq : A.vertLine hAP (A.oDiag hAP).1 = line A.o A.w :=
        parallelThrough_eq_self hAP A.isLine_vertAxis (refl_left A.o A.w)
      have hs_mem : (⟨s, Set.mem_univ _, hs_not_inf⟩ : B.affPlane hPP) ∈
          A.vertLine hAP (A.oDiag hAP).1 := by rw [hveq]; exact hsD
      rw [A.vertLine_eq_of_mem hAP hs_mem]
      exact (A.vertLine_spec hAP _).2.1
    · symm
      change A.coordY hAP ⟨s, Set.mem_univ _, hs_not_inf⟩ = φfun Y
      rw [A.coordY_eq_iff hAP]
      have hline_eq : line (xbar Y) h = S_line.1 := rfl
      by_cases hsp : s = φpt Y
      · have hmem : (φfun Y).1 = ⟨s, Set.mem_univ _, hs_not_inf⟩ := Subtype.ext hsp.symm
        rw [hmem]; exact (A.horizLine_spec hAP _).2.1
      · have hpar : IsParallel (line (⟨s, Set.mem_univ _, hs_not_inf⟩ : B.affPlane hPP)
            (φfun Y).1) (line A.o A.u) := by
          rw [hAP.isParallel_iff ⟨_, _, fun h1 => hsp (congrArg Subtype.val h1), rfl⟩
            A.isLine_horizAxis]
          by_cases heq : line (⟨s, Set.mem_univ _, hs_not_inf⟩ : B.affPlane hPP)
              (φfun Y).1 = line A.o A.u
          · exact Or.inl heq
          · right
            ext ⟨z, hz⟩
            simp only [Set.mem_inter_iff, line_subliner_eq_preimage, Set.mem_preimage,
              Set.mem_empty_iff_false, iff_false, not_and]
            intro hz1 hz2
            have hls : line s (φpt Y) = line (xbar Y) h :=
              line_eq_of_mem hsS (hφpt_spec Y).1 hsp
            have hne_L : line (xbar Y) h ≠ line B.o B.u := by
              intro h1; apply heq
              ext ⟨w, hw⟩; simp only [line_subliner_eq_preimage, Set.mem_preimage]
              change w ∈ line s (φpt Y) ↔ w ∈ line B.o B.u
              rw [hls, h1]
            rw [hls] at hz1
            have hzh := (hPP.existsUnique_inter S_line.2 ⟨B.o, B.u, B.o_ne_u, rfl⟩ hne_L).unique
              ⟨hz1, hz2⟩ ⟨refl_right (xbar Y) h, (B.horizInf_spec hPP).1⟩
            exact hz.2 (hzh ▸ refl_left h v)
        have hheq := parallelThrough_unique hAP A.isLine_horizAxis
          ⟨_, _, fun h1 => hsp (congrArg Subtype.val h1), rfl⟩ (refl_left _ _) hpar
        unfold AffineBase.horizLine
        rw [← hheq]; exact refl_right _ _
  -- Step 3: Identify `T = (A'.coordChart hAP').symm (X, Z)` as `line s (X ∩ V)`
  have hX_ne_V : X.1.1.1 ≠ B.infLine hPP := fun heq =>
    B.o_not_mem_infLine hPP (heq ▸ (hdiag'_mem X).1)
  obtain ⟨t, ⟨htX, htV⟩, ht_uniq⟩ := hPP.existsUnique_inter X.1.1.2 (B.isLine_infLine hPP) hX_ne_V
  have hs_ne_t : s ≠ t := fun h1 => hs_not_inf (h1 ▸ htV)
  let T_line : DualPlane P := ⟨line s t, ⟨s, t, hs_ne_t, rfl⟩⟩
  have hT_not_inf : T_line ∉ B'.infLine hPP' := by
    rw [hB'_inf]; intro hvT
    have ht_ne_v : t ≠ v := fun h1 => (hdiag'_mem X).2 (h1 ▸ htX)
    have hline_eq : line s t = B.infLine hPP :=
      (line_eq_of_mem hvT (refl_right s t) ht_ne_v.symm).symm.trans
        ((B.isLine_infLine hPP).line_eq (refl_right h v) htV ht_ne_v.symm)
    exact hs_not_inf (hline_eq ▸ refl_left s t)
  let T : B'.affPlane hPP' := ⟨T_line, Set.mem_univ _, hT_not_inf⟩
  have hT_mem_vert : T ∈ A'.vertLine hAP' X.1 := by
    by_cases hTX : T = X.1
    · rw [hTX]; exact (A'.vertLine_spec hAP' _).2.1
    · have hpar : IsParallel (line X.1 T) (line A'.o A'.w) := by
        rw [hAP'.isParallel_iff ⟨X.1, T, Ne.symm hTX, rfl⟩ A'.isLine_vertAxis]
        by_cases heq : line X.1 T = line A'.o A'.w
        · exact Or.inl heq
        · right
          ext ⟨M, hM⟩
          simp only [Set.mem_inter_iff, line_subliner_eq_preimage, Set.mem_preimage,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hM1 hM2
          have hTX' : X.1.1 ≠ T_line := fun h1 => hTX (Subtype.ext h1).symm
          have h1 : line X.1.1 T_line = dualPencil t :=
            dualLiner_line_eq hPP htX (refl_right s t) hTX'
          have h2 : line B'.o B'.w = dualPencil h :=
            dualLiner_line_eq hPP (B.horizInf_spec hPP).1 (refl_right B.e h) B'.o_ne_w
          change M ∈ line B'.o B'.w at hM2
          rw [h1] at hM1; rw [h2] at hM2
          have hth : t ≠ h := by
            intro hth
            apply heq
            ext ⟨K, hK⟩; simp only [line_subliner_eq_preimage, Set.mem_preimage]
            change K ∈ line X.1.1 T_line ↔ K ∈ line B'.o B'.w
            rw [h1, h2, hth]
          have hM_eq : M = V := Subtype.ext ((M.2.line_eq hM2 hM1 hth.symm).symm.trans
            ((B.isLine_infLine hPP).line_eq (refl_left h v) htV hth.symm))
          exact hM.2 (by
            unfold ProjectiveBase.infLine
            rw [hM_eq, ← hB'_v]
            exact refl_right (B'.horizInf hPP') (B'.vertInf hPP'))
      have hveq := parallelThrough_unique hAP' A'.isLine_vertAxis
        ⟨X.1, T, Ne.symm hTX, rfl⟩ (refl_left X.1 T) hpar
      unfold AffineBase.vertLine
      rw [← hveq]; exact refl_right X.1 T
  have hT_mem_aff : T ∈ A'.affineLine hAP' (A'.eDiag hAP') Y := by
    have hpar_diag : IsParallel (A'.affineLine hAP' (A'.eDiag hAP') Y) (A'.diag hAP') := by
      have := (A'.affineLine_spec hAP' (A'.eDiag hAP') Y).2.2
      rwa [A'.slopeLine_e hAP'] at this
    have hS_in : S ∈ A'.affineLine hAP' (A'.eDiag hAP') Y := by
      rw [← hS_eq]; exact (A'.affineLine_spec hAP' (A'.eDiag hAP') Y).2.1
    by_cases hST : S = T
    · rwa [← hST]
    · have hpar_ST : IsParallel (line S T) (A'.diag hAP') := by
        rw [hAP'.isParallel_iff ⟨S, T, hST, rfl⟩ (A'.isLine_diag hAP')]
        by_cases heq : line S T = A'.diag hAP'
        · exact Or.inl heq
        · right
          ext ⟨M, hM⟩
          simp only [Set.mem_inter_iff, line_subliner_eq_preimage, Set.mem_preimage,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hM1 hM2
          have hST' : S_line ≠ T_line := fun h1 => hST (Subtype.ext h1)
          have h1 : line S_line T_line = dualPencil s :=
            dualLiner_line_eq hPP hsS (refl_left s t) hST'
          have h2 : line B'.o B'.e = dualPencil B.o :=
            dualLiner_line_eq hPP (refl_left B.o B.u) (refl_left B.o B.e) B'.e_ne_o.symm
          rw [h1] at hM1
          have hM2' : M ∈ line B'.o B'.e := by
            have h3 : (⟨M, hM⟩ : B'.affPlane hPP') ∈ line A'.o (A'.diunit hAP') := hM2
            rw [B'.toAffineBase_diunit hPP' h4'] at h3; exact h3
          rw [h2] at hM2'
          have hso : s ≠ B.o := by
            intro hso; apply heq
            ext ⟨K, hK⟩; simp only [line_subliner_eq_preimage, Set.mem_preimage]
            change K ∈ line S_line T_line ↔ (⟨K, hK⟩ : B'.affPlane hPP') ∈
              line A'.o (A'.diunit hAP')
            rw [B'.toAffineBase_diunit hPP' h4']
            change K ∈ line S_line T_line ↔ K ∈ line B'.o B'.e
            rw [h1, h2, hso]
          have hM_eq : M = D := Subtype.ext ((M.2.line_eq hM2' hM1 hso.symm).symm.trans
            (D.2.line_eq (refl_left B.o B.w) hsD hso.symm))
          have hvM : v ∈ M.1 := hM_eq ▸ (B.vertInf_spec hPP).1
          exact hM.2 (by rw [hB'_inf]; exact hvM)
      have hheq := parallelThrough_unique hAP' (A'.isLine_diag hAP')
        ⟨S, T, hST, rfl⟩ (refl_left S T) hpar_ST
      have hheq2 := parallelThrough_unique hAP' (A'.isLine_diag hAP')
        (A'.affineLine_spec hAP' (A'.eDiag hAP') Y).1 hS_in hpar_diag
      rw [hheq2, ← hheq]; exact refl_right S T
  have hZ_eq : Z = A'.coordY hAP' T := by
    have hX_T : A'.coordX hAP' T = X := by
      rw [A'.coordX_eq_iff hAP', A'.vertLine_eq_of_mem hAP' hT_mem_vert]
      exact (A'.vertLine_spec hAP' _).2.1
    have hmem := (A'.mem_affineLine_iff hAP' (A'.eDiag hAP') Y T).mp hT_mem_aff
    rw [hX_T] at hmem
    exact hmem.symm
  -- Step 4: `xbar Z ∈ T_line ∩ H`, and `xbar Z =`
  -- `(A.coordChart hAP).symm (A.eDiag hAP, M.puls (φ X) (φ Y))`
  have hZ_xbar_T : xbar Z ∈ T_line.1 := by
    have hT_horiz : T ∈ A'.horizLine hAP' Z.1 := by
      rw [A'.horizLine_eq_setOf_snd hAP']; exact hZ_eq.symm
    by_cases hTZ : T = Z.1
    · rw [show T_line = Z.1.1 from congrArg Subtype.val hTZ]
      exact (hxbar_spec Z).1
    · have hpar := (A'.horizLine_spec hAP' Z.1).2.2
      have hTZ_line : A'.horizLine hAP' Z.1 = line Z.1 T :=
        ((A'.horizLine_spec hAP' Z.1).1.line_eq (A'.horizLine_spec hAP' Z.1).2.1 hT_horiz
          (Ne.symm hTZ)).symm
      rw [hTZ_line] at hpar
      have hTZ' : Z.1.1 ≠ T_line := fun h1 => hTZ (Subtype.ext h1).symm
      obtain ⟨p, ⟨hpZ, hpT⟩, -⟩ := hPP.existsUnique_inter Z.1.1.2 T_line.2
        (fun h1 => hTZ' (Subtype.ext h1))
      have hp_H : p ∈ line B.u B.e := by
        -- `line Z.1 T` is parallel to `line A'.o A'.u` (`dualPencil B.u`),
        -- so `H ∈ line Z.1.1 T_line`
        have h1 : line Z.1.1 T_line = dualPencil p := dualLiner_line_eq hPP hpZ hpT hTZ'
        have h2 : line B'.o B'.u = dualPencil B.u :=
          dualLiner_line_eq hPP (refl_right B.o B.u) (refl_right d B.u) B'.o_ne_u
        by_cases heq : line Z.1 T = line A'.o A'.u
        · have hZ_in : Z.1.1 ∈ line B'.o B'.u := by
            have : Z.1 ∈ line A'.o A'.u := heq ▸ refl_left Z.1 T; exact this
          have hT_in : T_line ∈ line B'.o B'.u := by
            have : T ∈ line A'.o A'.u := heq ▸ refl_right Z.1 T; exact this
          rw [h2] at hZ_in hT_in
          have hpu : p = B.u := (hPP.existsUnique_inter Z.1.1.2 T_line.2
            (fun h3 => hTZ' (Subtype.ext h3))).unique ⟨hpZ, hpT⟩ ⟨hZ_in, hT_in⟩
          exact hpu ▸ refl_left B.u B.e
        · have hdisj : line Z.1 T ∩ line A'.o A'.u = ∅ :=
            ((hAP'.isParallel_iff ⟨Z.1, T, Ne.symm hTZ, rfl⟩
              A'.isLine_horizAxis).mp hpar).resolve_left heq
          have hpu : p ≠ B.u := by
            intro hpu; apply heq
            ext ⟨K, hK⟩; simp only [line_subliner_eq_preimage, Set.mem_preimage]
            change K ∈ line Z.1.1 T_line ↔ K ∈ line B'.o B'.u
            rw [h1, h2, hpu]
          let M : DualPlane P := ⟨line B.u p, ⟨B.u, p, hpu.symm, rfl⟩⟩
          have hM_inf : M ∈ B'.infLine hPP' := by
            by_contra hM
            have hM1 : (⟨M, Set.mem_univ _, hM⟩ : B'.affPlane hPP') ∈ line Z.1 T := by
              change M ∈ line Z.1.1 T_line; rw [h1]; exact refl_right B.u p
            have hM2 : (⟨M, Set.mem_univ _, hM⟩ : B'.affPlane hPP') ∈ line A'.o A'.u := by
              change M ∈ line B'.o B'.u; rw [h2]; exact refl_left B.u p
            have : (⟨M, Set.mem_univ _, hM⟩ : B'.affPlane hPP') ∈ line Z.1 T ∩ line A'.o A'.u :=
              ⟨hM1, hM2⟩
            rw [hdisj] at this; exact this
          rw [hB'_inf] at hM_inf
          have hM_eq : line B.u p = line B.u B.e := by
            have h1' : line B.u v = line B.u B.e :=
              line_eq_of_mem (refl_left B.u B.e) (B.vertInf_spec hPP).2
                (fun h3 => B.u_not_mem_infLine hPP (h3 ▸ refl_right h v))
            rw [← h1']
            exact (line_eq_of_mem (refl_left B.u p) hM_inf
              (fun h3 => B.u_not_mem_infLine hPP (h3 ▸ refl_right h v))).symm
          exact hM_eq ▸ refl_right B.u p
      have hpx : p = xbar Z := hxbar_unique Z hpZ hp_H
      exact hpx ▸ hpT
  -- Step 5: Show `⟨xbar Z, _⟩ ∈ A.affineLine hAP (φfun X) (φfun Y)`,
  -- hence `φ Z = M.puls (φ X) (φ Y)`
  let zbar : B.affPlane hPP := ⟨xbar Z, Set.mem_univ _, hxbar_not_inf Z⟩
  have hzbar_mem : zbar ∈ A.affineLine hAP (φfun X) (φfun Y) := by
    have hpar_aff := (A.affineLine_spec hAP (φfun X) (φfun Y)).2.2
    have hs_in : (⟨s, Set.mem_univ _, hs_not_inf⟩ : B.affPlane hPP) ∈
        A.affineLine hAP (φfun X) (φfun Y) := by
      rw [← hs_eq_fromCoord]; exact (A.affineLine_spec hAP (φfun X) (φfun Y)).2.1
    by_cases hsz : (⟨s, Set.mem_univ _, hs_not_inf⟩ : B.affPlane hPP) = zbar
    · rwa [← hsz]
    · have hslope_eq : A.slopeLine hAP (φfun X) =
          line A.o ⟨xbar X, Set.mem_univ _, hxbar_not_inf X⟩ := by
        unfold AffineBase.slopeLine; rw [hxbar_eq_fromCoord X]
      have hpar_T : IsParallel (line (⟨s, Set.mem_univ _, hs_not_inf⟩ : B.affPlane hPP) zbar)
          (A.slopeLine hAP (φfun X)) := by
        rw [hslope_eq, hAP.isParallel_iff ⟨_, _, hsz, rfl⟩
          ⟨A.o, ⟨xbar X, Set.mem_univ _, hxbar_not_inf X⟩, fun h1 =>
            B.e_not_mem_uo (mem_line_right_of_mem
              ((show B.o = xbar X from congrArg Subtype.val h1) ▸ (hxbar_spec X).2)
              B.u_ne_o), rfl⟩]
        by_cases heq : line (⟨s, Set.mem_univ _, hs_not_inf⟩ : B.affPlane hPP) zbar =
            line A.o ⟨xbar X, Set.mem_univ _, hxbar_not_inf X⟩
        · exact Or.inl heq
        · right
          ext ⟨w, hw⟩
          simp only [Set.mem_inter_iff, line_subliner_eq_preimage, Set.mem_preimage,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hw1 hw2
          have hsz' : s ≠ xbar Z := fun h1 => hsz (Subtype.ext h1)
          have h1 : line s (xbar Z) = T_line.1 :=
            line_eq_of_mem (refl_left s t) hZ_xbar_T hsz'
          have ho_ne : B.o ≠ xbar X := fun h2 =>
            B.e_not_mem_uo (mem_line_right_of_mem (h2 ▸ (hxbar_spec X).2) B.u_ne_o)
          have h2 : line B.o (xbar X) = X.1.1.1 :=
            X.1.1.2.line_eq (hdiag'_mem X).1 (hxbar_spec X).1 ho_ne
          change w ∈ line B.o (xbar X) at hw2
          rw [h1] at hw1; rw [h2] at hw2
          have hne_TX : T_line.1 ≠ X.1.1.1 := by
            intro h3; apply heq
            ext ⟨q, hq⟩; simp only [line_subliner_eq_preimage, Set.mem_preimage]
            change q ∈ line s (xbar Z) ↔ q ∈ line B.o (xbar X)
            rw [h1, h2, h3]
          have hwt := (hPP.existsUnique_inter T_line.2 X.1.1.2 hne_TX).unique ⟨hw1, hw2⟩
            ⟨refl_right s t, htX⟩
          exact hw.2 (hwt ▸ htV)
      have hheq := parallelThrough_unique hAP (A.isLine_slopeLine hAP (φfun X))
        ⟨_, _, hsz, rfl⟩ (refl_left _ _) hpar_T
      have hheq2 := parallelThrough_unique hAP (A.isLine_slopeLine hAP (φfun X))
        (A.affineLine_spec hAP (φfun X) (φfun Y)).1 hs_in hpar_aff
      rw [hheq2, ← hheq]; exact refl_right _ _
  have hmem := (A.fromCoord_mem_affineLine_iff hAP (A.eDiag hAP) (φfun X) (φfun Y) (φfun Z)).mp
    (by rw [hxbar_eq_fromCoord Z]; exact hzbar_mem)
  exact hmem

/-- Definition 34.3.2 (1): A projective plane `P` (4-long) is `Q`-plus for a loop property `Q`
if for every projective base `B` in `P`, the plus loop of `B` has property `Q`. -/
def IsLoopPropPlus (Q : ∀ {R : Type u}, (R → R → R) → R → Prop)
    (P : Type u) [Liner P] (hPP : IsProjectivePlane P) (h4 : IsLong P 4) : Prop :=
  ∀ B : ProjectiveBase P, Q (B.toTernar hPP h4).plus (B.toTernar hPP h4).zero

/-- Definition 34.3.2 (2): A projective plane `P` (4-long) is `Q`-puls for a loop property `Q`
if for every projective base `B` in `P`, the puls loop of `B` has property `Q`. -/
def IsLoopPropPuls (Q : ∀ {R : Type u}, (R → R → R) → R → Prop)
    (P : Type u) [Liner P] (hPP : IsProjectivePlane P) (h4 : IsLong P 4) : Prop :=
  ∀ B : ProjectiveBase P, Q (B.toTernar hPP h4).puls (B.toTernar hPP h4).zero

lemma ProjectiveBase.exists_dualBase_eq (hPP : IsProjectivePlane P)
    (B' : letI := dualLiner hPP; ProjectiveBase (DualPlane P)) :
    ∃ B : ProjectiveBase P, B.dualBase hPP = B' := by
  let := dualLiner hPP
  let hPP' := dualLiner_isProjectivePlane hPP
  let H' : DualPlane P := B'.horizInf hPP'
  let V' : DualPlane P := B'.vertInf hPP'
  have hOE' : B'.o.1 ≠ B'.e.1 := fun h1 => B'.e_ne_o (Subtype.ext h1).symm
  obtain ⟨o, ⟨hoO, hoE⟩, -⟩ := hPP.existsUnique_inter B'.o.2 B'.e.2 hOE'
  have hOV' : B'.o.1 ≠ V'.1 := fun h1 =>
    B'.o_not_mem_infLine hPP' (by
      rw [Subtype.ext h1]; exact refl_right (B'.horizInf hPP') (B'.vertInf hPP'))
  obtain ⟨h, ⟨hhO, hhV⟩, -⟩ := hPP.existsUnique_inter B'.o.2 V'.2 hOV'
  have hHV' : H'.1 ≠ V'.1 := fun h1 => B'.horizInf_ne_vertInf hPP' (Subtype.ext h1)
  obtain ⟨v, ⟨hvH, hvV⟩, -⟩ := hPP.existsUnique_inter H'.2 V'.2 hHV'
  have hHE' : H'.1 ≠ B'.e.1 := fun h1 =>
    B'.e_not_mem_infLine hPP' (by
      rw [← Subtype.ext h1]; exact refl_left (B'.horizInf hPP') (B'.vertInf hPP'))
  obtain ⟨e, ⟨heH, heE⟩, -⟩ := hPP.existsUnique_inter H'.2 B'.e.2 hHE'
  have hOH' : B'.o.1 ≠ H'.1 := fun h1 =>
    B'.o_not_mem_infLine hPP' (by
      rw [Subtype.ext h1]; exact refl_left (B'.horizInf hPP') (B'.vertInf hPP'))
  obtain ⟨u, ⟨huO, huH⟩, -⟩ := hPP.existsUnique_inter B'.o.2 H'.2 hOH'
  -- Key incidences of `B'.u` and `B'.w`:
  -- `u ∈ B'.u`, `e ∈ B'.w`, `h ∈ B'.w`, `d ∈ B'.u`
  have huU : u ∈ B'.u.1 := by
    have hH' := (B'.horizInf_spec hPP').1
    have hline : line B'.o B'.u = dualPencil u := by
      have : H' ∈ line B'.o B'.u := hH'
      have hne : B'.o ≠ H' := fun h1 => B'.horizInf_ne_o hPP' h1.symm
      rw [← line_eq_of_mem (refl_left B'.o B'.u) hH' hne]
      exact dualLiner_line_eq hPP huO huH hne
    have : B'.u ∈ dualPencil u := hline ▸ refl_right B'.o B'.u
    exact this
  have heW : e ∈ B'.w.1 := by
    have hH' := (B'.horizInf_spec hPP').2
    have hne : B'.e ≠ H' := fun h1 =>
      B'.e_not_mem_infLine hPP' (by rw [h1]; exact refl_left (B'.horizInf hPP') (B'.vertInf hPP'))
    have hline : line B'.w B'.e = dualPencil e := by
      rw [← line_eq_of_mem (refl_right B'.w B'.e) hH' hne]
      exact dualLiner_line_eq hPP heE heH hne
    have : B'.w ∈ dualPencil e := hline ▸ refl_left B'.w B'.e
    exact this
  have hhW : h ∈ B'.w.1 := by
    have hV' := (B'.vertInf_spec hPP').1
    have hne : B'.o ≠ V' := fun h1 => B'.vertInf_ne_o hPP' h1.symm
    have hline : line B'.o B'.w = dualPencil h := by
      rw [← line_eq_of_mem (refl_left B'.o B'.w) hV' hne]
      exact dualLiner_line_eq hPP hhO hhV hne
    have : B'.w ∈ dualPencil h := hline ▸ refl_right B'.o B'.w
    exact this
  -- Distinctness facts
  have hov : o ≠ v := fun h1 => by
    have hB'o_inf : B'.o ∈ B'.infLine hPP' := by
      unfold ProjectiveBase.infLine
      rw [dualLiner_line_eq hPP hvH hvV (B'.horizInf_ne_vertInf hPP')]
      exact h1 ▸ hoO
    exact B'.o_not_mem_infLine hPP' hB'o_inf
  have heh : e ≠ h := fun h1 => by
    have hB'e_W : B'.e ∈ line B'.o B'.w := by
      have hV' := (B'.vertInf_spec hPP').1
      have hne : B'.o ≠ V' := fun h2 => B'.vertInf_ne_o hPP' h2.symm
      rw [← line_eq_of_mem (refl_left B'.o B'.w) hV' hne,
        dualLiner_line_eq hPP hhO hhV hne]
      exact h1 ▸ heE
    exact B'.e_not_mem_ow hB'e_W
  have hou : o ≠ u := fun h1 => by
    have hB'e_OU : B'.e ∈ line B'.u B'.o := by
      rw [line_comm]
      have hH' := (B'.horizInf_spec hPP').1
      have hne : B'.o ≠ H' := fun h2 => B'.horizInf_ne_o hPP' h2.symm
      rw [← line_eq_of_mem (refl_left B'.o B'.u) hH' hne,
        dualLiner_line_eq hPP huO huH hne]
      exact h1 ▸ hoE
    exact B'.e_not_mem_uo hB'e_OU
  have hoe : o ≠ e := fun h1 =>
    hou ((hPP.existsUnique_inter B'.o.2 H'.2 hOH').unique ⟨huO, huH⟩ ⟨hoO, h1 ▸ heH⟩).symm
  have hue : u ≠ e := fun h1 => by
    have hB'e_OU : B'.e ∈ line B'.u B'.o := by
      rw [line_comm]
      have hH' := (B'.horizInf_spec hPP').1
      have hne : B'.o ≠ H' := fun h2 => B'.horizInf_ne_o hPP' h2.symm
      rw [← line_eq_of_mem (refl_left B'.o B'.u) hH' hne,
        dualLiner_line_eq hPP huO huH hne]
      exact h1 ▸ heE
    exact B'.e_not_mem_uo hB'e_OU
  have hline_ov_ne_eh : line o v ≠ line e h := fun h1 => by
    have hoW : o ∈ B'.w.1 := by
      rw [B'.w.2.line_eq heW hhW heh |>.symm, ← h1]; exact refl_left o v
    have hB'w_inf : B'.w ∈ line B'.o B'.e := by
      rw [dualLiner_line_eq hPP hoO hoE B'.e_ne_o.symm]; exact hoW
    have hB'e_OW : B'.e ∈ line B'.o B'.w := mem_line_right_of_mem hB'w_inf B'.o_ne_w
    exact B'.e_not_mem_ow hB'e_OW
  obtain ⟨w, ⟨hw_ov, hw_eh⟩, -⟩ :=
    hPP.existsUnique_inter ⟨o, v, hov, rfl⟩ ⟨e, h, heh, rfl⟩ hline_ov_ne_eh
  have how : o ≠ w := fun h1 => by
    have ho_eh : o ∈ line e h := h1 ▸ hw_eh
    have hoW : o ∈ B'.w.1 := (B'.w.2.line_eq heW hhW heh) ▸ ho_eh
    have hB'w_OE : B'.w ∈ line B'.o B'.e := by
      rw [dualLiner_line_eq hPP hoO hoE B'.e_ne_o.symm]; exact hoW
    exact B'.e_not_mem_ow (mem_line_right_of_mem hB'w_OE B'.o_ne_w)
  have hw_not_uo : w ∉ line u o := by
    intro hw
    have hB'o_eq : line u o = B'.o.1 := B'.o.2.line_eq huO hoO hou.symm
    rw [hB'o_eq] at hw
    have hwh : w = h := (hPP.existsUnique_inter B'.o.2 B'.w.2
      (fun h1 => B'.o_ne_w (Subtype.ext h1))).unique
      ⟨hw, (B'.w.2.line_eq heW hhW heh) ▸ hw_eh⟩ ⟨hhO, hhW⟩
    have hh_ov : h ∈ line o v := hwh ▸ hw_ov
    have hhv : h ≠ v := fun h1 => by
      have hvO : v ∈ B'.o.1 := h1 ▸ hhO
      exact B'.o_not_mem_infLine hPP' (by
        unfold ProjectiveBase.infLine
        rw [dualLiner_line_eq hPP hvH hvV (B'.horizInf_ne_vertInf hPP')]; exact hvO)
    have hline_hv : line h v = V'.1 := V'.2.line_eq hhV hvV hhv
    have hoV : o ∈ V'.1 := by
      rw [← hline_hv]
      have h1 : line o v = line h v :=
        (line_eq_of_mem hh_ov (refl_right o v) hhv).symm
      rw [← h1]; exact refl_left o v
    exact B'.o_not_mem_infLine hPP' (by
      have hoh : o = h := (hPP.existsUnique_inter B'.o.2 V'.2 hOV').unique ⟨hoO, hoV⟩ ⟨hhO, hhV⟩
      have hB'e_OW : B'.e ∈ line B'.o B'.w := by
        have hV' := (B'.vertInf_spec hPP').1
        have hne : B'.o ≠ V' := fun h2 => B'.vertInf_ne_o hPP' h2.symm
        rw [← line_eq_of_mem (refl_left B'.o B'.w) hV' hne,
          dualLiner_line_eq hPP hhO hhV hne, ← hoh]
        exact hoE
      exact False.elim (B'.e_not_mem_ow hB'e_OW))
  have he_not_uo : e ∉ line u o := by
    intro he
    have hB'o_eq : line u o = B'.o.1 := B'.o.2.line_eq huO hoO hou.symm
    rw [hB'o_eq] at he
    have heu : e = u := (hPP.existsUnique_inter B'.o.2 H'.2 hOH').unique ⟨he, heH⟩ ⟨huO, huH⟩
    exact hue heu.symm
  have he_not_ow : e ∉ line o w := by
    intro he
    have hline_ow : line o w = line o v := line_eq_of_mem (refl_left o v) hw_ov how
    rw [hline_ow] at he
    have hev : e ≠ v := fun h1 => by
      have hvE : v ∈ B'.e.1 := h1 ▸ heE
      exact B'.e_not_mem_infLine hPP' (by
        unfold ProjectiveBase.infLine
        rw [dualLiner_line_eq hPP hvH hvV (B'.horizInf_ne_vertInf hPP')]; exact hvE)
    have hline_ev : line e v = H'.1 := H'.2.line_eq heH hvH hev
    have hoH : o ∈ H'.1 := by
      rw [← hline_ev]
      have : line o v = line e v := (line_eq_of_mem he (refl_right o v) hev).symm
      rw [← this]; exact refl_left o v
    have hou' : o = u := (hPP.existsUnique_inter B'.o.2 H'.2 hOH').unique ⟨hoO, hoH⟩ ⟨huO, huH⟩
    exact hou hou'
  have he_not_uw : e ∉ line u w := by
    intro he
    have huw : u ≠ w := fun h1 => hw_not_uo (h1 ▸ refl_left u o)
    have hwe : w ≠ e := fun h1 => he_not_ow (h1 ▸ refl_right o w)
    have hu_we : u ∈ line w e := mem_line_left_of_mem he hwe
    have hline_we : line w e = B'.w.1 :=
      B'.w.2.line_eq ((B'.w.2.line_eq heW hhW heh) ▸ hw_eh) heW hwe
    rw [hline_we] at hu_we
    have hB'w_OU : B'.w ∈ line B'.u B'.o := by
      rw [line_comm]
      have hH' := (B'.horizInf_spec hPP').1
      have hne : B'.o ≠ H' := fun h2 => B'.horizInf_ne_o hPP' h2.symm
      rw [← line_eq_of_mem (refl_left B'.o B'.u) hH' hne,
        dualLiner_line_eq hPP huO huH hne]
      exact hu_we
    exact B'.isTriangle.not_mem_line_ab hB'w_OU
  let B : ProjectiveBase P :=
    { u := u, o := o, w := w, e := e
      isTriangle := by
        have hP : IsPlane (flatHull (insert w (line u o))) :=
          isPlane_flatHull_insert ⟨u, o, hou.symm, rfl⟩ hw_not_uo
        have heq : flatHull (insert w (line u o)) = flatHull ({u, o, w} : Set P) := by
          rw [← flatHull_pair u o, flatHull_insert_flatHull]
          congr 1; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hrk : rank (flatHull ({u, o, w} : Set P)) = 3 := heq ▸ hP.2
        rw [rank_flatHull] at hrk; exact hrk
      e_not_mem_uo := he_not_uo
      e_not_mem_ow := he_not_ow
      e_not_mem_uw := he_not_uw }
  -- Now verify `B.dualBase hPP = B'`
  have hB_h : B.horizInf hPP = h := by
    symm; apply B.horizInf_unique hPP
    · rw [B'.o.2.line_eq hoO huO hou]; exact hhO
    · have hwe : w ≠ e := fun h1 => he_not_ow (h1 ▸ refl_right o w)
      rw [B'.w.2.line_eq ((B'.w.2.line_eq heW hhW heh) ▸ hw_eh) heW hwe]; exact hhW
  have hB_v : B.vertInf hPP = v := by
    symm; apply B.vertInf_unique hPP
    · rw [line_eq_of_mem (refl_left o v) hw_ov how]; exact refl_right o v
    · rw [H'.2.line_eq huH heH hue]; exact hvH
  have hB_inf : B.infLine hPP = V'.1 := by
    unfold ProjectiveBase.infLine
    rw [hB_h, hB_v]
    exact V'.2.line_eq hhV hvV (by
      intro h1; have := B.horizInf_ne_vertInf hPP; rw [hB_h, hB_v] at this; exact this h1)
  have hB_d_mem : B.diagInf hPP ∈ B'.u.1 := by
    have hdE : B.diagInf hPP ∈ B'.e.1 := by
      have := (B.diagInf_spec hPP).1; rwa [B'.e.2.line_eq hoE heE hoe] at this
    have hdV : B.diagInf hPP ∈ V'.1 := by
      have := (B.diagInf_spec hPP).2; rwa [hB_inf] at this
    have hV' := (B'.vertInf_spec hPP').2
    have hne : B'.e ≠ V' := fun h1 =>
      B'.e_not_mem_infLine hPP' (by rw [h1]; exact refl_right (B'.horizInf hPP') (B'.vertInf hPP'))
    have hline : line B'.u B'.e = dualPencil (B.diagInf hPP) := by
      rw [← line_eq_of_mem (refl_right B'.u B'.e) hV' hne]
      exact dualLiner_line_eq hPP hdE hdV hne
    have : B'.u ∈ dualPencil (B.diagInf hPP) := hline ▸ refl_left B'.u B'.e
    exact this
  refine ⟨B, ?_⟩
  cases B' with
  | mk U' O' W' E' _ _ _ _ =>
    have hU : (B.dualBase hPP).u = U' :=
      Subtype.ext (U'.2.line_eq hB_d_mem huU (B.diagInf_ne_u hPP))
    have hO : (B.dualBase hPP).o = O' := Subtype.ext (O'.2.line_eq hoO huO hou)
    have hW : (B.dualBase hPP).w = W' := Subtype.ext (by
      change line e (B.horizInf hPP) = W'.1
      rw [hB_h]; exact W'.2.line_eq heW hhW heh)
    have hE : (B.dualBase hPP).e = E' := Subtype.ext (E'.2.line_eq hoE heE hoe)
    cases hU; cases hO; cases hW; cases hE; rfl

/-- Theorem 34.3.3: For any isomorphism-invariant loop property `Q`, a (4-long) projective plane
is `Q`-puls if and only if its dual projective plane is `Q`-plus. -/
theorem isLoopPropPuls_iff_dual_isLoopPropPlus
    (Q : ∀ {R : Type u}, (R → R → R) → R → Prop)
    (hQ_iso : ∀ {R₁ R₂ : Type u} {op₁ : R₁ → R₁ → R₁} {op₂ : R₂ → R₂ → R₂} {e₁ : R₁} {e₂ : R₂}
      (e : R₁ ≃ R₂), e e₁ = e₂ → (∀ x y, e (op₁ x y) = op₂ (e x) (e y)) →
      Q op₁ e₁ → Q op₂ e₂)
    (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :
    letI := dualLiner hPP
    IsLoopPropPuls Q P hPP h4 ↔
      IsLoopPropPlus Q (DualPlane P) (dualLiner_isProjectivePlane hPP)
        (dualLiner_isLong hPP h4) := by
  let := dualLiner hPP
  let hPP' := dualLiner_isProjectivePlane hPP
  let h4' := dualLiner_isLong hPP h4
  constructor
  · intro hPuls B'
    obtain ⟨B, rfl⟩ := ProjectiveBase.exists_dualBase_eq hPP B'
    obtain ⟨φ, hφ0, _, hφop⟩ := B.dualBase_plus_equiv_puls hPP h4
    exact hQ_iso φ.symm (by rw [← hφ0, φ.symm_apply_apply])
      (fun x y => by apply φ.injective; rw [φ.apply_symm_apply,
        hφop, φ.apply_symm_apply, φ.apply_symm_apply])
      (hPuls B)
  · intro hPlus B
    obtain ⟨φ, hφ0, _, hφop⟩ := B.dualBase_plus_equiv_puls hPP h4
    exact hQ_iso φ hφ0 hφop (hPlus (B.dualBase hPP))

end PlusPulsDuality

end Liner
