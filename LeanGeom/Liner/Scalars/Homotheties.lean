import LeanGeom.Liner.Scalars.Portions
import LeanGeom.Liner.Vectors.VectorAddition
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Commutativity of Scalars and Homotheties (§16.7–16.8)

Formalization of Chapter 16, §16.7–16.8 of *Liner Geometry*:
* §16.7: Commutativity of scalar multiplication (Lem 16.7.1, Thm 16.7.2).
* §16.8: Scalars and homotheties (Prop 16.8.1, Thm 16.8.2, Thm 16.8.4, Thm 16.8.5).
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-! ## §16.7. The commutativity of multiplication of scalars -/

private lemma affEquiv_of_concurrent_parallel (hAffSp : IsAffineSpace X)
    {L L' : Set X} (hconc : Concurrent L L') {o x y x' y' : X}
    (ho : o ∈ L ∩ L') (hx : x ∈ L \ L') (hy : y ∈ L \ L')
    (hx' : x' ∈ L' \ L) (hy' : y' ∈ L' \ L)
    (hpar : IsParallel (line x x') (line y y')) :
    AffEquiv o x y o x' y' := by
  obtain ⟨R, ⟨hR, hRdom, hRrng, hoR, hxx'R⟩, _⟩ :=
    existsUnique_lineShear_of_concurrent hAffSp hconc ho hx.1 hx.2 hx'.1 hx'.2
  have hy_dom : y ∈ Prod.fst '' R := hRdom ▸ hy.1
  rcases hy_dom with ⟨⟨y₀, y''⟩, hyy''R, rfl⟩
  have hy''_mem : y'' ∈ L' := hRrng ▸ ⟨(y₀, y''), hyy''R, rfl⟩
  have hxx'_ne : x ≠ x' := fun h => hx.2 (h ▸ hx'.1)
  have hyy'_ne : y₀ ≠ y' := fun h => hy.2 (h ▸ hy'.1)
  have hyy''_ne : y₀ ≠ y'' := fun h => hy.2 (h ▸ hy''_mem)
  rcases hR.1.1 with ⟨d, hd⟩
  have hd_xx' : dirLine x d = line x x' := by
    have h1 := (hd.2 ▸ hxx'R).2.2
    exact (dirLine_isLine x d).line_eq (mem_dirLine x d) (h1 ▸ mem_dirLine x' d) hxx'_ne |>.symm
  have hd_yy'' : dirLine y₀ d = line y₀ y'' := by
    have h1 := (hd.2 ▸ hyy''R).2.2
    exact (dirLine_isLine y₀ d).line_eq (mem_dirLine y₀ d) (h1 ▸ mem_dirLine y'' d) hyy''_ne |>.symm
  have hpar1 : IsParallel (line x x') (line y₀ y'') :=
    hd_xx' ▸ hd_yy'' ▸ dirLine_isParallel x y₀ d
  have hpar2 : IsParallel (line y₀ y'') (line y₀ y') :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
      ⟨y₀, y'', hyy''_ne, rfl⟩ ⟨x, x', hxx'_ne, rfl⟩ ⟨y₀, y', hyy'_ne, rfl⟩
      (isParallel_symm hpar1) hpar
  have hline_eq : line y₀ y'' = line y₀ y' :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line y₀ y'') (isFlat_line y₀ y')
      ⟨y₀, refl_left y₀ y'', refl_left y₀ y'⟩).mp hpar2
  have hy''_eq : y'' = y' := by
    have hconc2 : Concurrent L' (line y₀ y') :=
      Concurrent.of_inter_nonempty_ne hconc.2.1 ⟨y₀, y', hyy'_ne, rfl⟩
        (fun h => hy.2 (h ▸ refl_left y₀ y')) ⟨y', hy'.1, refl_right y₀ y'⟩
    exact hconc2.2.2.unique ⟨hy''_mem, hline_eq ▸ refl_right y₀ y''⟩ ⟨hy'.1, refl_right y₀ y'⟩
  exact ⟨R, ⟨hR.1.isPartialInj hAffSp, hR.1.2.1, hR.1.2.2, InLineAffMonoid.of_lineProj hR.1⟩,
    hoR, hxx'R, hy''_eq ▸ hyy''R⟩

lemma lineShear_isParallel {R : Set (X × X)}
    (hR : IsLineShear R) {a a' b b' : X}
    (haa' : (a, a') ∈ R) (hbb' : (b, b') ∈ R) (ha : a ≠ a') (hb : b ≠ b') :
    IsParallel (line a a') (line b b') := by
  rcases hR.1.1 with ⟨d, hd⟩
  have h1 : dirLine a d = line a a' :=
    (dirLine_isLine a d).line_eq (mem_dirLine a d) ((hd.2 ▸ haa').2.2 ▸ mem_dirLine a' d) ha |>.symm
  have h2 : dirLine b d = line b b' :=
    (dirLine_isLine b d).line_eq (mem_dirLine b d) ((hd.2 ▸ hbb').2.2 ▸ mem_dirLine b' d) hb |>.symm
  exact h1 ▸ h2 ▸ dirLine_isParallel a b d

/-- **Lemma 16.7.1.** Commutativity of two scalars `α, β` is equivalent to the Pappus-type
parallelity condition on concurrent lines. -/
theorem portionMul_comm_iff (hAffSp : IsAffineSpace X) {α β : Set (X × X × X)}
    (hα : IsScalar α) (hβ : IsScalar β) :
    portionMul α β = portionMul β α ↔
      ∀ (L L' : Set X), Concurrent L L' →
        ∀ (o a b c a' b' c' : X),
          o ∈ L ∩ L' → a ∈ L \ L' → b ∈ L \ L' → c ∈ L \ L' →
          a' ∈ L' \ L → b' ∈ L' \ L → c' ∈ L' \ L →
          (o, b, a) ∈ α → (o, c, b) ∈ β →
          IsParallel (line a b') (line a' b) → IsParallel (line b c') (line b' c) →
          IsParallel (line a c') (line a' c) := by
  constructor
  · intro hcomm L L' hconc o a b c a' b' c' ho ha hb hc ha' hb' hc' hoba hocb hab hbc
    have heq1 : AffEquiv o b a o a' b' :=
      affEquiv_of_concurrent_parallel hAffSp hconc ho hb ha ha' hb'
        (by rw [line_comm b a']; exact isParallel_symm hab)
    have heq2 : AffEquiv o c b o b' c' :=
      affEquiv_of_concurrent_parallel hAffSp hconc ho hc hb hb' hc'
        (by rw [line_comm c b']; exact isParallel_symm hbc)
    have hoba_t : IsLineTriple o b a := hα.isPortion.isLineTriple_of_mem hoba
    have hocb_t : IsLineTriple o c b := hβ.isPortion.isLineTriple_of_mem hocb
    have hoa'b' : (o, a', b') ∈ α := by
      rw [← hα.isPortion.portion_eq_of_mem hAffSp hoba]
      exact ⟨heq1.isLineTriple_right hoba_t, heq1.symm hAffSp⟩
    have hob'c' : (o, b', c') ∈ β := by
      rw [← hβ.isPortion.portion_eq_of_mem hAffSp hocb]
      exact ⟨heq2.isLineTriple_right hocb_t, heq2.symm hAffSp⟩
    have hmul1 : portionMul α β = portion o a' c' :=
      portionMul_eq_portion hAffSp hα.isPortion hβ.isPortion (Or.inl hα) hoa'b' hob'c'
    have hmul2 : portionMul β α = portion o c a :=
      portionMul_eq_portion hAffSp hβ.isPortion hα.isPortion (Or.inl hβ) hocb hoba
    have hoca_eq : portion o c a = portion o a' c' := hmul2.symm.trans (hcomm.symm.trans hmul1)
    have hDes_oca : IsDesarguesianTriple o c a :=
      (hmul2 ▸ hβ.mul hAffSp hα).isDesarguesianTriple_of_mem hAffSp
        (mem_portion_self hAffSp ⟨hoba_t.1,
          (line_eq_of_mem (refl_left o a) hoba_t.2 hocb_t.1) ▸ hocb_t.2⟩)
    have hline_oa : line o a = L := hconc.1.line_eq ho.1 ha.1 (fun h => ha.2 (h ▸ ho.2))
    have hline_oc' : line o c' = L' := hconc.2.1.line_eq ho.2 hc'.1 (fun h => hc'.2 (h ▸ ho.1))
    obtain ⟨R, ⟨hR, hRdom, hRrng, hoR, hac'R⟩, _⟩ :=
      existsUnique_lineShear_of_concurrent hAffSp hconc ho ha.1 ha.2 hc'.1 hc'.2
    have hc_dom : c ∈ Prod.fst '' R := hRdom ▸ hc.1
    rcases hc_dom with ⟨⟨c₀, a''⟩, hca''R, rfl⟩
    have ha''_mem : a'' ∈ line o c' := hline_oc' ▸ hRrng ▸ ⟨(c₀, a''), hca''R, rfl⟩
    have hRaff : IsLineAffinity R :=
      ⟨hR.1.isPartialInj hAffSp, hR.1.2.1, hR.1.2.2, InLineAffMonoid.of_lineProj hR.1⟩
    obtain ⟨y₀, _, huniq⟩ := hDes_oca.2 o c' (fun h => hc'.2 (h ▸ ho.1))
    have h1 : a'' = y₀ := huniq a'' ⟨ha''_mem, AffEquiv.symm hAffSp ⟨R, hRaff, hoR, hca''R, hac'R⟩⟩
    have h2 : a' = y₀ := by
      have hm : (o, a', c') ∈ portion o c₀ a := hoca_eq ▸ mem_portion_self hAffSp
        (heq2.isLineTriple_right hocb_t |> fun ht => ⟨ht.1,
          (line_eq_of_mem (refl_left o c') ht.2 (heq1.isLineTriple_right hoba_t).1) ▸
            (heq1.isLineTriple_right hoba_t).2⟩)
      exact huniq a' ⟨hm.1.2, hm.2⟩
    have ha''_eq : a'' = a' := h1.trans h2.symm
    have hac'_ne : a ≠ c' := fun h => ha.2 (h ▸ hc'.1)
    have hca'_ne : c₀ ≠ a' := fun h => hc.2 (h ▸ ha'.1)
    rw [line_comm a' c₀]
    exact lineShear_isParallel hR hac'R (ha''_eq ▸ hca''R) hac'_ne hca'_ne
  · intro hcond
    by_cases hα0 : α = zeroScalar X
    · rw [hα0, (portionMul_zero_and_zero_mul hAffSp hβ.isPortion).2,
        (portionMul_zero_and_zero_mul hAffSp hβ.isPortion).1]
    · by_cases hβ0 : β = zeroScalar X
      · rw [hβ0, (portionMul_zero_and_zero_mul hAffSp hα.isPortion).1,
          (portionMul_zero_and_zero_mul hAffSp hα.isPortion).2]
      · obtain ⟨o, a, hoa⟩ := hAffSp.exists_two_ne
        have ⟨_, hspecα⟩ := scalarPairMul_spec hα o a
        rcases hspecα with ⟨heq, _⟩ | hoba
        · exact absurd heq hoa
        · set b := (scalarPairMul hα (o, a)).2
          have hob : o ≠ b := fun h => hα0 (by
            rw [← hα.isPortion.portion_eq_of_mem hAffSp hoba]
            exact (portion_eq_zeroScalar_iff hAffSp
              (hα.isPortion.isLineTriple_of_mem hoba)).mpr h.symm)
          have ⟨_, hspecβ⟩ := scalarPairMul_spec hβ o b
          rcases hspecβ with ⟨heq, _⟩ | hocb
          · exact absurd heq hob
          · set c := (scalarPairMul hβ (o, b)).2
            have hoc : o ≠ c := fun h => hβ0 (by
              rw [← hβ.isPortion.portion_eq_of_mem hAffSp hocb]
              exact (portion_eq_zeroScalar_iff hAffSp
                (hβ.isPortion.isLineTriple_of_mem hocb)).mpr h.symm)
            obtain ⟨L₀, hL₀, _, x₀, _, hx₀⟩ :=
              exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hAffSp.three_le_rank
            have ⟨a', ha'⟩ : ∃ a' : X, a' ∉ line o a := by
              by_cases hsub : line o a = L₀
              · exact ⟨x₀, hsub ▸ hx₀⟩
              · obtain ⟨y, _, hy⟩ := hL₀.exists_mem_not_mem_of_ne ⟨o, a, hoa, rfl⟩ (Ne.symm hsub)
                exact ⟨y, hy⟩
            have hoa' : o ≠ a' := fun h => ha' (h ▸ refl_left o a)
            set L := line o a
            set L' := line o a'
            have hconc : Concurrent L L' :=
              Concurrent.of_inter_nonempty_ne ⟨o, a, hoa, rfl⟩ ⟨o, a', hoa', rfl⟩
                (fun h => ha' (h ▸ refl_right o a')) ⟨o, refl_left o a, refl_left o a'⟩
            have ho : o ∈ L ∩ L' := ⟨refl_left o a, refl_left o a'⟩
            have haL : a ∈ L \ L' :=
              ⟨refl_right o a, fun hm => hoa (hconc.2.2.unique ⟨refl_right o a, hm⟩ ho).symm⟩
            have hbL : b ∈ L \ L' :=
              ⟨(hα.isPortion.isLineTriple_of_mem hoba).2,
                fun hm => hob (hconc.2.2.unique
                  ⟨(hα.isPortion.isLineTriple_of_mem hoba).2, hm⟩ ho).symm⟩
            have hc_mem_L : c ∈ L := by
              change c ∈ line o a
              rw [← line_eq_of_mem (refl_left o a) hbL.1 hob]
              exact (hβ.isPortion.isLineTriple_of_mem hocb).2
            have hcL : c ∈ L \ L' :=
              ⟨hc_mem_L, fun hm => hoc (hconc.2.2.unique ⟨hc_mem_L, hm⟩ ho).symm⟩
            have ha'L' : a' ∈ L' \ L := ⟨refl_right o a', ha'⟩
            obtain ⟨R₁, ⟨hR₁, hR₁dom, hR₁rng, hoR₁, hba'R₁⟩, _⟩ :=
              existsUnique_lineShear_of_concurrent hAffSp hconc ho hbL.1 hbL.2 ha'L'.1 ha'L'.2
            have ha_dom : a ∈ Prod.fst '' R₁ := hR₁dom ▸ haL.1
            rcases ha_dom with ⟨⟨a₀, b'⟩, hab'R₁, rfl⟩
            have hb'L' : b' ∈ L' \ L := by
              have hm : b' ∈ L' := hR₁rng ▸ ⟨(a₀, b'), hab'R₁, rfl⟩
              refine ⟨hm, fun hmL => hoa ?_⟩
              have hb'o : b' = o := hconc.2.2.unique ⟨hmL, hm⟩ ho
              exact (hR₁.1.isPartialInj hAffSp).2 o a₀ o hoR₁ (hb'o ▸ hab'R₁)
            obtain ⟨R₂, ⟨hR₂, hR₂dom, hR₂rng, hoR₂, hcb'R₂⟩, _⟩ :=
              existsUnique_lineShear_of_concurrent hAffSp hconc ho hcL.1 hcL.2 hb'L'.1 hb'L'.2
            have hb_dom : b ∈ Prod.fst '' R₂ := hR₂dom ▸ hbL.1
            rcases hb_dom with ⟨⟨b₀, c'⟩, hbc'R₂, rfl⟩
            have hc'L' : c' ∈ L' \ L := by
              have hm : c' ∈ L' := hR₂rng ▸ ⟨(b, c'), hbc'R₂, rfl⟩
              refine ⟨hm, fun hmL => hob ?_⟩
              have hc'o : c' = o := hconc.2.2.unique ⟨hmL, hm⟩ ho
              exact (hR₂.1.isPartialInj hAffSp).2 o b o hoR₂ (hc'o ▸ hbc'R₂)
            have hab_par : IsParallel (line a₀ b') (line a' b) := by
              rw [line_comm a' b]
              exact lineShear_isParallel hR₁ hab'R₁ hba'R₁
                (fun h => haL.2 (h ▸ hb'L'.1)) (fun h => hbL.2 (h ▸ ha'L'.1))
            have hbc_par : IsParallel (line b c') (line b' c) := by
              rw [line_comm b' c]
              exact lineShear_isParallel hR₂ hbc'R₂ hcb'R₂
                (fun h => hbL.2 (h ▸ hc'L'.1)) (fun h => hcL.2 (h ▸ hb'L'.1))
            have hac_par : IsParallel (line a₀ c') (line a' c) :=
              hcond L L' hconc o a₀ b c a' b' c' ho haL hbL hcL ha'L' hb'L' hc'L'
                hoba hocb hab_par hbc_par
            have heq1 : AffEquiv o b a₀ o a' b' :=
              affEquiv_of_concurrent_parallel hAffSp hconc ho hbL haL ha'L' hb'L'
                (by rw [line_comm b a']; exact isParallel_symm hab_par)
            have heq2 : AffEquiv o c b o b' c' :=
              affEquiv_of_concurrent_parallel hAffSp hconc ho hcL hbL hb'L' hc'L'
                (by rw [line_comm c b']; exact isParallel_symm hbc_par)
            have heq3 : AffEquiv o c a₀ o a' c' :=
              affEquiv_of_concurrent_parallel hAffSp hconc ho hcL haL ha'L' hc'L'
                (by rw [line_comm c a']; exact isParallel_symm hac_par)
            have hoa'b' : (o, a', b') ∈ α := by
              rw [← hα.isPortion.portion_eq_of_mem hAffSp hoba]
              exact ⟨heq1.isLineTriple_right (hα.isPortion.isLineTriple_of_mem hoba),
                heq1.symm hAffSp⟩
            have hob'c' : (o, b', c') ∈ β := by
              rw [← hβ.isPortion.portion_eq_of_mem hAffSp hocb]
              exact ⟨heq2.isLineTriple_right (hβ.isPortion.isLineTriple_of_mem hocb),
                heq2.symm hAffSp⟩
            have hoca_t : IsLineTriple o c a₀ := ⟨hoa, hc_mem_L⟩
            have hoa'c'_t : IsLineTriple o a' c' := heq3.isLineTriple_right hoca_t
            rw [portionMul_eq_portion hAffSp hα.isPortion hβ.isPortion (Or.inl hα) hoa'b' hob'c',
              portionMul_eq_portion hAffSp hβ.isPortion hα.isPortion (Or.inl hβ) hocb hoba]
            exact (portion_eq_portion_iff hAffSp hoa'c'_t hoca_t).mpr (heq3.symm hAffSp)

/-- **Theorem 16.7.2.** The multiplicative monoid of scalars is commutative iff the Pappus-type
parallelity condition holds for all Desarguesian triples `oba, ocb`. -/
theorem scalarMul_comm_iff (hAffSp : IsAffineSpace X) :
    (∀ α β : Set (X × X × X), IsScalar α → IsScalar β → portionMul α β = portionMul β α) ↔
      ∀ (L L' : Set X), Concurrent L L' →
        ∀ (o a b c a' b' c' : X),
          o ∈ L ∩ L' → a ∈ L \ L' → b ∈ L \ L' → c ∈ L \ L' →
          a' ∈ L' \ L → b' ∈ L' \ L → c' ∈ L' \ L →
          IsParallel (line a' b) (line a b') → IsParallel (line b c') (line b' c) →
          IsDesarguesianTriple o b a → IsDesarguesianTriple o c b →
          IsParallel (line a c') (line a' c) := by
  constructor
  · intro hcomm L L' hconc o a b c a' b' c' ho ha hb hc ha' hb' hc' hab hbc hDes1 hDes2
    exact (portionMul_comm_iff hAffSp ⟨o, b, a, hDes1, rfl⟩ ⟨o, c, b, hDes2, rfl⟩).mp
      (hcomm _ _ ⟨o, b, a, hDes1, rfl⟩ ⟨o, c, b, hDes2, rfl⟩)
      L L' hconc o a b c a' b' c' ho ha hb hc ha' hb' hc'
      (mem_portion_self hAffSp hDes1.1) (mem_portion_self hAffSp hDes2.1)
      (isParallel_symm hab) hbc
  · intro hcond α β hα hβ
    rw [portionMul_comm_iff hAffSp hα hβ]
    intro L L' hconc o a b c a' b' c' ho ha hb hc ha' hb' hc' hoba hocb hab hbc
    exact hcond L L' hconc o a b c a' b' c' ho ha hb hc ha' hb' hc'
      (isParallel_symm hab) hbc
      (hα.isDesarguesianTriple_of_mem hAffSp hoba)
      (hβ.isDesarguesianTriple_of_mem hAffSp hocb)

/-! ## §16.8. Scalars and homotheties in affine spaces -/

/-- The underlying function `s_o : X → X` associated with a scalar `s` and a center `o`. -/
noncomputable def scalarHomothetyFun {s : Set (X × X × X)} (hs : IsScalar s) (o x : X) : X :=
  (scalarPairMul hs (o, x)).2

lemma scalarHomothetyFun_self (hAffSp : IsAffineSpace X) {s : Set (X × X × X)} (hs : IsScalar s)
    (o : X) : scalarHomothetyFun hs o o = o := by
  unfold scalarHomothetyFun
  rw [scalarPairMul_self hAffSp hs o]

lemma scalarHomothetyFun_eq_of_mem (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}
    (hs : IsScalar s) {o y x : X} (hmem : (o = y ∧ o = x) ∨ (o, y, x) ∈ s) :
    scalarHomothetyFun hs o x = y := by
  unfold scalarHomothetyFun
  rw [scalarPairMul_eq_of_mem hAffSp hs hmem]

lemma scalarHomothetyFun_mem {s : Set (X × X × X)} (hs : IsScalar s) {o x : X} (hox : o ≠ x) :
    (o, scalarHomothetyFun hs o x, x) ∈ s := by
  have ⟨_, h2⟩ := scalarPairMul_spec hs o x
  rcases h2 with ⟨heq, _⟩ | hmem
  · exact absurd heq hox
  · exact hmem

lemma scalarHomothetyFun_mul (hAffSp : IsAffineSpace X) {s t : Set (X × X × X)}
    (hs : IsScalar s) (ht : IsScalar t) (o x : X) :
    scalarHomothetyFun hs o (scalarHomothetyFun ht o x) =
      scalarHomothetyFun (hs.mul hAffSp ht) o x := by
  unfold scalarHomothetyFun
  have h1 := (scalarPairMul_spec ht o x).1
  have hpair : (o, (scalarPairMul ht (o, x)).2) = scalarPairMul ht (o, x) :=
    Prod.ext h1.symm rfl
  rw [hpair, scalarPairMul_mul hAffSp hs ht o x]

lemma scalarHomothetyFun_one (hAffSp : IsAffineSpace X) (o x : X) :
    scalarHomothetyFun (oneScalar_isScalar hAffSp) o x = x := by
  unfold scalarHomothetyFun
  rw [oneScalar_scalarPairMul hAffSp o x]

private lemma scalarHomothetyFun_congr {s t : Set (X × X × X)}
    (hs : IsScalar s) (ht : IsScalar t) (heq : s = t) (o x : X) :
    scalarHomothetyFun hs o x = scalarHomothetyFun ht o x := by
  subst heq; rfl

private lemma scalarHomothetyFun_inv_left (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}
    (hs : IsScalar s) (hs0 : s ≠ zeroScalar X) (o x : X) :
    scalarHomothetyFun (hs.inv hAffSp hs0).1 o (scalarHomothetyFun hs o x) = x := by
  rw [scalarHomothetyFun_mul hAffSp (hs.inv hAffSp hs0).1 hs o x]
  have hmul : portionMul (portionInv s) s = oneScalar X := (portionMul_inv_self hAffSp hs hs0).2
  rw [scalarHomothetyFun_congr _ (oneScalar_isScalar hAffSp) hmul o x,
    scalarHomothetyFun_one hAffSp o x]

private lemma scalarHomothetyFun_inv_right (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}
    (hs : IsScalar s) (hs0 : s ≠ zeroScalar X) (o x : X) :
    scalarHomothetyFun hs o (scalarHomothetyFun (hs.inv hAffSp hs0).1 o x) = x := by
  rw [scalarHomothetyFun_mul hAffSp hs (hs.inv hAffSp hs0).1 o x]
  have hmul : portionMul s (portionInv s) = oneScalar X := (portionMul_inv_self hAffSp hs hs0).1
  rw [scalarHomothetyFun_congr _ (oneScalar_isScalar hAffSp) hmul o x,
    scalarHomothetyFun_one hAffSp o x]

private lemma scalarHomothetyFun_isParallel (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}
    (hs : IsScalar s) (hs0 : s ≠ zeroScalar X) (o : X) {x x' : X} (hxx' : x ≠ x') :
    IsParallel (line (scalarHomothetyFun hs o x) (scalarHomothetyFun hs o x')) (line x x') := by
  set y := scalarHomothetyFun hs o x
  set y' := scalarHomothetyFun hs o x'
  have hinj : Function.Injective (scalarHomothetyFun hs o) :=
    Function.LeftInverse.injective (scalarHomothetyFun_inv_left hAffSp hs hs0 o)
  have hyy' : y ≠ y' := fun h => hxx' (hinj h)
  by_cases hxo : x = o
  · subst hxo
    have hyo : y = x := scalarHomothetyFun_self hAffSp hs x
    have hmem : (x, y', x') ∈ s := scalarHomothetyFun_mem hs hxx'
    have hline : line y y' = line x x' := by
      rw [hyo]
      exact line_eq_of_mem (refl_left x x') (hs.isPortion.isLineTriple_of_mem hmem).2 (hyo ▸ hyy')
    rw [hline]
    exact isParallel_refl (line x x')
  · by_cases hx'o : x' = o
    · subst hx'o
      have hy'o : y' = x' := scalarHomothetyFun_self hAffSp hs x'
      have hmem : (x', y, x) ∈ s := scalarHomothetyFun_mem hs hxx'.symm
      have hline : line y y' = line x x' := by
        rw [hy'o, line_comm y x', line_comm x x']
        exact line_eq_of_mem (refl_left x' x) (hs.isPortion.isLineTriple_of_mem hmem).2
          (hy'o ▸ hyy').symm
      rw [hline]
      exact isParallel_refl (line x x')
    · by_cases ho_mem : o ∈ line x x'
      · have hox : line o x = line x x' :=
          line_eq_of_mem ho_mem (refl_left x x') (Ne.symm hxo)
        have hox' : line o x' = line x x' :=
          line_eq_of_mem ho_mem (refl_right x x') (Ne.symm hx'o)
        have hy_mem : y ∈ line x x' :=
          hox ▸ (hs.isPortion.isLineTriple_of_mem (scalarHomothetyFun_mem hs (Ne.symm hxo))).2
        have hy'_mem : y' ∈ line x x' :=
          hox' ▸ (hs.isPortion.isLineTriple_of_mem (scalarHomothetyFun_mem hs (Ne.symm hx'o))).2
        rw [line_eq_of_mem hy_mem hy'_mem hyy']
        exact isParallel_refl (line x x')
      · have hconc : Concurrent (line o x) (line o x') :=
          Concurrent.of_inter_nonempty_ne ⟨o, x, Ne.symm hxo, rfl⟩ ⟨o, x', Ne.symm hx'o, rfl⟩
            (fun h => ho_mem (mem_line_left_of_mem (h ▸ refl_right o x) hxx'.symm |>
              fun hm => line_comm x' x ▸ hm))
            ⟨o, refl_left o x, refl_left o x'⟩
        have hx_not : x ∉ line o x' := fun hm =>
          ho_mem (line_eq_of_mem hm (refl_right o x') hxx' ▸ refl_left o x')
        have hx'_not : x' ∉ line o x := fun hm =>
          ho_mem (line_eq_of_mem (refl_right o x) hm hxx' ▸ refl_left o x)
        obtain ⟨R, ⟨hR, hRdom, hRrng, hoR, hxx'R⟩, _⟩ :=
          existsUnique_lineShear_of_concurrent hAffSp hconc ⟨refl_left o x, refl_left o x'⟩
            (refl_right o x) hx_not (refl_right o x') hx'_not
        have hmem_x : (o, y, x) ∈ s := scalarHomothetyFun_mem hs (Ne.symm hxo)
        have hmem_x' : (o, y', x') ∈ s := scalarHomothetyFun_mem hs (Ne.symm hx'o)
        have hy_dom : y ∈ Prod.fst '' R :=
          hRdom ▸ (hs.isPortion.isLineTriple_of_mem hmem_x).2
        rcases hy_dom with ⟨⟨y₀, y''⟩, hyy''R, rfl⟩
        have hy''_mem : y'' ∈ line o x' := hRrng ▸ ⟨(y, y''), hyy''R, rfl⟩
        have hRaff : IsLineAffinity R :=
          ⟨hR.1.isPartialInj hAffSp, hR.1.2.1, hR.1.2.2, InLineAffMonoid.of_lineProj hR.1⟩
        have hDes := hs.isDesarguesianTriple_of_mem hAffSp hmem_x
        obtain ⟨v₀, _, huniq⟩ := hDes.2 o x' (Ne.symm hx'o)
        have h1 : y'' = v₀ :=
          huniq y'' ⟨hy''_mem, AffEquiv.symm hAffSp ⟨R, hRaff, hoR, hyy''R, hxx'R⟩⟩
        have h2 : y' = v₀ :=
          huniq y' ⟨(hs.isPortion.isLineTriple_of_mem hmem_x').2,
            hs.isPortion.affEquiv_of_mem_mem hAffSp hmem_x' hmem_x⟩
        have hy''_eq : y'' = y' := h1.trans h2.symm
        exact lineShear_isParallel hR (hy''_eq ▸ hyy''R) hxx'R hyy' hxx'

private lemma scalarHomothetyFun_map_L (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}
    (hs : IsScalar s) (hs0 : s ≠ zeroScalar X) (o : X) {x y z : X} (h : Liner.L x y z) :
    Liner.L (scalarHomothetyFun hs o x)
    (scalarHomothetyFun hs o y) (scalarHomothetyFun hs o z) := by
  by_cases hxz : x = z
  · subst hxz
    have hyx : y = x := (Liner.identity h).symm
    subst hyx
    exact refl_left _ _
  · by_cases hxy : x = y
    · subst hxy; exact refl_left _ _
    · have hline : line x y = line x z := line_eq_of_mem (refl_left x z) h hxy
      have hpar1 := scalarHomothetyFun_isParallel hAffSp hs hs0 o hxy
      have hpar2 := scalarHomothetyFun_isParallel hAffSp hs hs0 o hxz
      have hinj : Function.Injective (scalarHomothetyFun hs o) :=
        Function.LeftInverse.injective (scalarHomothetyFun_inv_left hAffSp hs hs0 o)
      have hpar3 : IsParallel
          (line (scalarHomothetyFun hs o x) (scalarHomothetyFun hs o y))
          (line (scalarHomothetyFun hs o x) (scalarHomothetyFun hs o z)) :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          ⟨_, _, fun e => hxy (hinj e), rfl⟩ ⟨x, z, hxz, rfl⟩
          ⟨_, _, fun e => hxz (hinj e), rfl⟩ (hline ▸ hpar1) (isParallel_symm hpar2)
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
        ⟨scalarHomothetyFun hs o x, refl_left _ _, refl_left _ _⟩).mp hpar3
      change scalarHomothetyFun hs o y ∈
        line (scalarHomothetyFun hs o x) (scalarHomothetyFun hs o z)
      rw [← heq]
      exact refl_right (scalarHomothetyFun hs o x) (scalarHomothetyFun hs o y)

/-- **Proposition 16.8.1.** The homothety `s_o : LinerEquiv X X` induced by a nonzero scalar `s`
and a center `o`. -/
noncomputable def scalarHomothety (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}
    (hs : IsScalar s) (hs0 : s ≠ zeroScalar X) (o : X) : LinerEquiv X X where
  toFun := scalarHomothetyFun hs o
  invFun := scalarHomothetyFun (hs.inv hAffSp hs0).1 o
  left_inv := scalarHomothetyFun_inv_left hAffSp hs hs0 o
  right_inv := scalarHomothetyFun_inv_right hAffSp hs hs0 o
  map_L_iff := by
    intro x y z
    constructor
    · intro h
      have h' := scalarHomothetyFun_map_L hAffSp (hs.inv hAffSp hs0).1 (hs.inv hAffSp hs0).2 o h
      rwa [scalarHomothetyFun_inv_left hAffSp hs hs0 o,
        scalarHomothetyFun_inv_left hAffSp hs hs0 o,
        scalarHomothetyFun_inv_left hAffSp hs hs0 o] at h'
    · exact scalarHomothetyFun_map_L hAffSp hs hs0 o

/-- **Proposition 16.8.1.** `scalarHomothety hAffSp hs hs0 o` is a homothety fixing `o`. -/
theorem scalarHomothety_isHomothety (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}
    (hs : IsScalar s) (hs0 : s ≠ zeroScalar X) (o : X) :
    IsHomothety (scalarHomothety hAffSp hs hs0 o) ∧ scalarHomothety hAffSp hs hs0 o o = o := by
  have hdil : IsDilation (scalarHomothety hAffSp hs hs0 o) := by
    intro L hL
    rcases hL with ⟨x, x', hxx', rfl⟩
    rw [LinerEquiv.image_line]
    exact scalarHomothetyFun_isParallel hAffSp hs hs0 o hxx'
  have hfix : scalarHomothety hAffSp hs hs0 o o = o := scalarHomothetyFun_self hAffSp hs o
  refine ⟨⟨hdil, ?_⟩, hfix⟩
  by_cases h1 : scalarHomothety hAffSp hs hs0 o = 1
  · exact Or.inl h1
  · right
    refine ⟨o, hfix, fun y hy => ?_⟩
    exact hdil.fixSet_subsingleton_of_ne_one hAffSp.three_le_rank h1 hy hfix

/-- The subtype of nonzero scalars `ℝ_X*`. -/
abbrev NonzeroScalar (X : Type u) [Liner X] :=
  {s : Set (X × X × X) // IsScalar s ∧ s ≠ zeroScalar X}

/-- Group structure on nonzero scalars `ℝ_X*` (Theorem 16.6.3 / Remark 16.6.4). -/
@[instance_reducible]
noncomputable def nonzeroScalarGroup (hAffSp : IsAffineSpace X) : Group (NonzeroScalar X) where
  mul a b := ⟨portionMul a.1 b.1, a.2.1.mul hAffSp b.2.1, fun h0 => by
    have h1 := portionMul_assoc_left hAffSp (a.2.1.inv hAffSp a.2.2).1 a.2.1 b.2.1.isPortion
    rw [(portionMul_inv_self hAffSp a.2.1 a.2.2).2,
      (portionMul_one_and_one_mul hAffSp b.2.1.isPortion).2,
      h0, portionMul_zeroScalar] at h1
    exact b.2.2 h1⟩
  mul_assoc a b c := Subtype.ext (portionMul_assoc_left hAffSp a.2.1 b.2.1 c.2.1.isPortion)
  one := ⟨oneScalar X, oneScalar_isScalar hAffSp, (zeroScalar_ne_oneScalar hAffSp).symm⟩
  one_mul a := Subtype.ext (portionMul_one_and_one_mul hAffSp a.2.1.isPortion).2
  mul_one a := Subtype.ext (portionMul_one_and_one_mul hAffSp a.2.1.isPortion).1
  inv a := ⟨portionInv a.1, a.2.1.inv hAffSp a.2.2⟩
  inv_mul_cancel a := Subtype.ext (portionMul_inv_self hAffSp a.2.1 a.2.2).2

/-- **Theorem 16.8.2 (1).** The map `s ↦ s_o` is an injective group homomorphism
`ℝ_X* → Dil_o(X)`. -/
noncomputable def scalarHomothetyHom (hAffSp : IsAffineSpace X) (o : X) :
    letI := nonzeroScalarGroup hAffSp
    NonzeroScalar X →* dilPointSubgroup hAffSp.isProaffine hAffSp.isRegular o := by
  letI := nonzeroScalarGroup hAffSp
  refine ⟨⟨fun s => ⟨scalarHomothety hAffSp s.2.1 s.2.2 o,
    (scalarHomothety_isHomothety hAffSp s.2.1 s.2.2 o).1.isDilation,
    (scalarHomothety_isHomothety hAffSp s.2.1 s.2.2 o).2⟩, ?_⟩, ?_⟩
  · apply Subtype.ext
    apply LinerEquiv.ext
    intro x
    exact scalarHomothetyFun_one hAffSp o x
  · intro a b
    apply Subtype.ext
    apply LinerEquiv.ext
    intro x
    exact (scalarHomothetyFun_mul hAffSp a.2.1 b.2.1 o x).symm

theorem scalarHomothetyHom_injective (hAffSp : IsAffineSpace X) (o : X) :
    Function.Injective (scalarHomothetyHom hAffSp o) := by
  intro a b hab
  obtain ⟨x, hx⟩ : ∃ x : X, o ≠ x := by
    obtain ⟨u, v, huv⟩ := hAffSp.exists_two_ne
    by_cases h : o = u
    · exact ⟨v, h ▸ huv⟩
    · exact ⟨u, h⟩
  have heval : scalarHomothetyFun a.2.1 o x = scalarHomothetyFun b.2.1 o x :=
    congr_arg (fun H => H.1 x) hab
  have hma : (o, scalarHomothetyFun a.2.1 o x, x) ∈ a.1 := scalarHomothetyFun_mem a.2.1 hx
  have hmb : (o, scalarHomothetyFun b.2.1 o x, x) ∈ b.1 := scalarHomothetyFun_mem b.2.1 hx
  rw [← heval] at hmb
  apply Subtype.ext
  rw [← a.2.1.isPortion.portion_eq_of_mem hAffSp hma, b.2.1.isPortion.portion_eq_of_mem hAffSp hmb]

private lemma relComp_funGraph_foldr_lineShear (hAffSp : IsAffineSpace X)
    {H : LinerEquiv X X} (hH : IsHomothety H) {o : X} (hHo : H o = o)
    (l : List (Set (X × X))) (hl : ∀ R ∈ l, IsLineShear R ∧ (o, o) ∈ R) :
    relComp (funGraph H) (l.foldr relComp (idRel Set.univ)) =
      relComp (l.foldr relComp (idRel Set.univ)) (funGraph H) := by
  induction l with
  | nil =>
    simp only [List.foldr_nil, relComp_idRel_univ_left, relComp_idRel_univ_right]
  | cons R tl ih =>
    simp only [List.foldr_cons]
    have hR := hl R List.mem_cons_self
    have htl := ih (fun S hS => hl S (List.mem_cons_of_mem R hS))
    rw [← relComp_assoc, hH.comm_lineShear hAffSp hHo hR.1 hR.2, relComp_assoc, htl,
      ← relComp_assoc]

/-- **Theorem 16.8.2 (2).** In a Thalesian affine space, `s ↦ s_o` is surjective onto `Dil_o(X)`,
hence a group isomorphism `ℝ_X* ≃* Dil_o(X)`. -/
theorem scalarHomothetyHom_surjective (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) (o : X) :
    Function.Surjective (scalarHomothetyHom hAffSp o) := by
  rintro ⟨H, hHdil, hHo⟩
  have hHhom : IsHomothety H := by
    refine ⟨hHdil, ?_⟩
    by_cases h1 : H = 1
    · exact Or.inl h1
    · exact Or.inr ⟨o, hHo, fun y hy =>
      hHdil.fixSet_subsingleton_of_ne_one hAffSp.three_le_rank h1 hy hHo⟩
  obtain ⟨x, hox⟩ : ∃ x : X, o ≠ x := by
    obtain ⟨u, v, huv⟩ := hAffSp.exists_two_ne
    by_cases h : o = u
    · exact ⟨v, h ▸ huv⟩
    · exact ⟨u, h⟩
  set y := H x
  have hoy : o ≠ y := fun h => hox (H.injective (hHo.trans h))
  have hy_mem : y ∈ line o x := by
    have hpar : IsParallel (H '' line o x) (line o x) := hHdil (line o x) ⟨o, x, hox, rfl⟩
    have heq : H '' line o x = line o x :=
      (isParallel_iff_eq_of_inter_nonempty (H.isFlat_image_iff (line o x) |>.mpr (isFlat_line o x))
        (isFlat_line o x) ⟨o, ⟨o, refl_left o x, hHo⟩, refl_left o x⟩).mp hpar
    exact heq ▸ ⟨x, refl_right o x, rfl⟩
  have hoyx : IsLineTriple o y x := ⟨hox, hy_mem⟩
  have hDes : IsDesarguesianTriple o y x := by
    rw [isDesarguesianTriple_iff_fix hAffSp hoyx]
    intro A hA hoo hxx
    obtain ⟨T, T', l, _, hT, hT', hl, hAeq, hTeq⟩ :=
      exists_lineAffinity_thalesian_decomp hAffSp hTh hA o
    have hT_id : T = idRel (Prod.fst '' A) := hTeq ⟨(o, o), hoo, rfl⟩
    have hdom_A : Prod.fst '' A = line o x := hA.dom_eq_line hox hoo hxx
    have hrng_A : Prod.snd '' A = line o x := hA.rng_eq_line hox hoo hxx
    have ho_foldr : (o, o) ∈ l.foldr relComp (idRel Set.univ) := by
      have aux : ∀ l' : List (Set (X × X)),
          (∀ R ∈ l', IsLineShear R ∧ (o, o) ∈ R) →
          (o, o) ∈ l'.foldr relComp (idRel Set.univ) := by
        intro l' hl'
        induction l' with
        | nil => exact ⟨trivial, rfl⟩
        | cons R tl ih =>
          exact ⟨o, ih (fun S hS => hl' S (List.mem_cons_of_mem R hS)),
            (hl' R List.mem_cons_self).2⟩
      exact aux l hl
    have hA_oo : (o, o) ∈ relComp T' (relComp (l.foldr relComp (idRel Set.univ)) T) :=
      hAeq ▸ hoo
    rcases hA_oo with ⟨o₁, ⟨o₂, hoo₂, ho₂o₁⟩, ho₁o⟩
    have ho₂_eq : o₂ = o := by rw [hT_id] at hoo₂; exact hoo₂.2
    subst ho₂_eq
    have hfoldr_inj : IsPartialInj (l.foldr relComp (idRel Set.univ)) := by
      have aux : ∀ l' : List (Set (X × X)),
          (∀ R ∈ l', IsLineShear R ∧ (o₂, o₂) ∈ R) →
          IsPartialInj (l'.foldr relComp (idRel Set.univ)) := by
        intro l' hl'
        induction l' with
        | nil =>
          exact ⟨fun _ _ _ h1 h2 => h1.2.trans h2.2.symm,
            fun _ _ _ h1 h2 => h1.2.symm.trans h2.2⟩
        | cons R tl ih =>
          exact isPartialInj_relComp ((hl' R List.mem_cons_self).1.1.isPartialInj hAffSp)
            (ih (fun S hS => hl' S (List.mem_cons_of_mem R hS)))
      exact aux l hl
    have ho₁_eq : o₁ = o₂ := hfoldr_inj.1 o₂ o₁ o₂ ho₂o₁ ho_foldr
    subst ho₁_eq
    have hT'_id : T' = idRel (Prod.fst '' T') := by
      have htr : IsTranslationLiner X :=
        (isThalesian_iff_isTranslationLiner hAffSp.isLong_three hAffSp.isAffine
          hAffSp.isRegular).mp hTh
      have h3 := ((translation_space_tfae hAffSp).out 1 3).mp htr
      obtain ⟨Tg, hTg, hTg_eq⟩ := h3 T' hT'
      have hTgo : Tg o₁ = o₁ := by
        have hm : (o₁, o₁) ∈ equivRestrict Tg (Prod.fst '' T') := by
          rw [hTg_eq]; exact ho₁o
        exact hm.2.symm
      have hTg1 : Tg = 1 := by
        rcases hTg.2 with rfl | hemp
        · rfl
        · exact absurd hTgo (Set.eq_empty_iff_forall_notMem.mp hemp o₁)
      calc T' = equivRestrict Tg (Prod.fst '' T') := hTg_eq.symm
        _ = equivRestrict 1 (Prod.fst '' T') := by rw [hTg1]
        _ = idRel (Prod.fst '' T') := equivRestrict_one _
    have hA_xx : (x, x) ∈ relComp T' (relComp (l.foldr relComp (idRel Set.univ)) T) :=
      hAeq ▸ hxx
    rcases hA_xx with ⟨x₁, ⟨x₂, hxx₂, hx₂x₁⟩, hx₁x⟩
    have hx₂_eq : x₂ = x := by rw [hT_id] at hxx₂; exact hxx₂.2
    have hx₁_eq : x = x₁ := by rw [hT'_id] at hx₁x; exact hx₁x.2
    subst hx₂_eq hx₁_eq
    have hcomm := relComp_funGraph_foldr_lineShear hAffSp hHhom hHo l hl
    have hmem_l : (x₂, y) ∈ relComp (funGraph H) (l.foldr relComp (idRel Set.univ)) :=
      ⟨x₂, hx₂x₁, rfl⟩
    rw [hcomm] at hmem_l
    rcases hmem_l with ⟨y', hxy', hy'y⟩
    have hy'_eq : y' = y := hxy'
    subst hy'_eq
    rw [hAeq]
    refine ⟨y, ⟨y, ?_, hy'y⟩, ?_⟩
    · rw [hT_id, hdom_A]; exact ⟨hy_mem, rfl⟩
    · rw [hT'_id]
      have hT'dom : Prod.fst '' T' = line o₁ x₂ :=
        (hT'.2.1.line_eq ⟨(o₁, o₁), ho₁o, rfl⟩ ⟨(x₂, x₂), hx₁x, rfl⟩ hox).symm
      rw [hT'dom]
      exact ⟨hy_mem, rfl⟩
  have hs0 : portion o y x ≠ zeroScalar X := by
    rw [ne_eq, portion_eq_zeroScalar_iff hAffSp hoyx]
    exact hoy.symm
  have hs : IsScalar (portion o y x) := ⟨o, y, x, hDes, rfl⟩
  refine ⟨⟨portion o y x, hs, hs0⟩, ?_⟩
  apply Subtype.ext
  have h1 : (scalarHomothety hAffSp hs hs0 o) o = H o :=
    (scalarHomothetyFun_self hAffSp hs o).trans hHo.symm
  have h2 : (scalarHomothety hAffSp hs hs0 o) x = H x :=
    scalarHomothetyFun_eq_of_mem hAffSp hs (Or.inr (mem_portion_self hAffSp hoyx))
  have hdil_inv : IsDilation (H⁻¹ * scalarHomothety hAffSp hs hs0 o) :=
    hHdil.inv.mul hAffSp.isProaffine hAffSp.isRegular
      (scalarHomothety_isHomothety hAffSp hs hs0 o).1.isDilation
  have heq1 : H⁻¹ * scalarHomothety hAffSp hs hs0 o = 1 :=
    hdil_inv.eq_one_of_two_fixed hAffSp.three_le_rank hox
      (by rw [LinerEquiv.mul_apply, h1, LinerEquiv.inv_apply]; exact H.left_inv o)
      (by rw [LinerEquiv.mul_apply, h2, LinerEquiv.inv_apply]; exact H.left_inv x)
  exact (eq_of_inv_mul_eq_one heq1).symm

/-- **Theorem 16.8.2 (3).** In a Thalesian affine space, `ℝ_X* ≃* Dil_o(X)`. -/
noncomputable def scalarHomothetyEquiv (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) (o : X) :
    letI := nonzeroScalarGroup hAffSp
    NonzeroScalar X ≃* dilPointSubgroup hAffSp.isProaffine hAffSp.isRegular o :=
  letI := nonzeroScalarGroup hAffSp
  MulEquiv.ofBijective (scalarHomothetyHom hAffSp o)
    ⟨scalarHomothetyHom_injective hAffSp o, scalarHomothetyHom_surjective hAffSp hTh o⟩

/-- **Theorem 16.8.4.** If an affine space has a scalar other than `0` and `1`, then it is
Thalesian. -/
theorem isThalesian_of_exists_scalar_ne_zero_ne_one (hAffSp : IsAffineSpace X)
    (h : ∃ s : Set (X × X × X), IsScalar s ∧ s ≠ zeroScalar X ∧ s ≠ oneScalar X) :
    IsThalesian X := by
  rw [isThalesian_iff_isTranslationLiner hAffSp.isLong_three hAffSp.isAffine hAffSp.isRegular]
  rcases h with ⟨s, hs, hs0, hs1⟩
  have h1s : IsScalar (portionSubOne s) := hs.subOne hAffSp
  have h1s0 : portionSubOne s ≠ zeroScalar X := fun heq =>
    hs1 (by rw [← portionSubOne_subOne s, heq, portionSubOne_zeroScalar])
  have h1s_inv := h1s.inv hAffSp h1s0
  have hsinv := hs.inv hAffSp hs0
  have hsinv1 : portionInv s ≠ oneScalar X := fun heq => by
    have hmul := (portionMul_inv_self hAffSp hs hs0).1
    rw [heq, (portionMul_one_and_one_mul hAffSp hs.isPortion).1] at hmul
    exact hs1 hmul
  have h1sinv : IsScalar (portionSubOne (portionInv s)) := hsinv.1.subOne hAffSp
  have h1sinv0 : portionSubOne (portionInv s) ≠ zeroScalar X := fun heq =>
    hsinv1 (by rw [← portionSubOne_subOne (portionInv s), heq, portionSubOne_zeroScalar])
  have h1sinv_inv := h1sinv.inv hAffSp h1sinv0
  intro x y
  by_cases hxy : x = y
  · subst hxy; exact ⟨1, isTranslation_one, rfl⟩
  · obtain ⟨L₀, hL₀, _, z₀, _, hz₀⟩ :=
      exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hAffSp.three_le_rank
    have ⟨z, hz⟩ : ∃ z : X, z ∉ line x y := by
      by_cases hsub : line x y = L₀
      · exact ⟨z₀, hsub ▸ hz₀⟩
      · obtain ⟨w, _, hw⟩ := hL₀.exists_mem_not_mem_of_ne ⟨x, y, hxy, rfl⟩ (Ne.symm hsub)
        exact ⟨w, hw⟩
    have hxz : x ≠ z := fun heq => hz (heq ▸ refl_left x y)
    have hzy : z ≠ y := fun heq => hz (heq ▸ refl_right x y)
    set a := scalarHomothetyFun h1s_inv.1 x z
    set b := scalarHomothetyFun h1sinv_inv.1 z y
    have hxaz : (x, a, z) ∈ portionInv (portionSubOne s) := scalarHomothetyFun_mem h1s_inv.1 hxz
    have hzby : (z, b, y) ∈ portionInv (portionSubOne (portionInv s)) :=
      scalarHomothetyFun_mem h1sinv_inv.1 hzy
    have hazx : (a, z, x) ∈ s := hxaz
    have hbyz : (b, y, z) ∈ portionInv s := hzby
    set sa := scalarHomothety hAffSp hs hs0 a
    set sbi := scalarHomothety hAffSp hsinv.1 hsinv.2 b
    set T := sbi * sa
    have hTdil : IsDilation T :=
      (scalarHomothety_isHomothety hAffSp hsinv.1 hsinv.2 b).1.isDilation.mul
        hAffSp.isProaffine hAffSp.isRegular
        (scalarHomothety_isHomothety hAffSp hs hs0 a).1.isDilation
    have hTxy : T x = y := by
      rw [LinerEquiv.mul_apply]
      have h1 : sa x = z := scalarHomothetyFun_eq_of_mem hAffSp hs (Or.inr hazx)
      have h2 : sbi z = y := scalarHomothetyFun_eq_of_mem hAffSp hsinv.1 (Or.inr hbyz)
      rw [h1, h2]
    refine ⟨T, ⟨hTdil, Or.inr ?_⟩, hTxy⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro o ho
    have hTo : T o = o := ho
    set sb := scalarHomothety hAffSp hs hs0 b
    have hsbo_eq : sb o = sa o := by
      have h1 : sbi (sa o) = o := hTo
      have h2 : sb (sbi (sa o)) = sa o := scalarHomothetyFun_inv_right hAffSp hs hs0 b (sa o)
      rw [h1] at h2
      exact h2
    have hab : a = b := by
      by_cases hoa : o = a
      · subst hoa
        have h3 : sb a = a := hsbo_eq.trans (scalarHomothetyFun_self hAffSp hs a)
        have hsb_ne1 : sb ≠ 1 := fun h1 => by
          have hmem : (b, sb z, z) ∈ s :=
            scalarHomothetyFun_mem hs (hsinv.1.isPortion.isLineTriple_of_mem hbyz).1
          have hsz : sb z = z := congr_arg (fun F => F z) h1
          rw [hsz] at hmem
          exact hs1 ((hs.isPortion.portion_eq_of_mem hAffSp hmem).symm.trans
            ((portion_eq_oneScalar_iff hAffSp (hs.isPortion.isLineTriple_of_mem hmem)).mpr rfl))
        exact (scalarHomothety_isHomothety hAffSp
          hs hs0 b).1.isDilation.fixSet_subsingleton_of_ne_one
          hAffSp.three_le_rank hsb_ne1 h3 (scalarHomothetyFun_self hAffSp hs b)
      · by_cases hob : o = b
        · subst hob
          have h3 : sa b = b := hsbo_eq.symm.trans (scalarHomothetyFun_self hAffSp hs b)
          have hsa_ne1 : sa ≠ 1 := fun h1 => by
            have hmem : (a, sa x, x) ∈ s :=
              scalarHomothetyFun_mem hs (hs.isPortion.isLineTriple_of_mem hazx).1
            have hsx : sa x = x := congr_arg (fun F => F x) h1
            rw [hsx] at hmem
            exact hs1 ((hs.isPortion.portion_eq_of_mem hAffSp hmem).symm.trans
              ((portion_eq_oneScalar_iff hAffSp (hs.isPortion.isLineTriple_of_mem hmem)).mpr rfl))
          exact ((scalarHomothety_isHomothety hAffSp
            hs hs0 a).1.isDilation.fixSet_subsingleton_of_ne_one
            hAffSp.three_le_rank hsa_ne1 h3 (scalarHomothetyFun_self hAffSp hs a)).symm
        · set o' := sa o
          have ha_mem : (a, o', o) ∈ s := scalarHomothetyFun_mem hs (Ne.symm hoa)
          have hb_mem : (b, o', o) ∈ s := hsbo_eq ▸ scalarHomothetyFun_mem hs (Ne.symm hob)
          have hao' : (o, a, o') ∈ portionInv (portionSubOne s) := ha_mem
          have hbo' : (o, b, o') ∈ portionInv (portionSubOne s) := hb_mem
          have hoo' : o ≠ o' := (h1s_inv.1.isPortion.isLineTriple_of_mem hao').1
          obtain ⟨v₀, _, huniq⟩ := h1s_inv.1.existsUnique_mem hoo'
          exact (huniq a hao').trans (huniq b hbo').symm
    have ha_mem_xz : a ∈ line x z := (h1s_inv.1.isPortion.isLineTriple_of_mem hxaz).2
    have hb_mem_zy : b ∈ line z y := (h1sinv_inv.1.isPortion.isLineTriple_of_mem hzby).2
    have hconc : Concurrent (line x z) (line z y) :=
      Concurrent.of_inter_nonempty_ne ⟨x, z, hxz, rfl⟩ ⟨z, y, hzy, rfl⟩
        (fun heq => hz (line_eq_of_mem (refl_left x z) (heq ▸ refl_right z y) hxy ▸ refl_right x z))
        ⟨z, refl_right x z, refl_left z y⟩
    have haz : a = z :=
      hconc.2.2.unique ⟨ha_mem_xz, hab ▸ hb_mem_zy⟩ ⟨refl_right x z, refl_left z y⟩
    have hmem1 : (x, z, z) ∈ portionSubOne s := by
      have : (x, z, a) ∈ portionSubOne s := hxaz
      rwa [haz] at this
    have h1s_eq : portionSubOne s = oneScalar X := by
      rw [← h1s.isPortion.portion_eq_of_mem hAffSp hmem1]
      exact (portion_eq_oneScalar_iff hAffSp (h1s.isPortion.isLineTriple_of_mem hmem1)).mpr rfl
    exact hs0 (by rw [← portionSubOne_subOne s, h1s_eq, portionSubOne_oneScalar])

/-- **Theorem 16.8.5.** An affine space is Desarguesian iff it is a dilation liner. -/
theorem isDesarguesian_iff_isDilationLiner (hAffSp : IsAffineSpace X) :
    IsDesarguesian X ↔ IsDilationLiner X := by
  constructor
  · intro hDes o x y hox hoy _ hy
    have hoyx : IsLineTriple o y x := ⟨hox, hy⟩
    have hDesT : IsDesarguesianTriple o y x :=
      (isDesarguesian_iff_forall_isDesarguesianTriple hAffSp).mp hDes o y x hoyx
    have hs0 : portion o y x ≠ zeroScalar X := by
      rw [ne_eq, portion_eq_zeroScalar_iff hAffSp hoyx]
      exact hoy.symm
    exact ⟨scalarHomothety hAffSp ⟨o, y, x, hDesT, rfl⟩ hs0 o,
      (scalarHomothety_isHomothety hAffSp ⟨o, y, x, hDesT, rfl⟩ hs0 o).1.isDilation,
      (scalarHomothety_isHomothety hAffSp ⟨o, y, x, hDesT, rfl⟩ hs0 o).2,
      scalarHomothetyFun_eq_of_mem hAffSp _ (Or.inr (mem_portion_self hAffSp hoyx))⟩
  · intro hDil
    rw [isDesarguesian_iff_hasAffineDesargues_of_isAffine hAffSp.isAffine]
    intro P hP a b c a' b' c' ha hb hc ha' hb' hc' hpersp hab_disj hbc_disj
    rcases hpersp with ⟨o, hp⟩
    have hbb' : b ≠ b' := fun h => not_mem_of_inter_eq_empty hab_disj (refl_right a b)
      (h ▸ refl_right a' b')
    have hb'_mem : b' ∈ line o b := hp.2.2.2.2.2.2.1 ▸ refl_right o b'
    obtain ⟨H, hHdil, hHo, hHb⟩ := hDil o b b' hp.ne_ob hp.ne_ob' hbb' hb'_mem
    have hH_ab : H '' line a b = line a' b' := by
      have hab_ne : a ≠ b := fun h => hp.2.2.2.2.2.2.2.2.1 (by rw [h])
      have ha'b'_ne : a' ≠ b' := fun h => hp.2.2.2.2.2.2.2.2.1 (by
        rw [hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, h])
      have hpar1 : IsParallel (H '' line a b) (line a b) := hHdil (line a b) ⟨a, b, hab_ne, rfl⟩
      have hpar2 : IsParallel (line a b) (line a' b') := by
        rw [isParallel_lines_iff hAffSp.isKRanked_three ⟨a, b, hab_ne, rfl⟩ ⟨a', b', ha'b'_ne, rfl⟩]
        refine ⟨?_, Or.inr hab_disj⟩
        have hsub : line a b ∪ line a' b' ⊆ P :=
          Set.union_subset (hP.1 a ha b hb) (hP.1 a' ha' b' hb')
        exact (rank_mono hsub).trans hP.2.le
      have hpar3 : IsParallel (H '' line a b) (line a' b') :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          ((H.isLine_image_iff _).mpr ⟨a, b, hab_ne, rfl⟩) ⟨a, b, hab_ne, rfl⟩
          ⟨a', b', ha'b'_ne, rfl⟩ hpar1 hpar2
      exact (isParallel_iff_eq_of_inter_nonempty
        ((H.isFlat_image_iff _).mpr (isFlat_line a b)) (isFlat_line a' b')
        ⟨b', ⟨b, refl_right a b, hHb⟩, refl_right a' b'⟩).mp hpar3
    have hH_oa : H '' line o a = line o a' := by
      have hpar := hHdil (line o a) ⟨o, a, hp.ne_oa, rfl⟩
      have heq := (isParallel_iff_eq_of_inter_nonempty
        ((H.isFlat_image_iff _).mpr (isFlat_line o a)) (isFlat_line o a)
        ⟨o, ⟨o, refl_left o a, hHo⟩, refl_left o a⟩).mp hpar
      exact heq.trans hp.2.2.2.2.2.1
    have hHa : H a = a' := by
      have ha'b'_ne : a' ≠ b' := fun h => hp.2.2.2.2.2.2.2.2.1 (by
        rw [hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, h])
      have hconc : Concurrent (line a' b') (line o a') :=
        Concurrent.of_inter_nonempty_ne ⟨a', b', ha'b'_ne, rfl⟩ ⟨o, a', hp.ne_oa', rfl⟩
          (fun h => hp.o_not_mem_a'b' (h ▸ refl_left o a'))
          ⟨a', refl_left a' b', refl_right o a'⟩
      exact hconc.2.2.unique
        ⟨hH_ab ▸ ⟨a, refl_left a b, rfl⟩, hH_oa ▸ ⟨a, refl_right o a, rfl⟩⟩
        ⟨refl_left a' b', refl_right o a'⟩
    have hH_bc : H '' line b c = line b' c' := by
      have hbc_ne : b ≠ c := fun h => hp.2.2.2.2.2.2.2.2.2.2 (by rw [h])
      have hb'c'_ne : b' ≠ c' := fun h => hp.2.2.2.2.2.2.2.2.2.2 (by
        rw [hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, h])
      have hpar1 : IsParallel (H '' line b c) (line b c) := hHdil (line b c) ⟨b, c, hbc_ne, rfl⟩
      have hpar2 : IsParallel (line b c) (line b' c') := by
        rw [isParallel_lines_iff hAffSp.isKRanked_three ⟨b, c, hbc_ne, rfl⟩ ⟨b', c', hb'c'_ne, rfl⟩]
        refine ⟨?_, Or.inr hbc_disj⟩
        have hsub : line b c ∪ line b' c' ⊆ P :=
          Set.union_subset (hP.1 b hb c hc) (hP.1 b' hb' c' hc')
        exact (rank_mono hsub).trans hP.2.le
      have hpar3 : IsParallel (H '' line b c) (line b' c') :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          ((H.isLine_image_iff _).mpr ⟨b, c, hbc_ne, rfl⟩) ⟨b, c, hbc_ne, rfl⟩
          ⟨b', c', hb'c'_ne, rfl⟩ hpar1 hpar2
      exact (isParallel_iff_eq_of_inter_nonempty
        ((H.isFlat_image_iff _).mpr (isFlat_line b c)) (isFlat_line b' c')
        ⟨b', ⟨b, refl_left b c, hHb⟩, refl_left b' c'⟩).mp hpar3
    have hH_oc : H '' line o c = line o c' := by
      have hpar := hHdil (line o c) ⟨o, c, hp.ne_oc, rfl⟩
      have heq := (isParallel_iff_eq_of_inter_nonempty
        ((H.isFlat_image_iff _).mpr (isFlat_line o c)) (isFlat_line o c)
        ⟨o, ⟨o, refl_left o c, hHo⟩, refl_left o c⟩).mp hpar
      exact heq.trans hp.2.2.2.2.2.2.2.1
    have hHc : H c = c' := by
      have hb'c'_ne : b' ≠ c' := fun h => hp.2.2.2.2.2.2.2.2.2.2 (by
        rw [hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, h])
      have hconc : Concurrent (line b' c') (line o c') :=
        Concurrent.of_inter_nonempty_ne ⟨b', c', hb'c'_ne, rfl⟩ ⟨o, c', hp.ne_oc', rfl⟩
          (fun h => hp.o_not_mem_b'c' (h ▸ refl_left o c'))
          ⟨c', refl_right b' c', refl_right o c'⟩
      exact hconc.2.2.unique
        ⟨hH_bc ▸ ⟨c, refl_right b c, rfl⟩, hH_oc ▸ ⟨c, refl_right o c, rfl⟩⟩
        ⟨refl_right b' c', refl_right o c'⟩
    have hac_ne : a ≠ c := fun h => hp.2.2.2.2.2.2.2.2.2.1 (by rw [h])
    have hpar_ac : IsParallel (line a' c') (line a c) := by
      rw [← hHa, ← hHc, ← LinerEquiv.image_line]
      exact hHdil (line a c) ⟨a, c, hac_ne, rfl⟩
    by_contra hne
    rw [← ne_eq, ← Set.nonempty_iff_ne_empty] at hne
    have heq_ac : line a' c' = line a c :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a' c') (isFlat_line a c)
        (Set.inter_comm (line a c) (line a' c') ▸ hne)).mp hpar_ac
    have hconc_c : Concurrent (line o c) (line a c) :=
      Concurrent.of_inter_nonempty_ne ⟨o, c, hp.ne_oc, rfl⟩ ⟨a, c, hac_ne, rfl⟩
        (fun h => hp.o_not_mem_ac (h ▸ refl_left o c))
        ⟨c, refl_right o c, refl_right a c⟩
    have hcc' : c' = c :=
      hconc_c.2.2.unique
        ⟨hp.2.2.2.2.2.2.2.1 ▸ refl_right o c', heq_ac ▸ refl_right a' c'⟩
        ⟨refl_right o c, refl_right a c⟩
    exact not_mem_of_inter_eq_empty hbc_disj (refl_right b c) (hcc' ▸ refl_right b' c')

/-! ### Corollary 16.8.3: Semidirect product decomposition of `Dil(X)` -/

private lemma scalarVecMul_funGraph_eq_conj (hAffSp : IsAffineSpace X)
    (s : NonzeroScalar X) (o : X) {T : LinerEquiv X X} (hT : IsTranslation T) :
    let H := scalarHomothety hAffSp s.2.1 s.2.2 o
    scalarVecMul s.1 (funGraph T) = funGraph (H * T * H⁻¹) := by
  intro H
  have hHo : H o = o := (scalarHomothety_isHomothety hAffSp s.2.1 s.2.2 o).2
  have hHinv_o : H⁻¹ o = o := by
    rw [LinerEquiv.inv_apply]
    exact H.injective (by rw [H.apply_symm_apply, hHo])
  have hconjT : IsTranslation (H * T * H⁻¹) :=
    (traSubgroup_normal hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank).conj_mem T hT H
  rw [hT.funGraph_eq_vec hAffSp o, hconjT.funGraph_eq_vec hAffSp o,
    LinerEquiv.mul_apply, LinerEquiv.mul_apply, hHinv_o]
  by_cases hTo : o = T o
  · rw [← hTo, hHo]
    exact scalarVecMul_vec hAffSp s.2.1 (Or.inl ⟨rfl, rfl⟩)
  · exact scalarVecMul_vec hAffSp s.2.1 (Or.inr (scalarHomothetyFun_mem s.2.1 hTo))

/-- Action of `ℝ_X*` on `(X⃗, +)` by scalar multiplication (`MulAut`). -/
noncomputable def scalarVecMulAut (hAffSp : IsAffineSpace X) :
    letI := funVectorGroup hAffSp
    letI := nonzeroScalarGroup hAffSp
    NonzeroScalar X →* MulAut (FunVector X) := by
  letI := funVectorGroup hAffSp
  letI := nonzeroScalarGroup hAffSp
  let o : X := Classical.choice hAffSp.nonempty
  let actHom : NonzeroScalar X → (FunVector X →* FunVector X) := fun s =>
    ⟨⟨fun v => ⟨scalarVecMul s.1 v.1, v.2.scalarVecMul hAffSp s.2.1⟩,
      Subtype.ext (scalarVecMul_zeroVec hAffSp s.2.1)⟩, fun u v => Subtype.ext (by
        obtain ⟨T₁, hT₁, hG₁⟩ := u.2.exists_isTranslation hAffSp
        obtain ⟨T₂, hT₂, hG₂⟩ := v.2.exists_isTranslation hAffSp
        have hT₂₁ : IsTranslation (T₂ * T₁) :=
          (traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank).mul_mem hT₂ hT₁
        change scalarVecMul s.1 (vecAdd u.1 v.1) =
          vecAdd (scalarVecMul s.1 u.1) (scalarVecMul s.1 v.1)
        rw [← hG₁, ← hG₂, vecAdd, vecAdd, ← funGraph_mul T₁ T₂,
          scalarVecMul_funGraph_eq_conj hAffSp s o hT₂₁,
          scalarVecMul_funGraph_eq_conj hAffSp s o hT₁,
          scalarVecMul_funGraph_eq_conj hAffSp s o hT₂,
          ← funGraph_mul]
        congr 1
        group)⟩
  let actEquiv : NonzeroScalar X → MulAut (FunVector X) := fun s =>
    MulEquiv.ofBijective (actHom s) ⟨by
      intro u v h
      have h' : scalarVecMul (portionInv s.1) (scalarVecMul s.1 u.1) =
          scalarVecMul (portionInv s.1) (scalarVecMul s.1 v.1) :=
        congr_arg (scalarVecMul (portionInv s.1)) (congr_arg Subtype.val h)
      rw [scalarVecMul_mul hAffSp (s.2.1.inv hAffSp s.2.2).1 s.2.1 u.2.1,
        scalarVecMul_mul hAffSp (s.2.1.inv hAffSp s.2.2).1 s.2.1 v.2.1,
        (portionMul_inv_self hAffSp s.2.1 s.2.2).2,
        oneScalar_scalarVecMul hAffSp u.2.1,
        oneScalar_scalarVecMul hAffSp v.2.1] at h'
      exact Subtype.ext h', by
      intro v
      refine ⟨⟨scalarVecMul (portionInv s.1) v.1,
        v.2.scalarVecMul hAffSp (s.2.1.inv hAffSp s.2.2).1⟩, Subtype.ext ?_⟩
      change scalarVecMul s.1 (scalarVecMul (portionInv s.1) v.1) = v.1
      rw [scalarVecMul_mul hAffSp s.2.1 (s.2.1.inv hAffSp s.2.2).1 v.2.1,
        (portionMul_inv_self hAffSp s.2.1 s.2.2).1,
        oneScalar_scalarVecMul hAffSp v.2.1]⟩
  refine ⟨⟨actEquiv, ?_⟩, ?_⟩
  · exact MulEquiv.ext fun v => Subtype.ext (oneScalar_scalarVecMul hAffSp v.2.1)
  · intro s t
    exact MulEquiv.ext fun v => Subtype.ext (scalarVecMul_mul hAffSp s.2.1 t.2.1 v.2.1).symm

/-- **Corollary 16.8.3.** For every Thalesian affine space `X`, `Dil(X) ≃* X⃗ ⋊ ℝ_X*`. -/
noncomputable def dilEquivSemidirectProduct (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    (o : X) :
    letI := funVectorGroup hAffSp
    letI := nonzeroScalarGroup hAffSp
    dilSubgroup hAffSp.isProaffine hAffSp.isRegular ≃*
      SemidirectProduct (FunVector X) (NonzeroScalar X) (scalarVecMulAut hAffSp) := by
  letI := funVectorGroup hAffSp
  letI := nonzeroScalarGroup hAffSp
  let fL : FunVector X →* dilSubgroup hAffSp.isProaffine hAffSp.isRegular :=
    ⟨⟨fun v => ⟨((traEquivFunVector hAffSp hTh).symm v).1,
        ((traEquivFunVector hAffSp hTh).symm v).2.isDilation⟩,
      by apply Subtype.ext; simp only [map_one]; rfl⟩,
    fun u v => by apply Subtype.ext; simp only [map_mul]; rfl⟩
  let fR : NonzeroScalar X →* dilSubgroup hAffSp.isProaffine hAffSp.isRegular :=
    ⟨⟨fun s => ⟨(scalarHomothetyHom hAffSp o s).1, (scalarHomothetyHom hAffSp o s).2.1⟩,
      by apply Subtype.ext; simp only [map_one]; rfl⟩,
    fun s t => by apply Subtype.ext; simp only [map_mul]; rfl⟩
  have hconj : ∀ s : NonzeroScalar X, ∀ v : FunVector X,
      fR s * fL v * (fR s)⁻¹ = fL ((scalarVecMulAut hAffSp s) v) := by
    intro s v
    apply Subtype.ext
    set T := (traEquivFunVector hAffSp hTh).symm v
    have hG : funGraph T.1 = v.1 :=
      congr_arg Subtype.val ((traEquivFunVector hAffSp hTh).apply_symm_apply v)
    have hconj_eq := scalarVecMul_funGraph_eq_conj hAffSp s o T.2
    rw [hG] at hconj_eq
    set H := scalarHomothety hAffSp s.2.1 s.2.2 o
    have hconjT : IsTranslation (H * T.1 * H⁻¹) :=
      (traSubgroup_normal hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank).conj_mem
        T.1 T.2 H
    have hsymm : (traEquivFunVector hAffSp hTh).symm ((scalarVecMulAut hAffSp s) v) =
        ⟨H * T.1 * H⁻¹, hconjT⟩ := by
      apply (traEquivFunVector hAffSp hTh).injective
      rw [(traEquivFunVector hAffSp hTh).apply_symm_apply]
      exact Subtype.ext hconj_eq
    exact (congr_arg Subtype.val hsymm).symm
  let φ : SemidirectProduct (FunVector X) (NonzeroScalar X) (scalarVecMulAut hAffSp) →*
      dilSubgroup hAffSp.isProaffine hAffSp.isRegular :=
    SemidirectProduct.lift fL fR (fun s => MonoidHom.ext fun v => (hconj s v).symm)
  refine (MulEquiv.ofBijective φ ⟨?_, ?_⟩).symm
  · rintro ⟨l₁, r₁⟩ ⟨l₂, r₂⟩ hp
    have hmul : (fL l₁).1 * (fR r₁).1 = (fL l₂).1 * (fR r₂).1 := congr_arg Subtype.val hp
    have hinv : ((fL l₂).1)⁻¹ * (fL l₁).1 = (fR r₂).1 * ((fR r₁).1)⁻¹ := by
      calc ((fL l₂).1)⁻¹ * (fL l₁).1
          = ((fL l₂).1)⁻¹ * ((fL l₁).1 * (fR r₁).1) * ((fR r₁).1)⁻¹ := by group
        _ = ((fL l₂).1)⁻¹ * ((fL l₂).1 * (fR r₂).1) * ((fR r₁).1)⁻¹ := by rw [hmul]
        _ = (fR r₂).1 * ((fR r₁).1)⁻¹ := by group
    have hT_mem : ((fL l₂).1)⁻¹ * (fL l₁).1 ∈
        traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank :=
      (traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank).mul_mem
        ((traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank).inv_mem
          ((traEquivFunVector hAffSp hTh).symm l₂).2)
        ((traEquivFunVector hAffSp hTh).symm l₁).2
    have hD_mem : (fR r₂).1 * ((fR r₁).1)⁻¹ ∈
        dilPointSubgroup hAffSp.isProaffine hAffSp.isRegular o :=
      (dilPointSubgroup hAffSp.isProaffine hAffSp.isRegular o).mul_mem
        (scalarHomothetyHom hAffSp o r₂).2
        ((dilPointSubgroup hAffSp.isProaffine hAffSp.isRegular o).inv_mem
          (scalarHomothetyHom hAffSp o r₁).2)
    have h1 : ((fL l₂).1)⁻¹ * (fL l₁).1 = 1 :=
      dilPointSubgroup_inter_traSubgroup hAffSp.isProaffine hAffSp.isRegular
        hAffSp.three_le_rank o (hinv ▸ hD_mem) hT_mem
    have hL_eq : l₁ = l₂ := by
      apply (traEquivFunVector hAffSp hTh).symm.injective
      apply Subtype.ext
      exact (eq_of_inv_mul_eq_one h1).symm
    have hR_eq : r₁ = r₂ := by
      apply scalarHomothetyHom_injective hAffSp o
      apply Subtype.ext
      exact (eq_of_mul_inv_eq_one (hinv ▸ h1)).symm
    rw [hL_eq, hR_eq]
  · rintro ⟨D, hD⟩
    have hTr : IsTranslationLiner X :=
      (isThalesian_iff_isTranslationLiner hAffSp.isLong_three hAffSp.isAffine
        hAffSp.isRegular).mp hTh
    obtain ⟨H, hH, ⟨T, hT, hD_eq⟩, _⟩ :=
      isTranslationLiner_dil_eq_tra_mul_dilPoint hTr hAffSp.isProaffine hAffSp.isRegular
        hAffSp.three_le_rank o hD
    obtain ⟨s, hs⟩ := scalarHomothetyHom_surjective hAffSp hTh o ⟨H, hH⟩
    refine ⟨SemidirectProduct.inl (traEquivFunVector hAffSp hTh ⟨T, hT⟩) *
      SemidirectProduct.inr s, ?_⟩
    apply Subtype.ext
    simp only [map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr, φ]
    change (fL (traEquivFunVector hAffSp hTh ⟨T, hT⟩)).1 * (fR s).1 = D
    have h1 : (fL (traEquivFunVector hAffSp hTh ⟨T, hT⟩)).1 = T :=
      congr_arg Subtype.val ((traEquivFunVector hAffSp hTh).symm_apply_apply ⟨T, hT⟩)
    have h2 : (fR s).1 = H := congr_arg Subtype.val hs
    rw [h1, h2, ← hD_eq]

/-! ### Theorem 16.8.6: Local characterization of homotheties -/

private lemma existsUnique_parallel_on_ray (hAffSp : IsAffineSpace X)
    {o a a' b : X} (hoa : o ≠ a) (hoa' : o ≠ a') (ha' : a' ∈ line o a) (hb : b ∉ line o a) :
    ∃! b' : X, b' ∈ line o b ∧ IsParallel (line a b) (line a' b') := by
  have hab : a ≠ b := fun h => hb (h ▸ refl_right o a)
  have hob : o ≠ b := fun h => hb (h ▸ refl_left o a)
  by_cases haa' : a = a'
  · subst haa'
    refine ⟨b, ⟨refl_right o b, isParallel_refl _⟩, ?_⟩
    rintro b' ⟨hb', hpar⟩
    have heq : line a b = line a b' :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line a b')
        ⟨a, refl_left a b, refl_left a b'⟩).mp hpar
    have hconc : Concurrent (line a b) (line o b) :=
      Concurrent.of_inter_nonempty_ne ⟨a, b, hab, rfl⟩ ⟨o, b, hob, rfl⟩
        (fun h => hb (by
          have ha : a ∈ line o b := by rw [← h]; exact refl_left a b
          rw [line_eq_of_mem (refl_left o b) ha hoa]
          exact refl_right o b))
        ⟨b, refl_right a b, refl_right o b⟩
    exact hconc.2.2.unique ⟨heq ▸ refl_right a b', hb'⟩ ⟨refl_right a b, refl_right o b⟩
  · have ha'_not : a' ∉ line a b := fun hm => hb (by
      rw [← line_eq_of_mem (refl_right o a) ha' haa', line_eq_of_mem (refl_left a b) hm haa']
      exact refl_right a b)
    obtain ⟨Λ, ⟨hΛ, ha'Λ, hΛpar⟩, hΛuniq⟩ :=
      existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair ⟨a, b, hab, rfl⟩ ha'_not
    have hsub : line o b ⊆ flatHull (line a b ∪ Λ) := by
      apply isFlat_flatHull _ o _ b (subset_flatHull _ (Or.inl (refl_right a b)))
      have hoa_eq : line o a = line a a' :=
        (line_eq_of_mem (refl_right o a) ha' haa').symm
      exact isFlat_flatHull _ a (subset_flatHull _ (Or.inl (refl_left a b)))
        a' (subset_flatHull _ (Or.inr ha'Λ)) (hoa_eq ▸ refl_left o a)
    have hconc : Concurrent (line o b) (line a b) :=
      Concurrent.of_inter_nonempty_ne ⟨o, b, hob, rfl⟩ ⟨a, b, hab, rfl⟩
        (fun h => hb (line_eq_of_mem (refl_left o b) (h ▸ refl_left a b) hoa ▸ refl_right o b))
        ⟨b, refl_right o b, refl_right a b⟩
    obtain ⟨b', ⟨hb'ob, hb'Λ⟩, hb'uniq⟩ :=
      exists_unique_inter_of_isParallel_of_isProaffine_of_isRegular hAffSp.isProaffine
        hAffSp.isRegular (isFlat_line a b) (isFlat_of_isLine hΛ) ⟨o, b, hob, rfl⟩
        (isParallel_symm hΛpar) hsub hconc.2.2
    have ha'b' : a' ≠ b' := fun h => by
      have ha'ob : a' ∈ line o b := h ▸ hb'ob
      have hconc_oa : Concurrent (line o a) (line o b) :=
        Concurrent.of_inter_nonempty_ne ⟨o, a, hoa, rfl⟩ ⟨o, b, hob, rfl⟩
          (fun he => hb (he ▸ refl_right o b)) ⟨o, refl_left o a, refl_left o b⟩
      exact hoa' (hconc_oa.2.2.unique ⟨ha', ha'ob⟩ ⟨refl_left o a, refl_left o b⟩).symm
    have hΛeq : line a' b' = Λ := hΛ.line_eq ha'Λ hb'Λ ha'b'
    refine ⟨b', ⟨hb'ob, hΛeq.symm ▸ isParallel_symm hΛpar⟩, ?_⟩
    rintro b'' ⟨hb''ob, hpar''⟩
    have ha'b'' : a' ≠ b'' := fun h => by
      have ha'ob : a' ∈ line o b := h ▸ hb''ob
      have hconc_oa : Concurrent (line o a) (line o b) :=
        Concurrent.of_inter_nonempty_ne ⟨o, a, hoa, rfl⟩ ⟨o, b, hob, rfl⟩
          (fun he => hb (he ▸ refl_right o b)) ⟨o, refl_left o a, refl_left o b⟩
      exact hoa' (hconc_oa.2.2.unique ⟨ha', ha'ob⟩ ⟨refl_left o a, refl_left o b⟩).symm
    have hΛ'' : line a' b'' = Λ :=
      hΛuniq (line a' b'') ⟨⟨a', b'', ha'b'', rfl⟩, refl_left a' b'', isParallel_symm hpar''⟩
    exact hb'uniq b'' ⟨hb''ob, hΛ'' ▸ refl_right a' b''⟩

/-- **Theorem 16.8.6.** Local characterization of homotheties: for distinct collinear points
`o, a, a'` in an affine space `X`, there exists a homothety `H` with `H o = o` and `H a = a'`
iff the local Desargues parallelity condition holds. -/
theorem exists_isHomothety_apply_iff (hAffSp : IsAffineSpace X)
    {o a a' : X} (hoa : o ≠ a) (hoa' : o ≠ a') (ha' : a' ∈ line o a) :
    (∃ H : LinerEquiv X X, IsHomothety H ∧ H o = o ∧ H a = a') ↔
      ∀ b c b' c' : X, b ≠ o → c ≠ o → b' ∈ line o b → c' ∈ line o c →
        IsParallel (line a b) (line a' b') → IsParallel (line b c) (line b' c') →
        line o a ∩ line o b = {o} → line o b ∩ line o c = {o} →
        IsParallel (line a c) (line a' c') := by
  classical
  constructor
  · rintro ⟨H, hH, hHo, hHa⟩ b c b' c' hbo hco hb' hc' hab hbc hoab hobc
    have ha'_not_ob : a' ∉ line o b := fun hm =>
      hoa' (Set.mem_singleton_iff.mp (hoab ▸ ⟨ha', hm⟩)).symm
    have ha_not_ob : a ∉ line o b := fun hm =>
      hoa (Set.mem_singleton_iff.mp (hoab ▸ ⟨refl_right o a, hm⟩)).symm
    have hab_ne : a ≠ b := fun h => ha_not_ob (h ▸ refl_right o b)
    have ha'b'_ne : a' ≠ b' := fun h => ha'_not_ob (h ▸ hb')
    have hH_ob : H '' line o b = line o b :=
      (isParallel_iff_eq_of_inter_nonempty ((H.isFlat_image_iff _).mpr (isFlat_line o b))
        (isFlat_line o b) ⟨o, ⟨o, refl_left o b, hHo⟩, refl_left o b⟩).mp
        (hH.isDilation (line o b) ⟨o, b, hbo.symm, rfl⟩)
    have hHb_ob : H b ∈ line o b := hH_ob ▸ ⟨b, refl_right o b, rfl⟩
    have hH_ab : H '' line a b = line a' b' := by
      have hpar := isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine
        hAffSp.isRegular ((H.isLine_image_iff _).mpr ⟨a, b, hab_ne, rfl⟩)
        ⟨a, b, hab_ne, rfl⟩ ⟨a', b', ha'b'_ne, rfl⟩
        (hH.isDilation (line a b) ⟨a, b, hab_ne, rfl⟩) hab
      exact (isParallel_iff_eq_of_inter_nonempty ((H.isFlat_image_iff _).mpr (isFlat_line a b))
        (isFlat_line a' b') ⟨a', ⟨a, refl_left a b, hHa⟩, refl_left a' b'⟩).mp hpar
    have hHb_eq : H b = b' := by
      have hconc : Concurrent (line a' b') (line o b) :=
        Concurrent.of_inter_nonempty_ne ⟨a', b', ha'b'_ne, rfl⟩ ⟨o, b, hbo.symm, rfl⟩
          (fun h => ha'_not_ob (h ▸ refl_left a' b')) ⟨b', refl_right a' b', hb'⟩
      exact hconc.2.2.unique ⟨hH_ab ▸ ⟨b, refl_right a b, rfl⟩, hHb_ob⟩ ⟨refl_right a' b', hb'⟩
    have hb'_ne_o : b' ≠ o := fun h => hbo (H.injective (hHb_eq.trans (h.trans hHo.symm)))
    have hb'_not_oc : b' ∉ line o c := fun hm =>
      hb'_ne_o (Set.mem_singleton_iff.mp (hobc ▸ ⟨hb', hm⟩))
    have hb_not_oc : b ∉ line o c := fun hm =>
      hbo (Set.mem_singleton_iff.mp (hobc ▸ ⟨refl_right o b, hm⟩))
    have hbc_ne : b ≠ c := fun h => hb_not_oc (h ▸ refl_right o c)
    have hb'c'_ne : b' ≠ c' := fun h => hb'_not_oc (h ▸ hc')
    have hH_oc : H '' line o c = line o c :=
      (isParallel_iff_eq_of_inter_nonempty ((H.isFlat_image_iff _).mpr (isFlat_line o c))
        (isFlat_line o c) ⟨o, ⟨o, refl_left o c, hHo⟩, refl_left o c⟩).mp
        (hH.isDilation (line o c) ⟨o, c, hco.symm, rfl⟩)
    have hHc_oc : H c ∈ line o c := hH_oc ▸ ⟨c, refl_right o c, rfl⟩
    have hH_bc : H '' line b c = line b' c' := by
      have hpar := isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine
        hAffSp.isRegular ((H.isLine_image_iff _).mpr ⟨b, c, hbc_ne, rfl⟩)
        ⟨b, c, hbc_ne, rfl⟩ ⟨b', c', hb'c'_ne, rfl⟩
        (hH.isDilation (line b c) ⟨b, c, hbc_ne, rfl⟩) hbc
      exact (isParallel_iff_eq_of_inter_nonempty ((H.isFlat_image_iff _).mpr (isFlat_line b c))
        (isFlat_line b' c') ⟨b', ⟨b, refl_left b c, hHb_eq⟩, refl_left b' c'⟩).mp hpar
    have hHc_eq : H c = c' := by
      have hconc : Concurrent (line b' c') (line o c) :=
        Concurrent.of_inter_nonempty_ne ⟨b', c', hb'c'_ne, rfl⟩ ⟨o, c, hco.symm, rfl⟩
          (fun h => hb'_not_oc (h ▸ refl_left b' c')) ⟨c', refl_right b' c', hc'⟩
      exact hconc.2.2.unique ⟨hH_bc ▸ ⟨c, refl_right b c, rfl⟩, hHc_oc⟩ ⟨refl_right b' c', hc'⟩
    by_cases hac : a = c
    · subst hac
      have ha'c' : a' = c' := hHa.symm.trans hHc_eq
      subst ha'c'
      rw [line_self, line_self]
      exact isParallel_singleton a a'
    · rw [← hHa, ← hHc_eq, ← LinerEquiv.image_line]
      exact isParallel_symm (hH.isDilation (line a c) ⟨a, c, hac, rfl⟩)
  · intro hcond
    -- Pick a basepoint b₀ ∉ line o a
    obtain ⟨L₀, hL₀, _, z₀, _, hz₀⟩ :=
      exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hAffSp.three_le_rank
    have ⟨b₀, hb₀⟩ : ∃ b₀ : X, b₀ ∉ line o a := by
      by_cases hsub : line o a = L₀
      · exact ⟨z₀, hsub ▸ hz₀⟩
      · obtain ⟨w, _, hw⟩ := hL₀.exists_mem_not_mem_of_ne ⟨o, a, hoa, rfl⟩ (Ne.symm hsub)
        exact ⟨w, hw⟩
    -- Define H₀ on X \ line o a
    let H₀ : ∀ x : X, x ∉ line o a → X := fun x hx =>
      Classical.choose (existsUnique_parallel_on_ray hAffSp hoa hoa' ha' hx)
    have hH₀_mem : ∀ (x : X) (hx : x ∉ line o a), H₀ x hx ∈ line o x := fun x hx =>
      (Classical.choose_spec (existsUnique_parallel_on_ray hAffSp hoa hoa' ha' hx)).1.1
    have hH₀_par : ∀ (x : X) (hx : x ∉ line o a), IsParallel (line a x) (line a' (H₀ x hx)) :=
      fun x hx =>
        (Classical.choose_spec (existsUnique_parallel_on_ray hAffSp hoa hoa' ha' hx)).1.2
    have hH₀_uniq : ∀ (x : X) (hx : x ∉ line o a) (x' : X),
        x' ∈ line o x → IsParallel (line a x) (line a' x') → x' = H₀ x hx := fun x hx x' hm hp =>
      (Classical.choose_spec (existsUnique_parallel_on_ray hAffSp hoa hoa' ha' hx)).2 x' ⟨hm, hp⟩
    have hH₀_ne_o : ∀ (x : X) (hx : x ∉ line o a), H₀ x hx ≠ o := by
      intro x hx heq
      have hpar := hH₀_par x hx
      rw [heq, line_comm a' o, line_eq_of_mem (refl_left o a) ha' hoa'] at hpar
      have heq_l := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a x) (isFlat_line o a)
        ⟨a, refl_left a x, refl_right o a⟩).mp hpar
      exact hx (heq_l ▸ refl_right a x)
    have hH₀_not : ∀ (x : X) (hx : x ∉ line o a), H₀ x hx ∉ line o a := by
      intro x hx hm
      have hox : o ≠ x := fun h => hx (h ▸ refl_left o a)
      have hconc : Concurrent (line o a) (line o x) :=
        Concurrent.of_inter_nonempty_ne ⟨o, a, hoa, rfl⟩ ⟨o, x, hox, rfl⟩
          (fun h => hx (h ▸ refl_right o x)) ⟨o, refl_left o a, refl_left o x⟩
      exact hH₀_ne_o x hx (hconc.2.2.unique ⟨hm, hH₀_mem x hx⟩ ⟨refl_left o a, refl_left o x⟩)
    -- H₀ is injective and surjective on X \ line o a
    have hH₀_inj : ∀ (x y : X) (hx : x ∉ line o a) (hy : y ∉ line o a),
        H₀ x hx = H₀ y hy → x = y := by
      intro x y hx hy heq
      have hox : o ≠ x := fun h => hx (h ▸ refl_left o a)
      have hoy : o ≠ y := fun h => hy (h ▸ refl_left o a)
      have hline_xy : line o x = line o y := by
        rw [← line_eq_of_mem (refl_left o x) (hH₀_mem x hx) (hH₀_ne_o x hx).symm,
          heq, line_eq_of_mem (refl_left o y) (hH₀_mem y hy) (hH₀_ne_o y hy).symm]
      have hpar : IsParallel (line a x) (line a y) :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          ⟨a, x, fun h => hx (h ▸ refl_right o a), rfl⟩
          ⟨a', H₀ x hx, fun h => hH₀_not x hx (h ▸ ha'), rfl⟩
          ⟨a, y, fun h => hy (h ▸ refl_right o a), rfl⟩
          (hH₀_par x hx) (heq ▸ isParallel_symm (hH₀_par y hy))
      have hax_eq : line a x = line a y :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a x) (isFlat_line a y)
          ⟨a, refl_left a x, refl_left a y⟩).mp hpar
      have hconc : Concurrent (line a x) (line o x) :=
        Concurrent.of_inter_nonempty_ne ⟨a, x, fun h => hx (h ▸ refl_right o a), rfl⟩
          ⟨o, x, hox, rfl⟩
          (fun h => hx (line_eq_of_mem (refl_left o x) (h ▸ refl_left a x) hoa ▸ refl_right o x))
          ⟨x, refl_right a x, refl_right o x⟩
      exact (hconc.2.2.unique ⟨hax_eq ▸ refl_right a y, hline_xy ▸ refl_right o y⟩
        ⟨refl_right a x, refl_right o x⟩).symm
    have hH₀_surj : ∀ (y : X) (hy : y ∉ line o a), ∃ (x : X) (hx : x ∉ line o a), H₀ x hx = y := by
      intro y hy
      have ha_in : a ∈ line o a' := (line_eq_of_mem (refl_left o a) ha' hoa').symm ▸ refl_right o a
      have hy' : y ∉ line o a' := by
        rwa [line_eq_of_mem (refl_left o a) ha' hoa']
      obtain ⟨x, ⟨hx_oy, hpar⟩, _⟩ := existsUnique_parallel_on_ray hAffSp hoa' hoa ha_in hy'
      have hxo : x ≠ o := by
        intro heq
        rw [heq, line_comm a o, ← line_eq_of_mem (refl_left o a) ha' hoa'] at hpar
        have heq_l := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a' y) (isFlat_line o a')
          ⟨a', refl_left a' y, refl_right o a'⟩).mp hpar
        exact hy' (heq_l ▸ refl_right a' y)
      have hx_not : x ∉ line o a := by
        intro hm
        have hoy : o ≠ y := fun h => hy (h ▸ refl_left o a)
        have hconc : Concurrent (line o a) (line o y) :=
          Concurrent.of_inter_nonempty_ne ⟨o, a, hoa, rfl⟩ ⟨o, y, hoy, rfl⟩
            (fun h => hy (h ▸ refl_right o y)) ⟨o, refl_left o a, refl_left o y⟩
        exact hxo (hconc.2.2.unique ⟨hm, hx_oy⟩ ⟨refl_left o a, refl_left o y⟩)
      have hy_ox : y ∈ line o x :=
        line_eq_of_mem (refl_left o y) hx_oy hxo.symm ▸ refl_right o y
      exact ⟨x, hx_not, (hH₀_uniq x hx_not y hy_ox (isParallel_symm hpar)).symm⟩
    -- H₀ preserves parallelity on X \ line o a
    have hH₀_pair_par : ∀ (x y : X) (hx : x ∉ line o a) (hy : y ∉ line o a),
        x ≠ y → IsParallel (line x y) (line (H₀ x hx) (H₀ y hy)) := by
      intro x y hx hy hxy
      have hox : o ≠ x := fun h => hx (h ▸ refl_left o a)
      have hoy : o ≠ y := fun h => hy (h ▸ refl_left o a)
      by_cases hray : line o x = line o y
      · have hne' : H₀ x hx ≠ H₀ y hy := fun h => hxy (hH₀_inj x y hx hy h)
        rw [line_eq_of_mem (refl_right o x) (hray ▸ refl_right o y) hxy,
          line_eq_of_mem (hH₀_mem x hx) (hray ▸ hH₀_mem y hy) hne']
        exact isParallel_refl _
      · have hx'_in : H₀ x hx ∈ line o x := hH₀_mem x hx
        have hy_not_ox : y ∉ line o x := fun hm =>
          hray (line_eq_of_mem (refl_left o x) hm hoy).symm
        obtain ⟨y', ⟨hy'_oy, hpar_xy⟩, _⟩ :=
          existsUnique_parallel_on_ray hAffSp hox (hH₀_ne_o x hx).symm hx'_in hy_not_ox
        have hoax : line o a ∩ line o x = {o} := by
          have hconc : Concurrent (line o a) (line o x) :=
            Concurrent.of_inter_nonempty_ne ⟨o, a, hoa, rfl⟩ ⟨o, x, hox, rfl⟩
              (fun h => hx (h ▸ refl_right o x)) ⟨o, refl_left o a, refl_left o x⟩
          ext p
          simp only [Set.mem_singleton_iff]
          exact ⟨fun hp => hconc.2.2.unique hp ⟨refl_left o a, refl_left o x⟩,
            fun hp => hp ▸ ⟨refl_left p a, refl_left p x⟩⟩
        have hoxy : line o x ∩ line o y = {o} := by
          have hconc : Concurrent (line o x) (line o y) :=
            Concurrent.of_inter_nonempty_ne ⟨o, x, hox, rfl⟩ ⟨o, y, hoy, rfl⟩
              hray ⟨o, refl_left o x, refl_left o y⟩
          ext p
          simp only [Set.mem_singleton_iff]
          exact ⟨fun hp => hconc.2.2.unique hp ⟨refl_left o x, refl_left o y⟩,
            fun hp => hp ▸ ⟨refl_left p x, refl_left p y⟩⟩
        have hpar_ay : IsParallel (line a y) (line a' y') :=
          hcond x y (H₀ x hx) y' hox.symm hoy.symm hx'_in hy'_oy (hH₀_par x hx) hpar_xy hoax hoxy
        have hy'_eq : y' = H₀ y hy := hH₀_uniq y hy y' hy'_oy hpar_ay
        exact hy'_eq ▸ hpar_xy
    -- Now define H on all of X
    have hob₀ : o ≠ b₀ := fun h => hb₀ (h ▸ refl_left o a)
    have hH_oa_uniq : ∀ (c : X), c ∈ line o a → c ≠ o →
        ∃! c' : X, c' ∈ line o a ∧ IsParallel (line b₀ c) (line (H₀ b₀ hb₀) c') := by
      intro c hc hco
      have hc_not : c ∉ line o b₀ := fun hm =>
        hco ((Concurrent.of_inter_nonempty_ne ⟨o, a, hoa, rfl⟩ ⟨o, b₀, hob₀, rfl⟩
          (fun h => hb₀ (h ▸ refl_right o b₀)) ⟨o, refl_left o a, refl_left o b₀⟩).2.2.unique
          ⟨hc, hm⟩ ⟨refl_left o a, refl_left o b₀⟩)
      have hline_oc : line o c = line o a := line_eq_of_mem (refl_left o a) hc hco.symm
      obtain ⟨c', ⟨hc'oc, hpar⟩, huniq⟩ :=
        existsUnique_parallel_on_ray hAffSp hob₀ (hH₀_ne_o b₀ hb₀).symm (hH₀_mem b₀ hb₀) hc_not
      exact ⟨c', ⟨hline_oc ▸ hc'oc, hpar⟩, fun c'' ⟨h1, h2⟩ => huniq c'' ⟨hline_oc.symm ▸ h1, h2⟩⟩
    let Hfun : X → X := fun x =>
      if hx : x ∉ line o a then H₀ x hx
      else if hxo : x = o then o
      else Classical.choose (hH_oa_uniq x (by push Not at hx; exact hx) hxo)
    have hH_o : Hfun o = o := by
      have ho_in : o ∈ line o a := refl_left o a
      simp [Hfun, ho_in]
    have hH_out : ∀ (x : X) (hx : x ∉ line o a), Hfun x = H₀ x hx := fun x hx => by
      simp [Hfun, hx]
    have hH_in_mem : ∀ (c : X) (hc : c ∈ line o a) (hco : c ≠ o),
        Hfun c ∈ line o a ∧ IsParallel (line b₀ c) (line (H₀ b₀ hb₀) (Hfun c)) := by
      intro c hc hco
      have hnot : ¬ c ∉ line o a := not_not.mpr hc
      simp only [Hfun, hnot, hco, ↓reduceDIte]
      exact (Classical.choose_spec (hH_oa_uniq c hc hco)).1
    have hH_a : Hfun a = a' := by
      have ha_in : a ∈ line o a := refl_right o a
      have hspec := Classical.choose_spec (hH_oa_uniq a ha_in hoa.symm)
      have hnot : ¬ a ∉ line o a := not_not.mpr ha_in
      simp only [Hfun, hnot, hoa.symm, ↓reduceDIte]
      exact (hspec.2 a' ⟨ha', by rw [line_comm b₀ a,
        line_comm (H₀ b₀ hb₀) a']; exact hH₀_par b₀ hb₀⟩).symm
    -- Key lemma: for any b ∉ line o a and c ∈ line o a \ {o}, line b c ∥ line (H₀ b) (Hfun c)
    have hH_cross_par : ∀ (b : X) (hb : b ∉ line o a) (c : X) (hc : c ∈ line o a) (hco : c ≠ o),
        IsParallel (line b c) (line (H₀ b hb) (Hfun c)) := by
      have hdiff_ray : ∀ (b₁ b₂ : X) (hb₁ : b₁ ∉ line o a) (hb₂ : b₂ ∉ line o a)
          (c : X) (hc : c ∈ line o a) (hco : c ≠ o),
          line o b₁ ≠ line o b₂ →
          IsParallel (line b₁ c) (line (H₀ b₁ hb₁) (Hfun c)) →
          IsParallel (line b₂ c) (line (H₀ b₂ hb₂) (Hfun c)) := by
        intro b₁ b₂ hb₁ hb₂ c hc hco hne_ray hpar₁
        have hob₁ : o ≠ b₁ := fun h => hb₁ (h ▸ refl_left o a)
        have hob₂ : o ≠ b₂ := fun h => hb₂ (h ▸ refl_left o a)
        have hline_oc : line o c = line o a := line_eq_of_mem (refl_left o a) hc hco.symm
        have hc_not_ob₂ : c ∉ line o b₂ := fun hm =>
          hco ((Concurrent.of_inter_nonempty_ne ⟨o, a, hoa, rfl⟩ ⟨o, b₂, hob₂, rfl⟩
            (fun h => hb₂ (h ▸ refl_right o b₂)) ⟨o, refl_left o a, refl_left o b₂⟩).2.2.unique
            ⟨hc, hm⟩ ⟨refl_left o a, refl_left o b₂⟩)
        obtain ⟨c'', ⟨hc''_oc, hpar₂⟩, _⟩ :=
          existsUnique_parallel_on_ray hAffSp hob₂ (hH₀_ne_o b₂ hb₂).symm
          (hH₀_mem b₂ hb₂) hc_not_ob₂
        have hc''_oa : c'' ∈ line o a := hline_oc ▸ hc''_oc
        have hc'_oa : Hfun c ∈ line o a := (hH_in_mem c hc hco).1
        suffices heq : c'' = Hfun c by exact heq ▸ hpar₂
        have hb₁b₂ : b₁ ≠ b₂ := fun h => hne_ray (by rw [h])
        have hpar_b : IsParallel (line b₁ b₂) (line (H₀ b₁ hb₁) (H₀ b₂ hb₂)) :=
          hH₀_pair_par b₁ b₂ hb₁ hb₂ hb₁b₂
        by_cases hcol : b₂ ∈ line b₁ c
        · have hl1 : line b₁ c = line b₁ b₂ :=
            (line_eq_of_mem (refl_left b₁ c) hcol hb₁b₂).symm
          have hl2 : line b₂ c = line b₁ b₂ :=
            (line_eq_of_mem hcol (refl_right b₁ c) (fun h => hb₂ (h ▸ hc))).trans hl1
          have hpar_eq : IsParallel (line (H₀ b₁ hb₁) (Hfun c)) (line (H₀ b₁ hb₁) (H₀ b₂ hb₂)) :=
            isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
              ⟨H₀ b₁ hb₁, Hfun c, fun h => hH₀_not b₁ hb₁ (h ▸ hc'_oa), rfl⟩
              ⟨b₁, c, fun h => hb₁ (h ▸ hc), rfl⟩
              ⟨H₀ b₁ hb₁, H₀ b₂ hb₂, fun h => hb₁b₂ (hH₀_inj b₁ b₂ hb₁ hb₂ h), rfl⟩
              (isParallel_symm hpar₁) (hl1 ▸ hpar_b)
          have hline_eq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
            ⟨H₀ b₁ hb₁, refl_left _ _, refl_left _ _⟩).mp hpar_eq
          have hpar_c' : IsParallel (line b₂ c) (line (H₀ b₂ hb₂) (Hfun c)) := by
            rw [hl2]
            have hne_b2c' : H₀ b₂ hb₂ ≠ Hfun c := fun h => hH₀_not b₂ hb₂ (h ▸ hc'_oa)
            have hline2 : line (H₀ b₂ hb₂) (Hfun c) = line (H₀ b₁ hb₁) (H₀ b₂ hb₂) :=
              line_eq_of_mem (refl_right _ _) (hline_eq ▸ refl_right _ _) hne_b2c'
            rw [hline2]
            exact hpar_b
          have huniq := (existsUnique_parallel_on_ray hAffSp hob₂ (hH₀_ne_o b₂ hb₂).symm
            (hH₀_mem b₂ hb₂) hc_not_ob₂).choose_spec.2
          exact (huniq c'' ⟨hc''_oc, hpar₂⟩).trans
            (huniq (Hfun c) ⟨hline_oc.symm ▸ hc'_oa, hpar_c'⟩).symm
        · by_cases hcop : b₂ ∈ flatHull (insert b₁ (line o a))
          · -- Coplanar case: L₁ = line (H₀ b₁) (Hfun c) and L₂ = line (H₀ b₂) c'' meet in P
            set P := flatHull (insert b₁ (line o a))
            have hP : IsPlane P := isPlane_flatHull_insert ⟨o, a, hoa, rfl⟩ hb₁
            have hL₁_sub : line (H₀ b₁ hb₁) (Hfun c) ⊆ P :=
              isFlat_flatHull _ _ (isFlat_flatHull _ o (subset_flatHull _ (Or.inr (refl_left o a)))
                b₁ (subset_flatHull _ (Or.inl rfl)) (hH₀_mem b₁ hb₁)) _
                (subset_flatHull _ (Or.inr hc'_oa))
            have hL₂_sub : line (H₀ b₂ hb₂) c'' ⊆ P :=
              isFlat_flatHull _ _ (isFlat_flatHull _ o (subset_flatHull _ (Or.inr (refl_left o a)))
                b₂ hcop (hH₀_mem b₂ hb₂)) _ (subset_flatHull _ (Or.inr hc''_oa))
            have hL₁ : IsLine (line (H₀ b₁ hb₁) (Hfun c)) :=
              ⟨H₀ b₁ hb₁, Hfun c, fun h => hH₀_not b₁ hb₁ (h ▸ hc'_oa), rfl⟩
            have hL₂ : IsLine (line (H₀ b₂ hb₂) c'') :=
              ⟨H₀ b₂ hb₂, c'', fun h => hH₀_not b₂ hb₂ (h ▸ hc''_oa), rfl⟩
            have hnot_par : ¬ IsParallel (line (H₀ b₁ hb₁) (Hfun c)) (line (H₀ b₂ hb₂) c'') := by
              intro hpar12
              have hpar_bc : IsParallel (line b₁ c) (line b₂ c) :=
                isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine
                  hAffSp.isRegular ⟨b₁, c, fun h => hb₁ (h ▸ hc), rfl⟩ hL₁
                  ⟨b₂, c, fun h => hb₂ (h ▸ hc), rfl⟩ hpar₁
                  (isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine
                    hAffSp.isRegular hL₁ hL₂ ⟨b₂, c, fun h => hb₂ (h ▸ hc), rfl⟩ hpar12
                    (isParallel_symm hpar₂))
              have heq_bc := (isParallel_iff_eq_of_inter_nonempty (isFlat_line b₁ c)
                (isFlat_line b₂ c) ⟨c, refl_right b₁ c, refl_right b₂ c⟩).mp hpar_bc
              exact hcol (heq_bc ▸ refl_left b₂ c)
            have hinter : (line (H₀ b₁ hb₁) (Hfun c) ∩ line (H₀ b₂ hb₂) c'').Nonempty := by
              by_contra hemp
              rw [Set.not_nonempty_iff_eq_empty] at hemp
              apply hnot_par
              rw [isParallel_lines_iff hAffSp.isKRanked_three hL₁ hL₂]
              exact ⟨(rank_mono (Set.union_subset hL₁_sub hL₂_sub)).trans hP.2.le, Or.inr hemp⟩
            rcases hinter with ⟨y', hy'1, hy'2⟩
            by_cases hy'_oa : y' ∈ line o a
            · have h1 : y' = Hfun c :=
                (Concurrent.of_inter_nonempty_ne hL₁ ⟨o, a, hoa, rfl⟩
                  (fun h => hH₀_not b₁ hb₁ (h ▸ refl_left _ _))
                  ⟨Hfun c, refl_right _ _, hc'_oa⟩).2.2.unique ⟨hy'1, hy'_oa⟩
                  ⟨refl_right _ _, hc'_oa⟩
              have h2 : y' = c'' :=
                (Concurrent.of_inter_nonempty_ne hL₂ ⟨o, a, hoa, rfl⟩
                  (fun h => hH₀_not b₂ hb₂ (h ▸ refl_left _ _))
                  ⟨c'', refl_right _ _, hc''_oa⟩).2.2.unique ⟨hy'2, hy'_oa⟩
                  ⟨refl_right _ _, hc''_oa⟩
              exact h2.symm.trans h1
            · obtain ⟨y, hy_not, hy_eq⟩ := hH₀_surj y' hy'_oa
              have hy_ne_b₁ : y ≠ b₁ := fun h => by
                have hy'b₁ : y' = H₀ b₁ hb₁ := hy_eq.symm.trans (by subst h; rfl)
                exact hb₁ (by
                  have hconc : Concurrent (line b₁ c) (line b₂ c) :=
                    Concurrent.of_inter_nonempty_ne ⟨b₁, c, fun h => hb₁ (h ▸ hc), rfl⟩
                      ⟨b₂, c, fun h => hb₂ (h ▸ hc), rfl⟩
                      (fun h => hcol (h ▸ refl_left b₂ c)) ⟨c, refl_right b₁ c, refl_right b₂ c⟩
                  have hpar_y : IsParallel (line b₂ b₁) (line b₂ c) :=
                    isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine
                      hAffSp.isRegular ⟨b₂, b₁, hb₁b₂.symm, rfl⟩ hL₂
                      ⟨b₂, c, fun h => hb₂ (h ▸ hc), rfl⟩
                      (by rw [line_comm b₂ b₁]
                          have heq2 : line (H₀ b₂ hb₂) (H₀ b₁ hb₁) = line (H₀ b₂ hb₂) c'' :=
                            line_eq_of_mem (refl_left _ _) (hy'b₁ ▸ hy'2)
                              (fun e => hb₁b₂ (hH₀_inj b₁ b₂ hb₁ hb₂ e.symm))
                          rw [← heq2, line_comm (H₀ b₂ hb₂) (H₀ b₁ hb₁)]
                          exact hpar_b)
                      (isParallel_symm hpar₂)
                  have heq_b := (isParallel_iff_eq_of_inter_nonempty (isFlat_line b₂ b₁)
                    (isFlat_line b₂ c) ⟨b₂, refl_left _ _, refl_left _ _⟩).mp hpar_y
                  exfalso
                  have hm : b₁ ∈ line b₂ c := by rw [← heq_b]; exact refl_right b₂ b₁
                  exact hcol (by
                    rw [line_comm b₁ c]
                    exact mem_line_left_of_mem hm (fun e => hb₁ (by rw [← e]; exact hc))))
              have hy_ne_b₂ : y ≠ b₂ := fun h => by
                have hy'b₂ : y' = H₀ b₂ hb₂ := hy_eq.symm.trans (by subst h; rfl)
                have hpar_y : IsParallel (line b₁ b₂) (line b₁ c) :=
                  isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine
                    hAffSp.isRegular ⟨b₁, b₂, hb₁b₂, rfl⟩ hL₁
                    ⟨b₁, c, fun h => hb₁ (h ▸ hc), rfl⟩
                    (by have heq1 : line (H₀ b₁ hb₁) (H₀ b₂ hb₂) = line (H₀ b₁ hb₁) (Hfun c) :=
                          line_eq_of_mem (refl_left _ _) (hy'b₂ ▸ hy'1)
                            (fun e => hb₁b₂ (hH₀_inj b₁ b₂ hb₁ hb₂ e))
                        rw [← heq1]; exact hpar_b)
                    (isParallel_symm hpar₁)
                have heq_b := (isParallel_iff_eq_of_inter_nonempty (isFlat_line b₁ b₂)
                  (isFlat_line b₁ c) ⟨b₁, refl_left _ _, refl_left _ _⟩).mp hpar_y
                exact hcol (heq_b ▸ refl_right b₁ b₂)
              have hy_in_1 : y ∈ line b₁ c := by
                have hpar_y1 : IsParallel (line b₁ y) (line b₁ c) :=
                  isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine
                    hAffSp.isRegular ⟨b₁, y, hy_ne_b₁.symm, rfl⟩ hL₁
                    ⟨b₁, c, fun h => hb₁ (h ▸ hc), rfl⟩
                    (by have heq1 : line (H₀ b₁ hb₁) y' = line (H₀ b₁ hb₁) (Hfun c) :=
                          line_eq_of_mem (refl_left _ _) hy'1
                            (fun e => hy_ne_b₁ (hH₀_inj y b₁ hy_not hb₁ (hy_eq.trans e.symm)))
                        rw [← heq1, ← hy_eq]; exact hH₀_pair_par b₁ y hb₁ hy_not hy_ne_b₁.symm)
                    (isParallel_symm hpar₁)
                exact ((isParallel_iff_eq_of_inter_nonempty (isFlat_line b₁ y) (isFlat_line b₁ c)
                  ⟨b₁, refl_left _ _, refl_left _ _⟩).mp hpar_y1) ▸ refl_right b₁ y
              have hy_in_2 : y ∈ line b₂ c := by
                have hpar_y2 : IsParallel (line b₂ y) (line b₂ c) :=
                  isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine
                    hAffSp.isRegular ⟨b₂, y, hy_ne_b₂.symm, rfl⟩ hL₂
                    ⟨b₂, c, fun h => hb₂ (h ▸ hc), rfl⟩
                    (by have heq2 : line (H₀ b₂ hb₂) y' = line (H₀ b₂ hb₂) c'' :=
                          line_eq_of_mem (refl_left _ _) hy'2
                            (fun e => hy_ne_b₂ (hH₀_inj y b₂ hy_not hb₂ (hy_eq.trans e.symm)))
                        rw [← heq2, ← hy_eq]; exact hH₀_pair_par b₂ y hb₂ hy_not hy_ne_b₂.symm)
                    (isParallel_symm hpar₂)
                exact ((isParallel_iff_eq_of_inter_nonempty (isFlat_line b₂ y) (isFlat_line b₂ c)
                  ⟨b₂, refl_left _ _, refl_left _ _⟩).mp hpar_y2) ▸ refl_right b₂ y
              have hyc : y = c :=
                (Concurrent.of_inter_nonempty_ne ⟨b₁, c, fun h => hb₁ (h ▸ hc), rfl⟩
                  ⟨b₂, c, fun h => hb₂ (h ▸ hc), rfl⟩
                  (fun h => hcol (h ▸ refl_left b₂ c))
                  ⟨c, refl_right b₁ c, refl_right b₂ c⟩).2.2.unique
                  ⟨hy_in_1, hy_in_2⟩ ⟨refl_right b₁ c, refl_right b₂ c⟩
              exact absurd (hyc ▸ hc) hy_not
          · -- Non-coplanar case: Q' = flatHull {H₀ b₁, H₀ b₂, Hfun c}
            -- is parallel to flatHull {b₁, b₂, c}
            set Q := flatHull (line b₁ c ∪ line b₁ b₂)
            set Q' := flatHull (line (H₀ b₁ hb₁) (Hfun c) ∪ line (H₀ b₁ hb₁) (H₀ b₂ hb₂))
            have hQ_sub_Q' : IsSubparallel Q Q' :=
              isSubparallel_union_line hAffSp.isProaffine hAffSp.isRegular
                (isFlat_line b₁ c) (isFlat_flatHull _) ⟨b₁, b₂, hb₁b₂, rfl⟩
                (isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
                  (isFlat_line b₁ c) (isFlat_line _ _) (isFlat_flatHull _) hpar₁.1
                  (isSubparallel_of_subset (Set.Subset.trans Set.subset_union_left
                  (subset_flatHull _))))
                (isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
                  (isFlat_line b₁ b₂) (isFlat_line _ _) (isFlat_flatHull _) hpar_b.1
                  (isSubparallel_of_subset (Set.Subset.trans Set.subset_union_right
                  (subset_flatHull _))))
                ⟨b₁, refl_left b₁ c, refl_left b₁ b₂⟩
            have hL₂_sub_Q' : line (H₀ b₂ hb₂) c'' ⊆ Q' := by
              have hsub : IsSubparallel (line (H₀ b₂ hb₂) c'') Q' :=
                isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
                  (isFlat_line _ _) (isFlat_line b₂ c) (isFlat_flatHull _) (isParallel_symm hpar₂).1
                  (isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine
                  hAffSp.isRegular
                    (isFlat_line b₂ c) (isFlat_flatHull _) (isFlat_flatHull _)
                    (isSubparallel_of_subset (isFlat_flatHull _ b₂
                      (subset_flatHull _ (Or.inr (refl_right b₁ b₂))) c
                      (subset_flatHull _ (Or.inl (refl_right b₁ c)))))
                    hQ_sub_Q')
              exact (isSubparallel_iff_subset_of_inter_nonempty (isFlat_flatHull _)
                ⟨H₀ b₂ hb₂, refl_left _ _, subset_flatHull _ (Or.inr (refl_right _ _))⟩).mp hsub
            by_contra hne_c
            have hoa_sub_Q' : line o a ⊆ Q' := by
              rw [← line_eq_of_mem hc''_oa hc'_oa hne_c]
              exact isFlat_flatHull _ c'' (hL₂_sub_Q' (refl_right _ _)) (Hfun c)
                (subset_flatHull _ (Or.inl (refl_right _ _)))
            have hP_sub_Q' : flatHull (insert b₁ (line o a)) ⊆ Q' := by
              have hb₁_in_Q' : b₁ ∈ Q' := by
                have hline : line o (H₀ b₁ hb₁) = line o b₁ :=
                  line_eq_of_mem (refl_left o b₁) (hH₀_mem b₁ hb₁) (hH₀_ne_o b₁ hb₁).symm
                exact isFlat_flatHull _ o (hoa_sub_Q' (refl_left o a)) (H₀ b₁ hb₁)
                  (subset_flatHull _ (Or.inl (refl_left _ _)))
                  (by rw [hline]; exact refl_right o b₁)
              exact flatHull_minimal (isFlat_flatHull _) (Set.insert_subset hb₁_in_Q' hoa_sub_Q')
            have hrk_Q' : rank Q' ≤ 3 := by
              have hsub : line (H₀ b₁ hb₁) (Hfun c) ∪ line (H₀ b₁ hb₁) (H₀ b₂ hb₂) ⊆
                  flatHull ({H₀ b₁ hb₁, Hfun c, H₀ b₂ hb₂} : Set X) :=
                Set.union_subset
                  (isFlat_flatHull _ _ (subset_flatHull _ (by simp)) _
                  (subset_flatHull _ (by simp)))
                  (isFlat_flatHull _ _ (subset_flatHull _ (by simp)) _
                  (subset_flatHull _ (by simp)))
              calc rank Q'
                  = rank (line (H₀ b₁ hb₁) (Hfun c) ∪ line (H₀ b₁ hb₁) (H₀ b₂ hb₂)) :=
                      rank_flatHull _
                _ ≤ rank (flatHull ({H₀ b₁ hb₁, Hfun c, H₀ b₂ hb₂} : Set X)) := rank_mono hsub
                _ = rank ({H₀ b₁ hb₁, Hfun c, H₀ b₂ hb₂} : Set X) := rank_flatHull _
                _ ≤ Cardinal.mk ({H₀ b₁ hb₁, Hfun c, H₀ b₂ hb₂} : Set X) := rank_le_mk _
                _ ≤ 3 := mk_triple_le_three _ _ _
            have hP_eq_Q' : flatHull (insert b₁ (line o a)) = Q' := by
              have hP := isPlane_flatHull_insert ⟨o, a, hoa, rfl⟩ hb₁
              have hrk_eq : rank (flatHull (insert b₁ (line o a))) = rank Q' :=
                le_antisymm (rank_mono hP_sub_Q') (hP.2.symm ▸ hrk_Q')
              exact hAffSp.isKRanked_three _ _ (isFlat_flatHull _) (isFlat_flatHull _)
                hP_sub_Q' hrk_eq (hP.2 ▸ by norm_num) hP.2.le
            have hb₂_in_P : b₂ ∈ flatHull (insert b₁ (line o a)) := by
              rw [hP_eq_Q']
              have hline : line o (H₀ b₂ hb₂) = line o b₂ :=
                line_eq_of_mem (refl_left o b₂) (hH₀_mem b₂ hb₂) (hH₀_ne_o b₂ hb₂).symm
              exact isFlat_flatHull _ o (hoa_sub_Q' (refl_left o a)) (H₀ b₂ hb₂)
                (subset_flatHull _ (Or.inr (refl_right _ _))) (hline ▸ refl_right o b₂)
            exact hcop hb₂_in_P
      intro b hb c hc hco
      by_cases hray : line o b₀ = line o b
      · obtain ⟨d, hd_mem, hda, hdb₀⟩ := hAffSp.isLong_three.exists_third_point
          (fun h : a = b₀ => hb₀ (h ▸ refl_right o a))
        have hd_not_oa : d ∉ line o a := fun hm =>
          hb₀ (line_eq_of_mem (refl_right o a) hm hda.symm ▸
            line_eq_of_mem (refl_left a b₀) hd_mem hda.symm ▸ refl_right a b₀)
        have hray_d : line o b₀ ≠ line o d := fun he => by
          have hconc : Concurrent (line o b₀) (line a b₀) :=
            Concurrent.of_inter_nonempty_ne ⟨o, b₀, hob₀, rfl⟩
              ⟨a, b₀, fun h => hb₀ (h ▸ refl_right o a), rfl⟩
              (fun h => hb₀ (by
                have ha : a ∈ line o b₀ := by rw [h]; exact refl_left a b₀
                rw [line_eq_of_mem (refl_left o b₀) ha hoa]
                exact refl_right o b₀))
              ⟨b₀, refl_right o b₀, refl_right a b₀⟩
          exact hdb₀ (hconc.2.2.unique ⟨he ▸ refl_right o d, hd_mem⟩
            ⟨refl_right o b₀, refl_right a b₀⟩)
        have hd_par := hdiff_ray b₀ d hb₀ hd_not_oa c hc hco hray_d (hH_in_mem c hc hco).2
        exact hdiff_ray d b hd_not_oa hb c hc hco (hray ▸ hray_d.symm) hd_par
      · exact hdiff_ray b₀ b hb₀ hb c hc hco hray (hH_in_mem c hc hco).2
    -- Hfun is bijective and maps every line to a parallel line
    have hH_ne_o_of_ne : ∀ {x : X}, x ≠ o → Hfun x ≠ o := by
      intro x hxo
      by_cases hx : x ∉ line o a
      · rw [hH_out x hx]; exact hH₀_ne_o x hx
      · push Not at hx
        intro heq
        have hpar := (hH_in_mem x hx hxo).2
        rw [heq, line_comm (H₀ b₀ hb₀) o, line_eq_of_mem (refl_left o b₀) (hH₀_mem b₀ hb₀)
          (hH₀_ne_o b₀ hb₀).symm] at hpar
        have heq_l := (isParallel_iff_eq_of_inter_nonempty (isFlat_line b₀ x) (isFlat_line o b₀)
          ⟨b₀, refl_left b₀ x, refl_right o b₀⟩).mp hpar
        have hxo' : x = o :=
          (Concurrent.of_inter_nonempty_ne ⟨o, a, hoa, rfl⟩ ⟨o, b₀, hob₀, rfl⟩
            (fun h => hb₀ (h ▸ refl_right o b₀)) ⟨o, refl_left o a, refl_left o b₀⟩).2.2.unique
            ⟨hx, heq_l ▸ refl_right b₀ x⟩ ⟨refl_left o a, refl_left o b₀⟩
        exact hxo hxo'
    have hH_bij : Function.Bijective Hfun := by
      constructor
      · intro x y hxy
        by_cases hxo : x = o
        · subst hxo
          by_contra hyo
          exact hH_ne_o_of_ne (Ne.symm hyo) (hxy.symm.trans hH_o)
        · by_cases hyo : y = o
          · subst hyo
            exact absurd (hxy.trans hH_o) (hH_ne_o_of_ne hxo)
          · by_cases hx : x ∉ line o a
            · by_cases hy : y ∉ line o a
              · rw [hH_out x hx, hH_out y hy] at hxy
                exact hH₀_inj x y hx hy hxy
              · push Not at hy
                exfalso
                rw [hH_out x hx] at hxy
                exact hH₀_not x hx (hxy ▸ (hH_in_mem y hy hyo).1)
            · push Not at hx
              by_cases hy : y ∉ line o a
              · exfalso
                rw [hH_out y hy] at hxy
                exact hH₀_not y hy (hxy.symm ▸ (hH_in_mem x hx hxo).1)
              · push Not at hy
                have hpar : IsParallel (line b₀ x) (line b₀ y) :=
                  isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine
                    hAffSp.isRegular ⟨b₀, x, fun h => hb₀ (h ▸ hx), rfl⟩
                    ⟨H₀ b₀ hb₀, Hfun x, fun h => hH₀_not b₀ hb₀ (h ▸ (hH_in_mem x hx hxo).1), rfl⟩
                    ⟨b₀, y, fun h => hb₀ (h ▸ hy), rfl⟩
                    (hH_in_mem x hx hxo).2 (hxy ▸ isParallel_symm (hH_in_mem y hy hyo).2)
                have heq_l := (isParallel_iff_eq_of_inter_nonempty (isFlat_line b₀ x)
                  (isFlat_line b₀ y) ⟨b₀, refl_left _ _, refl_left _ _⟩).mp hpar
                have hconc : Concurrent (line b₀ x) (line o a) :=
                  Concurrent.of_inter_nonempty_ne ⟨b₀, x, fun h => hb₀ (h ▸ hx), rfl⟩
                    ⟨o, a, hoa, rfl⟩ (fun h => hb₀ (h ▸ refl_left b₀ x))
                    ⟨x, refl_right b₀ x, hx⟩
                exact (hconc.2.2.unique ⟨heq_l ▸ refl_right b₀ y, hy⟩ ⟨refl_right b₀ x, hx⟩).symm
      · intro y
        by_cases hyo : y = o
        · exact ⟨o, hH_o.trans hyo.symm⟩
        · by_cases hy : y ∉ line o a
          · obtain ⟨x, hx, hxy⟩ := hH₀_surj y hy
            exact ⟨x, (hH_out x hx).trans hxy⟩
          · push Not at hy
            have hy_not_ob₀ : y ∉ line o b₀ := fun hm =>
              hyo ((Concurrent.of_inter_nonempty_ne ⟨o, a, hoa, rfl⟩ ⟨o, b₀, hob₀, rfl⟩
                (fun h => hb₀ (h ▸ refl_right o b₀)) ⟨o, refl_left o a, refl_left o b₀⟩).2.2.unique
                ⟨hy, hm⟩ ⟨refl_left o a, refl_left o b₀⟩)
            have hline_ob₀ : line o (H₀ b₀ hb₀) = line o b₀ :=
              line_eq_of_mem (refl_left o b₀) (hH₀_mem b₀ hb₀) (hH₀_ne_o b₀ hb₀).symm
            obtain ⟨x, ⟨hx_oy, hpar⟩, _⟩ :=
              existsUnique_parallel_on_ray hAffSp (hH₀_ne_o b₀ hb₀).symm hob₀
                (hline_ob₀.symm ▸ refl_right o b₀) (hline_ob₀.symm ▸ hy_not_ob₀)
            have hx_oa : x ∈ line o a := (line_eq_of_mem (refl_left o a) hy (Ne.symm hyo)) ▸ hx_oy
            have hxo : x ≠ o := by
              intro heq
              rw [heq, line_comm b₀ o, ← hline_ob₀] at hpar
              have heq_l := (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _)
                (isFlat_line _ _) ⟨H₀ b₀ hb₀, refl_left _ _, refl_right _ _⟩).mp hpar
              exact hy_not_ob₀ (hline_ob₀ ▸ heq_l ▸ refl_right _ _)
            refine ⟨x, ?_⟩
            have huniq := (Classical.choose_spec (hH_oa_uniq x hx_oa hxo)).2
            have hnot : ¬ x ∉ line o a := not_not.mpr hx_oa
            simp only [Hfun, hnot, hxo, ↓reduceDIte]
            exact (huniq y ⟨hy, isParallel_symm hpar⟩).symm
    have hH_par : ∀ {x y : X}, x ≠ y → IsParallel (line (Hfun x) (Hfun y)) (line x y) := by
      intro x y hxy
      by_cases hxo : x = o
      · subst hxo
        rw [hH_o]
        by_cases hy : y ∉ line x a
        · rw [hH_out y hy, line_eq_of_mem (refl_left x y) (hH₀_mem y hy) (hH₀_ne_o y hy).symm]
          exact isParallel_refl _
        · push Not at hy
          rw [line_eq_of_mem (refl_left x a) (hH_in_mem y hy hxy.symm).1
            (hH_ne_o_of_ne hxy.symm).symm, line_eq_of_mem (refl_left x a) hy hxy]
          exact isParallel_refl _
      · by_cases hyo : y = o
        · subst hyo
          rw [hH_o, line_comm (Hfun x) y, line_comm x y]
          by_cases hx : x ∉ line y a
          · rw [hH_out x hx, line_eq_of_mem (refl_left y x) (hH₀_mem x hx) (hH₀_ne_o x hx).symm]
            exact isParallel_refl _
          · push Not at hx
            rw [line_eq_of_mem (refl_left y a) (hH_in_mem x hx hxy).1 (hH_ne_o_of_ne hxy).symm,
              line_eq_of_mem (refl_left y a) hx hxy.symm]
            exact isParallel_refl _
        · by_cases hx : x ∉ line o a
          · by_cases hy : y ∉ line o a
            · rw [hH_out x hx, hH_out y hy]
              exact isParallel_symm (hH₀_pair_par x y hx hy hxy)
            · push Not at hy
              rw [hH_out x hx]
              exact isParallel_symm (hH_cross_par x hx y hy hyo)
          · push Not at hx
            by_cases hy : y ∉ line o a
            · rw [hH_out y hy, line_comm (Hfun x) _, line_comm x y]
              exact isParallel_symm (hH_cross_par y hy x hx hxo)
            · push Not at hy
              have hne' : Hfun x ≠ Hfun y := fun h => hxy (hH_bij.1 h)
              rw [line_eq_of_mem (hH_in_mem x hx hxo).1 (hH_in_mem y hy hyo).1 hne',
                line_eq_of_mem hx hy hxy]
              exact isParallel_refl _
    -- Upgrade Hfun to LinerEquiv X X
    have hmap_L : ∀ {x y z : X}, Liner.L x y z → Liner.L (Hfun x) (Hfun y) (Hfun z) := by
      intro x y z h
      by_cases hxz : x = z
      · subst hxz; rw [Liner.identity h]; exact refl_left _ _
      · by_cases hxy : x = y
        · subst hxy; exact refl_left _ _
        · have hline : line x y = line x z := line_eq_of_mem (refl_left x z) h hxy
          have hpar := isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine
            hAffSp.isRegular ⟨_, _, fun e => hxy (hH_bij.1 e), rfl⟩ ⟨x, z, hxz, rfl⟩
            ⟨_, _, fun e => hxz (hH_bij.1 e), rfl⟩ (hline ▸ hH_par hxy)
            (isParallel_symm (hH_par hxz))
          have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
            ⟨Hfun x, refl_left _ _, refl_left _ _⟩).mp hpar
          change Hfun y ∈ line (Hfun x) (Hfun z)
          rw [← heq]; exact refl_right _ _
    let Heq : X ≃ X := Equiv.ofBijective Hfun hH_bij
    have hHinv_par : ∀ {x y : X}, x ≠ y →
      IsParallel (line (Heq.symm x) (Heq.symm y)) (line x y) := by
      intro x y hxy
      have h1 := hH_par (x := Heq.symm x) (y := Heq.symm y) (fun e => hxy (Heq.symm.injective e))
      change IsParallel (line (Heq (Heq.symm x)) (Heq (Heq.symm y)))
        (line (Heq.symm x) (Heq.symm y)) at h1
      rw [Heq.apply_symm_apply, Heq.apply_symm_apply] at h1
      exact isParallel_symm h1
    let H : LinerEquiv X X :=
      { toEquiv := Heq
        map_L_iff := by
          intro x y z
          constructor
          · intro h
            by_cases hxz : x = z
            · subst hxz; exact (Heq.injective (Liner.identity h)) ▸ refl_left _ _
            · by_cases hxy : x = y
              · subst hxy; exact refl_left _ _
              · have hline : line (Heq x) (Heq y) = line (Heq x) (Heq z) :=
                  line_eq_of_mem (refl_left _ _) h (fun e => hxy (Heq.injective e))
                have hpar := isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine
                  hAffSp.isRegular ⟨x, y, hxy, rfl⟩
                  ⟨Heq x, Heq z, fun e => hxz (Heq.injective e), rfl⟩ ⟨x, z, hxz, rfl⟩
                  (hline ▸ isParallel_symm (hH_par hxy)) (hH_par hxz)
                have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _)
                  (isFlat_line _ _) ⟨x, refl_left _ _, refl_left _ _⟩).mp hpar
                change y ∈ line x z
                rw [← heq]; exact refl_right x y
          · exact hmap_L }
    have hHdil : IsDilation H := by
      intro L hL
      rcases hL with ⟨x, y, hxy, rfl⟩
      rw [LinerEquiv.image_line]
      exact hH_par hxy
    refine ⟨H, ⟨hHdil, ?_⟩, hH_o, hH_a⟩
    by_cases h1 : H = 1
    · exact Or.inl h1
    · exact Or.inr ⟨o, hH_o, fun y hy =>
        hHdil.fixSet_subsingleton_of_ne_one hAffSp.three_le_rank h1 hy hH_o⟩

end Liner
