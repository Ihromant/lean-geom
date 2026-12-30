import LeanGeom.Liner.Ternar.Subternar
import LeanGeom.Liner.Completion.Normal
import LeanGeom.Liner.Spread.CompletelyRegular
import LeanGeom.Liner.Axioms.Projective
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Subternar Order Bound and Characteristic of a Ternar (Chapter 28, §28.1 & §28.3)

Formalizes:
- Proposition 28.1.6 (`Ternar.IsSubternar.card_sq_eq_or_le`)
- Definition 28.3.1 (`Ternar.char`)
- Remark 28.3.2 (`Ternar.isMinimal_iff_char_eq_mk`)
- Proposition 28.3.3 (2) (`Ternar.char_eq_or_sq_eq_or_le`)

Note: Proposition 28.3.3 (1) (`p ≤ 10 → p ∈ {2, 3, 5, 7, 9}`) depends on the external
non-existence of a projective plane of order 10 (Lam–Thiel–Swiercz) and future-chapter
results (Corollary 38.6.2, Remark 28.5.11), so it is not formalized here.
-/

namespace Liner

universe u

open Cardinal

section SubternarOrderBound

variable {R : Type u} (M : Ternar R)

private lemma TernarPlane.mk_vertLine (c : R) :
    #(TernarPlane.vertLine M c) = #R := by
  refine Cardinal.mk_congr
    { toFun := fun p => p.1.2
      invFun := fun y => ⟨(c, y), rfl⟩
      left_inv := fun ⟨⟨x, y⟩, h⟩ => Subtype.ext (Prod.ext h.symm rfl)
      right_inv := fun _ => rfl }

private lemma TernarPlane.mk_nonVertLine (a b : R) :
    #(TernarPlane.nonVertLine M a b) = #R := by
  refine Cardinal.mk_congr
    { toFun := fun p => p.1.1
      invFun := fun x => ⟨(x, M.T x a b), rfl⟩
      left_inv := fun ⟨⟨x, y⟩, h⟩ => Subtype.ext (Prod.ext rfl h.symm)
      right_inv := fun _ => rfl }

private lemma TernarPlane.isParallel_vertLine (hAP : IsAffinePlane (TernarPlane M)) (c₁ c₂ : R) :
    IsParallel (TernarPlane.vertLine M c₁) (TernarPlane.vertLine M c₂) := by
  rw [hAP.isParallel_iff (TernarPlane.isLine_vertLine M c₁) (TernarPlane.isLine_vertLine M c₂)]
  by_cases h : c₁ = c₂
  · exact Or.inl (by rw [h])
  · right
    exact Set.eq_empty_iff_forall_notMem.mpr fun ⟨x, y⟩ ⟨h1, h2⟩ => h (h1.symm.trans h2)

private lemma TernarPlane.isParallel_nonVertLine (hAP : IsAffinePlane (TernarPlane M))
    (a b₁ b₂ : R) :
    IsParallel (TernarPlane.nonVertLine M a b₁) (TernarPlane.nonVertLine M a b₂) := by
  rw [hAP.isParallel_iff (TernarPlane.isLine_nonVertLine M a b₁)
    (TernarPlane.isLine_nonVertLine M a b₂)]
  by_cases h : b₁ = b₂
  · exact Or.inl (by rw [h])
  · right
    exact Set.eq_empty_iff_forall_notMem.mpr fun ⟨x, y⟩ ⟨h1, h2⟩ =>
      h ((M.t2 a x y).unique h1.symm h2.symm)

private lemma TernarPlane.not_isParallel_vert_nonVert (hAP : IsAffinePlane (TernarPlane M))
    (c a b : R) :
    ¬ IsParallel (TernarPlane.vertLine M c) (TernarPlane.nonVertLine M a b) := by
  rw [hAP.isParallel_iff (TernarPlane.isLine_vertLine M c) (TernarPlane.isLine_nonVertLine M a b)]
  rintro (heq | hdisj)
  · have hmem : (M.zero, M.T M.zero a b) ∈ TernarPlane.vertLine M c := by
      rw [heq]; rfl
    have hmem' : (M.one, M.T M.one a b) ∈ TernarPlane.vertLine M c := by
      rw [heq]; rfl
    exact M.zero_ne_one (hmem.trans hmem'.symm)
  · have hmem : (c, M.T c a b) ∈ TernarPlane.vertLine M c ∩ TernarPlane.nonVertLine M a b :=
      ⟨rfl, rfl⟩
    rw [hdisj] at hmem
    exact hmem

private lemma TernarPlane.not_isParallel_nonVert_of_ne (hAP : IsAffinePlane (TernarPlane M))
    {a c : R} (hac : a ≠ c) (b d : R) :
    ¬ IsParallel (TernarPlane.nonVertLine M a b) (TernarPlane.nonVertLine M c d) := by
  rw [hAP.isParallel_iff (TernarPlane.isLine_nonVertLine M a b)
    (TernarPlane.isLine_nonVertLine M c d)]
  rintro (heq | hdisj)
  · have h0 : (M.zero, M.T M.zero a b) ∈ TernarPlane.nonVertLine M c d := by
      rw [← heq]; rfl
    have h1 : (M.one, M.T M.one a b) ∈ TernarPlane.nonVertLine M c d := by
      rw [← heq]; rfl
    exact M.zero_ne_one ((M.t3 a b c d hac).unique h0 h1)
  · obtain ⟨x, hx, _⟩ := M.t3 a b c d hac
    have hmem : (x, M.T x a b) ∈
        TernarPlane.nonVertLine M a b ∩ TernarPlane.nonVertLine M c d := ⟨rfl, hx⟩
    rw [hdisj] at hmem
    exact hmem

/-- Proposition 28.1.6: If `S` is a subternar of a ternar `M` with `#S < #R`, then
`#S ^ 2 = #R` or `#S ^ 2 + #S ≤ #R`. -/
theorem Ternar.IsSubternar.card_sq_eq_or_le {M : Ternar R} {S : Set R}
    (hS : M.IsSubternar S) (hlt : #S < #R) :
    #S ^ 2 = #R ∨ #S ^ 2 + #S ≤ #R := by
  by_cases hinf : Infinite R
  · right
    have hRinf : ℵ₀ ≤ #R := Cardinal.aleph0_le_mk R
    by_cases hSinf : ℵ₀ ≤ #S
    · rw [sq, Cardinal.mul_eq_self hSinf, Cardinal.add_eq_self hSinf]
      exact hlt.le
    · push Not at hSinf
      have hsq : #S ^ 2 < ℵ₀ := by
        rw [sq]
        exact Cardinal.mul_lt_aleph0 hSinf hSinf
      exact (Cardinal.add_lt_aleph0 hsq hSinf).le.trans hRinf
  · rw [not_infinite_iff_finite] at hinf
    have : Finite R := hinf
    have : Fintype R := Fintype.ofFinite R
    have : Fintype S := Fintype.ofFinite S
    set n : ℕ := Fintype.card R
    set p : ℕ := Fintype.card S
    have hRcard : #R = (n : Cardinal.{u}) := Cardinal.mk_fintype R
    have hScard : #S = (p : Cardinal.{u}) := Cardinal.mk_fintype S
    have hp_lt_n : p < n := by
      rw [← Nat.cast_lt (α := Cardinal.{u}), ← hScard, ← hRcard]
      exact hlt
    have hp_ge2 : 2 ≤ p :=
      Fintype.one_lt_card_iff.mpr
        ⟨⟨M.zero, hS.zero_mem⟩, ⟨M.one, hS.one_mem⟩,
          fun h => M.zero_ne_one (congrArg Subtype.val h)⟩
    have hn_ge3 : 3 ≤ n := by omega
    have h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one := by
      by_contra hall
      push Not at hall
      classical
      have hsub : (Finset.univ : Finset R) ⊆ {M.zero, M.one} := fun x _ => by
        by_cases h0 : x = M.zero
        · simp [h0]
        · simp [hall x h0]
      have hle : n ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    have hAP : IsAffinePlane (TernarPlane M) := (TernarPlane.ternarPlane_isAffinePlane M h3).1
    have hCR : IsCompletelyRegular (TernarPlane M) :=
      isCompletelyRegular_of_isAffine_of_isRegular hAP.isAffine hAP.isRegular
    have h3rk : IsKRanked (TernarPlane M) 3 := hCR.1
    let : Liner (SpreadCompletion (TernarPlane M)) := spreadCompletionLiner h3rk
    have hProjX : IsProjective (SpreadCompletion (TernarPlane M)) := by
      obtain ⟨h3rk', hProj', _⟩ :=
        spreadCompletion_isProjective_and_three_long_of_three_long hCR hAP.isLong_three
      exact hProj'
    have hSpread : ∀ L : Set (TernarPlane M), IsLine L → IsSpreadingLine L :=
      ((isRegular_and_isPlayfair_iff_isKRanked_three_and_forall_isSpreadingLine).mp
        ⟨hAP.isRegular, hAP.isPlayfair⟩).2
    -- Boundary directions: vertical and slope `a` for each `a : R`.
    let vertDir : Boundary (TernarPlane M) :=
      Boundary.ofSpreading (hSpread _ (TernarPlane.isLine_vertLine M M.zero))
    let slopeDir : R → Boundary (TernarPlane M) := fun a =>
      Boundary.ofSpreading (hSpread _ (TernarPlane.isLine_nonVertLine M a M.zero))
    have hvert_mem : ∀ c : R, TernarPlane.vertLine M c ∈ vertDir.1 := fun c =>
      ⟨TernarPlane.isLine_vertLine M c, TernarPlane.isParallel_vertLine M hAP c M.zero⟩
    have hslope_mem : ∀ a b : R, TernarPlane.nonVertLine M a b ∈ (slopeDir a).1 := fun a b =>
      ⟨TernarPlane.isLine_nonVertLine M a b, TernarPlane.isParallel_nonVertLine M hAP a b M.zero⟩
    have hvert_ne_slope : ∀ a : R, vertDir ≠ slopeDir a := fun a heq => by
      have hmem : TernarPlane.vertLine M M.zero ∈ (slopeDir a).1 :=
        heq ▸ hvert_mem M.zero
      exact TernarPlane.not_isParallel_vert_nonVert M hAP M.zero a M.zero hmem.2
    have hslope_inj : Function.Injective slopeDir := fun a c heq => by
      by_contra hac
      have hmem : TernarPlane.nonVertLine M a M.zero ∈ (slopeDir c).1 :=
        heq ▸ hslope_mem a M.zero
      exact TernarPlane.not_isParallel_nonVert_of_ne M hAP hac M.zero M.zero hmem.2
    have hbdry_eq : ∀ d : Boundary (TernarPlane M), d = vertDir ∨ ∃ a : R, d = slopeDir a := by
      intro d
      obtain ⟨L, hLsp, hd⟩ := d.2
      have hL : L ∈ d.1 := hd ▸ mem_parallelClass_self hLsp.1
      have hL_line : IsLine L := hLsp.1
      rw [TernarPlane.isLine_iff] at hL_line
      rcases hL_line with ⟨c, rfl⟩ | ⟨a, b, rfl⟩
      · exact Or.inl (Boundary.eq_of_mem_mem hL (hvert_mem c))
      · exact Or.inr ⟨a, Boundary.eq_of_mem_mem hL (hslope_mem a b)⟩
    have hmk_bdry : #(Boundary (TernarPlane M)) = (n + 1 : ℕ) := by
      have e : Option R ≃ Boundary (TernarPlane M) :=
        Equiv.ofBijective
          (fun o => match o with | none => vertDir | some a => slopeDir a)
          ⟨by
            rintro (rfl | a) (rfl | c) h
            · rfl
            · exact absurd h (hvert_ne_slope c)
            · exact absurd h.symm (hvert_ne_slope a)
            · exact congrArg some (hslope_inj h),
           by
            intro d
            rcases hbdry_eq d with rfl | ⟨a, rfl⟩
            · exact ⟨none, rfl⟩
            · exact ⟨some a, rfl⟩⟩
      rw [← Cardinal.mk_congr e, Cardinal.mk_option, hRcard, Nat.cast_add, Nat.cast_one]
    -- Show `HasProjectiveOrder (SpreadCompletion (TernarPlane M)) n`.
    have hOrdX : HasProjectiveOrder (SpreadCompletion (TernarPlane M)) n := by
      refine ⟨hProjX, (isKBalancedWith_two_iff _).mpr fun Λ hΛ => ?_⟩
      by_cases hne : (Sum.inl ⁻¹' Λ).Nonempty
      · obtain ⟨hL, hbdry⟩ := spreadCompletion_line_inter_carrier h3rk hΛ hne
        have hLsp : IsSpreadingLine (Sum.inl ⁻¹' Λ) := hSpread _ hL
        have hΛ_eq : Λ = insert (Sum.inr (Boundary.ofSpreading hLsp))
            (Sum.inl '' (Sum.inl ⁻¹' Λ)) := by
          have hL_compl := spreadCompletion_line_of_isSpreadingLine h3rk hLsp
          obtain ⟨a, ha, b, hb, hab⟩ := hL.exists_two_ne
          exact hΛ.eq_of_mem_two hL_compl
            ha hb (Or.inr ⟨a, ha, rfl⟩) (Or.inr ⟨b, hb, rfl⟩) (fun h => hab (Sum.inl.inj h))
        rw [hΛ_eq, Cardinal.mk_insert (by rintro ⟨x, _, h⟩; cases h),
          Cardinal.mk_image_eq Sum.inl_injective]
        rw [TernarPlane.isLine_iff] at hL
        rcases hL with ⟨c, hc⟩ | ⟨a, b, hab⟩
        · rw [hc, TernarPlane.mk_vertLine, hRcard, Nat.cast_add, Nat.cast_one]
        · rw [hab, TernarPlane.mk_nonVertLine, hRcard, Nat.cast_add, Nat.cast_one]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have hΛ_sub : Λ ⊆ Sum.inr '' (Set.univ : Set (Boundary (TernarPlane M))) := by
          rintro (x | d) hx
          · exfalso
            have : x ∈ (Sum.inl ⁻¹' Λ : Set (TernarPlane M)) := hx
            rw [hne] at this
            exact this
          · exact ⟨d, trivial, rfl⟩
        obtain ⟨u, hu, v, hv, huv⟩ := hΛ.exists_two_ne
        obtain ⟨d₁, _, rfl⟩ := hΛ_sub hu
        obtain ⟨d₂, _, rfl⟩ := hΛ_sub hv
        have hd12 : d₁ ≠ d₂ := fun h => huv (congrArg Sum.inr h)
        have hΛ_eq : Λ = Sum.inr '' (Set.univ : Set (Boundary (TernarPlane M))) := by
          apply Set.Subset.antisymm hΛ_sub
          rintro _ ⟨d, _, rfl⟩
          -- Any two boundary points lie on the boundary line, which equals `Λ`.
          obtain ⟨A, hAd1, hA⟩ : ∃ A ∈ d₁.1, True := by
            obtain ⟨L, hLsp, hd⟩ := d₁.2
            exact ⟨L, hd ▸ mem_parallelClass_self hLsp.1, trivial⟩
          obtain ⟨B, hBd2, hB⟩ : ∃ B ∈ d₂.1, True := by
            obtain ⟨L, hLsp, hd⟩ := d₂.2
            exact ⟨L, hd ▸ mem_parallelClass_self hLsp.1, trivial⟩
          have hnotpar : ¬ IsParallel A B := fun hpar => by
            have hA_in : A ∈ d₂.1 := by
              rw [← d₂.parallelClass_eq hBd2]
              exact ⟨(d₁.isSpreadingLine_of_mem hAd1).1, hpar⟩
            exact hd12 (Boundary.eq_of_mem_mem hAd1 hA_in)
          obtain ⟨q, hq, _⟩ := hAP.existsUnique_inter_of_not_isParallel
            (d₁.isSpreadingLine_of_mem hAd1).1 (d₂.isSpreadingLine_of_mem hBd2).1 hnotpar
          have hbd :=
            spreadCompletion_line_boundary (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular
            hΛ hd12 hu hv hAd1 hBd2 ⟨q, hq⟩
          rw [hbd]
          refine ⟨d, ?_, rfl⟩
          obtain ⟨L, hLsp, hd⟩ := d.2
          have hL_in : L ∈ d.1 := hd ▸ mem_parallelClass_self hLsp.1
          have hflat : flatHull (A ∪ B) = Set.univ := by
            have hPl : IsPlane (flatHull (A ∪ B)) :=
              (Concurrent.of_inter_nonempty_ne (d₁.isSpreadingLine_of_mem hAd1).1
                (d₂.isSpreadingLine_of_mem hBd2).1 (fun h => hnotpar (h ▸ isParallel_refl A))
                ⟨q, hq⟩).isPlane_flatHull_union
            exact hAP.isKRanked_three _ _ (isFlat_flatHull _) isFlat_univ (Set.subset_univ _)
              (hPl.2.trans hAP.isPlaneLiner.symm) (by rw [hPl.2]; exact Cardinal.natCast_lt_aleph0)
              (by rw [hPl.2])
          exact ⟨L, hL_in, hflat ▸ Set.subset_univ _⟩
        rw [hΛ_eq, Cardinal.mk_image_eq Sum.inr_injective, Cardinal.mk_univ, hmk_bdry]
    -- Define the projective subplane `P ⊆ SpreadCompletion (TernarPlane M)` corresponding to `S`.
    let P_aff : Set (TernarPlane M) := {q | q.1 ∈ S ∧ q.2 ∈ S}
    let P_bdry : Set (Boundary (TernarPlane M)) :=
      {d | d = vertDir ∨ ∃ a ∈ S, d = slopeDir a}
    let P : Set (SpreadCompletion (TernarPlane M)) :=
      (Sum.inl '' P_aff) ∪ (Sum.inr '' P_bdry)
    have hS_iff := (M.isSubternar_iff S).mp hS
    -- Helper: classify every line of `P` and compute its cardinality `p + 1`.
    have hP_line_card : ∀ u v : P, u ≠ v →
        #(line u v : Set P) = (p + 1 : ℕ) := by
      intro u v huv
      have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
      rw [line_subliner_eq_preimage u v]
      -- Case analysis on whether `u.1, v.1` are affine or boundary points.
      rcases u.2 with ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, hu⟩ | ⟨d₁, hd₁, hu⟩ <;>
        rcases v.2 with ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, hv⟩ | ⟨d₂, hd₂, hv⟩
      · -- Both affine: `(x₁, y₁)` and `(x₂, y₂)` in `S × S`.
        by_cases hx : x₁ = x₂
        · -- Vertical line `vertLine M x₁` + `vertDir`.
          subst hx
          have hy : y₁ ≠ y₂ := fun h => huv' (by rw [← hu, ← hv, h])
          have hL : line u.1 v.1 = insert (Sum.inr vertDir)
              (Sum.inl '' TernarPlane.vertLine M x₁) := by
            have hsp := hSpread _ (TernarPlane.isLine_vertLine M x₁)
            have hL_compl := spreadCompletion_line_of_isSpreadingLine h3rk hsp
            have hdir : Boundary.ofSpreading hsp = vertDir :=
              Boundary.eq_of_mem_mem (Boundary.mem_ofSpreading hsp) (hvert_mem x₁)
            rw [hdir] at hL_compl
            exact (hL_compl.line_eq
              (Or.inr ⟨(x₁, y₁), rfl, hu⟩) (Or.inr ⟨(x₁, y₂), rfl, hv⟩) huv')
          rw [hL]
          let e : Option S ≃ (Subtype.val ⁻¹'
              insert (Sum.inr vertDir) (Sum.inl '' TernarPlane.vertLine M x₁) : Set P) :=
            Equiv.ofBijective
              (fun o => match o with
                | none => ⟨⟨Sum.inr vertDir, Or.inr ⟨vertDir, Or.inl rfl, rfl⟩⟩, Or.inl rfl⟩
                | some y => ⟨⟨Sum.inl (x₁, y.1), Or.inl ⟨(x₁, y.1), ⟨hx₁, y.2⟩, rfl⟩⟩,
                    Or.inr ⟨(x₁, y.1), rfl, rfl⟩⟩)
              ⟨by
                rintro (rfl | y) (rfl | y') h
                · rfl
                · exact absurd (congrArg (fun z => z.1.1) h) (by rintro ⟨⟩)
                · exact absurd (congrArg (fun z => z.1.1) h) (by rintro ⟨⟩)
                · have := congrArg (fun z => z.1.1) h
                  exact congrArg some (Subtype.ext (congrArg Prod.snd (Sum.inl.inj this))),
              by
                rintro ⟨⟨z, hzP⟩, hzL⟩
                rcases hzL with hz | ⟨⟨x, y⟩, hxy, hz⟩
                · exact ⟨none, Subtype.ext (Subtype.ext hz.symm)⟩
                · change x = x₁ at hxy
                  subst hxy
                  rcases hzP with ⟨q, ⟨_, hyS⟩, hq⟩ | ⟨d, _, hd⟩
                  · have hq' := Sum.inl.inj (hq.trans hz.symm)
                    subst hq'
                    exact ⟨some ⟨y, hyS⟩, Subtype.ext (Subtype.ext hz)⟩
                  · exact absurd (hd.trans hz.symm) (by rintro ⟨⟩)⟩
          rw [← Cardinal.mk_congr e, Cardinal.mk_option, hScard, Nat.cast_add, Nat.cast_one]
        · -- Non-vertical line with slope `a = T4' ∈ S`, intercept `b = T4'' ∈ S`.
          set a := M.T4' x₁ y₁ x₂ y₂ hx
          set b := M.T4'' x₁ y₁ x₂ y₂ hx
          have haS : a ∈ S := (hS_iff.2.2.2.2.2 x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hx).1
          have hbS : b ∈ S := (hS_iff.2.2.2.2.2 x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hx).2
          have hL : line u.1 v.1 = insert (Sum.inr (slopeDir a))
              (Sum.inl '' TernarPlane.nonVertLine M a b) := by
            have hsp := hSpread _ (TernarPlane.isLine_nonVertLine M a b)
            have hL_compl := spreadCompletion_line_of_isSpreadingLine h3rk hsp
            have hdir : Boundary.ofSpreading hsp = slopeDir a :=
              Boundary.eq_of_mem_mem (Boundary.mem_ofSpreading hsp) (hslope_mem a b)
            rw [hdir] at hL_compl
            exact hL_compl.line_eq
              (Or.inr ⟨(x₁, y₁), (M.T_T4_left x₁ y₁ x₂ y₂ hx).symm, hu⟩)
              (Or.inr ⟨(x₂, y₂), (M.T_T4_right x₁ y₁ x₂ y₂ hx).symm, hv⟩) huv'
          rw [hL]
          let e : Option S ≃ (Subtype.val ⁻¹'
              insert (Sum.inr (slopeDir a)) (Sum.inl '' TernarPlane.nonVertLine M a b) : Set P) :=
            Equiv.ofBijective
              (fun o => match o with
                | none => ⟨⟨Sum.inr (slopeDir a),
                    Or.inr ⟨slopeDir a, Or.inr ⟨a, haS, rfl⟩, rfl⟩⟩, Or.inl rfl⟩
                | some x => ⟨⟨Sum.inl (x.1, M.T x.1 a b),
                    Or.inl ⟨(x.1, M.T x.1 a b), ⟨x.2, hS.T_mem x.2 haS hbS⟩, rfl⟩⟩,
                    Or.inr ⟨(x.1, M.T x.1 a b), rfl, rfl⟩⟩)
              ⟨by
                rintro (rfl | x) (rfl | x') h
                · rfl
                · exact absurd (congrArg (fun z => z.1.1) h) (by rintro ⟨⟩)
                · exact absurd (congrArg (fun z => z.1.1) h) (by rintro ⟨⟩)
                · have := congrArg (fun z => z.1.1) h
                  exact congrArg some (Subtype.ext (congrArg Prod.fst (Sum.inl.inj this))),
              by
                rintro ⟨⟨z, hzP⟩, hzL⟩
                rcases hzL with hz | ⟨⟨x, y⟩, hxy, hz⟩
                · exact ⟨none, Subtype.ext (Subtype.ext hz.symm)⟩
                · change y = M.T x a b at hxy
                  subst hxy
                  rcases hzP with ⟨q, ⟨hxS, _⟩, hq⟩ | ⟨d, _, hd⟩
                  · have hq' := Sum.inl.inj (hq.trans hz.symm)
                    subst hq'
                    exact ⟨some ⟨x, hxS⟩, Subtype.ext (Subtype.ext hz)⟩
                  · exact absurd (hd.trans hz.symm) (by rintro ⟨⟩)⟩
          rw [← Cardinal.mk_congr e, Cardinal.mk_option, hScard, Nat.cast_add, Nat.cast_one]
      · -- `u` affine `(x₁, y₁)`, `v` boundary `d₂`.
        rcases hd₂ with rfl | ⟨a, haS, rfl⟩
        · have hL : line u.1 v.1 = insert (Sum.inr vertDir)
              (Sum.inl '' TernarPlane.vertLine M x₁) := by
            have hsp := hSpread _ (TernarPlane.isLine_vertLine M x₁)
            have hL_compl := spreadCompletion_line_of_isSpreadingLine h3rk hsp
            have hdir : Boundary.ofSpreading hsp = vertDir :=
              Boundary.eq_of_mem_mem (Boundary.mem_ofSpreading hsp) (hvert_mem x₁)
            rw [hdir] at hL_compl
            exact hL_compl.line_eq
              (Or.inr ⟨(x₁, y₁), rfl, hu⟩) (Or.inl hv.symm) huv'
          rw [hL]
          let e : Option S ≃ (Subtype.val ⁻¹'
              insert (Sum.inr vertDir) (Sum.inl '' TernarPlane.vertLine M x₁) : Set P) :=
            Equiv.ofBijective
              (fun o => match o with
                | none => ⟨⟨Sum.inr vertDir, Or.inr ⟨vertDir, Or.inl rfl, rfl⟩⟩, Or.inl rfl⟩
                | some y => ⟨⟨Sum.inl (x₁, y.1), Or.inl ⟨(x₁, y.1), ⟨hx₁, y.2⟩, rfl⟩⟩,
                    Or.inr ⟨(x₁, y.1), rfl, rfl⟩⟩)
              ⟨by
                rintro (rfl | y) (rfl | y') h
                · rfl
                · exact absurd (congrArg (fun z => z.1.1) h) (by rintro ⟨⟩)
                · exact absurd (congrArg (fun z => z.1.1) h) (by rintro ⟨⟩)
                · have := congrArg (fun z => z.1.1) h
                  exact congrArg some (Subtype.ext (congrArg Prod.snd (Sum.inl.inj this))),
               by
                rintro ⟨⟨z, hzP⟩, hzL⟩
                rcases hzL with hz | ⟨⟨x, y⟩, hxy, hz⟩
                · exact ⟨none, Subtype.ext (Subtype.ext hz.symm)⟩
                · change x = x₁ at hxy
                  subst hxy
                  rcases hzP with ⟨q, ⟨_, hyS⟩, hq⟩ | ⟨d, _, hd⟩
                  · have hq' : q = (x, y) := Sum.inl.inj (hq.trans hz.symm)
                    subst hq'
                    exact ⟨some ⟨y, hyS⟩, Subtype.ext (Subtype.ext hz)⟩
                  · cases hd.trans hz.symm⟩
          rw [← Cardinal.mk_congr e, Cardinal.mk_option, hScard, Nat.cast_add, Nat.cast_one]
        · set b := M.T2 x₁ a y₁
          have hbS : b ∈ S := hS_iff.2.2.2.1 x₁ hx₁ a haS y₁ hy₁
          have hL : line u.1 v.1 = insert (Sum.inr (slopeDir a))
              (Sum.inl '' TernarPlane.nonVertLine M a b) := by
            have hsp := hSpread _ (TernarPlane.isLine_nonVertLine M a b)
            have hL_compl := spreadCompletion_line_of_isSpreadingLine h3rk hsp
            have hdir : Boundary.ofSpreading hsp = slopeDir a :=
              Boundary.eq_of_mem_mem (Boundary.mem_ofSpreading hsp) (hslope_mem a b)
            rw [hdir] at hL_compl
            exact hL_compl.line_eq
              (Or.inr ⟨(x₁, y₁), (M.T_T2 x₁ a y₁).symm, hu⟩) (Or.inl hv.symm) huv'
          rw [hL]
          let e : Option S ≃ (Subtype.val ⁻¹'
              insert (Sum.inr (slopeDir a)) (Sum.inl '' TernarPlane.nonVertLine M a b) : Set P) :=
            Equiv.ofBijective
              (fun o => match o with
                | none => ⟨⟨Sum.inr (slopeDir a),
                    Or.inr ⟨slopeDir a, Or.inr ⟨a, haS, rfl⟩, rfl⟩⟩, Or.inl rfl⟩
                | some x => ⟨⟨Sum.inl (x.1, M.T x.1 a b),
                    Or.inl ⟨(x.1, M.T x.1 a b), ⟨x.2, hS.T_mem x.2 haS hbS⟩, rfl⟩⟩,
                    Or.inr ⟨(x.1, M.T x.1 a b), rfl, rfl⟩⟩)
              ⟨by
                rintro (rfl | x) (rfl | x') h
                · rfl
                · exact absurd (congrArg (fun z => z.1.1) h) (by rintro ⟨⟩)
                · exact absurd (congrArg (fun z => z.1.1) h) (by rintro ⟨⟩)
                · have := congrArg (fun z => z.1.1) h
                  exact congrArg some (Subtype.ext (congrArg Prod.fst (Sum.inl.inj this))),
              by
                rintro ⟨⟨z, hzP⟩, hzL⟩
                rcases hzL with hz | ⟨⟨x, y⟩, hxy, hz⟩
                · exact ⟨none, Subtype.ext (Subtype.ext hz.symm)⟩
                · change y = M.T x a b at hxy
                  subst hxy
                  rcases hzP with ⟨q, ⟨hxS, _⟩, hq⟩ | ⟨d, _, hd⟩
                  · have hq' : q = (x, M.T x a b) := Sum.inl.inj (hq.trans hz.symm)
                    subst hq'
                    exact ⟨some ⟨x, hxS⟩, Subtype.ext (Subtype.ext hz)⟩
                  · cases hd.trans hz.symm⟩
          rw [← Cardinal.mk_congr e, Cardinal.mk_option, hScard, Nat.cast_add, Nat.cast_one]
      · -- `u` boundary `d₁`, `v` affine `(x₂, y₂)` — symmetric via `line_comm`.
        rw [line_comm]
        rcases hd₁ with rfl | ⟨a, haS, rfl⟩
        · have hL : line v.1 u.1 = insert (Sum.inr vertDir)
              (Sum.inl '' TernarPlane.vertLine M x₂) := by
            have hsp := hSpread _ (TernarPlane.isLine_vertLine M x₂)
            have hL_compl := spreadCompletion_line_of_isSpreadingLine h3rk hsp
            have hdir : Boundary.ofSpreading hsp = vertDir :=
              Boundary.eq_of_mem_mem (Boundary.mem_ofSpreading hsp) (hvert_mem x₂)
            rw [hdir] at hL_compl
            exact hL_compl.line_eq
              (Or.inr ⟨(x₂, y₂), rfl, hv⟩) (Or.inl hu.symm) huv'.symm
          rw [hL]
          let e : Option S ≃ (Subtype.val ⁻¹'
              insert (Sum.inr vertDir) (Sum.inl '' TernarPlane.vertLine M x₂) : Set P) :=
            Equiv.ofBijective
              (fun o => match o with
                | none => ⟨⟨Sum.inr vertDir, Or.inr ⟨vertDir, Or.inl rfl, rfl⟩⟩, Or.inl rfl⟩
                | some y => ⟨⟨Sum.inl (x₂, y.1), Or.inl ⟨(x₂, y.1), ⟨hx₂, y.2⟩, rfl⟩⟩,
                    Or.inr ⟨(x₂, y.1), rfl, rfl⟩⟩)
              ⟨by
                rintro (rfl | y) (rfl | y') h
                · rfl
                · exact absurd (congrArg (fun z => z.1.1) h) (by rintro ⟨⟩)
                · exact absurd (congrArg (fun z => z.1.1) h) (by rintro ⟨⟩)
                · have := congrArg (fun z => z.1.1) h
                  exact congrArg some (Subtype.ext (congrArg Prod.snd (Sum.inl.inj this))),
              by
                rintro ⟨⟨z, hzP⟩, hzL⟩
                rcases hzL with hz | ⟨⟨x, y⟩, hxy, hz⟩
                · exact ⟨none, Subtype.ext (Subtype.ext hz.symm)⟩
                · change x = x₂ at hxy
                  subst hxy
                  rcases hzP with ⟨q, ⟨_, hyS⟩, hq⟩ | ⟨d, _, hd⟩
                  · have hq' : q = (x, y) := Sum.inl.inj (hq.trans hz.symm)
                    subst hq'
                    exact ⟨some ⟨y, hyS⟩, Subtype.ext (Subtype.ext hz)⟩
                  · cases hd.trans hz.symm⟩
          rw [← Cardinal.mk_congr e, Cardinal.mk_option, hScard, Nat.cast_add, Nat.cast_one]
        · set b := M.T2 x₂ a y₂
          have hbS : b ∈ S := hS_iff.2.2.2.1 x₂ hx₂ a haS y₂ hy₂
          have hL : line v.1 u.1 = insert (Sum.inr (slopeDir a))
              (Sum.inl '' TernarPlane.nonVertLine M a b) := by
            have hsp := hSpread _ (TernarPlane.isLine_nonVertLine M a b)
            have hL_compl := spreadCompletion_line_of_isSpreadingLine h3rk hsp
            have hdir : Boundary.ofSpreading hsp = slopeDir a :=
              Boundary.eq_of_mem_mem (Boundary.mem_ofSpreading hsp) (hslope_mem a b)
            rw [hdir] at hL_compl
            exact hL_compl.line_eq
              (Or.inr ⟨(x₂, y₂), (M.T_T2 x₂ a y₂).symm, hv⟩) (Or.inl hu.symm) huv'.symm
          rw [hL]
          let e : Option S ≃ (Subtype.val ⁻¹'
              insert (Sum.inr (slopeDir a)) (Sum.inl '' TernarPlane.nonVertLine M a b) : Set P) :=
            Equiv.ofBijective
              (fun o => match o with
                | none => ⟨⟨Sum.inr (slopeDir a),
                    Or.inr ⟨slopeDir a, Or.inr ⟨a, haS, rfl⟩, rfl⟩⟩, Or.inl rfl⟩
                | some x => ⟨⟨Sum.inl (x.1, M.T x.1 a b),
                    Or.inl ⟨(x.1, M.T x.1 a b), ⟨x.2, hS.T_mem x.2 haS hbS⟩, rfl⟩⟩,
                    Or.inr ⟨(x.1, M.T x.1 a b), rfl, rfl⟩⟩)
              ⟨by
                rintro (rfl | x) (rfl | x') h
                · rfl
                · exact absurd (congrArg (fun z => z.1.1) h) (by rintro ⟨⟩)
                · exact absurd (congrArg (fun z => z.1.1) h) (by rintro ⟨⟩)
                · have := congrArg (fun z => z.1.1) h
                  exact congrArg some (Subtype.ext (congrArg Prod.fst (Sum.inl.inj this))),
              by
                rintro ⟨⟨z, hzP⟩, hzL⟩
                rcases hzL with hz | ⟨⟨x, y⟩, hxy, hz⟩
                · exact ⟨none, Subtype.ext (Subtype.ext hz.symm)⟩
                · change y = M.T x a b at hxy
                  subst hxy
                  rcases hzP with ⟨q, ⟨hxS, _⟩, hq⟩ | ⟨d, _, hd⟩
                  · have hq' : q = (x, M.T x a b) := Sum.inl.inj (hq.trans hz.symm)
                    subst hq'
                    exact ⟨some ⟨x, hxS⟩, Subtype.ext (Subtype.ext hz)⟩
                  · cases hd.trans hz.symm⟩
          rw [← Cardinal.mk_congr e, Cardinal.mk_option, hScard, Nat.cast_add, Nat.cast_one]
      · -- Both boundary: `d₁` and `d₂` in `P_bdry`.
        have hL_bdry : line u.1 v.1 = Sum.inr '' (Set.univ : Set (Boundary (TernarPlane M))) := by
          have hsub : line u.1 v.1 ⊆ Sum.inr '' (Set.univ : Set (Boundary (TernarPlane M))) :=
            isFlat_boundary h3rk _ ⟨d₁, trivial, hu⟩ _ ⟨d₂, trivial, hv⟩
          apply Set.Subset.antisymm hsub
          rintro _ ⟨d, _, rfl⟩
          have hd12 : d₁ ≠ d₂ := fun h => huv' (by rw [← hu, ← hv, h])
          obtain ⟨A, hAd1⟩ : ∃ A, A ∈ d₁.1 := by
            obtain ⟨L, hLsp, hd⟩ := d₁.2; exact ⟨L, hd ▸ mem_parallelClass_self hLsp.1⟩
          obtain ⟨B, hBd2⟩ : ∃ B, B ∈ d₂.1 := by
            obtain ⟨L, hLsp, hd⟩ := d₂.2; exact ⟨L, hd ▸ mem_parallelClass_self hLsp.1⟩
          have hnotpar : ¬ IsParallel A B := fun hpar => by
            have hA_in : A ∈ d₂.1 := by
              rw [← d₂.parallelClass_eq hBd2]
              exact ⟨(d₁.isSpreadingLine_of_mem hAd1).1, hpar⟩
            exact hd12 (Boundary.eq_of_mem_mem hAd1 hA_in)
          obtain ⟨q, hq, _⟩ := hAP.existsUnique_inter_of_not_isParallel
            (d₁.isSpreadingLine_of_mem hAd1).1 (d₂.isSpreadingLine_of_mem hBd2).1 hnotpar
          have hbd :=
            spreadCompletion_line_boundary (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular
            ⟨u.1, v.1, huv', rfl⟩ hd12 (hu ▸ refl_left u.1 v.1) (hv ▸ refl_right u.1 v.1)
            hAd1 hBd2 ⟨q, hq⟩
          rw [hbd]
          refine ⟨d, ?_, rfl⟩
          obtain ⟨L, hLsp, hd⟩ := d.2
          have hL_in : L ∈ d.1 := hd ▸ mem_parallelClass_self hLsp.1
          have hflat : flatHull (A ∪ B) = Set.univ := by
            have hPl : IsPlane (flatHull (A ∪ B)) :=
              (Concurrent.of_inter_nonempty_ne (d₁.isSpreadingLine_of_mem hAd1).1
                (d₂.isSpreadingLine_of_mem hBd2).1 (fun h => hnotpar (h ▸ isParallel_refl A))
                ⟨q, hq⟩).isPlane_flatHull_union
            exact hAP.isKRanked_three _ _ (isFlat_flatHull _) isFlat_univ (Set.subset_univ _)
              (hPl.2.trans hAP.isPlaneLiner.symm) (by rw [hPl.2]; exact Cardinal.natCast_lt_aleph0)
              (by rw [hPl.2])
          exact ⟨L, hL_in, hflat ▸ Set.subset_univ _⟩
        rw [hL_bdry]
        let e : Option S ≃ (Subtype.val ⁻¹'
            (Sum.inr '' (Set.univ : Set (Boundary (TernarPlane M)))) : Set P) :=
          Equiv.ofBijective
            (fun o => match o with
              | none => ⟨⟨Sum.inr vertDir, Or.inr ⟨vertDir, Or.inl rfl, rfl⟩⟩,
                  ⟨vertDir, trivial, rfl⟩⟩
              | some a => ⟨⟨Sum.inr (slopeDir a.1),
                  Or.inr ⟨slopeDir a.1, Or.inr ⟨a.1, a.2, rfl⟩, rfl⟩⟩,
                  ⟨slopeDir a.1, trivial, rfl⟩⟩)
            ⟨by
              rintro (rfl | a) (rfl | c) h
              · rfl
              · exact absurd (Sum.inr.inj (congrArg (fun z => z.1.1) h)) (hvert_ne_slope c.1)
              · exact absurd (Sum.inr.inj (congrArg (fun z => z.1.1) h)).symm (hvert_ne_slope a.1)
              · exact congrArg some (Subtype.ext (hslope_inj
                  (Sum.inr.inj (congrArg (fun z => z.1.1) h)))),
            by
              rintro ⟨⟨z, hzP⟩, ⟨d, _, hz⟩⟩
              rcases hzP with ⟨q, _, hq⟩ | ⟨d', hd', hd⟩
              · cases hq.trans hz.symm
              · have hd'eq : d' = d := Sum.inr.inj (hd.trans hz.symm)
                subst hd'eq
                rcases hd' with rfl | ⟨a, haS, rfl⟩
                · exact ⟨none, Subtype.ext (Subtype.ext hz)⟩
                · exact ⟨some ⟨a, haS⟩, Subtype.ext (Subtype.ext hz)⟩⟩
        rw [← Cardinal.mk_congr e, Cardinal.mk_option, hScard, Nat.cast_add, Nat.cast_one]
    -- Show `P` is a projective liner: any two lines of `P` meet in `P`!
    have hP_bal2 : IsKBalancedWith P 2 ((p + 1 : ℕ) : Cardinal.{u}) :=
      (isKBalancedWith_two_iff _).mpr fun L hL => by
        obtain ⟨u, v, huv, rfl⟩ := hL
        exact hP_line_card u v huv
    -- `P` is a closed subset of `SpreadCompletion (TernarPlane M)`:
    -- the intersection of any two distinct lines joining pairs in `P` lies in `P`.
    have hP_closed : IsClosed P := by
      intro a ha b hb c hc d hd hab hcd hne z hz
      -- Every line joining two distinct points of `P` is either:
      -- (1) `insert (Sum.inr vertDir) (Sum.inl '' vertLine M x)` with `x ∈ S`,
      -- (2) `insert (Sum.inr (slopeDir α)) (Sum.inl '' nonVertLine M α β)` with `α, β ∈ S`,
      -- (3) `Sum.inr '' Set.univ`.
      have hclass : ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
          (∃ x ∈ S, line u v = insert (Sum.inr vertDir) (Sum.inl '' TernarPlane.vertLine M x)) ∨
          (∃ α ∈ S, ∃ β ∈ S, line u v =
            insert (Sum.inr (slopeDir α)) (Sum.inl '' TernarPlane.nonVertLine M α β)) ∨
          line u v = Sum.inr '' (Set.univ : Set (Boundary (TernarPlane M))) := by
        intro u hu v hv huv
        rcases hu with ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, rfl⟩ | ⟨d₁, hd₁, rfl⟩ <;>
          rcases hv with ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, rfl⟩ | ⟨d₂, hd₂, rfl⟩
        · by_cases hx : x₁ = x₂
          · subst hx
            left
            refine ⟨x₁, hx₁, ?_⟩
            have hsp := hSpread _ (TernarPlane.isLine_vertLine M x₁)
            have hL_compl := spreadCompletion_line_of_isSpreadingLine h3rk hsp
            have hdir : Boundary.ofSpreading hsp = vertDir :=
              Boundary.eq_of_mem_mem (Boundary.mem_ofSpreading hsp) (hvert_mem x₁)
            rw [hdir] at hL_compl
            exact hL_compl.line_eq (Or.inr ⟨(x₁, y₁), rfl, rfl⟩) (Or.inr ⟨(x₁, y₂), rfl, rfl⟩) huv
          · right; left
            set α := M.T4' x₁ y₁ x₂ y₂ hx
            set β := M.T4'' x₁ y₁ x₂ y₂ hx
            have hα : α ∈ S := (hS_iff.2.2.2.2.2 x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hx).1
            have hβ : β ∈ S := (hS_iff.2.2.2.2.2 x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hx).2
            refine ⟨α, hα, β, hβ, ?_⟩
            have hsp := hSpread _ (TernarPlane.isLine_nonVertLine M α β)
            have hL_compl := spreadCompletion_line_of_isSpreadingLine h3rk hsp
            have hdir : Boundary.ofSpreading hsp = slopeDir α :=
              Boundary.eq_of_mem_mem (Boundary.mem_ofSpreading hsp) (hslope_mem α β)
            rw [hdir] at hL_compl
            exact hL_compl.line_eq
              (Or.inr ⟨(x₁, y₁), (M.T_T4_left x₁ y₁ x₂ y₂ hx).symm, rfl⟩)
              (Or.inr ⟨(x₂, y₂), (M.T_T4_right x₁ y₁ x₂ y₂ hx).symm, rfl⟩) huv
        · rcases hd₂ with rfl | ⟨α, hα, rfl⟩
          · left
            refine ⟨x₁, hx₁, ?_⟩
            have hsp := hSpread _ (TernarPlane.isLine_vertLine M x₁)
            have hL_compl := spreadCompletion_line_of_isSpreadingLine h3rk hsp
            have hdir : Boundary.ofSpreading hsp = vertDir :=
              Boundary.eq_of_mem_mem (Boundary.mem_ofSpreading hsp) (hvert_mem x₁)
            rw [hdir] at hL_compl
            exact hL_compl.line_eq (Or.inr ⟨(x₁, y₁), rfl, rfl⟩) (Or.inl rfl) huv
          · right; left
            set β := M.T2 x₁ α y₁
            have hβ : β ∈ S := hS_iff.2.2.2.1 x₁ hx₁ α hα y₁ hy₁
            refine ⟨α, hα, β, hβ, ?_⟩
            have hsp := hSpread _ (TernarPlane.isLine_nonVertLine M α β)
            have hL_compl := spreadCompletion_line_of_isSpreadingLine h3rk hsp
            have hdir : Boundary.ofSpreading hsp = slopeDir α :=
              Boundary.eq_of_mem_mem (Boundary.mem_ofSpreading hsp) (hslope_mem α β)
            rw [hdir] at hL_compl
            exact hL_compl.line_eq
              (Or.inr ⟨(x₁, y₁), (M.T_T2 x₁ α y₁).symm, rfl⟩) (Or.inl rfl) huv
        · rw [line_comm]
          rcases hd₁ with rfl | ⟨α, hα, rfl⟩
          · left
            refine ⟨x₂, hx₂, ?_⟩
            have hsp := hSpread _ (TernarPlane.isLine_vertLine M x₂)
            have hL_compl := spreadCompletion_line_of_isSpreadingLine h3rk hsp
            have hdir : Boundary.ofSpreading hsp = vertDir :=
              Boundary.eq_of_mem_mem (Boundary.mem_ofSpreading hsp) (hvert_mem x₂)
            rw [hdir] at hL_compl
            exact hL_compl.line_eq (Or.inr ⟨(x₂, y₂), rfl, rfl⟩) (Or.inl rfl) huv.symm
          · right; left
            set β := M.T2 x₂ α y₂
            have hβ : β ∈ S := hS_iff.2.2.2.1 x₂ hx₂ α hα y₂ hy₂
            refine ⟨α, hα, β, hβ, ?_⟩
            have hsp := hSpread _ (TernarPlane.isLine_nonVertLine M α β)
            have hL_compl := spreadCompletion_line_of_isSpreadingLine h3rk hsp
            have hdir : Boundary.ofSpreading hsp = slopeDir α :=
              Boundary.eq_of_mem_mem (Boundary.mem_ofSpreading hsp) (hslope_mem α β)
            rw [hdir] at hL_compl
            exact hL_compl.line_eq
              (Or.inr ⟨(x₂, y₂), (M.T_T2 x₂ α y₂).symm, rfl⟩) (Or.inl rfl) huv.symm
        · right; right
          have hsub : line (Sum.inr d₁) (Sum.inr d₂) ⊆
              Sum.inr '' (Set.univ : Set (Boundary (TernarPlane M))) :=
            isFlat_boundary h3rk _ ⟨d₁, trivial, rfl⟩ _ ⟨d₂, trivial, rfl⟩
          apply Set.Subset.antisymm hsub
          rintro _ ⟨d, _, rfl⟩
          have hd12 : d₁ ≠ d₂ := fun h => huv (congrArg Sum.inr h)
          obtain ⟨A, hAd1⟩ : ∃ A, A ∈ d₁.1 := by
            obtain ⟨L, hLsp, hd⟩ := d₁.2; exact ⟨L, hd ▸ mem_parallelClass_self hLsp.1⟩
          obtain ⟨B, hBd2⟩ : ∃ B, B ∈ d₂.1 := by
            obtain ⟨L, hLsp, hd⟩ := d₂.2; exact ⟨L, hd ▸ mem_parallelClass_self hLsp.1⟩
          have hnotpar : ¬ IsParallel A B := fun hpar => by
            have hA_in : A ∈ d₂.1 := by
              rw [← d₂.parallelClass_eq hBd2]
              exact ⟨(d₁.isSpreadingLine_of_mem hAd1).1, hpar⟩
            exact hd12 (Boundary.eq_of_mem_mem hAd1 hA_in)
          obtain ⟨q, hq, _⟩ := hAP.existsUnique_inter_of_not_isParallel
            (d₁.isSpreadingLine_of_mem hAd1).1 (d₂.isSpreadingLine_of_mem hBd2).1 hnotpar
          let p₁ : SpreadCompletion (TernarPlane M) := Sum.inr d₁
          let p₂ : SpreadCompletion (TernarPlane M) := Sum.inr d₂
          have hbd := spreadCompletion_line_boundary (isProaffine_of_isAffine hAP.isAffine)
            hAP.isRegular ⟨p₁, p₂, huv, rfl⟩ hd12
            (refl_left p₁ p₂) (refl_right p₁ p₂)
            hAd1 hBd2 ⟨q, hq⟩
          rw [hbd]
          refine ⟨d, ?_, rfl⟩
          obtain ⟨L, hLsp, hd⟩ := d.2
          have hL_in : L ∈ d.1 := hd ▸ mem_parallelClass_self hLsp.1
          have hflat : flatHull (A ∪ B) = Set.univ := by
            have hPl : IsPlane (flatHull (A ∪ B)) :=
              (Concurrent.of_inter_nonempty_ne (d₁.isSpreadingLine_of_mem hAd1).1
                (d₂.isSpreadingLine_of_mem hBd2).1 (fun h => hnotpar (h ▸ isParallel_refl A))
                ⟨q, hq⟩).isPlane_flatHull_union
            exact hAP.isKRanked_three _ _ (isFlat_flatHull _) isFlat_univ (Set.subset_univ _)
              (hPl.2.trans hAP.isPlaneLiner.symm) (by rw [hPl.2]; exact Cardinal.natCast_lt_aleph0)
              (by rw [hPl.2])
          exact ⟨L, hL_in, hflat ▸ Set.subset_univ _⟩
      obtain ⟨hz1, hz2⟩ := hz
      rcases hclass a ha b hb hab with ⟨x₁, hx₁, hL1⟩ | ⟨α₁, hα₁, β₁, hβ₁, hL1⟩ | hL1 <;>
        rcases hclass c hc d hd hcd with ⟨x₂, hx₂, hL2⟩ | ⟨α₂, hα₂, β₂, hβ₂, hL2⟩ | hL2
      · rw [hL1] at hz1; rw [hL2] at hz2
        rcases hz1 with rfl | ⟨⟨x, y⟩, hxy, rfl⟩
        · exact Or.inr ⟨vertDir, Or.inl rfl, rfl⟩
        · rcases hz2 with h | ⟨⟨x', y'⟩, hxy', h⟩
          · exact absurd h (by rintro ⟨⟩)
          · cases Sum.inl.inj h
            change x = x₁ at hxy; change x = x₂ at hxy'
            subst hxy; subst hxy'
            exact absurd (hL1.trans hL2.symm) hne
      · rw [hL1] at hz1; rw [hL2] at hz2
        rcases hz1 with rfl | ⟨⟨x, y⟩, hxy, rfl⟩
        · exact Or.inr ⟨vertDir, Or.inl rfl, rfl⟩
        · rcases hz2 with h | ⟨⟨x', y'⟩, hxy', h⟩
          · exact absurd h (by rintro ⟨⟩)
          · cases Sum.inl.inj h
            change x = x₁ at hxy; change y = M.T x α₂ β₂ at hxy'
            subst hxy; subst hxy'
            exact Or.inl ⟨(x, M.T x α₂ β₂), ⟨hx₁, hS.T_mem hx₁ hα₂ hβ₂⟩, rfl⟩
      · rw [hL1] at hz1; rw [hL2] at hz2
        rcases hz1 with rfl | ⟨_, _, rfl⟩
        · exact Or.inr ⟨vertDir, Or.inl rfl, rfl⟩
        · rcases hz2 with ⟨_, _, h⟩; exact absurd h (by rintro ⟨⟩)
      · rw [hL1] at hz1; rw [hL2] at hz2
        rcases hz1 with rfl | ⟨⟨x, y⟩, hxy, rfl⟩
        · exact Or.inr ⟨slopeDir α₁, Or.inr ⟨α₁, hα₁, rfl⟩, rfl⟩
        · rcases hz2 with h | ⟨⟨x', y'⟩, hxy', h⟩
          · exact absurd h (by rintro ⟨⟩)
          · cases Sum.inl.inj h
            change y = M.T x α₁ β₁ at hxy; change x = x₂ at hxy'
            subst hxy; subst hxy'
            exact Or.inl ⟨(x, M.T x α₁ β₁), ⟨hx₂, hS.T_mem hx₂ hα₁ hβ₁⟩, rfl⟩
      · rw [hL1] at hz1; rw [hL2] at hz2
        rcases hz1 with rfl | ⟨⟨x, y⟩, hxy, rfl⟩
        · exact Or.inr ⟨slopeDir α₁, Or.inr ⟨α₁, hα₁, rfl⟩, rfl⟩
        · rcases hz2 with h | ⟨⟨x', y'⟩, hxy', h⟩
          · exact absurd h (by rintro ⟨⟩)
          · cases Sum.inl.inj h
            change y = M.T x α₁ β₁ at hxy; change y = M.T x α₂ β₂ at hxy'
            by_cases hα : α₁ = α₂
            · subst hα
              have hβ : β₁ = β₂ := (M.t2 α₁ x y).unique hxy.symm hxy'.symm
              subst hβ
              exact absurd (hL1.trans hL2.symm) hne
            · have hxS : x ∈ S := by
                rw [M.T3_unique hα (hxy.symm.trans hxy')]
                exact hS_iff.2.2.2.2.1 α₁ hα₁ β₁ hβ₁ α₂ hα₂ β₂ hβ₂ hα
              exact Or.inl ⟨(x, y), ⟨hxS, hxy ▸ hS.T_mem hxS hα₁ hβ₁⟩, rfl⟩
      · rw [hL1] at hz1; rw [hL2] at hz2
        rcases hz1 with rfl | ⟨_, _, rfl⟩
        · exact Or.inr ⟨slopeDir α₁, Or.inr ⟨α₁, hα₁, rfl⟩, rfl⟩
        · rcases hz2 with ⟨_, _, h⟩; exact absurd h (by rintro ⟨⟩)
      · rw [hL1] at hz1; rw [hL2] at hz2
        rcases hz2 with rfl | ⟨_, _, rfl⟩
        · exact Or.inr ⟨vertDir, Or.inl rfl, rfl⟩
        · rcases hz1 with ⟨_, _, h⟩; exact absurd h (by rintro ⟨⟩)
      · rw [hL1] at hz1; rw [hL2] at hz2
        rcases hz2 with rfl | ⟨_, _, rfl⟩
        · exact Or.inr ⟨slopeDir α₂, Or.inr ⟨α₂, hα₂, rfl⟩, rfl⟩
        · rcases hz1 with ⟨_, _, h⟩; exact absurd h (by rintro ⟨⟩)
      · exact absurd (hL1.trans hL2.symm) hne
    -- Projectivity of `P` follows from projectivity of `X` and `IsClosed P`.
    have hProjP : IsProjective P := by
      intro o x y q hq v hv
      rcases hv with ⟨hvoy, hvq⟩
      by_cases hvo : v = o
      · exact ⟨o, hvo ▸ refl_left v q, refl_left o x⟩
      by_cases hox : o = x
      · by_cases hqo : q = o
        · exact ⟨o, hqo ▸ refl_right v q, refl_left o x⟩
        · have hline : line v q = line o y :=
            line_eq_of_mem hvoy (hox ▸ hq) hvq
          exact ⟨o, hline ▸ refl_left o y, refl_left o x⟩
      have hne_vq : v.1 ≠ q.1 := fun h => hvq (Subtype.ext h)
      have hne_ox : o.1 ≠ x.1 := fun h => hox (Subtype.ext h)
      obtain ⟨z, hzvq, hzox⟩ := hProjX o.1 x.1 y.1 q.1 hq v.1 ⟨hvoy, hne_vq⟩
      by_cases hline : line v.1 q.1 = line o.1 x.1
      · exact ⟨v, refl_left v q,
        by change v.1 ∈ line o.1 x.1; rw [← hline]; exact refl_left v.1 q.1⟩
      · have hzP : z ∈ P := hP_closed v.1 v.2 q.1 q.2 o.1 o.2 x.1 x.2 hne_vq hne_ox hline
          ⟨hzvq, hzox⟩
        exact ⟨⟨z, hzP⟩, hzvq, hzox⟩
    -- `3 ≤ rank (Set.univ : Set P)` because `(0,0), (1,0), (0,1) ∈ P` are non-collinear.
    have hrankP : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set P) := by
      by_contra hlt3
      push Not at hlt3
      have hle2 : rank (Set.univ : Set P) ≤ 2 :=
        cardinal_le_nat_of_lt_succ (by simpa using hlt3)
      obtain ⟨B, hBcov, hBmk⟩ := exists_set_mk_eq_rank (Set.univ : Set P)
      have hB2 : #B ≤ 2 := hBmk.le.trans hle2
      let pO : P := ⟨Sum.inl (M.zero, M.zero),
        Or.inl ⟨(M.zero, M.zero), ⟨hS.zero_mem, hS.zero_mem⟩, rfl⟩⟩
      let pU : P := ⟨Sum.inl (M.one, M.zero),
        Or.inl ⟨(M.one, M.zero), ⟨hS.one_mem, hS.zero_mem⟩, rfl⟩⟩
      let pW : P := ⟨Sum.inl (M.zero, M.one),
        Or.inl ⟨(M.zero, M.one), ⟨hS.zero_mem, hS.one_mem⟩, rfl⟩⟩
      have hOU : pO ≠ pU := fun h =>
        M.zero_ne_one (congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val h)))
      have hsub_line : ∃ a b : P, (Set.univ : Set P) ⊆ line a b := by
        by_cases hBempty : B = ∅
        · rw [hBempty, flatHull_empty] at hBcov
          exact False.elim (hBcov (Set.mem_univ pO))
        · obtain ⟨a, haB⟩ := Set.nonempty_iff_ne_empty.mpr hBempty
          by_cases hBsing : B = {a}
          · rw [hBsing, flatHull_singleton] at hBcov
            exact ⟨a, a, hBcov.trans (by rw [line_self])⟩
          · obtain ⟨b, hbB, hba⟩ : ∃ b ∈ B, b ≠ a := by
              by_contra hall
              push Not at hall
              exact hBsing (Set.Subset.antisymm (fun x hx => hall x hx)
                (Set.singleton_subset_iff.mpr haB))
            have hBeq : B = {a, b} := by
              apply Set.Subset.antisymm _ (Set.pair_subset haB hbB)
              intro c hc
              by_contra hcab
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hcab
              have h3le : (3 : Cardinal.{u}) ≤ #B := by
                rw [← mk_triple_eq_three hba.symm (Ne.symm hcab.1) (Ne.symm hcab.2)]
                exact Cardinal.mk_le_mk_of_subset
                  (Set.insert_subset haB (Set.pair_subset hbB hc))
              exact not_lt.mpr h3le (hB2.trans_lt (by norm_num))
            rw [hBeq, flatHull_pair] at hBcov
            exact ⟨a, b, hBcov⟩
      obtain ⟨a, b, hab⟩ := hsub_line
      have hW_in : pW ∈ line pO pU := by
        rw [line_eq_of_mem (hab (Set.mem_univ pO)) (hab (Set.mem_univ pU)) hOU]
        exact hab (Set.mem_univ pW)
      have hL_OU : line (X := SpreadCompletion (TernarPlane M)) pO.1 pU.1 =
          insert (Sum.inr (slopeDir M.zero))
            (Sum.inl '' TernarPlane.nonVertLine M M.zero M.zero) := by
        have hsp := hSpread _ (TernarPlane.isLine_nonVertLine M M.zero M.zero)
        have hL_compl := spreadCompletion_line_of_isSpreadingLine h3rk hsp
        have hdir : Boundary.ofSpreading hsp = slopeDir M.zero :=
          Boundary.eq_of_mem_mem (Boundary.mem_ofSpreading hsp) (hslope_mem M.zero M.zero)
        rw [hdir] at hL_compl
        exact hL_compl.line_eq
          (Or.inr ⟨(M.zero, M.zero), (M.t1_zero_right M.zero M.zero).symm, rfl⟩)
          (Or.inr ⟨(M.one, M.zero), (M.t1_zero_right M.one M.zero).symm, rfl⟩)
          (fun h => hOU (Subtype.ext h))
      have hW_in' : pW.1 ∈ line pO.1 pU.1 := hW_in
      rw [hL_OU] at hW_in'
      rcases hW_in' with h | ⟨q, hq, hqW⟩
      · cases h
      · cases Sum.inl.inj hqW
        change M.one = M.T M.zero M.zero M.zero at hq
        rw [M.t1_zero_right] at hq
        exact M.zero_ne_one hq.symm
    have hBruck := bruck_subplane_order hOrdX ⟨hProjP, hP_bal2⟩ hp_lt_n hrankP
    rcases hBruck with heq | hle
    · left
      rw [hScard, hRcard, heq, Nat.cast_pow]
    · right
      rw [hScard, hRcard, ← Nat.cast_pow, ← Nat.cast_add, Nat.cast_le]
      exact hle

end SubternarOrderBound

section Characteristic

variable {R : Type u} (M : Ternar R)

/-- The *characteristic* `char(M)` of a ternar `M` is the cardinality of its minimal subternar
(Definition 28.3.1). -/
def Ternar.char : Cardinal.{u} :=
  #M.minSubternar

/-- Remark 28.3.2: A finite ternar `M` is minimal iff `char(M) = #R`. -/
theorem Ternar.isMinimal_iff_char_eq_mk [Finite R] :
    M.IsMinimal ↔ M.char = #R := by
  constructor
  · intro hmin
    have h := hmin M.minSubternar M.isSubternar_minSubternar
    rw [Ternar.char, h, Cardinal.mk_univ]
  · intro hchar S hS
    have hsub : M.minSubternar ⊆ S := M.minSubternar_subset hS
    have : Fintype R := Fintype.ofFinite R
    have : Fintype S := Fintype.ofFinite S
    have : Fintype M.minSubternar := Fintype.ofFinite M.minSubternar
    have hle : #M.minSubternar ≤ #S := Cardinal.mk_le_mk_of_subset hsub
    have hS_eq : #S = #R := le_antisymm (Cardinal.mk_set_le S) (hchar ▸ hle)
    have hcard : Fintype.card S = Fintype.card R := by
      rw [← Nat.cast_inj (R := Cardinal.{u}), ← Cardinal.mk_fintype, ← Cardinal.mk_fintype]
      exact hS_eq
    ext x
    simp only [Set.mem_univ, iff_true]
    have hbij : Function.Bijective (Subtype.val : S → R) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hcard⟩
    obtain ⟨y, hy⟩ := hbij.2 x
    exact hy ▸ y.2

/-- Proposition 28.3.3 (2): For any ternar `M` with `p = char(M)`, either `p = #R`,
`p ^ 2 = #R`, or `p ^ 2 + p ≤ #R`. -/
theorem Ternar.char_eq_or_sq_eq_or_le :
    M.char = #R ∨ M.char ^ 2 = #R ∨ M.char ^ 2 + M.char ≤ #R := by
  have hle : M.char ≤ #R := Cardinal.mk_set_le M.minSubternar
  rcases hle.eq_or_lt with heq | hlt
  · exact Or.inl heq
  · exact Or.inr (M.isSubternar_minSubternar.card_sq_eq_or_le hlt)

end Characteristic

end Liner
