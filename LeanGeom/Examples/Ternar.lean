import LeanGeom.Liner.Ternar.TriangleChar
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination

/-!
# Counterexample to Theorem 28.4.10 without Closedness

Demonstrates that the closedness hypothesis (`IsClosed Q`) in
`IsPlayfairTriangle.minSubplane_subset_of_isPlayfair_isClosed` (Theorem 28.4.10) cannot be
omitted: in the real affine plane `X = TernarPlane (Ternar.ofDivisionRing (K := ℝ))`, the
image `Q` of `ℚ × ℚ` under the projective transformation
`f(x, y) = (x / (x * √2 + 1), y / (x * √2 + 1))`
is a Playfair subliner of `X` containing the Playfair triangle
`u = f(1, 0)`, `o = f(0, 0)`, `w = f(0, 1)` of characteristic `> 2`, yet
`¬ h.minSubplane ⊆ Q` because the diunit `e = (1 / (√2 + 1), 1)` lies in `h.minSubplane \ Q`.
-/

namespace Liner.Examples

open Cardinal

private lemma denom_ne_zero (x : ℚ) : (x : ℝ) * Real.sqrt 2 + 1 ≠ 0 := by
  intro h
  by_cases hx : x = 0
  · simp [hx] at h
  · have hrt : Real.sqrt 2 = ((-x⁻¹ : ℚ) : ℝ) := by
      have hx' : (x : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hx
      push_cast
      field_simp
      linarith
    exact irrational_sqrt_two ⟨-x⁻¹, hrt.symm⟩

/-- Counterexample showing that `IsClosed Q` cannot be omitted in Theorem 28.4.10. -/
theorem exists_playfair_subliner_not_superset_minSubplane :
    ∃ (X : Type) (_ : Liner X) (_ : IsPlayfair X) (u o w : X)
      (h : IsPlayfairTriangle u o w) (Q : Set X),
      (2 : Cardinal.{0}) < h.toTernar.char ∧
      IsPlayfair Q ∧ u ∈ Q ∧ o ∈ Q ∧ w ∈ Q ∧ ¬ h.minSubplane ⊆ Q := by
  let Mℝ := Ternar.ofDivisionRing (K := ℝ)
  let Mℚ := Ternar.ofDivisionRing (K := ℚ)
  let X := TernarPlane Mℝ
  have h3ℝ : ∃ c : ℝ, c ≠ Mℝ.zero ∧ c ≠ Mℝ.one :=
    ⟨2, by dsimp [Mℝ, Ternar.ofDivisionRing]; norm_num,
      by dsimp [Mℝ, Ternar.ofDivisionRing]; norm_num⟩
  have h3ℚ : ∃ c : ℚ, c ≠ Mℚ.zero ∧ c ≠ Mℚ.one :=
    ⟨2, by dsimp [Mℚ, Ternar.ofDivisionRing]; norm_num,
      by dsimp [Mℚ, Ternar.ofDivisionRing]; norm_num⟩
  have hAPℝ : IsAffinePlane X := (TernarPlane.ternarPlane_isAffinePlane Mℝ h3ℝ).1
  have hAPℚ : IsAffinePlane (TernarPlane Mℚ) := (TernarPlane.ternarPlane_isAffinePlane Mℚ h3ℚ).1
  let f : TernarPlane Mℚ → X := fun p =>
    ((p.1 : ℝ) / ((p.1 : ℝ) * Real.sqrt 2 + 1), (p.2 : ℝ) / ((p.1 : ℝ) * Real.sqrt 2 + 1))
  have hf_inj : Function.Injective f := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only [f] at h1 h2
    have hd1 := denom_ne_zero x₁
    have hd2 := denom_ne_zero x₂
    have hx : (x₁ : ℝ) = (x₂ : ℝ) := by
      have hm : (x₁ : ℝ) * ((x₂ : ℝ) * Real.sqrt 2 + 1) =
          (x₂ : ℝ) * ((x₁ : ℝ) * Real.sqrt 2 + 1) := by
        rw [div_eq_div_iff hd1 hd2] at h1
        exact h1
      linarith
    have hx' : x₁ = x₂ := Rat.cast_injective hx
    subst hx'
    rw [div_eq_div_iff hd1 hd1] at h2
    have hy : (y₁ : ℝ) = (y₂ : ℝ) := mul_right_cancel₀ hd1 h2
    exact Prod.ext rfl (Rat.cast_injective hy)
  let Q : Set X := Set.range f
  -- `e : LinerEquiv (TernarPlane Mℚ) Q` witnesses `IsPlayfair Q`.
  have hL_iff : ∀ p q r : TernarPlane Mℚ, L (f p) (f q) (f r) ↔ L p q r := by
    intro p q r
    rw [lines_axioms.2.2, lines_axioms.2.2]
    have hcol : ∀ (K : Type) [Field K] (a b c : TernarPlane (Ternar.ofDivisionRing (K := K))),
        a ≠ c → ((∃ S, IsLine S ∧ a ∈ S ∧ b ∈ S ∧ c ∈ S) ↔
          (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2)) := by
      intro K _ a b c hac
      constructor
      · rintro ⟨S, hS, ha, hb, hc⟩
        rw [TernarPlane.isLine_iff] at hS
        rcases hS with ⟨d, rfl⟩ | ⟨α, β, rfl⟩
        · change a.1 = d at ha; change b.1 = d at hb; change c.1 = d at hc
          rw [ha, hb, hc]; ring
        · change a.2 = a.1 * α + β at ha
          change b.2 = b.1 * α + β at hb
          change c.2 = c.1 * α + β at hc
          rw [ha, hb, hc]; ring
      · intro hdet
        by_cases hx : a.1 = c.1
        · have hy : a.2 ≠ c.2 := fun h => hac (Prod.ext hx h)
          have hbx : b.1 = a.1 := by
            rw [hx, sub_self, zero_mul] at hdet
            rcases mul_eq_zero.mp hdet with h | h
            · exact (sub_eq_zero.mp h).trans hx.symm
            · exact absurd (sub_eq_zero.mp h).symm hy
          exact ⟨TernarPlane.vertLine _ a.1, TernarPlane.isLine_vertLine _ a.1,
            rfl, hbx, hx.symm⟩
        · have hx' : c.1 - a.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
          let α : K := (c.2 - a.2) / (c.1 - a.1)
          let β : K := a.2 - a.1 * α
          refine ⟨TernarPlane.nonVertLine _ α β, TernarPlane.isLine_nonVertLine _ α β,
            ?_, ?_, ?_⟩
          · change a.2 = a.1 * α + β; dsimp only [β]; ring
          · change b.2 = b.1 * α + β
            dsimp only [α, β]
            field_simp [hx']
            linear_combination -hdet
          · change c.2 = c.1 * α + β
            dsimp only [α, β]
            field_simp [hx']
            ring
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hpr => hf_inj (h1 (congrArg f hpr)), fun hpr => ?_⟩
      have hdetℝ := (hcol ℝ (f p) (f q) (f r) (fun h => hpr (hf_inj h))).mp
        (h2 (fun h => hpr (hf_inj h)))
      refine (hcol ℚ p q r hpr).mpr ?_
      have hd1 := denom_ne_zero p.1
      have hd2 := denom_ne_zero q.1
      have hd3 := denom_ne_zero r.1
      have hdetℚ : ((q.1 - p.1 : ℚ) : ℝ) * ((r.2 - p.2 : ℚ) : ℝ) =
          ((r.1 - p.1 : ℚ) : ℝ) * ((q.2 - p.2 : ℚ) : ℝ) := by
        dsimp only [f] at hdetℝ
        push_cast
        have hmul : (((q.1 : ℝ) - (p.1 : ℝ)) * ((r.2 : ℝ) - (p.2 : ℝ)) -
            ((r.1 : ℝ) - (p.1 : ℝ)) * ((q.2 : ℝ) - (p.2 : ℝ))) /
            (((p.1 : ℝ) * Real.sqrt 2 + 1) * ((q.1 : ℝ) * Real.sqrt 2 + 1) *
              ((r.1 : ℝ) * Real.sqrt 2 + 1)) = 0 := by
          have hsub : ((q.1 : ℝ) / ((q.1 : ℝ) * Real.sqrt 2 + 1) -
              (p.1 : ℝ) / ((p.1 : ℝ) * Real.sqrt 2 + 1)) *
            ((r.2 : ℝ) / ((r.1 : ℝ) * Real.sqrt 2 + 1) -
              (p.2 : ℝ) / ((p.1 : ℝ) * Real.sqrt 2 + 1)) -
            ((r.1 : ℝ) / ((r.1 : ℝ) * Real.sqrt 2 + 1) -
              (p.1 : ℝ) / ((p.1 : ℝ) * Real.sqrt 2 + 1)) *
            ((q.2 : ℝ) / ((q.1 : ℝ) * Real.sqrt 2 + 1) -
              (p.2 : ℝ) / ((p.1 : ℝ) * Real.sqrt 2 + 1)) = 0 := sub_eq_zero.mpr hdetℝ
          rw [← hsub]
          field_simp [hd1, hd2, hd3]
          ring
        have hden : ((p.1 : ℝ) * Real.sqrt 2 + 1) * ((q.1 : ℝ) * Real.sqrt 2 + 1) *
            ((r.1 : ℝ) * Real.sqrt 2 + 1) ≠ 0 := mul_ne_zero (mul_ne_zero hd1 hd2) hd3
        exact sub_eq_zero.mp ((div_eq_zero_iff.mp hmul).resolve_right hden)
      exact Rat.cast_injective hdetℚ
    · rintro ⟨h1, h2⟩
      refine ⟨fun hpr => congrArg f (h1 (hf_inj hpr)), fun hpr => ?_⟩
      have hpr' : p ≠ r := fun h => hpr (congrArg f h)
      have hdetℚ := (hcol ℚ p q r hpr').mp (h2 hpr')
      refine (hcol ℝ (f p) (f q) (f r) hpr).mpr ?_
      have hd1 := denom_ne_zero p.1
      have hd2 := denom_ne_zero q.1
      have hd3 := denom_ne_zero r.1
      have hdetℝ : ((q.1 : ℝ) - (p.1 : ℝ)) * ((r.2 : ℝ) - (p.2 : ℝ)) =
          ((r.1 : ℝ) - (p.1 : ℝ)) * ((q.2 : ℝ) - (p.2 : ℝ)) := by
        have := congrArg (Rat.cast (K := ℝ)) hdetℚ
        push_cast at this
        exact this
      dsimp only [f]
      apply sub_eq_zero.mp
      set d1 : ℝ := (p.1 : ℝ) * Real.sqrt 2 + 1
      set d2 : ℝ := (q.1 : ℝ) * Real.sqrt 2 + 1
      set d3 : ℝ := (r.1 : ℝ) * Real.sqrt 2 + 1
      have hden : d1 * d2 * d3 ≠ 0 := mul_ne_zero (mul_ne_zero hd1 hd2) hd3
      have hid :
          ((q.1 : ℝ) / d2 - (p.1 : ℝ) / d1) * ((r.2 : ℝ) / d3 - (p.2 : ℝ) / d1) -
          ((r.1 : ℝ) / d3 - (p.1 : ℝ) / d1) * ((q.2 : ℝ) / d2 - (p.2 : ℝ) / d1) =
          (((q.1 : ℝ) - (p.1 : ℝ)) * ((r.2 : ℝ) - (p.2 : ℝ)) -
            ((r.1 : ℝ) - (p.1 : ℝ)) * ((q.2 : ℝ) - (p.2 : ℝ))) / (d1 * d2 * d3) := by
        field_simp
        dsimp only [d1, d2, d3]
        ring
      rw [hid, sub_eq_zero.mpr hdetℝ, zero_div]
  let e : LinerEquiv (TernarPlane Mℚ) Q := {
    toEquiv := Equiv.ofBijective (fun p => ⟨f p, p, rfl⟩)
      ⟨fun p q h => hf_inj (congrArg Subtype.val h), fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
    map_L_iff := fun {p q r} => hL_iff p q r
  }
  have hQ_pf : IsPlayfair Q := ((parallelity_invariance e 1).2.2.2.2.2.2.2.1).mp hAPℚ.isPlayfair
  -- Take triangle `u = f(1, 0)`, `o = f(0, 0)`, `w = f(0, 1)`.
  let u : X := f (1, 0)
  let o : X := f (0, 0)
  let w : X := f (0, 1)
  have hu_eq : u = (1 / (Real.sqrt 2 + 1), 0) :=
    Prod.ext (by simp [u, f]) (by simp [u, f])
  have ho_eq : o = (0, 0) :=
    Prod.ext (by simp [o, f]) (by simp [o, f])
  have hw_eq : w = (0, 1) :=
    Prod.ext (by simp [w, f]) (by simp [w, f])
  have ht : IsTriangle u o w := by
    refine le_antisymm ((rank_le_mk _).trans (mk_triple_le_three u o w)) ?_
    have hcov : (Set.univ : Set X) ⊆ flatHull ({u, o, w} : Set X) := by
      have hPl : IsPlane (flatHull ({u, o, w} : Set X)) := by
        have huo : u ≠ o := by
          intro h
          have h1 := congrArg Prod.fst (hu_eq.symm.trans (h.trans ho_eq))
          have hpos : (0 : ℝ) < Real.sqrt 2 + 1 := by positivity
          exact absurd h1 (ne_of_gt (div_pos one_pos hpos))
        have hw_not : w ∉ line u o := by
          intro hw_mem
          have hL : line u o = TernarPlane.nonVertLine Mℝ 0 0 := by
            refine (TernarPlane.isLine_nonVertLine Mℝ 0 0).line_eq ?_ ?_ huo
            · change u.2 = u.1 * 0 + 0; rw [hu_eq]; ring
            · change o.2 = o.1 * 0 + 0; rw [ho_eq]; ring
          rw [hL] at hw_mem
          change w.2 = w.1 * 0 + 0 at hw_mem
          rw [hw_eq] at hw_mem
          norm_num at hw_mem
        have := isPlane_flatHull_insert ⟨u, o, huo, rfl⟩ hw_not
        have hset : flatHull (insert w (line u o)) = flatHull ({u, o, w} : Set X) := by
          rw [← flatHull_pair u o, flatHull_insert_flatHull]
          congr 1; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rwa [hset] at this
      rw [hAPℝ.isKRanked_three _ _ hPl.1 isFlat_univ (Set.subset_univ _)
        (hPl.2.trans hAPℝ.isPlaneLiner.symm) (by rw [hPl.2]; exact Cardinal.natCast_lt_aleph0)
        (by rw [hPl.2])]
    rw [← rank_flatHull ({u, o, w} : Set X)]
    exact hAPℝ.isPlaneLiner.symm.le.trans (rank_mono hcov)
  have hPfT : IsPlayfairTriangle u o w := isPlayfairTriangle_of_isPlayfair hAPℝ.isPlayfair ht
  -- Diunit of `u o w` in `X` is `(1 / (√2 + 1), 1)`.
  let ePt : X := (1 / (Real.sqrt 2 + 1), 1)
  have he_par : IsParallelogram u o w ePt := by
    rw [isParallelogram_iff_of_isKRanked_three hAPℝ.isKRanked_three]
    have hpos : (0 : ℝ) < Real.sqrt 2 + 1 := by positivity
    have hα0 : (1 / (Real.sqrt 2 + 1) : ℝ) ≠ 0 := ne_of_gt (div_pos one_pos hpos)
    have hLu : line u o = TernarPlane.nonVertLine Mℝ 0 0 :=
      (TernarPlane.isLine_nonVertLine Mℝ 0 0).line_eq
        (by change u.2 = u.1 * 0 + 0; rw [hu_eq]; ring)
        (by change o.2 = o.1 * 0 + 0; rw [ho_eq]; ring)
        (fun h => hα0 (congrArg Prod.fst (hu_eq.symm.trans (h.trans ho_eq))))
    have hLw : line w ePt = TernarPlane.nonVertLine Mℝ 0 1 :=
      (TernarPlane.isLine_nonVertLine Mℝ 0 1).line_eq
        (by change w.2 = w.1 * 0 + 1; rw [hw_eq]; ring)
        (by change ePt.2 = ePt.1 * 0 + 1; dsimp only [ePt]; ring)
        (fun h => hα0 (congrArg Prod.fst (hw_eq.symm.trans h)).symm)
    have hLo : line o w = TernarPlane.vertLine Mℝ 0 :=
      (TernarPlane.isLine_vertLine Mℝ 0).line_eq
        (by change o.1 = 0; rw [ho_eq])
        (by change w.1 = 0; rw [hw_eq])
        (fun h => zero_ne_one (congrArg Prod.snd (ho_eq.symm.trans (h.trans hw_eq))))
    have hLe : line u ePt = TernarPlane.vertLine Mℝ (1 / (Real.sqrt 2 + 1)) :=
      (TernarPlane.isLine_vertLine Mℝ _).line_eq
        (by change u.1 = _; rw [hu_eq])
        (by change ePt.1 = _; rfl)
        (fun h => zero_ne_one (congrArg Prod.snd (hu_eq.symm.trans h)))
    refine ⟨?_, ?_, (rank_mono (Set.subset_univ _)).trans hAPℝ.isPlaneLiner.le⟩
    · rw [hLu, hLw]
      exact Set.eq_empty_iff_forall_notMem.mpr fun p ⟨h1, h2⟩ => by
        change p.2 = p.1 * 0 + 0 at h1; change p.2 = p.1 * 0 + 1 at h2; linarith
    · rw [hLo, hLe]
      exact Set.eq_empty_iff_forall_notMem.mpr fun p ⟨h1, h2⟩ => by
        change p.1 = 0 at h1; change p.1 = 1 / (Real.sqrt 2 + 1) at h2
        exact hα0 (h2.symm.trans h1)
  -- `ePt` is not Boolean with `u o w` (so `char(u o w) > 2`).
  have hgt2 : (2 : Cardinal.{0}) < hPfT.toTernar.char := by
    have hge2 : (2 : Cardinal.{0}) ≤ hPfT.toTernar.char := by
      have hpair : ({hPfT.toTernar.zero, hPfT.toTernar.one} : Set _) ⊆
          hPfT.toTernar.minSubternar :=
        Set.pair_subset hPfT.toTernar.isSubternar_minSubternar.zero_mem
          hPfT.toTernar.isSubternar_minSubternar.one_mem
      rw [← mk_pair_eq_two hPfT.toTernar.zero_ne_one]
      exact Cardinal.mk_le_mk_of_subset hpair
    refine lt_of_le_of_ne hge2 fun heq => ?_
    have hbool : IsBooleanTriangle u o w :=
      (isBooleanTriangle_iff_triangleChar_eq_two hAPℝ.isPlayfair ht).mpr
        (by rw [triangleChar_of_isPlayfairTriangle _ hPfT]; exact heq.symm)
    obtain ⟨e', he'_par, he'_diag⟩ := hbool
    have he'_eq : e' = ePt :=
      ((isPlayfair_iff_unique_parallelogram.mp hAPℝ.isPlayfair).2.2 u o w ht).unique he'_par he_par
    subst he'_eq
    have hpos : (0 : ℝ) < Real.sqrt 2 + 1 := by positivity
    have hα0 : (1 / (Real.sqrt 2 + 1) : ℝ) ≠ 0 := ne_of_gt (div_pos one_pos hpos)
    let mid : X := (1 / (2 * (Real.sqrt 2 + 1)), 1 / 2)
    have hLuw : line u w = TernarPlane.nonVertLine Mℝ (-(Real.sqrt 2 + 1)) 1 :=
      (TernarPlane.isLine_nonVertLine Mℝ _ _).line_eq
        (by change u.2 = u.1 * -(Real.sqrt 2 + 1) + 1; rw [hu_eq]; field_simp; ring)
        (by change w.2 = w.1 * -(Real.sqrt 2 + 1) + 1; rw [hw_eq]; ring)
        (fun h => zero_ne_one (congrArg Prod.snd (hu_eq.symm.trans (h.trans hw_eq))))
    have hLoe : line o ePt = TernarPlane.nonVertLine Mℝ (Real.sqrt 2 + 1) 0 :=
      (TernarPlane.isLine_nonVertLine Mℝ _ _).line_eq
        (by change o.2 = o.1 * (Real.sqrt 2 + 1) + 0; rw [ho_eq]; ring)
        (by change ePt.2 = ePt.1 * (Real.sqrt 2 + 1) + 0; dsimp only [ePt]; field_simp; ring)
        (fun h => zero_ne_one (congrArg Prod.snd (ho_eq.symm.trans h)))
    have hmid1 : mid ∈ line u w := by
      rw [hLuw]; change (1 / 2 : ℝ) = (1 / (2 * (Real.sqrt 2 + 1))) * -(Real.sqrt 2 + 1) + 1
      field_simp; ring
    have hmid2 : mid ∈ line o ePt := by
      rw [hLoe]; change (1 / 2 : ℝ) = (1 / (2 * (Real.sqrt 2 + 1))) * (Real.sqrt 2 + 1) + 0
      field_simp; ring
    have hpar_eq : line u w = line o ePt :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line u w) (isFlat_line o ePt)
        ⟨mid, hmid1, hmid2⟩).mp he'_diag
    exact ht.not_mem_line_ac (hpar_eq ▸ refl_left o ePt)
  -- Show `ePt ∈ hPfT.minSubplane` and `ePt ∉ Q`.
  have hePt_eq : (hPfT.toAffineBase.diunit hPfT.isAffinePlane).1 = ePt := by
    have hparP := hPfT.toAffineBase.isParallelogram_diunit hPfT.isAffinePlane
    have hval_isFlatFun : IsFlatFun (Subtype.val : flatHull ({u, o, w} : Set X) → X) := by
      refine ⟨fun A hA => ?_, fun A hA x hx y hy z hz => hA x.1 hx y.1 hy hz⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
      exact ⟨⟨z, isFlat_flatHull _ x.1 x.2 y.1 y.2 hz⟩, hA x hx y hy hz, rfl⟩
    have hparX : IsParallelogram u o w (hPfT.toAffineBase.diunit hPfT.isAffinePlane).1 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := hval_isFlatFun.isParallel_image hparP.1
        rwa [val_image_line_of_isFlat (isFlat_flatHull _),
          val_image_line_of_isFlat (isFlat_flatHull _)] at h
      · intro heq
        apply hparP.2.1
        apply Set.image_injective.mpr Subtype.val_injective
        rw [val_image_line_of_isFlat (isFlat_flatHull _),
          val_image_line_of_isFlat (isFlat_flatHull _)]
        exact heq
      · have h := hval_isFlatFun.isParallel_image hparP.2.2.1
        rwa [val_image_line_of_isFlat (isFlat_flatHull _),
          val_image_line_of_isFlat (isFlat_flatHull _)] at h
      · intro heq
        apply hparP.2.2.2
        apply Set.image_injective.mpr Subtype.val_injective
        rw [val_image_line_of_isFlat (isFlat_flatHull _),
          val_image_line_of_isFlat (isFlat_flatHull _)]
        exact heq
    exact ((isPlayfair_iff_unique_parallelogram.mp hAPℝ.isPlayfair).2.2 u o w ht).unique
      hparX he_par
  have hePt_not_Q : ePt ∉ Q := by
    rintro ⟨⟨x, y⟩, hxy⟩
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    dsimp only [f, ePt] at h1 h2
    have hd := denom_ne_zero x
    have hpos : (0 : ℝ) < Real.sqrt 2 + 1 := by positivity
    rw [div_eq_div_iff hd (ne_of_gt hpos)] at h1
    have hx : (x : ℝ) = 1 := by linarith
    have hx' : x = 1 := Rat.cast_injective (by simpa using hx)
    subst hx'
    rw [Rat.cast_one, one_mul, div_eq_one_iff_eq (ne_of_gt hpos)] at h2
    exact irrational_sqrt_two ⟨y - 1, by push_cast; linarith⟩
  refine ⟨X, inferInstance, hAPℝ.isPlayfair, u, o, w, hPfT, Q, hgt2, hQ_pf,
    ⟨(1, 0), rfl⟩, ⟨(0, 0), rfl⟩, ⟨(0, 1), rfl⟩, fun hsub =>
      hePt_not_Q (hsub (hePt_eq ▸ hPfT.diunit_mem_minSubplane))⟩

end Liner.Examples
