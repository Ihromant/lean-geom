import LeanGeom.Liner.Completion.Uniqueness

/-!
# Interplay Between a Liner and Its Horizon (Chapter 8, §8.3, Part 1)

- Definition 8.3.1 (`IsProflat`)
- Exercise 8.3.2 (`isProflat_sdiff_of_isFlat`)
- Exercise 8.3.4 (`inter_subsingleton_of_isProflat`)
- Proposition 8.3.5 (`isProclus_sdiff_of_isProflat`)
- Theorem 8.3.6 (`isProclus_tfae_of_isProjectiveCompletion`)
- Theorem 8.3.7 (`isParaPlayfair_iff_isFlat_horizon`)
- Proposition 8.3.8 (`flat_horizon_props`)
- Corollary 8.3.9 (`rank_eq_of_isProjectiveCompletion`)
-/

open Cardinal

namespace Liner

section Proflat

variable {Y : Type u} [Liner Y]

/-- Definition 8.3.1: A subset `A` of a liner `Y` is proflat if `line x y \ A` has at most
one point for all `x, y ∈ A`. -/
def IsProflat (A : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, (line x y \ A).Subsingleton

/-- Every flat is proflat. -/
lemma isProflat_of_isFlat {A : Set Y} (hA : IsFlat A) : IsProflat A :=
  fun x hx y hy _ hu => absurd (hA x hx y hy hu.1) hu.2

/-- Exercise 8.3.2: For any two flats `A, B` in a liner `Y`, the difference `B \ A` is proflat.
(The book's hypothesis `A ⊆ B` is unnecessary, since `B \ A = B \ (A ∩ B)` and `A ∩ B` is a flat.)
-/
theorem isProflat_sdiff_of_isFlat {A B : Set Y} (hA : IsFlat A) (hB : IsFlat B) :
    IsProflat (B \ A) := by
  intro x hx y hy u hu v hv
  have huB : u ∈ B := hB x hx.1 y hy.1 hu.1
  have hvB : v ∈ B := hB x hx.1 y hy.1 hv.1
  have huA : u ∈ A := by
    by_contra h; exact hu.2 ⟨huB, h⟩
  have hvA : v ∈ A := by
    by_contra h; exact hv.2 ⟨hvB, h⟩
  by_contra huv
  have hEq : line u v = line x y := line_eq_of_mem hu.1 hv.1 huv
  exact hx.2 (hA u huA v hvA (hEq.symm.subset (pair_subset_line x y (Or.inl rfl))))

/-- Exercise 8.3.4: If `H` is proflat in `Y`, then `line x y ∩ H` has at most one point
for any `x, y ∈ Y \ H`. -/
theorem inter_subsingleton_of_isProflat {H : Set Y} (hH : IsProflat H) {x y : Y}
    (hx : x ∉ H) (hy : y ∉ H) : (line x y ∩ H).Subsingleton := by
  intro a ha b hb
  by_contra hab
  have hEq : line a b = line x y := line_eq_of_mem ha.1 hb.1 hab
  have hx' : x ∈ line a b \ H := ⟨hEq.symm.subset (pair_subset_line x y (Or.inl rfl)), hx⟩
  have hy' : y ∈ line a b \ H := ⟨hEq.symm.subset (pair_subset_line x y (Or.inr rfl)), hy⟩
  have hxy : x = y := hH a ha.2 b hb.2 hx' hy'
  subst hxy
  rw [line_self] at ha
  exact hx (ha.1 ▸ ha.2)

/-- Proposition 8.3.5: For every proflat set `H` in a projective liner `Y`, the subliner
`Y \ H` is Proclus. -/
theorem isProclus_sdiff_of_isProflat (hProj : IsProjective Y) {H : Set Y} (hH : IsProflat H) :
    IsProclus (Set.univ \ H : Set Y) := by
  let X : Set Y := Set.univ \ H
  apply ((proclus_tfae (X := X)).out 1 2).mpr
  constructor
  · -- Proaffine
    intro o x y p hp
    let I : Set X := {v : X | v ∈ line o y ∧ line v p ∩ line o x = ∅}
    have hIsub : I.Subsingleton := by
      intro u hu v hv
      by_contra huv
      have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
      have hup : u ≠ p := by
        rintro rfl
        have hEq : line v u = line o y := line_eq_of_mem hv.1 hu.1 (Ne.symm huv)
        have ho_in : o ∈ line v u ∩ line o x :=
          ⟨hEq.symm.subset (pair_subset_line o y (Or.inl rfl)),
            pair_subset_line o x (Or.inl rfl)⟩
        exact Set.eq_empty_iff_forall_notMem.mp hv.2 o ho_in
      have hvp : v ≠ p := by
        rintro rfl
        have hEq : line u v = line o y := line_eq_of_mem hu.1 hv.1 huv
        have ho_in : o ∈ line u v ∩ line o x :=
          ⟨hEq.symm.subset (pair_subset_line o y (Or.inl rfl)),
            pair_subset_line o x (Or.inl rfl)⟩
        exact Set.eq_empty_iff_forall_notMem.mp hu.2 o ho_in
      obtain ⟨u', hu'up, hu'ox⟩ :=
        hProj o.1 x.1 y.1 p.1 hp.1 u.1 ⟨hu.1, fun h => hup (Subtype.ext h)⟩
      obtain ⟨v', hv'vp, hv'ox⟩ :=
        hProj o.1 x.1 y.1 p.1 hp.1 v.1 ⟨hv.1, fun h => hvp (Subtype.ext h)⟩
      have hu'H : u' ∈ H := by
        by_contra h
        exact Set.eq_empty_iff_forall_notMem.mp hu.2 ⟨u', Set.mem_univ u', h⟩ ⟨hu'up, hu'ox⟩
      have hv'H : v' ∈ H := by
        by_contra h
        exact Set.eq_empty_iff_forall_notMem.mp hv.2 ⟨v', Set.mem_univ v', h⟩ ⟨hv'vp, hv'ox⟩
      have hu'v' : u' ≠ v' := by
        intro hEq; subst hEq
        have hu'p : u' ≠ p.1 := fun h => p.2.2 (h ▸ hu'H)
        have hL1 : line u.1 p.1 = line u' p.1 :=
          (line_eq_of_mem hu'up (pair_subset_line u.1 p.1 (Or.inr rfl)) hu'p).symm
        have hL2 : line v.1 p.1 = line u' p.1 :=
          (line_eq_of_mem hv'vp (pair_subset_line v.1 p.1 (Or.inr rfl)) hu'p).symm
        have hv_up : v.1 ∈ line u.1 p.1 :=
          (hL1.trans hL2.symm).symm.subset (pair_subset_line v.1 p.1 (Or.inl rfl))
        have hL3 : line o.1 y.1 = line u.1 p.1 := by
          rw [← line_eq_of_mem (X := Y) hu.1 hv.1 huv',
            line_eq_of_mem (pair_subset_line u.1 p.1 (Or.inl rfl)) hv_up huv']
        have hu'oy : u' ∈ line o.1 y.1 := hL3.symm.subset hu'up
        have ho_ne : o.1 ≠ u' := fun h => o.2.2 (h ▸ hu'H)
        have hox_eq : line o.1 x.1 = line o.1 y.1 := by
          rw [← line_eq_of_mem (pair_subset_line o.1 x.1 (Or.inl rfl)) hu'ox ho_ne,
            line_eq_of_mem (pair_subset_line o.1 y.1 (Or.inl rfl)) hu'oy ho_ne]
        have hpoy : p.1 ∈ line o.1 y.1 := hL3.symm.subset (pair_subset_line u.1 p.1 (Or.inr rfl))
        exact hp.2 (hox_eq.symm.subset hpoy)
      exact hu'v' (inter_subsingleton_of_isProflat hH o.2.2 x.2.2 ⟨hu'ox, hu'H⟩ ⟨hv'ox, hv'H⟩)
    by_cases hIne : I.Nonempty
    · obtain ⟨u, huI⟩ := hIne
      refine ⟨u, huI.1, fun v hv => ?_⟩
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      exact hv.2 (hIsub ⟨hv.1, hemp⟩ huI)
    · refine ⟨o, pair_subset_line o y (Or.inl rfl), fun v hv => ?_⟩
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      exact hIne ⟨v, hv.1, hemp⟩
  · -- 3-proregular
    intro A hA3 o ho p hp hop_ne
    refine Set.Subset.antisymm ?_
      (flatHull_insert_flatHull A p ▸ lineUnion_line_subset_flatHull_insert ho)
    intro z hz
    by_cases hzA : z ∈ flatHull A
    · exact mem_lineUnion.mpr ⟨z, hzA, o, pair_subset_line o p (Or.inl rfl),
        pair_subset_line z o (Or.inl rfl)⟩
    by_cases hzop : z ∈ line o p
    · exact mem_lineUnion.mpr ⟨o, ho, z, hzop, pair_subset_line o z (Or.inr rfl)⟩
    have hAne_sing : flatHull A ≠ {o} := by
      intro hEq
      have h1 : flatHull (insert p A) = line o p := by
        rw [← flatHull_insert_flatHull, hEq, Set.pair_comm, flatHull_pair]
      exact hzop (h1 ▸ hz)
    obtain ⟨a, haA, hao⟩ : ∃ a ∈ flatHull A, a ≠ o := by
      by_contra h; push Not at h
      exact hAne_sing (Set.eq_singleton_iff_unique_mem.mpr ⟨ho, h⟩)
    have hA_eq : flatHull A = line o a := by
      have hle2 : rank (flatHull A) ≤ 2 := by
        rw [rank_flatHull]
        exact (rank_le_mk A).trans (cardinal_le_nat_of_lt_succ (by simpa using hA3))
      have hL : IsLine (line o a) := ⟨o, a, hao.symm, rfl⟩
      have h2 : rank (line o a) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
      have hsub : line o a ⊆ flatHull A := isFlat_flatHull A o ho a haA
      exact (isKRanked_two _ _ (isFlat_line o a) (isFlat_flatHull A) hsub
        (le_antisymm (rank_mono hsub) (hle2.trans_eq h2.symm))
        (by rw [h2]; simp) h2.le).symm
    have hpoa : p.1 ∉ line o.1 a.1 := fun h => hp (hA_eq.symm.subset h)
    have hP : IsPlane (flatHull (insert p.1 (line o.1 a.1))) :=
      isPlane_flatHull_insert ⟨o.1, a.1, fun h => hao (Subtype.ext h.symm), rfl⟩ hpoa
    have hsubP : Subtype.val '' flatHull (insert p A) ⊆ flatHull (insert p.1 (line o.1 a.1)) := by
      rw [← flatHull_insert_flatHull, hA_eq]
      refine (image_flatHull_subset_flatHull_image _).trans (flatHull_mono ?_)
      rintro _ ⟨w, rfl | hw, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ hw
    have hzP : z.1 ∈ flatHull (insert p.1 (line o.1 a.1)) := hsubP ⟨z, hz, rfl⟩
    have hoaP : line o.1 a.1 ⊆ flatHull (insert p.1 (line o.1 a.1)) :=
      (Set.subset_insert _ _).trans (subset_flatHull _)
    have hopP : line o.1 p.1 ⊆ flatHull (insert p.1 (line o.1 a.1)) :=
      isFlat_flatHull _ o.1 (hoaP (pair_subset_line _ _ (Or.inl rfl)))
        p.1 (subset_flatHull _ (Set.mem_insert _ _))
    obtain ⟨y₁, hy₁op, hy₁o, hy₁p⟩ := exists_third_point_of_line_ne_pair hop_ne
    have hzp : z.1 ≠ p.1 := fun h => hzop (Subtype.ext h ▸ pair_subset_line o p (Or.inr rfl))
    have hzy₁ : z.1 ≠ y₁.1 := fun h => hzop (Subtype.ext h ▸ hy₁op)
    obtain ⟨x₁, hx₁pz, hx₁oa⟩ := hProj.inter_nonempty_of_subset_plane hP
      ⟨p.1, z.1, hzp.symm, rfl⟩ ⟨o.1, a.1, fun h => hao (Subtype.ext h.symm), rfl⟩
      (isFlat_flatHull _ p.1 (subset_flatHull _ (Set.mem_insert _ _)) z.1 hzP) hoaP
    obtain ⟨x₂, hx₂yz, hx₂oa⟩ := hProj.inter_nonempty_of_subset_plane hP
      ⟨y₁.1, z.1, hzy₁.symm, rfl⟩ ⟨o.1, a.1, fun h => hao (Subtype.ext h.symm), rfl⟩
      (isFlat_flatHull _ y₁.1 (hopP hy₁op) z.1 hzP) hoaP
    have hxne : x₁ ≠ x₂ := by
      intro hEq; subst hEq
      have hx₁z : x₁ ≠ z.1 := by
        rintro rfl
        exact hzA (hA_eq.symm.subset hx₁oa)
      have hL1 : line p.1 z.1 = line x₁ z.1 :=
        (line_eq_of_mem hx₁pz (pair_subset_line p.1 z.1 (Or.inr rfl)) hx₁z).symm
      have hL2 : line y₁.1 z.1 = line x₁ z.1 :=
        (line_eq_of_mem hx₂yz (pair_subset_line y₁.1 z.1 (Or.inr rfl)) hx₁z).symm
      have hp_in : p.1 ∈ line x₁ z.1 := hL1 ▸ pair_subset_line p.1 z.1 (Or.inl rfl)
      have hy₁_in : y₁.1 ∈ line x₁ z.1 := hL2 ▸ pair_subset_line y₁.1 z.1 (Or.inl rfl)
      have hpy₁ : p.1 ≠ y₁.1 := fun h => hy₁p (Subtype.ext h.symm)
      have hL3 : line o.1 p.1 = line x₁ z.1 := by
        rw [← line_eq_of_mem (pair_subset_line o.1 p.1 (Or.inr rfl)) hy₁op hpy₁,
          line_eq_of_mem hp_in hy₁_in hpy₁]
      exact hzop (hL3.symm.subset (pair_subset_line x₁ z.1 (Or.inr rfl)))
    have hgood : (x₁ ∉ H) ∨ (x₂ ∉ H) := by
      by_contra h; push Not at h
      exact hxne (inter_subsingleton_of_isProflat hH o.2.2 a.2.2 ⟨hx₁oa, h.1⟩ ⟨hx₂oa, h.2⟩)
    rcases hgood with hx₁X | hx₂X
    · refine mem_lineUnion.mpr ⟨⟨x₁, Set.mem_univ x₁, hx₁X⟩, hA_eq.symm.subset hx₁oa,
        p, pair_subset_line o p (Or.inr rfl), ?_⟩
      have hpx₁ : p.1 ≠ x₁ := fun h => hpoa (h ▸ hx₁oa)
      exact (line_comm p.1 x₁).subset (mem_line_right_of_mem hx₁pz hpx₁)
    · refine mem_lineUnion.mpr ⟨⟨x₂, Set.mem_univ x₂, hx₂X⟩, hA_eq.symm.subset hx₂oa,
        y₁, hy₁op, ?_⟩
      have hy₁x₂ : y₁.1 ≠ x₂ := fun h => by
        have hEq : line o.1 y₁.1 = line o.1 a.1 :=
          line_eq_of_mem (pair_subset_line o.1 a.1 (Or.inl rfl)) (h ▸ hx₂oa)
            (fun h' => hy₁o (Subtype.ext h'.symm))
        have hEq2 : line o.1 p.1 = line o.1 y₁.1 :=
          (line_eq_of_mem (pair_subset_line o.1 p.1 (Or.inl rfl)) hy₁op
            (fun h' => hy₁o (Subtype.ext h'.symm))).symm
        exact hpoa ((hEq2.trans hEq).subset (pair_subset_line o.1 p.1 (Or.inr rfl)))
      exact (line_comm y₁.1 x₂).subset (mem_line_right_of_mem hx₂yz hy₁x₂)

/-- Theorem 8.3.6: For a projective completion `Y` of `X`, the following are equivalent:
1. `X` is Proclus;
2. `X` is proaffine;
3. the horizon `Y \ X` is proflat in `Y`. -/
theorem isProclus_tfae_of_isProjectiveCompletion {X : Set Y} (hPC : IsProjectiveCompletion X) :
    List.TFAE [IsProclus X, IsProaffine X, IsProflat (Set.univ \ X)] := by
  tfae_have 1 → 2 := isProaffine_of_isProclus
  tfae_have 3 → 1 := by
    intro hProf
    have hProcl := isProclus_sdiff_of_isProflat hPC.2.1 hProf
    have hEq : (Set.univ : Set Y) \ (Set.univ \ X) = X := by ext y; simp
    let e : LinerEquiv (Set.univ \ (Set.univ \ X) : Set Y) X :=
      { toFun := fun p => ⟨p.1, hEq.subset p.2⟩
        invFun := fun p => ⟨p.1, hEq.symm.subset p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_L_iff := Iff.rfl }
    exact ((parallelity_invariance e 0).2.2.2.2.2.2.1).mp hProcl
  tfae_have 2 → 3 := by
    intro hPA
    by_contra hNot
    unfold IsProflat Set.Subsingleton at hNot
    push Not at hNot
    obtain ⟨a, haH, b, hbH, o, ⟨ho_ab, ho_notH⟩, x, ⟨hx_ab, hx_notH⟩, hox⟩ := hNot
    have hoX : o ∈ X := by
      by_contra h; exact ho_notH ⟨Set.mem_univ o, h⟩
    have hxX : x ∈ X := by
      by_contra h; exact hx_notH ⟨Set.mem_univ x, h⟩
    have hab : a ≠ b := by
      rintro rfl; rw [line_self] at ho_ab hx_ab; exact hox (ho_ab.trans hx_ab.symm)
    have hEq_ab : line o x = line a b := line_eq_of_mem ho_ab hx_ab hox
    let H : Set Y := Set.univ \ X
    have hox_H : line o x ⊆ flatHull H :=
      hEq_ab ▸ isFlat_flatHull H a (subset_flatHull H haH) b (subset_flatHull H hbH)
    obtain ⟨p, hpnotH⟩ : ∃ p : Y, p ∉ flatHull H := by
      by_contra h; push Not at h; exact hPC.1.2 (Set.eq_univ_of_forall h)
    have hpX : p ∈ X := by
      by_contra h; exact hpnotH (subset_flatHull H ⟨Set.mem_univ p, h⟩)
    have hxp : x ≠ p := fun h => hpnotH (h ▸ hox_H (pair_subset_line o x (Or.inr rfl)))
    obtain ⟨y, hyxp, hyx, hyp⟩ := hPC.1.1.exists_third_point hxp
    have hynotH : y ∉ flatHull H := by
      intro hyH
      have hpxy : p ∈ line x y := mem_line_right_of_mem hyxp hyx.symm
      exact hpnotH (isFlat_flatHull H x (hox_H (pair_subset_line o x (Or.inr rfl))) y hyH hpxy)
    have hyX : y ∈ X := by
      by_contra h; exact hynotH (subset_flatHull H ⟨Set.mem_univ y, h⟩)
    have hyox : y ∉ line o x := fun h => hynotH (hox_H h)
    have hpox : p ∉ line o x := fun h => hpnotH (hox_H h)
    have hpxy : p ∈ line x y := mem_line_right_of_mem hyxp hyx.symm
    have hP : IsPlane (flatHull (insert y (line o x))) :=
      isPlane_flatHull_insert ⟨o, x, hox, rfl⟩ hyox
    have hoy : o ≠ y := fun h => hyox (h ▸ pair_subset_line o x (Or.inl rfl))
    have hap : a ≠ p := fun h => hpnotH (h ▸ subset_flatHull H haH)
    have hbp : b ≠ p := fun h => hpnotH (h ▸ subset_flatHull H hbH)
    have hoxP : line o x ⊆ flatHull (insert y (line o x)) :=
      (Set.subset_insert _ _).trans (subset_flatHull _)
    have hoyP : line o y ⊆ flatHull (insert y (line o x)) :=
      isFlat_flatHull _ o (hoxP (pair_subset_line o x (Or.inl rfl)))
        y (subset_flatHull _ (Set.mem_insert _ _))
    have hpP : p ∈ flatHull (insert y (line o x)) :=
      isFlat_flatHull _ x (hoxP (pair_subset_line o x (Or.inr rfl)))
        y (subset_flatHull _ (Set.mem_insert _ _)) hpxy
    obtain ⟨u, huoy, huap⟩ := hPC.2.1.inter_nonempty_of_subset_plane hP
      ⟨o, y, hoy, rfl⟩ ⟨a, p, hap, rfl⟩ hoyP
      (isFlat_flatHull _ a (hoxP (hEq_ab.symm.subset (pair_subset_line a b (Or.inl rfl)))) p hpP)
    obtain ⟨v, hvoy, hvbp⟩ := hPC.2.1.inter_nonempty_of_subset_plane hP
      ⟨o, y, hoy, rfl⟩ ⟨b, p, hbp, rfl⟩ hoyP
      (isFlat_flatHull _ b (hoxP (hEq_ab.symm.subset (pair_subset_line a b (Or.inr rfl)))) p hpP)
    have hunotH : u ∉ flatHull H := by
      intro huH
      have hua : u ≠ a := by
        rintro rfl
        have hao : u ≠ o := fun h => ho_notH (h ▸ haH)
        have hEq : line o x = line o y := by
          rw [← line_eq_of_mem (pair_subset_line o x (Or.inl rfl))
            (hEq_ab.symm.subset (pair_subset_line u b (Or.inl rfl))) hao.symm,
            line_eq_of_mem (pair_subset_line o y (Or.inl rfl)) huoy hao.symm]
        exact hyox (hEq.symm.subset (pair_subset_line o y (Or.inr rfl)))
      exact hpnotH (isFlat_flatHull H a (subset_flatHull H haH) u huH
        (mem_line_right_of_mem huap hua.symm))
    have hvnotH : v ∉ flatHull H := by
      intro hvH
      have hvb : v ≠ b := by
        rintro rfl
        have hbo : v ≠ o := fun h => ho_notH (h ▸ hbH)
        have hEq : line o x = line o y := by
          rw [← line_eq_of_mem (pair_subset_line o x (Or.inl rfl))
            (hEq_ab.symm.subset (pair_subset_line a v (Or.inr rfl))) hbo.symm,
            line_eq_of_mem (pair_subset_line o y (Or.inl rfl)) hvoy hbo.symm]
        exact hyox (hEq.symm.subset (pair_subset_line o y (Or.inr rfl)))
      exact hpnotH (isFlat_flatHull H b (subset_flatHull H hbH) v hvH
        (mem_line_right_of_mem hvbp hvb.symm))
    have huX : u ∈ X := by
      by_contra h; exact hunotH (subset_flatHull H ⟨Set.mem_univ u, h⟩)
    have hvX : v ∈ X := by
      by_contra h; exact hvnotH (subset_flatHull H ⟨Set.mem_univ v, h⟩)
    have huv : u ≠ v := by
      intro hEq; subst hEq
      have hup : u ≠ p := by
        rintro rfl
        have hxoy : x ∈ line o y :=
          isFlat_line o y y (pair_subset_line o y (Or.inr rfl)) u huoy
            (mem_line_left_of_mem hpxy hyp)
        have hEq' : line o x = line o y :=
          line_eq_of_mem (pair_subset_line o y (Or.inl rfl)) hxoy hox
        exact hyox (hEq'.symm.subset (pair_subset_line o y (Or.inr rfl)))
      have hL1 : line a p = line u p :=
        (line_eq_of_mem huap (pair_subset_line a p (Or.inr rfl)) hup).symm
      have hL2 : line b p = line u p :=
        (line_eq_of_mem hvbp (pair_subset_line b p (Or.inr rfl)) hup).symm
      have ha_up : a ∈ line u p := hL1 ▸ pair_subset_line a p (Or.inl rfl)
      have hb_up : b ∈ line u p := hL2 ▸ pair_subset_line b p (Or.inl rfl)
      have hEq' : line a b = line u p := line_eq_of_mem ha_up hb_up hab
      exact hpox (hEq_ab.symm.subset (hEq'.symm.subset (pair_subset_line u p (Or.inr rfl))))
    have hdisj_u : (line (⟨u, huX⟩ : X) ⟨p, hpX⟩ ∩ line ⟨o, hoX⟩ ⟨x, hxX⟩).Nonempty → False := by
      rintro ⟨w, hwup, hwox⟩
      have hwa : w.1 = a := by
        by_contra hne
        have hup : u ≠ p := by
          rintro rfl
          have hxoy : x ∈ line o y :=
            isFlat_line o y y (pair_subset_line o y (Or.inr rfl)) u huoy
              (mem_line_left_of_mem hpxy hyp)
          have hEq' : line o x = line o y :=
            line_eq_of_mem (pair_subset_line o y (Or.inl rfl)) hxoy hox
          exact hyox (hEq'.symm.subset (pair_subset_line o y (Or.inr rfl)))
        have ha_up : a ∈ line u p :=
          (line_eq_of_mem huap (pair_subset_line a p (Or.inr rfl)) hup).symm.subset
            (pair_subset_line a p (Or.inl rfl))
        have hEq1 : line u p = line w.1 a := (line_eq_of_mem (X := Y) hwup ha_up hne).symm
        have hEq2 : line o x = line w.1 a :=
          (line_eq_of_mem (X := Y) hwox
          (hEq_ab.symm.subset (pair_subset_line a b (Or.inl rfl))) hne).symm
        exact hpox ((hEq2.trans hEq1.symm).symm.subset (pair_subset_line u p (Or.inr rfl)))
      exact haH.2 (hwa ▸ w.2)
    have hdisj_v : (line (⟨v, hvX⟩ : X) ⟨p, hpX⟩ ∩ line ⟨o, hoX⟩ ⟨x, hxX⟩).Nonempty → False := by
      rintro ⟨w, hwvp, hwox⟩
      have hwb : w.1 = b := by
        by_contra hne
        have hvp : v ≠ p := by
          rintro rfl
          have hxoy : x ∈ line o y :=
            isFlat_line o y y (pair_subset_line o y (Or.inr rfl)) v hvoy
              (mem_line_left_of_mem hpxy hyp)
          have hEq' : line o x = line o y :=
            line_eq_of_mem (pair_subset_line o y (Or.inl rfl)) hxoy hox
          exact hyox (hEq'.symm.subset (pair_subset_line o y (Or.inr rfl)))
        have hb_vp : b ∈ line v p :=
          (line_eq_of_mem hvbp (pair_subset_line b p (Or.inr rfl)) hvp).symm.subset
            (pair_subset_line b p (Or.inl rfl))
        have hEq1 : line v p = line w.1 b := (line_eq_of_mem (X := Y) hwvp hb_vp hne).symm
        have hEq2 : line o x = line w.1 b :=
          (line_eq_of_mem (X := Y) hwox
          (hEq_ab.symm.subset (pair_subset_line a b (Or.inr rfl))) hne).symm
        exact hpox ((hEq2.trans hEq1.symm).symm.subset (pair_subset_line v p (Or.inr rfl)))
      exact hbH.2 (hwb ▸ w.2)
    obtain ⟨w, _, hw⟩ := hPA ⟨o, hoX⟩ ⟨x, hxX⟩ ⟨y, hyX⟩ ⟨p, hpX⟩ ⟨hpxy, hpox⟩
    by_cases hwu : (⟨u, huX⟩ : X) = w
    · exact hdisj_v (hw ⟨v, hvX⟩ ⟨hvoy, fun h => huv (congrArg Subtype.val (hwu.trans h.symm))⟩)
    · exact hdisj_u (hw ⟨u, huX⟩ ⟨huoy, hwu⟩)
  tfae_finish

/-- Theorem 8.3.7: For a projective completion `Y` of `X`, `X` is para-Playfair if and only if
the horizon `Y \ X` is flat in `Y`. -/
theorem isParaPlayfair_iff_isFlat_horizon {X : Set Y} (hPC : IsProjectiveCompletion X) :
    IsParaPlayfair X ↔ IsFlat (Set.univ \ X) := by
  let H : Set Y := Set.univ \ X
  constructor
  · intro hPP
    have hProcl : IsProclus X := isProclus_of_isParaPlayfair hPP
    have hProf : IsProflat H := ((isProclus_tfae_of_isProjectiveCompletion hPC).out 1 3).mp hProcl
    by_contra hNotFlat
    unfold IsFlat at hNotFlat
    push Not at hNotFlat
    obtain ⟨x, hxH, y, hyH, hnotSub⟩ := hNotFlat
    obtain ⟨z, hzxy, hznotH⟩ := Set.not_subset.mp hnotSub
    have hzX : z ∈ X := by
      by_contra h; exact hznotH ⟨Set.mem_univ z, h⟩
    have hxy : x ≠ y := by
      rintro rfl; rw [line_self] at hzxy; exact hznotH (hzxy ▸ hxH)
    obtain ⟨o, honotH⟩ : ∃ o : Y, o ∉ flatHull H := by
      by_contra h; push Not at h; exact hPC.1.2 (Set.eq_univ_of_forall h)
    have hoX : o ∈ X := by
      by_contra h; exact honotH (subset_flatHull H ⟨Set.mem_univ o, h⟩)
    have hox : o ≠ x := fun h => honotH (h ▸ subset_flatHull H hxH)
    have hoy : o ≠ y := fun h => honotH (h ▸ subset_flatHull H hyH)
    have hoz : o ≠ z := fun h => honotH (h ▸ isFlat_flatHull H x (subset_flatHull H hxH)
      y (subset_flatHull H hyH) hzxy)
    obtain ⟨a, haox, hao, hax⟩ := hPC.1.1.exists_third_point hox
    obtain ⟨b, hboy, hbo, hby⟩ := hPC.1.1.exists_third_point hoy
    have hanotH : a ∉ flatHull H := fun haH =>
      honotH (isFlat_flatHull H a haH x (subset_flatHull H hxH) (mem_line_left_of_mem' haox hax))
    have hbnotH : b ∉ flatHull H := fun hbH =>
      honotH (isFlat_flatHull H b hbH y (subset_flatHull H hyH) (mem_line_left_of_mem' hboy hby))
    have haX : a ∈ X := by
      by_contra h; exact hanotH (subset_flatHull H ⟨Set.mem_univ a, h⟩)
    have hbX : b ∈ X := by
      by_contra h; exact hbnotH (subset_flatHull H ⟨Set.mem_univ b, h⟩)
    have hyox : y ∉ line o x := fun h =>
      honotH (isFlat_flatHull H x (subset_flatHull H hxH) y (subset_flatHull H hyH)
        (mem_line_left_of_mem h hxy))
    have hP : IsPlane (flatHull (insert y (line o x))) :=
      isPlane_flatHull_insert ⟨o, x, hox, rfl⟩ hyox
    have hoxP : line o x ⊆ flatHull (insert y (line o x)) :=
      (Set.subset_insert _ _).trans (subset_flatHull _)
    have hoyP : line o y ⊆ flatHull (insert y (line o x)) :=
      isFlat_flatHull _ o (hoxP (pair_subset_line o x (Or.inl rfl)))
        y (subset_flatHull _ (Set.mem_insert _ _))
    have hzP : z ∈ flatHull (insert y (line o x)) :=
      isFlat_flatHull _ x (hoxP (pair_subset_line o x (Or.inr rfl)))
        y (subset_flatHull _ (Set.mem_insert _ _)) hzxy
    have hab : a ≠ b := by
      rintro rfl
      have hEq : line o x = line o y := by
        rw [← line_eq_of_mem (pair_subset_line o x (Or.inl rfl)) haox hao.symm,
          line_eq_of_mem (pair_subset_line o y (Or.inl rfl)) hboy hao.symm]
      exact hyox (hEq.symm.subset (pair_subset_line o y (Or.inr rfl)))
    have hxb : x ≠ b := fun h => hbnotH (h ▸ subset_flatHull H hxH)
    obtain ⟨c, hcab, hcoz⟩ := hPC.2.1.inter_nonempty_of_subset_plane hP
      ⟨a, b, hab, rfl⟩ ⟨o, z, hoz, rfl⟩
      (isFlat_flatHull _ a (hoxP haox) b (hoyP hboy))
      (isFlat_flatHull _ o (hoxP (pair_subset_line o x (Or.inl rfl))) z hzP)
    obtain ⟨d, hdxb, hdoz⟩ := hPC.2.1.inter_nonempty_of_subset_plane hP
      ⟨x, b, hxb, rfl⟩ ⟨o, z, hoz, rfl⟩
      (isFlat_flatHull _ x (hoxP (pair_subset_line o x (Or.inr rfl))) b (hoyP hboy))
      (isFlat_flatHull _ o (hoxP (pair_subset_line o x (Or.inl rfl))) z hzP)
    have hoz_X : line o z ⊆ X := by
      intro w hw
      by_contra hwX
      have hwH : w ∈ flatHull H := subset_flatHull H ⟨Set.mem_univ w, hwX⟩
      have hwo : w ≠ o := fun h => honotH (h ▸ hwH)
      have hwz : w = z := by
        by_contra hne
        have hEq : line w z = line o z := line_eq_of_mem hw (pair_subset_line o z (Or.inr rfl)) hne
        exact honotH (isFlat_flatHull H w hwH z
          (isFlat_flatHull H x (subset_flatHull H hxH) y (subset_flatHull H hyH) hzxy)
          (hEq.symm.subset (pair_subset_line o z (Or.inl rfl))))
      exact hwX (hwz ▸ hzX)
    have hcX : c ∈ X := hoz_X hcoz
    have hdX : d ∈ X := hoz_X hdoz
    have hco : c ≠ o := by
      intro h; rw [h] at hcab
      have hEq : line o x = line a o :=
        (line_eq_of_mem haox (pair_subset_line o x (Or.inl rfl)) hao).symm
      have hb_ox : b ∈ line o x := hEq.symm.subset (mem_line_right_of_mem hcab hao)
      have hEq2 : line o x = line o y := by
        rw [← line_eq_of_mem (pair_subset_line o x (Or.inl rfl)) hb_ox hbo.symm,
          line_eq_of_mem (pair_subset_line o y (Or.inl rfl)) hboy hbo.symm]
      exact hyox (hEq2.symm.subset (pair_subset_line o y (Or.inr rfl)))
    have hdb : d ≠ b := by
      rintro rfl
      have hEq : line o y = line o z := by
        rw [← line_eq_of_mem (pair_subset_line o y (Or.inl rfl)) hboy hbo.symm,
          line_eq_of_mem (pair_subset_line o z (Or.inl rfl)) hdoz hbo.symm]
      have hz_oy : z ∈ line o y := hEq.symm.subset (pair_subset_line o z (Or.inr rfl))
      have hzy : z ≠ y := fun h => hznotH (h ▸ hyH)
      have hEq2 : line x y = line o y :=
        (line_eq_of_mem hzxy (pair_subset_line x y (Or.inr rfl)) hzy).symm.trans
          (line_eq_of_mem hz_oy (pair_subset_line o y (Or.inr rfl)) hzy)
      exact honotH (isFlat_flatHull H x (subset_flatHull H hxH) y (subset_flatHull H hyH)
        (hEq2.symm.subset (pair_subset_line o y (Or.inl rfl))))
    have hboa : b ∉ line o a := by
      intro h
      have hEq : line o x = line o a :=
        (line_eq_of_mem (pair_subset_line o x (Or.inl rfl)) haox hao.symm).symm
      have hEq2 : line o x = line o y := by
        rw [← line_eq_of_mem (pair_subset_line o x (Or.inl rfl)) (hEq.symm.subset h) hbo.symm,
          line_eq_of_mem (pair_subset_line o y (Or.inl rfl)) hboy hbo.symm]
      exact hyox (hEq2.symm.subset (pair_subset_line o y (Or.inr rfl)))
    let o' : X := ⟨o, hoX⟩
    let a' : X := ⟨a, haX⟩
    let b' : X := ⟨b, hbX⟩
    let c' : X := ⟨c, hcX⟩
    let d' : X := ⟨d, hdX⟩
    let z' : X := ⟨z, hzX⟩
    let P₀ : Set X := flatHull (insert b' (line o' a'))
    have hP₀ : IsPlane P₀ :=
      isPlane_flatHull_insert ⟨o', a', fun h => hao (congrArg Subtype.val h.symm), rfl⟩ hboa
    have hcP₀ : c' ∈ P₀ :=
      isFlat_flatHull _ a' (subset_flatHull _
      (Set.mem_insert_of_mem _ (pair_subset_line o' a' (Or.inr rfl))))
        b' (subset_flatHull _ (Set.mem_insert _ _)) hcab
    have hoP₀ : o' ∈ P₀ :=
      subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line o' a' (Or.inl rfl)))
    have hcoz_eq : line o c = line o z :=
      line_eq_of_mem (pair_subset_line o z (Or.inl rfl)) hcoz hco.symm
    have hzP₀ : z' ∈ P₀ :=
      isFlat_flatHull _ o' hoP₀ c' hcP₀ (hcoz_eq.symm.subset (pair_subset_line o z (Or.inr rfl)))
    have hdP₀ : d' ∈ P₀ :=
      isFlat_flatHull _ o' hoP₀ c' hcP₀ (hcoz_eq.symm.subset hdoz)
    have hL1 : IsLine (line o' a') := ⟨o', a', fun h => hao (congrArg Subtype.val h.symm), rfl⟩
    have hL2 : IsLine (line b' d') := ⟨b', d', fun h => hdb (congrArg Subtype.val h.symm), rfl⟩
    have hL1P₀ : line o' a' ⊆ P₀ := (Set.subset_insert _ _).trans (subset_flatHull _)
    have hL2P₀ : line b' d' ⊆ P₀ :=
      isFlat_flatHull _ b' (subset_flatHull _ (Set.mem_insert _ _)) d' hdP₀
    have hdisj : Disjoint (line o' a') (line b' d') := by
      rw [Set.disjoint_left]
      intro w hwoa hwbd
      have hox_eq : line o a = line o x :=
        line_eq_of_mem (pair_subset_line o x (Or.inl rfl)) haox hao.symm
      have hxb_eq : line b d = line x b :=
        line_eq_of_mem (pair_subset_line x b (Or.inr rfl)) hdxb hdb.symm
      have hwox : w.1 ∈ line o x := hox_eq ▸ hwoa
      have hwxb : w.1 ∈ line x b := hxb_eq ▸ hwbd
      have hwx : w.1 ≠ x := fun h => hxH.2 (h ▸ w.2)
      have hEq : line o x = line x b :=
        (line_eq_of_mem hwox (pair_subset_line o x (Or.inr rfl)) hwx).symm.trans
          (line_eq_of_mem hwxb (pair_subset_line x b (Or.inl rfl)) hwx)
      exact hboa (hox_eq.symm.subset (hEq.symm.subset (pair_subset_line x b (Or.inr rfl))))
    have hznotL1 : z' ∉ line o' a' := by
      intro h
      have hox_eq : line o a = line o x :=
        line_eq_of_mem (pair_subset_line o x (Or.inl rfl)) haox hao.symm
      have hzox : z ∈ line o x := hox_eq ▸ h
      have hzx : z ≠ x := fun h' => hxH.2 (h' ▸ hzX)
      have hEq : line x y = line o x :=
        (line_eq_of_mem (pair_subset_line x y (Or.inl rfl)) hzxy hzx.symm).symm.trans
          (line_eq_of_mem (pair_subset_line o x (Or.inr rfl)) hzox hzx.symm)
      exact hyox (hEq.subset (pair_subset_line x y (Or.inr rfl)))
    obtain ⟨LX, ⟨hLXline, hzLX, hLXsub⟩, _⟩ :=
      hPP P₀ (line o' a') (line b' d') hP₀ hL1 hL2 hL1P₀ hL2P₀ hdisj z' ⟨hzP₀, hznotL1⟩
    let L : Set Y := flatHull (Subtype.val '' LX : Set Y)
    have hLspec : IsLine L ∧ (Subtype.val : X → Y) ⁻¹' L = LX :=
      ambient_line_of_subliner_line hLXline
    have hLsubP : L ⊆ flatHull (insert y (line o x)) := by
      refine flatHull_minimal (isFlat_flatHull _) ?_
      rintro _ ⟨w, hw, rfl⟩
      have hwP₀ : w ∈ P₀ := (hLXsub hw).1
      have hsub : Subtype.val '' P₀ ⊆ flatHull (insert y (line o x)) := by
        refine (image_flatHull_subset_flatHull_image _).trans
          (flatHull_minimal (isFlat_flatHull _) ?_)
        rintro _ ⟨u, rfl | hu, rfl⟩
        · exact hoyP hboy
        · exact hoxP ((line_eq_of_mem (pair_subset_line o x (Or.inl rfl)) haox hao.symm).subset hu)
      exact hsub ⟨w, hwP₀, rfl⟩
    obtain ⟨p, hpL, hpox⟩ := hPC.2.1.inter_nonempty_of_subset_plane hP hLspec.1
      ⟨o, x, hox, rfl⟩ hLsubP hoxP
    have hpnotX : p ∉ X := by
      intro hpX
      have hpLX : (⟨p, hpX⟩ : X) ∈ LX := hLspec.2 ▸ hpL
      have hpoa : (⟨p, hpX⟩ : X) ∈ line o' a' :=
        (line_eq_of_mem (pair_subset_line o x (Or.inl rfl)) haox hao.symm).symm.subset hpox
      exact (hLXsub hpLX).2 hpoa
    have hpx : p = x := by
      by_contra hne
      have hEq : line p x = line o x := line_eq_of_mem hpox (pair_subset_line o x (Or.inr rfl)) hne
      exact honotH (isFlat_flatHull H p (subset_flatHull H ⟨Set.mem_univ p, hpnotX⟩)
        x (subset_flatHull H hxH) (hEq.symm.subset (pair_subset_line o x (Or.inl rfl))))
    rw [hpx] at hpL
    have hzx : z ≠ x := fun h => hxH.2 (h ▸ hzX)
    have hLeq : L = line x y := by
      have hzL : z ∈ L := subset_flatHull _ ⟨z', hzLX, rfl⟩
      rw [← hLspec.1.line_eq hpL hzL hzx.symm,
        line_eq_of_mem (pair_subset_line x y (Or.inl rfl)) hzxy hzx.symm]
    obtain ⟨u, huLX, v, hvLX, huv⟩ := hLXline.exists_two_ne
    have hu_in : u.1 ∈ line x y \ H := ⟨hLeq.subset (hLspec.2.symm.subset huLX), fun h => h.2 u.2⟩
    have hv_in : v.1 ∈ line x y \ H := ⟨hLeq.subset (hLspec.2.symm.subset hvLX), fun h => h.2 v.2⟩
    exact huv (Subtype.ext (hProf x hxH y hyH hu_in hv_in))
  · intro hHflat
    have hProcl : IsProclus X :=
      ((isProclus_tfae_of_isProjectiveCompletion hPC).out 3 1).mp (isProflat_of_isFlat hHflat)
    intro P L Λ hP hL hΛ hLP hΛP hdisj x hx
    let LY : Set Y := flatHull (Subtype.val '' L : Set Y)
    let ΛY : Set Y := flatHull (Subtype.val '' Λ : Set Y)
    let PY : Set Y := flatHull (Subtype.val '' P : Set Y)
    have hLY := ambient_line_of_subliner_line hL
    have hΛY := ambient_line_of_subliner_line hΛ
    have hLY_sub : LY ⊆ PY := flatHull_mono (Set.image_mono hLP)
    have hΛY_sub : ΛY ⊆ PY := flatHull_mono (Set.image_mono hΛP)
    have hPY_plane : IsPlane PY := by
      refine ⟨isFlat_flatHull _, le_antisymm ?_ ?_⟩
      · obtain ⟨B, hBspan, hBmk⟩ := exists_set_mk_eq_rank P
        have hsub : Subtype.val '' P ⊆ flatHull (Subtype.val '' B : Set Y) :=
          (Set.image_mono hBspan).trans (image_flatHull_subset_flatHull_image B)
        calc rank PY = rank (Subtype.val '' P) := rank_flatHull _
          _ ≤ #(Subtype.val '' B : Set Y) := rank_le_mk_of_subset_flatHull hsub
          _ = #B := Cardinal.mk_image_eq Subtype.val_injective
          _ = 3 := hBmk.trans hP.2
      · have hxnotLY : x.1 ∉ LY := fun h => hx.2 (hLY.2 ▸ h)
        have hPl := isPlane_flatHull_insert hLY.1 hxnotLY
        have hsub : flatHull (insert x.1 LY) ⊆ PY :=
          flatHull_minimal (isFlat_flatHull _) (Set.insert_subset (subset_flatHull _ ⟨x, hx.1, rfl⟩)
            hLY_sub)
        exact hPl.2 ▸ rank_mono hsub
    obtain ⟨y, hyLY, hyΛY⟩ := hPC.2.1.inter_nonempty_of_subset_plane hPY_plane hLY.1 hΛY.1
      hLY_sub hΛY_sub
    have hyH : y ∈ H := by
      refine ⟨Set.mem_univ y, fun hyX => ?_⟩
      exact Set.disjoint_left.mp hdisj
        (hLY.2.subset (show (⟨y, hyX⟩ : X) ∈ _ from hyLY))
        (hΛY.2.subset (show (⟨y, hyX⟩ : X) ∈ _ from hyΛY))
    have hxy : x.1 ≠ y := fun h => hyH.2 (h ▸ x.2)
    have hLx_line : IsLine ((Subtype.val : X → Y) ⁻¹' line x.1 y) :=
      isLine_preimage_of_isCompletion hPC.1 ⟨x.1, y, hxy, rfl⟩
        (fun h => (flatHull_eq_self hHflat ▸ h (pair_subset_line x.1 y (Or.inl rfl))).2 x.2)
    -- Show `PY ∩ X ⊆ P` directly using `LY` and `ΛY` meeting at `y ∈ H`
    have hPY_pre : (Subtype.val : X → Y) ⁻¹' PY ⊆ P := by
      intro z hzPY
      by_cases hzL : z ∈ L
      · exact hLP hzL
      by_cases hzΛ : z ∈ Λ
      · exact hΛP hzΛ
      obtain ⟨a, haL, _⟩ := hL.exists_two_ne
      have haz : a.1 ≠ z.1 := fun h => hzL (Subtype.ext h ▸ haL)
      have hznotLY : z.1 ∉ LY := fun h => hzL (hLY.2 ▸ h)
      obtain ⟨b, hbaz, hbΛY⟩ := hPC.2.1.inter_nonempty_of_subset_plane hPY_plane
        ⟨a.1, z.1, haz, rfl⟩ hΛY.1
        (hPY_plane.1 a.1 (subset_flatHull _ ⟨a, hLP haL, rfl⟩) z.1 hzPY) hΛY_sub
      have hby : b ≠ y := by
        intro h; rw [h] at hbaz
        have hay : a.1 ≠ y := fun h' => hyH.2 (h' ▸ a.2)
        have hEq : line a.1 y = LY := hLY.1.line_eq (subset_flatHull _ ⟨a, haL, rfl⟩) hyLY hay
        exact hznotLY (hEq ▸ mem_line_right_of_mem hbaz hay)
      have hbX : b ∈ X := by
        by_contra hbnotX
        have hbH : b ∈ H := ⟨Set.mem_univ b, hbnotX⟩
        have hEq : line b y = ΛY := hΛY.1.line_eq hbΛY hyΛY hby
        obtain ⟨c, hcΛ, _⟩ := hΛ.exists_two_ne
        exact (hHflat b hbH y hyH (hEq.symm.subset (subset_flatHull _ ⟨c, hcΛ, rfl⟩))).2 c.2
      have hbΛ : (⟨b, hbX⟩ : X) ∈ Λ := hΛY.2 ▸ hbΛY
      have hab : a ≠ ⟨b, hbX⟩ := fun h => Set.disjoint_left.mp hdisj haL (h.symm ▸ hbΛ)
      exact hP.1 a (hLP haL) ⟨b, hbX⟩ (hΛP hbΛ) (mem_line_right_of_mem hbaz hab)
    have hLx_mem : (Subtype.val : X → Y) ⁻¹' line x.1 y ∈ parallelLines P L x := by
      refine ⟨hLx_line, pair_subset_line x.1 y (Or.inl rfl), fun z hz => ⟨?_, ?_⟩⟩
      · exact hPY_pre (hPY_plane.1 x.1 (subset_flatHull _ ⟨x, hx.1, rfl⟩) y (hLY_sub hyLY) hz)
      · intro hzL
        have hzy : z.1 ≠ y := fun h => hyH.2 (h ▸ z.2)
        have hEq : line x.1 y = LY := by
          rw [← line_eq_of_mem hz (pair_subset_line x.1 y (Or.inr rfl)) hzy,
            hLY.1.line_eq (subset_flatHull _ ⟨z, hzL, rfl⟩) hyLY hzy]
        exact hx.2 (hLY.2.subset (hEq.subset (pair_subset_line x.1 y (Or.inl rfl))))
    exact ⟨_, hLx_mem, fun Λ' hΛ' => hProcl P L hP hL hLP x hx hΛ' hLx_mem⟩

/-- Proposition 8.3.8: Let `Y` be a projective completion of a 3-long liner `X` with flat
horizon `Y \ X`. Then:
1. for every `A : Set X`, `flatHull A = Subtype.val ⁻¹' flatHull (Subtype.val '' A)`;
2. `X` is regular;
3. `rank (Set.univ : Set X) = rank (Set.univ : Set Y)`. -/
theorem flat_horizon_props {X : Set Y} (hPC : IsProjectiveCompletion X) (h3X : IsLong X 3)
    (hHflat : IsFlat (Set.univ \ X)) :
    (∀ A : Set X, flatHull A = (Subtype.val : X → Y) ⁻¹' flatHull (Subtype.val '' A)) ∧
    IsRegular X ∧
    rank (Set.univ : Set X) = rank (Set.univ : Set Y) := by
  let H : Set Y := Set.univ \ X
  have h1 : ∀ A : Set X, flatHull A = (Subtype.val : X → Y) ⁻¹' flatHull (Subtype.val '' A) := by
    intro A
    by_cases hAne : A.Nonempty
    · obtain ⟨a, haA⟩ := hAne
      have hBnot : ¬ Subtype.val '' flatHull A ⊆ flatHull H := by
        intro h
        have haH : a.1 ∈ H := (flatHull_eq_self hHflat).subset (h ⟨a, subset_flatHull A haA, rfl⟩)
        exact haH.2 a.2
      have hEq := preimage_flatHull_eq_of_isProjectiveCompletion hPC h3X (isFlat_flatHull A) hBnot
      refine Set.Subset.antisymm
        (fun x hx => image_flatHull_subset_flatHull_image A ⟨x, hx, rfl⟩) ?_
      calc (Subtype.val : X → Y) ⁻¹' flatHull (Subtype.val '' A)
          ⊆ (Subtype.val : X → Y) ⁻¹' flatHull (Subtype.val '' flatHull A) :=
            Set.preimage_mono (flatHull_mono (Set.image_mono (subset_flatHull A)))
        _ = flatHull A := hEq
    · rw [Set.not_nonempty_iff_eq_empty.mp hAne, Set.image_empty, flatHull_empty, flatHull_empty,
        Set.preimage_empty]
  have h2 : IsRegular X := by
    intro A hA o ho b hb
    refine Set.Subset.antisymm ?_ (lineUnion_line_subset_flatHull_insert ho)
    intro z hz
    by_cases hzA : z ∈ A
    · exact mem_lineUnion.mpr ⟨z, hzA, o, pair_subset_line o b (Or.inl rfl),
        pair_subset_line z o (Or.inl rfl)⟩
    by_cases hzob : z ∈ line o b
    · exact mem_lineUnion.mpr ⟨o, ho, z, hzob, pair_subset_line o z (Or.inr rfl)⟩
    have hzY : z.1 ∈ flatHull (insert b.1 (flatHull (Subtype.val '' A : Set Y))) := by
      rw [flatHull_insert_flatHull]
      have hEq := h1 (insert b A)
      rw [hEq, Set.mem_preimage, Set.image_insert_eq] at hz
      exact hz
    have hAY_ne : (flatHull (Subtype.val '' A : Set Y)).Nonempty :=
      ⟨o.1, subset_flatHull _ ⟨o, ho, rfl⟩⟩
    have hbnotAY : b.1 ∉ flatHull (Subtype.val '' A : Set Y) := by
      intro hbAY
      have hEq := h1 A
      rw [flatHull_eq_self hA] at hEq
      exact hb (hEq.symm.subset hbAY)
    have hSR : IsStronglyRegular Y := isStronglyRegular_of_isProjective hPC.2.1
    rw [hSR _ (isFlat_flatHull _) hAY_ne b.1 hbnotAY, mem_lineUnion] at hzY
    obtain ⟨a, haAY, b', hb', hzab⟩ := hzY
    rw [Set.mem_singleton_iff] at hb'; subst hb'
    have hba : b.1 ≠ a := fun h => hbnotAY (h ▸ haAY)
    have hoa : o.1 ≠ a := by
      rintro rfl; exact hzob hzab
    have haob : a ∉ line o.1 b.1 := by
      intro h
      exact hzob (isFlat_line o.1 b.1 a h b.1 (pair_subset_line o.1 b.1 (Or.inr rfl)) hzab)
    have hzoa : z.1 ∉ line o.1 a := by
      intro h
      have hEq := h1 A
      rw [flatHull_eq_self hA] at hEq
      exact hzA (hEq.symm.subset (isFlat_flatHull (Subtype.val '' A : Set Y) o.1
        (subset_flatHull _ ⟨o, ho, rfl⟩) a haAY h))
    have hP : IsPlane (flatHull (insert b.1 (line o.1 a))) :=
      isPlane_flatHull_insert ⟨o.1, a, hoa, rfl⟩
        (fun h => haob (mem_line_right_of_mem h (fun h' => hb (Subtype.ext h'.symm ▸ ho))))
    have hoaP : line o.1 a ⊆ flatHull (insert b.1 (line o.1 a)) :=
      (Set.subset_insert _ _).trans (subset_flatHull _)
    have hobP : line o.1 b.1 ⊆ flatHull (insert b.1 (line o.1 a)) :=
      isFlat_flatHull _ o.1 (hoaP (pair_subset_line o.1 a (Or.inl rfl)))
        b.1 (subset_flatHull _ (Set.mem_insert _ _))
    have hzP : z.1 ∈ flatHull (insert b.1 (line o.1 a)) :=
      isFlat_flatHull _ a (hoaP (pair_subset_line o.1 a (Or.inr rfl)))
        b.1 (subset_flatHull _ (Set.mem_insert _ _)) hzab
    have hLoaX : IsLine ((Subtype.val : X → Y) ⁻¹' line o.1 a) :=
      isLine_preimage_of_isCompletion hPC.1 ⟨o.1, a, hoa, rfl⟩
        (fun h => (flatHull_eq_self hHflat ▸ h (pair_subset_line o.1 a (Or.inl rfl))).2 o.2)
    have h3oa : (2 : Cardinal.{u}) < #((Subtype.val : X → Y) ⁻¹' line o.1 a) :=
      lt_of_lt_of_le (by norm_num) (h3X _ hLoaX)
    obtain ⟨x₁, hx₁, hx₁o⟩ := hLoaX.exists_ne o
    obtain ⟨x₂, hx₂, hx₂o, hx₂x₁⟩ := exists_third_ne_of_two_lt_mk h3oa o x₁
    have hxz₁ : x₁.1 ≠ z.1 := fun h => hzoa (h ▸ hx₁)
    have hxz₂ : x₂.1 ≠ z.1 := fun h => hzoa (h ▸ hx₂)
    obtain ⟨y₁, hy₁xz, hy₁ob⟩ := hPC.2.1.inter_nonempty_of_subset_plane hP
      ⟨x₁.1, z.1, hxz₁, rfl⟩ ⟨o.1, b.1, fun h => hb (Subtype.ext h.symm ▸ ho), rfl⟩
      (isFlat_flatHull _ x₁.1 (hoaP hx₁) z.1 hzP) hobP
    obtain ⟨y₂, hy₂xz, hy₂ob⟩ := hPC.2.1.inter_nonempty_of_subset_plane hP
      ⟨x₂.1, z.1, hxz₂, rfl⟩ ⟨o.1, b.1, fun h => hb (Subtype.ext h.symm ▸ ho), rfl⟩
      (isFlat_flatHull _ x₂.1 (hoaP hx₂) z.1 hzP) hobP
    have hyne : y₁ ≠ y₂ := by
      intro hEq; subst hEq
      have hyz : y₁ ≠ z.1 := by
        rintro rfl
        exact hzob hy₁ob
      have hx₁yz : x₁.1 ∈ line y₁ z.1 := mem_line_left_of_mem' hy₁xz hyz
      have hx₂yz : x₂.1 ∈ line y₁ z.1 := mem_line_left_of_mem' hy₂xz hyz
      have hxne : x₁.1 ≠ x₂.1 := fun h => hx₂x₁ (Subtype.ext h.symm)
      have hEqL : line y₁ z.1 = line o.1 a :=
        (line_eq_of_mem hx₁yz hx₂yz hxne).symm.trans (line_eq_of_mem (X := Y) hx₁ hx₂ hxne)
      exact hzoa (hEqL ▸ pair_subset_line y₁ z.1 (Or.inr rfl))
    have hHsub : (line o.1 b.1 ∩ H).Subsingleton :=
      inter_subsingleton_of_isProflat (isProflat_of_isFlat hHflat)
        (fun h => h.2 o.2) (fun h => h.2 b.2)
    have hex_good : ∃ x : X, x.1 ∈ line o.1 a ∧ x ≠ o ∧
        ∃ y : X, y.1 ∈ line x.1 z.1 ∧ y.1 ∈ line o.1 b.1 := by
      by_cases hy₁H : y₁ ∈ H
      · have hy₂X : y₂ ∈ X := by
          by_contra h; exact hyne (hHsub ⟨hy₁ob, hy₁H⟩ ⟨hy₂ob, Set.mem_univ y₂, h⟩)
        exact ⟨x₂, hx₂, hx₂o, ⟨y₂, hy₂X⟩, hy₂xz, hy₂ob⟩
      · have hy₁X : y₁ ∈ X := by
          by_contra h; exact hy₁H ⟨Set.mem_univ y₁, h⟩
        exact ⟨x₁, hx₁, hx₁o, ⟨y₁, hy₁X⟩, hy₁xz, hy₁ob⟩
    obtain ⟨x, hxoa, hxo, y, hyxz, hyob⟩ := hex_good
    have hxA : x ∈ A := by
      have hEq := h1 A
      rw [flatHull_eq_self hA] at hEq
      exact hEq.symm.subset (isFlat_flatHull (Subtype.val '' A : Set Y) o.1
        (subset_flatHull _ ⟨o, ho, rfl⟩) a haAY hxoa)
    have hxy : x.1 ≠ y.1 := by
      intro hEq
      have hxo' : o.1 ≠ x.1 := fun h => hxo (Subtype.ext h.symm)
      have hEqL : line o.1 a = line o.1 b.1 :=
        (line_eq_of_mem (pair_subset_line o.1 a (Or.inl rfl)) hxoa hxo').symm.trans
          (line_eq_of_mem (pair_subset_line o.1 b.1 (Or.inl rfl)) (hEq ▸ hyob) hxo')
      exact haob (hEqL ▸ pair_subset_line o.1 a (Or.inr rfl))
    exact mem_lineUnion.mpr ⟨x, hxA, y, hyob, mem_line_right_of_mem (X := Y) hyxz hxy⟩
  have h3 : rank (Set.univ : Set X) = rank (Set.univ : Set Y) := by
    have hExX : HasExchange X :=
      (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular h2).1).2
    have hExY : HasExchange Y := (isRanked_and_hasExchange_of_isProjective hPC.2.1).2
    obtain ⟨M, _, hMmax⟩ := exists_maximal_relIndependent (∅ : Set X) Set.univ (Set.empty_subset _)
      (fun _ h => h.elim)
    have hMmk : #M = rank (Set.univ : Set X) :=
      mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hExX _) hMmax
    have hMspan : (Set.univ : Set X) ⊆ flatHull M := by
      simpa only [Set.empty_union] using
        subset_flatHull_union_of_isMaximalRelIndependent (hasKExchange_of_hasExchange hExX _) hMmax
    have hMY_ind : IsRelIndependent (∅ : Set Y) (Subtype.val '' M) := by
      rintro _ ⟨m, hmM, rfl⟩ hmem
      rw [Set.empty_union] at hmem
      have hEq : (Subtype.val '' M) \ {m.1} = Subtype.val '' (M \ {m}) := by
        ext y; simp only [Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨x, hxM, rfl⟩, hne⟩
          exact ⟨x, ⟨hxM, fun h => hne (congrArg Subtype.val h)⟩, rfl⟩
        · rintro ⟨x, ⟨hxM, hne⟩, rfl⟩
          exact ⟨⟨x, hxM, rfl⟩, fun h => hne (Subtype.ext h)⟩
      rw [hEq] at hmem
      have hm_in : m ∈ flatHull (M \ {m}) := (h1 (M \ {m})).symm.subset hmem
      exact hMmax.2.1 m hmM (by rwa [Set.empty_union])
    have hMY_span : flatHull (Subtype.val '' M : Set Y) = Set.univ := by
      apply Set.Subset.antisymm (Set.subset_univ _)
      rw [← flatHull_eq_univ_of_isCompletion hPC.1]
      refine flatHull_minimal (isFlat_flatHull _) ?_
      intro x hx
      exact image_flatHull_subset_flatHull_image M ⟨⟨x, hx⟩, hMspan (Set.mem_univ _), rfl⟩
    have hMY_max : IsMaximalRelIndependent (∅ : Set Y) Set.univ (Subtype.val '' M) := by
      refine ⟨Set.subset_univ _, hMY_ind, fun J hMJ _ hJind => ?_⟩
      apply Set.Subset.antisymm hMJ
      intro y hyJ
      by_contra hynot
      have hsub : Subtype.val '' M ⊆ J \ {y} := fun z hz => ⟨hMJ hz, fun h => hynot (h ▸ hz)⟩
      have hy_in : y ∈ flatHull (∅ ∪ (J \ {y})) := by
        rw [Set.empty_union]
        exact (flatHull_mono hsub) (hMY_span ▸ Set.mem_univ y)
      exact hJind y hyJ hy_in
    have hMY_mk : #(Subtype.val '' M : Set Y) = rank (Set.univ : Set Y) :=
      mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hExY _) hMY_max
    rw [← hMmk, ← hMY_mk, Cardinal.mk_image_eq Subtype.val_injective]
  exact ⟨h1, h2, h3⟩

/-- Corollary 8.3.9: The rank of a 3-long liner `X` coincides with the rank of any projective
completion `Y` of `X`. -/
theorem rank_eq_of_isProjectiveCompletion {X : Set Y} (hPC : IsProjectiveCompletion X)
    (h3X : IsLong X 3) : rank (Set.univ : Set X) = rank (Set.univ : Set Y) := by
  by_cases hHflat : IsFlat (Set.univ \ X)
  · exact (flat_horizon_props hPC h3X hHflat).2.2
  · let H : Set Y := Set.univ \ X
    have hHne : H.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hHflat (by change IsFlat H; rw [hemp]; exact isFlat_empty)
    obtain ⟨u, huH⟩ := hHne
    let Z : Set Y := Set.univ \ flatHull H
    have hZX : Z ⊆ X := fun z hz => by
      by_contra h; exact hz.2 (subset_flatHull H ⟨Set.mem_univ z, h⟩)
    obtain ⟨o, hoZ⟩ : Z.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hPC.1.2 (Set.eq_univ_of_univ_subset (Set.sdiff_eq_empty.mp hemp))
    have hou : o ≠ u := fun h => hoZ.2 (h ▸ subset_flatHull H huH)
    have hLouX : IsLine ((Subtype.val : X → Y) ⁻¹' line o u) :=
      isLine_preimage_of_isCompletion hPC.1 ⟨o, u, hou, rfl⟩
        (fun h => hoZ.2 (h (pair_subset_line o u (Or.inl rfl))))
    have h3ou : (3 : Cardinal.{u}) ≤ #((Subtype.val : X → Y) ⁻¹' line o u) := h3X _ hLouX
    have h4ou : (4 : Cardinal.{u}) ≤ #(line o u) := by
      have hsub : insert u (Subtype.val '' ((Subtype.val : X → Y) ⁻¹' line o u)) ⊆ line o u := by
        rintro p (rfl | ⟨x, hx, rfl⟩)
        · exact pair_subset_line o p (Or.inr rfl)
        · exact hx
      have hunot : u ∉ Subtype.val '' ((Subtype.val : X → Y) ⁻¹' line o u) := by
        rintro ⟨x, _, hEq⟩; exact huH.2 (hEq ▸ x.2)
      have hmk := Cardinal.mk_le_mk_of_subset hsub
      rw [Cardinal.mk_insert hunot, Cardinal.mk_image_eq Subtype.val_injective] at hmk
      exact le_trans (by norm_num : (4 : Cardinal.{u}) ≤ 3 + 1)
        ((add_le_add h3ou le_rfl).trans hmk)
    obtain ⟨μ, h2bal⟩ := isKBalanced_two_of_isLong_three_and_isProjective hPC.1.1 hPC.2.1
    have h4Y : IsLong Y 4 := by
      intro L hL
      rw [h2bal.mk_line hL, ← h2bal.mk_line ⟨o, u, hou, rfl⟩]
      exact h4ou
    have h3Z : IsLong Z 3 := by
      intro L hL
      obtain ⟨a, b, hab, rfl⟩ := hL
      have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      have h4L : (4 : Cardinal.{u}) ≤ #(line a.1 b.1) := h4Y _ ⟨a.1, b.1, hab', rfl⟩
      have hsub : (line a.1 b.1 ∩ flatHull H).Subsingleton := by
        intro p hp q hq; by_contra hpq
        exact a.2.2 (line_eq_of_mem hp.1 hq.1 hpq ▸
          isFlat_flatHull H p hp.2 q hq.2 <| pair_subset_line a.1 b.1 (Or.inl rfl))
      have hmk_le : #(line a.1 b.1) ≤ #(line a b : Set Z) + 1 := by
        by_cases hne : (line a.1 b.1 ∩ flatHull H).Nonempty
        · obtain ⟨w, hwL, hwH⟩ := hne
          have hcov : line a.1 b.1 ⊆ insert w (Subtype.val '' (line a b : Set Z)) := by
            intro p hp
            by_cases hpH : p ∈ flatHull H
            · exact Or.inl (hsub ⟨hp, hpH⟩ ⟨hwL, hwH⟩)
            · exact Or.inr ⟨⟨p, Set.mem_univ p, hpH⟩, hp, rfl⟩
          have hwnot : w ∉ Subtype.val '' (line a b : Set Z) := by
            rintro ⟨z, _, rfl⟩; exact z.2.2 hwH
          calc #(line a.1 b.1) ≤ #(insert w (Subtype.val '' (line a b : Set Z)) : Set Y) :=
                Cardinal.mk_le_mk_of_subset hcov
            _ = #(Subtype.val '' (line a b : Set Z) : Set Y) + 1 := Cardinal.mk_insert hwnot
            _ = #(line a b : Set Z) + 1 := by rw [Cardinal.mk_image_eq Subtype.val_injective]
        · have hcov : line a.1 b.1 ⊆ Subtype.val '' (line a b : Set Z) := fun p hp =>
            ⟨⟨p, Set.mem_univ p, fun hpH => hne ⟨p, hp, hpH⟩⟩, hp, rfl⟩
          calc #(line a.1 b.1) ≤ #(Subtype.val '' (line a b : Set Z)) :=
                Cardinal.mk_le_mk_of_subset hcov
            _ = #(line a b : Set Z) := Cardinal.mk_image_eq Subtype.val_injective
            _ ≤ #(line a b : Set Z) + 1 := le_self_add
      have h4' : (3 : Cardinal.{u}) + 1 ≤ #(line a b : Set Z) + 1 :=
        (by norm_num : (3 : Cardinal.{u}) + 1 ≤ 4).trans (h4L.trans hmk_le)
      by_contra hlt; push Not at hlt
      have hle2 : #(line a b : Set Z) ≤ 2 := cardinal_le_nat_of_lt_succ (by simpa using hlt)
      have hle3 : #(line a b : Set Z) + 1 ≤ 3 :=
        (add_le_add hle2 le_rfl).trans (by norm_num)
      exact absurd (h4'.trans hle3) (by norm_num)
    have hZdiff : (Set.univ : Set Y) \ Z = flatHull H := by
      ext y; simp [Z]
    have hPCZ : IsProjectiveCompletion Z := by
      refine ⟨⟨hPC.1.1, ?_⟩, hPC.2.1, fun _ => ⟨u, hZdiff.symm ▸ subset_flatHull H huH⟩⟩
      rw [hZdiff, flatHull_flatHull]
      exact hPC.1.2
    have hrkZY : rank (Set.univ : Set Z) = rank (Set.univ : Set Y) :=
      (flat_horizon_props hPCZ h3Z (hZdiff ▸ isFlat_flatHull H)).2.2
    have hYleX : rank (Set.univ : Set Y) ≤ rank (Set.univ : Set X) :=
      rank_univ_le_rank_subliner_of_isCompletion hPC.1
    have hXleZ : rank (Set.univ : Set X) ≤ rank (Set.univ : Set Z) := by
      obtain ⟨B, hBspan, hBmk⟩ := exists_set_mk_eq_rank (Set.univ : Set Z)
      let BX : Set X := (fun z : Z => (⟨z.1, hZX z.2⟩ : X)) '' B
      have hZsub : (fun z : Z => (⟨z.1, hZX z.2⟩ : X)) '' Set.univ ⊆ flatHull BX := by
        rintro _ ⟨z, _, rfl⟩
        have hzB : z ∈ flatHull B := hBspan (Set.mem_univ z)
        have hflat : IsFlat ((fun z : Z => (⟨z.1, hZX z.2⟩ : X)) ⁻¹' flatHull BX) :=
          fun a ha b hb w hw => isFlat_flatHull BX _ ha _ hb hw
        exact flatHull_minimal hflat (fun b hb => subset_flatHull BX ⟨b, hb, rfl⟩) hzB
      have hXspan : (Set.univ : Set X) ⊆ flatHull BX := by
        intro x _
        by_cases hxo : x.1 = o
        · exact hZsub ⟨⟨o, hoZ⟩, Set.mem_univ _, Subtype.ext hxo.symm⟩
        · have hLoxX : IsLine ((Subtype.val : X → Y) ⁻¹' line o x.1) :=
            isLine_preimage_of_isCompletion hPC.1 ⟨o, x.1, Ne.symm hxo, rfl⟩
              (fun h => hoZ.2 (h (pair_subset_line o x.1 (Or.inl rfl))))
          have h3ox : (2 : Cardinal.{u}) < #((Subtype.val : X → Y) ⁻¹' line o x.1) :=
            lt_of_lt_of_le (by norm_num) (h3X _ hLoxX)
          have hHsub : (line o x.1 ∩ flatHull H).Subsingleton := by
            intro p hp q hq; by_contra hpq
            exact hoZ.2 (line_eq_of_mem hp.1 hq.1 hpq ▸
              isFlat_flatHull H p hp.2 q hq.2 <| pair_subset_line o x.1 (Or.inl rfl))
          obtain ⟨z, hzL, hzo, hzZ⟩ : ∃ z : X, z.1 ∈ line o x.1 ∧ z.1 ≠ o ∧ z.1 ∈ Z := by
            by_cases hne : (line o x.1 ∩ flatHull H).Nonempty
            · obtain ⟨w, hwL, hwH⟩ := hne
              by_cases hwX : w ∈ X
              · obtain ⟨z, hzL, hzo, hzw⟩ :=
                  exists_third_ne_of_two_lt_mk h3ox ⟨o, hZX hoZ⟩ ⟨w, hwX⟩
                refine ⟨z, hzL, fun h => hzo (Subtype.ext h), Set.mem_univ z.1,
                  fun hzH => hzw (Subtype.ext (hHsub ⟨hzL, hzH⟩ ⟨hwL, hwH⟩))⟩
              · obtain ⟨z, hzL, hzo⟩ := hLoxX.exists_ne ⟨o, hZX hoZ⟩
                refine ⟨z, hzL, fun h => hzo (Subtype.ext h), Set.mem_univ z.1,
                  fun hzH => hwX (hHsub ⟨hzL, hzH⟩ ⟨hwL, hwH⟩ ▸ z.2)⟩
            · obtain ⟨z, hzL, hzo⟩ := hLoxX.exists_ne ⟨o, hZX hoZ⟩
              refine ⟨z, hzL, fun h => hzo (Subtype.ext h), Set.mem_univ z.1,
                fun hzH => hne ⟨z.1, hzL, hzH⟩⟩
          have hx_oz : x ∈ line (⟨o, hZX hoZ⟩ : X) z :=
            mem_line_right_of_mem hzL (mt (congrArg Subtype.val) hzo.symm)
          exact isFlat_flatHull BX _ (hZsub ⟨⟨o, hoZ⟩, Set.mem_univ _, rfl⟩)
            z (hZsub ⟨⟨z.1, hzZ⟩, Set.mem_univ _, rfl⟩) hx_oz
      have hinj : Function.Injective (fun z : Z => (⟨z.1, hZX z.2⟩ : X)) :=
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)
      calc rank (Set.univ : Set X) ≤ #BX := rank_le_mk_of_subset_flatHull hXspan
        _ = #B := Cardinal.mk_image_eq hinj
        _ = rank (Set.univ : Set Z) := hBmk
    exact le_antisymm (hXleZ.trans hrkZY.le) hYleX

end Proflat

end Liner
