import LeanGeom.Liner.Playfair.CommMoufang

/-!
# Hall Liners (Chapter 4, §4.4)

Formalization of Definition 4.4.1, Theorem 4.4.2, Theorem 4.4.3 (with Claim 4.4.4),
and Theorem 4.4.5 (with Claim 4.4.6).
-/

open Set Cardinal

universe u

namespace Liner

section HallLiners

variable {X : Type u} [Liner X]

private lemma isFlat_iff_isSubloop (hS : IsSteiner X) {F : Set X} {e : X} (he : e ∈ F) :
    IsFlat F ↔ IsSubloop (steinerLoopOp hS e) F :=
  (steiner_isFlat_tfae hS he).out 1 2

private lemma isFlat_iff_isSubmagma (hS : IsSteiner X) {F : Set X} {e : X} (he : e ∈ F) :
    IsFlat F ↔ IsSubmagma (steinerLoopOp hS e) F :=
  (steiner_isFlat_tfae hS he).out 1 3

/-- **Definition 4.4.1**: A liner `X` is *Hall* if it is `2`-balanced with `|X|₂ = 3`
(i.e. Steiner) and `3`-balanced with `|X|₃ = 9`. -/
def IsHall (X : Type u) [Liner X] : Prop :=
  IsSteiner X ∧ IsKBalancedWith X 3 9

/-- **Theorem 4.4.2**: A liner `X` is Hall if and only if `X` is Steiner and Playfair. -/
theorem isHall_iff_isSteiner_and_isPlayfair :
    IsHall X ↔ IsSteiner X ∧ IsPlayfair X := by
  constructor
  · rintro ⟨hS, h3⟩
    refine ⟨hS, isPlayfair_iff_isKParallel_one.mpr ?_⟩
    intro P L hP hL hLP x ⟨hxP, hxL⟩
    have hP9 : #P = 9 := h3 P hP.1 hP.2
    have hformula : #P = 1 + (#(parallelLines P L x) + 3) * 2 := by
      rw [mk_flat_eq_one_add_mul_linesInThrough hS hP.1 hxP,
        mk_linesInThrough_plane hP hL hLP hxP hxL, hS.mk_line hL,
        show cardSubOne (3 : Cardinal.{u}) = 2 by simpa using cardSubOne_nat.{u} 3]
    have h1 : 1 + (#(parallelLines P L x) + 3) * 2 = 1 + (1 + 3) * 2 := by
      rw [← hformula, hP9]; norm_num
    have h2 : #(parallelLines P L x) + 3 = 1 + 3 :=
      cardinal_one_add_mul_right_cancel (c := (2 : Cardinal.{u})) (by norm_num) h1
        (Or.inl (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 2)))
    exact cardinal_add_right_cancel h2
      (Or.inl (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 3)))
  · rintro ⟨hS, hPlay⟩
    refine ⟨hS, ?_⟩
    have hPar1 : IsKParallel X 1 := isPlayfair_iff_isKParallel_one.mp hPlay
    have h3 := isKBalancedWith_three_of_isKBalancedWith_two_and_isKParallel hS hPar1
    have h9 : (1 : Cardinal.{u}) + (1 + 3) * cardSubOne (3 : Cardinal.{u}) = 9 := by
      rw [show cardSubOne (3 : Cardinal.{u}) = 2 by simpa using cardSubOne_nat.{u} 3]
      norm_num
    rwa [h9] at h3

/-! ### Algebraic characterization of Hall liners (Theorem 4.4.3 & Claim 4.4.4) -/

omit [Liner X] in
/-- Helper: in a finite set `P` of cardinality `9`, the union of three pairwise disjoint
3-element subsets equals `P`. -/
private lemma eq_union_three_of_mk_nine {P A B C : Set X}
    (hP : #P = 9) (hAP : A ⊆ P) (hBP : B ⊆ P) (hCP : C ⊆ P)
    (hA : #A = 3) (hB : #B = 3) (hC : #C = 3)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    P = A ∪ B ∪ C := by
  have hsub : A ∪ B ∪ C ⊆ P := union_subset (union_subset hAP hBP) hCP
  have hcard : #(A ∪ B ∪ C : Set X) = 9 := by
    rw [Cardinal.mk_union_of_disjoint (Disjoint.union_left hAC hBC),
      Cardinal.mk_union_of_disjoint hAB, hA, hB, hC]
    norm_num
  apply Subset.antisymm _ hsub
  intro x hxP
  by_contra hx_not
  have hfin : P.Finite :=
    Cardinal.lt_aleph0_iff_set_finite.mp (hP ▸ Cardinal.natCast_lt_aleph0)
  have hsub' : A ∪ B ∪ C ⊆ P \ {x} := fun z hz => ⟨hsub hz, fun hzx => hx_not (hzx ▸ hz)⟩
  have h9le : (9 : Cardinal.{u}) ≤ #(P \ {x} : Set X) :=
    hcard ▸ Cardinal.mk_le_mk_of_subset hsub'
  exact not_lt_of_ge h9le (hP ▸ mk_diff_singleton_lt hxP hfin)

/-- **Claim 4.4.4**: If `X` is a Steiner liner such that `X_e` is Moufang, then for any
`x ≠ e` and `y ∉ line e x`, the plane `flatHull {e, x, y}` has cardinality `9`. -/
theorem mk_flatHull_triple_eq_nine_of_isMoufang (hS : IsSteiner X) {e x y : X}
    (hM : IsMoufangOp (steinerLoopOp hS e)) (hex : e ≠ x) (hy : y ∉ line e x) :
    #(flatHull ({e, x, y} : Set X)) = 9 := by
  set op := steinerLoopOp hS e
  have ⟨hC, hL, hE⟩ : IsCommOp op ∧ IsLoopOp op e ∧ HasExpThreeOp op e :=
    steinerLoopOp_isCommLoop_exp3 hS e
  set G := subloopGen op ({x, y, e} : Set X)
  have hG_sub : IsSubloop op G := isSubloop_subloopGen hL _
  have hxG : x ∈ G := subset_subloopGen _ (Or.inl rfl)
  have hyG : y ∈ G := subset_subloopGen _ (Or.inr (Or.inl rfl))
  have heG : e ∈ G := subset_subloopGen _ (Or.inr (Or.inr rfl))
  have hG_assoc := moufang_theorem hC hL hM (a := x) (b := y) (c := e)
    (by rw [(hL.1 _).1, (hL.1 _).1])
  have hG_flat : IsFlat G := (isFlat_iff_isSubloop hS heG).mpr hG_sub
  have hP_sub : IsSubloop op (flatHull ({e, x, y} : Set X)) :=
    (isFlat_iff_isSubloop hS (subset_flatHull _ (Or.inl rfl))).mp (isFlat_flatHull _)
  have hGP : flatHull ({e, x, y} : Set X) = G := by
    apply Subset.antisymm
    · refine flatHull_minimal hG_flat ?_
      rintro t (rfl | rfl | rfl) <;> assumption
    · refine subloopGen_min ?_ hP_sub
      rintro t (rfl | rfl | rfl)
      · exact subset_flatHull _ (Or.inr (Or.inl rfl))
      · exact subset_flatHull _ (Or.inr (Or.inr rfl))
      · exact subset_flatHull _ (Or.inl rfl)
  rw [hGP]
  let gop := subloopOp hG_sub
  let ge : G := ⟨e, heG⟩
  have hgC : IsCommOp gop := subloopOp_isComm hC hG_sub
  have hgL : IsLoopOp gop ge := subloopOp_isLoop hL hG_sub heG
  have hgE : HasExpThreeOp gop ge := subloopOp_hasExpThree hE hG_sub heG
  have hgA : IsAssocOp gop := fun a b c => Subtype.ext (hG_assoc a.1 a.2 b.1 b.2 c.1 c.2)
  let f : Fin 3 × Fin 3 → G := fun ⟨i, j⟩ =>
    gop (powFin3 gop ge ⟨x, hxG⟩ i) (powFin3 gop ge ⟨y, hyG⟩ j)
  have hpow_add : ∀ (t : G) (i j : Fin 3),
      gop (powFin3 gop ge t i) (powFin3 gop ge t j) = powFin3 gop ge t (i + j) := by
    have hgA' : ∀ a b c : G, gop (gop a b) c = gop a (gop b c) := hgA
    intro t ⟨i, hi⟩ ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
      simp [powFin3, hgA', (hgL.1 _).1, (hgL.1 _).2, (hgE t).2]
  have hf_mul : ∀ p q : Fin 3 × Fin 3, gop (f p) (f q) = f (p.1 + q.1, p.2 + q.2) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    dsimp only [f]
    calc gop (gop (powFin3 gop ge ⟨x, hxG⟩ i₁) (powFin3 gop ge ⟨y, hyG⟩ j₁))
             (gop (powFin3 gop ge ⟨x, hxG⟩ i₂) (powFin3 gop ge ⟨y, hyG⟩ j₂))
        = gop (powFin3 gop ge ⟨x, hxG⟩ i₁)
              (gop (powFin3 gop ge ⟨y, hyG⟩ j₁)
                   (gop (powFin3 gop ge ⟨x, hxG⟩ i₂) (powFin3 gop ge ⟨y, hyG⟩ j₂))) :=
            hgA _ _ _
      _ = gop (powFin3 gop ge ⟨x, hxG⟩ i₁)
              (gop (gop (powFin3 gop ge ⟨x, hxG⟩ i₂) (powFin3 gop ge ⟨y, hyG⟩ j₁))
                   (powFin3 gop ge ⟨y, hyG⟩ j₂)) := by
            rw [← hgA (powFin3 gop ge ⟨y, hyG⟩ j₁), hgC (powFin3 gop ge ⟨y, hyG⟩ j₁)]
      _ = gop (gop (powFin3 gop ge ⟨x, hxG⟩ i₁) (powFin3 gop ge ⟨x, hxG⟩ i₂))
              (gop (powFin3 gop ge ⟨y, hyG⟩ j₁) (powFin3 gop ge ⟨y, hyG⟩ j₂)) := by
            rw [hgA (powFin3 gop ge ⟨x, hxG⟩ i₂), ← hgA (powFin3 gop ge ⟨x, hxG⟩ i₁)]
      _ = f (i₁ + i₂, j₁ + j₂) := by rw [hpow_add, hpow_add]
  have hsurj : Function.Surjective f := by
    have hrange_sub : IsSubloop op (Subtype.val '' Set.range f) := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ _ ⟨_, ⟨q, rfl⟩, rfl⟩
        exact ⟨f (p.1 + q.1, p.2 + q.2), ⟨(p.1 + q.1, p.2 + q.2), rfl⟩,
          (congrArg Subtype.val (hf_mul p q)).symm⟩
      · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ _ ⟨_, ⟨q, rfl⟩, rfl⟩
        let r : Fin 3 × Fin 3 := (q.1 - p.1, q.2 - p.2)
        have hfin3 : ∀ a b : Fin 3, a + (b - a) = b := by decide
        have hEq : (p.1 + r.1, p.2 + r.2) = q :=
          Prod.ext (hfin3 p.1 q.1) (hfin3 p.2 q.2)
        have hsol : op (f p).1 (f r).1 = (f q).1 :=
          congrArg Subtype.val ((hf_mul p r).trans (congrArg f hEq))
        exact ⟨⟨(f r).1, ⟨f r, ⟨r, rfl⟩, rfl⟩, hsol⟩,
          ⟨(f r).1, ⟨f r, ⟨r, rfl⟩, rfl⟩, (hC _ _).trans hsol⟩⟩
    have hgen_sub : ({x, y, e} : Set X) ⊆ Subtype.val '' Set.range f := by
      rintro t (rfl | rfl | rfl)
      · exact ⟨f (1, 0), ⟨(1, 0), rfl⟩, (hL.1 t).1⟩
      · exact ⟨f (0, 1), ⟨(0, 1), rfl⟩, (hL.1 t).2⟩
      · exact ⟨f (0, 0), ⟨(0, 0), rfl⟩, (hL.1 t).1⟩
    intro g
    rcases subloopGen_min hgen_sub hrange_sub g.2 with ⟨g', ⟨p, rfl⟩, hval⟩
    exact ⟨p, Subtype.ext hval⟩
  have hinj : Function.Injective f := by
    have hpow_line : ∀ i : Fin 3, (powFin3 gop ge ⟨x, hxG⟩ i).1 ∈ line e x := by
      intro ⟨i, hi⟩
      interval_cases i
      · exact refl_left e x
      · exact refl_right e x
      · change midpoint hS e (midpoint hS x x) ∈ line e x
        rw [midpoint_self hS]; exact midpoint_mem_line hS e x
    have hker : ∀ i j : Fin 3, f (i, j) = ge → i = 0 ∧ j = 0 := by
      intro i j hij
      have hval : op (powFin3 gop ge ⟨x, hxG⟩ i).1 (powFin3 gop ge ⟨y, hyG⟩ j).1 = e :=
        congrArg Subtype.val hij
      have hj0 : j = 0 := by
        by_contra hj
        rcases j with ⟨j, hj'⟩
        have hy_pow : (powFin3 gop ge ⟨y, hyG⟩ ⟨j, hj'⟩).1 ∈ line e x := by
          have hinv : (powFin3 gop ge ⟨y, hyG⟩ ⟨j, hj'⟩).1 =
              op (powFin3 gop ge ⟨x, hxG⟩ i).1 (powFin3 gop ge ⟨x, hxG⟩ i).1 := by
            have h1 := hL.2.left_cancel (hval.trans (hE (powFin3 gop ge ⟨x, hxG⟩ i).1).2.symm)
            exact h1
          rw [hinv]
          have hxi := hpow_line i
          have hflat := isFlat_line e x
          exact hflat e (refl_left e x) _ (hflat _ hxi _ hxi (midpoint_mem_line hS _ _))
            (midpoint_mem_line hS e _)
        interval_cases j
        · exact hj rfl
        · exact hy hy_pow
        · have hy2 : midpoint hS e y ∈ line e x := by
            simpa [powFin3, gop, subloopOp, op, steinerLoopOp, midpoint_self hS] using hy_pow
          exact hy (midpoint_invol hS e y ▸
            isFlat_line e x e (refl_left e x) _ hy2 (midpoint_mem_line hS e _))
      subst hj0
      dsimp only [f] at hij
      rw [show powFin3 gop ge ⟨y, hyG⟩ 0 = ge from rfl, (hgL.1 _).1] at hij
      have hi0 : i = 0 := by
        have hval' : (powFin3 gop ge ⟨x, hxG⟩ i).1 = e := congrArg Subtype.val hij
        rcases i with ⟨i, hi'⟩
        interval_cases i
        · rfl
        · exact (hex hval'.symm).elim
        · have : midpoint hS e x = e := by
            simpa [powFin3, gop, subloopOp, op, steinerLoopOp, midpoint_self hS] using hval'
          exact (midpoint_ne_left hS hex this).elim
      exact ⟨hi0, rfl⟩
    have hneg : ∀ a : Fin 3, -a + a = 0 := by decide
    have hsub : ∀ a b : Fin 3, -b + a = a - b := by decide
    have hsub0 : ∀ a b : Fin 3, a - b = 0 → a = b := by decide
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    have hdiff : f (i₁ - i₂, j₁ - j₂) = ge := by
      have h1 := (hf_mul (-i₂, -j₂) (i₁, j₁)).symm.trans
        ((congrArg (gop (f (-i₂, -j₂))) heq).trans (hf_mul (-i₂, -j₂) (i₂, j₂)))
      rw [hsub, hsub, hneg, hneg] at h1
      have h0 : f (0, 0) = ge := by simp [f, powFin3, (hgL.1 _).1]
      exact h1.trans h0
    have ⟨hi, hj⟩ := hker _ _ hdiff
    exact Prod.ext (hsub0 _ _ hi) (hsub0 _ _ hj)
  let f' : ULift.{u} (Fin 3 × Fin 3) → G := fun p => f p.down
  have hbij : Function.Bijective f' :=
    ⟨fun ⟨a⟩ ⟨b⟩ h => congrArg ULift.up (hinj h),
     fun g => let ⟨p, hp⟩ := hsurj g; ⟨⟨p⟩, hp⟩⟩
  rw [← Cardinal.mk_congr (Equiv.ofBijective f' hbij)]
  simp

/-- **Theorem 4.4.3**: For a Steiner liner `X`, the following are equivalent:
(1) `X` is Hall;
(2) the midpoint operation on `X` is self-distributive;
(3) for every `e : X`, the commutative loop `X_e` is Moufang. -/
theorem hall_steiner_tfae (hS : IsSteiner X) :
    List.TFAE
      [ IsHall X
      , IsSelfDistribOp (midpoint hS)
      , ∀ e : X, IsMoufangOp (steinerLoopOp hS e) ] := by
  have h12 : IsHall X → IsSelfDistribOp (midpoint hS) := by
    intro hH x y z
    have hPlay : IsPlayfair X := (isHall_iff_isSteiner_and_isPlayfair.mp hH).2
    by_cases hyz : y = z
    · subst hyz; simp [midpoint_self hS]
    set p := midpoint hS y z
    have hpy : p ≠ y := midpoint_ne_left hS hyz
    have hpz : p ≠ z := midpoint_ne_right hS hyz
    by_cases hx_yz : x ∈ line y z
    · rw [line_eq_triple_midpoint hS y z] at hx_yz
      rcases hx_yz with rfl | rfl | rfl
      · rw [midpoint_self hS, midpoint_invol hS]
      · rw [midpoint_self hS, midpoint_comm hS x y, midpoint_comm hS x p]
      · rw [midpoint_self hS, midpoint_comm hS p y, midpoint_comm hS p z]
        have h1 : midpoint hS y p = z := midpoint_invol hS y z
        have h2 : midpoint hS z p = y := by
          rw [show p = midpoint hS z y from midpoint_comm hS y z, midpoint_invol hS]
        rw [h1, h2, midpoint_comm hS z y]
    · set P : Set X := flatHull (insert x (line y z))
      have hP : IsPlane P := isPlane_flatHull_insert ⟨y, z, hyz, rfl⟩ hx_yz
      have hP9 : #P = 9 := hH.2 P hP.1 hP.2
      have hxP : x ∈ P := subset_flatHull _ (Or.inl rfl)
      have hyP : y ∈ P := subset_flatHull _ (Or.inr (refl_left y z))
      have hzP : z ∈ P := subset_flatHull _ (Or.inr (refl_right y z))
      have hpP : p ∈ P := subset_flatHull _ (Or.inr (midpoint_mem_line hS y z))
      have hxy : x ≠ y := fun h => hx_yz (h ▸ refl_left y z)
      have hxz : x ≠ z := fun h => hx_yz (h ▸ refl_right y z)
      have hxp : x ≠ p := fun h => hx_yz (h ▸ midpoint_mem_line hS y z)
      -- Parallel lines to L_y = line x y through p and z
      set Ly := line x y
      have hLy : IsLine Ly := ⟨x, y, hxy, rfl⟩
      have hLyP : Ly ⊆ P := hP.1 x hxP y hyP
      have hp_not_Ly : p ∉ Ly := fun h =>
        hx_yz (line_eq_of_mem (refl_left y z) (midpoint_mem_line hS y z) hpy.symm ▸
          (line_eq_of_mem (refl_right x y) h hpy.symm ▸ refl_left x y))
      have hz_not_Ly : z ∉ Ly := fun h =>
        hx_yz (line_eq_of_mem (refl_right x y) h hyz ▸ refl_left x y)
      rcases hPlay P Ly hP hLy hLyP p ⟨hpP, hp_not_Ly⟩ with ⟨Lp, ⟨hLp, hpLp, hLp_sub⟩, _⟩
      rcases hPlay P Ly hP hLy hLyP z ⟨hzP, hz_not_Ly⟩ with ⟨Lz, ⟨hLz, hzLz, hLz_sub⟩, _⟩
      have hLy_disj_Lp : Disjoint Ly Lp :=
        Set.disjoint_left.mpr fun _ hw1 hw2 => (hLp_sub hw2).2 hw1
      have hLy_disj_Lz : Disjoint Ly Lz :=
        Set.disjoint_left.mpr fun _ hw1 hw2 => (hLz_sub hw2).2 hw1
      have hp_not_Lz : p ∉ Lz := fun h =>
        (hLz_sub (isFlat_of_isLine hLz p h z hzLz
          (line_comm p z ▸ mem_line_left_of_mem (midpoint_mem_line hS y z) hpz.symm))).2
          (refl_right x y)
      have hLp_disj_Lz : Disjoint Lp Lz := by
        rw [Set.disjoint_left]
        intro w hwLp hwLz
        have hEq : Lp = Lz :=
          (hPlay P Ly hP hLy hLyP w ⟨(hLp_sub hwLp).1, (hLp_sub hwLp).2⟩).unique
            ⟨hLp, hwLp, hLp_sub⟩ ⟨hLz, hwLz, hLz_sub⟩
        exact hp_not_Lz (hEq ▸ hpLp)
      have hP_L : P = Ly ∪ Lp ∪ Lz :=
        eq_union_three_of_mk_nine hP9 hLyP (fun _ h => (hLp_sub h).1) (fun _ h => (hLz_sub h).1)
          (hS.mk_line hLy) (hS.mk_line hLp) (hS.mk_line hLz)
          hLy_disj_Lp hLy_disj_Lz hLp_disj_Lz
      -- Parallel lines to Λ_z = line x z through y and p
      set Λz := line x z
      have hΛz : IsLine Λz := ⟨x, z, hxz, rfl⟩
      have hΛzP : Λz ⊆ P := hP.1 x hxP z hzP
      have hy_not_Λz : y ∉ Λz := fun h =>
        hx_yz (line_eq_of_mem h (refl_right x z) hyz ▸ refl_left x z)
      have hp_not_Λz : p ∉ Λz := fun h =>
        hx_yz (line_eq_of_mem (midpoint_mem_line hS y z) (refl_right y z) hpz ▸
          (line_eq_of_mem h (refl_right x z) hpz ▸ refl_left x z))
      rcases hPlay P Λz hP hΛz hΛzP y ⟨hyP, hy_not_Λz⟩ with ⟨Λy, ⟨hΛy, hyΛy, hΛy_sub⟩, _⟩
      rcases hPlay P Λz hP hΛz hΛzP p ⟨hpP, hp_not_Λz⟩ with ⟨Λp, ⟨hΛp, hpΛp, hΛp_sub⟩, _⟩
      have hΛz_disj_Λy : Disjoint Λz Λy :=
        Set.disjoint_left.mpr fun _ hw1 hw2 => (hΛy_sub hw2).2 hw1
      have hΛz_disj_Λp : Disjoint Λz Λp :=
        Set.disjoint_left.mpr fun _ hw1 hw2 => (hΛp_sub hw2).2 hw1
      have hp_not_Λy : p ∉ Λy := fun h =>
        (hΛy_sub (isFlat_of_isLine hΛy y hyΛy p h (midpoint_invol hS y z ▸
          midpoint_mem_line hS y p))).2 (refl_right x z)
      have hΛy_disj_Λp : Disjoint Λy Λp := by
        rw [Set.disjoint_left]
        intro w hwΛy hwΛp
        have hEq : Λy = Λp :=
          (hPlay P Λz hP hΛz hΛzP w ⟨(hΛy_sub hwΛy).1, (hΛy_sub hwΛy).2⟩).unique
            ⟨hΛy, hwΛy, hΛy_sub⟩ ⟨hΛp, hwΛp, hΛp_sub⟩
        exact hp_not_Λy (hEq ▸ hpΛp)
      have hP_Λ : P = Λz ∪ Λp ∪ Λy :=
        eq_union_three_of_mk_nine hP9 hΛzP (fun _ h => (hΛp_sub h).1) (fun _ h => (hΛy_sub h).1)
          (hS.mk_line hΛz) (hS.mk_line hΛp) (hS.mk_line hΛy)
          hΛz_disj_Λp hΛz_disj_Λy hΛy_disj_Λp.symm
      -- Show x ∘ p ∈ Lz ∩ Λy
      have hxpP : midpoint hS x p ∈ P := hP.1 x hxP p hpP (midpoint_mem_line hS x p)
      have hxp_Lz : midpoint hS x p ∈ Lz := by
        have h := hxpP; rw [hP_L] at h
        rcases h with (hLy' | hLp') | hLz'
        · exfalso
          exact hp_not_Ly (midpoint_invol hS x p ▸
            isFlat_line x y x (refl_left x y) _ hLy' (midpoint_mem_line hS x _))
        · exfalso
          have hx_in : x ∈ Lp := midpoint_invol hS p x ▸
            isFlat_of_isLine hLp p hpLp _ (midpoint_comm hS x p ▸ hLp')
              (midpoint_mem_line hS p _)
          exact Set.disjoint_left.mp hLy_disj_Lp (refl_left x y) hx_in
        · exact hLz'
      have hxp_Λy : midpoint hS x p ∈ Λy := by
        have h := hxpP; rw [hP_Λ] at h
        rcases h with (hΛz' | hΛp') | hΛy'
        · exfalso
          exact hp_not_Λz (midpoint_invol hS x p ▸
            isFlat_line x z x (refl_left x z) _ hΛz' (midpoint_mem_line hS x _))
        · exfalso
          have hx_in : x ∈ Λp := midpoint_invol hS p x ▸
            isFlat_of_isLine hΛp p hpΛp _ (midpoint_comm hS x p ▸ hΛp')
              (midpoint_mem_line hS p _)
          exact Set.disjoint_left.mp hΛz_disj_Λp (refl_left x z) hx_in
        · exact hΛy'
      -- Show x ∘ z ∈ Lp and x ∘ y ∈ Λp
      have hxz_Lp : midpoint hS x z ∈ Lp := by
        have h : midpoint hS x z ∈ P := hP.1 x hxP z hzP (midpoint_mem_line hS x z)
        rw [hP_L] at h
        rcases h with (hLy' | hLp') | hLz'
        · exfalso
          exact hz_not_Ly (midpoint_invol hS x z ▸
            isFlat_line x y x (refl_left x y) _ hLy' (midpoint_mem_line hS x _))
        · exact hLp'
        · exfalso
          have hx_in : x ∈ Lz := midpoint_invol hS z x ▸
            isFlat_of_isLine hLz z hzLz _ (midpoint_comm hS x z ▸ hLz')
              (midpoint_mem_line hS z _)
          exact Set.disjoint_left.mp hLy_disj_Lz (refl_left x y) hx_in
      have hxy_Λp : midpoint hS x y ∈ Λp := by
        have h : midpoint hS x y ∈ P := hP.1 x hxP y hyP (midpoint_mem_line hS x y)
        rw [hP_Λ] at h
        rcases h with (hΛz' | hΛp') | hΛy'
        · exfalso
          exact hy_not_Λz (midpoint_invol hS x y ▸
            isFlat_line x z x (refl_left x z) _ hΛz' (midpoint_mem_line hS x _))
        · exact hΛp'
        · exfalso
          have hx_in : x ∈ Λy := midpoint_invol hS y x ▸
            isFlat_of_isLine hΛy y hyΛy _ (midpoint_comm hS x y ▸ hΛy')
              (midpoint_mem_line hS y _)
          exact Set.disjoint_left.mp hΛz_disj_Λy (refl_left x z) hx_in
      -- Show (x ∘ y) ∘ (x ∘ z) ∈ Lz ∩ Λy
      set w := midpoint hS (midpoint hS x y) (midpoint hS x z)
      have hwP : w ∈ P :=
        hP.1 _ (hLyP (midpoint_mem_line hS x y)) _ (hΛzP (midpoint_mem_line hS x z))
          (midpoint_mem_line hS _ _)
      have hw_Lz : w ∈ Lz := by
        have h := hwP; rw [hP_L] at h
        rcases h with (hLy' | hLp') | hLz'
        · exfalso
          have hxz_in : midpoint hS x z ∈ Ly := midpoint_invol hS (midpoint hS x y)
            (midpoint hS x z) ▸
            isFlat_line x y _ (midpoint_mem_line hS x y) _ hLy' (midpoint_mem_line hS _ _)
          exact Set.disjoint_left.mp hLy_disj_Lp hxz_in hxz_Lp
        · exfalso
          have hxy_in : midpoint hS x y ∈ Lp :=
            midpoint_invol hS (midpoint hS x z) (midpoint hS x y) ▸
            isFlat_of_isLine hLp _ hxz_Lp _ (midpoint_comm hS _ _ ▸ hLp')
              (midpoint_mem_line hS _ _)
          exact Set.disjoint_left.mp hLy_disj_Lp (midpoint_mem_line hS x y) hxy_in
        · exact hLz'
      have hw_Λy : w ∈ Λy := by
        have h := hwP; rw [hP_Λ] at h
        rcases h with (hΛz' | hΛp') | hΛy'
        · exfalso
          have hxy_in : midpoint hS x y ∈ Λz :=
            midpoint_invol hS (midpoint hS x z) (midpoint hS x y) ▸
            isFlat_line x z _ (midpoint_mem_line hS x z) _ (midpoint_comm hS _ _ ▸ hΛz')
              (midpoint_mem_line hS _ _)
          exact Set.disjoint_left.mp hΛz_disj_Λp hxy_in hxy_Λp
        · exfalso
          have hxz_in : midpoint hS x z ∈ Λp :=
            midpoint_invol hS (midpoint hS x y) (midpoint hS x z) ▸
            isFlat_of_isLine hΛp _ hxy_Λp _ hΛp' (midpoint_mem_line hS _ _)
          exact Set.disjoint_left.mp hΛz_disj_Λp (midpoint_mem_line hS x z) hxz_in
        · exact hΛy'
      -- Lz ≠ Λy (since z ∈ Lz \ Λy), so Lz ∩ Λy is a singleton
      by_contra hne
      have hEq : Lz = Λy := hLz.eq_of_mem_two hΛy hxp_Lz hw_Lz hxp_Λy hw_Λy hne
      exact Set.disjoint_left.mp hΛz_disj_Λy (refl_right x z) (hEq ▸ hzLz)
  have h23 : IsSelfDistribOp (midpoint hS) → ∀ e : X, IsMoufangOp (steinerLoopOp hS e) := by
    intro hSD e x y z
    have hL : steinerLoopOp hS e (steinerLoopOp hS e x y) (steinerLoopOp hS e z x) =
        midpoint hS x (midpoint hS y z) := by
      simp only [steinerLoopOp]
      rw [midpoint_comm hS z x, ← hSD e (midpoint hS x y) (midpoint hS x z),
        midpoint_invol hS, ← hSD x y z]
    have hR : steinerLoopOp hS e (steinerLoopOp hS e x (steinerLoopOp hS e y z)) x =
        midpoint hS x (midpoint hS y z) := by
      simp only [steinerLoopOp]
      rw [hSD e (midpoint hS e (midpoint hS x (midpoint hS e (midpoint hS y z)))) x,
        midpoint_invol hS e (midpoint hS x (midpoint hS e (midpoint hS y z))),
        midpoint_comm hS e x, ← hSD x (midpoint hS e (midpoint hS y z)) e,
        midpoint_comm hS (midpoint hS e (midpoint hS y z)) e, midpoint_invol hS e]
    exact hL.trans hR.symm
  have h31 : (∀ e : X, IsMoufangOp (steinerLoopOp hS e)) → IsHall X := by
    intro hM
    refine ⟨hS, fun P hPflat hPrank => ?_⟩
    rcases exists_set_mk_eq_rank P with ⟨B, hPB, hBcard⟩
    rw [hPrank] at hBcard
    rcases exists_pair_ne_of_two_le_mk (by rw [hBcard]; norm_num) with ⟨a, haB, b, hbB, hab⟩
    rcases exists_third_ne_of_two_lt_mk (by rw [hBcard]; norm_num) a b with ⟨c, hcB, hca, hcb⟩
    have hB_eq : B = {a, b, c} := by
      apply Subset.antisymm _ (fun t ht => by rcases ht with rfl | rfl | rfl <;> assumption)
      intro t htB
      by_contra ht_not
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht_not
      have h4le : (4 : Cardinal.{u}) ≤ #B :=
        mk_quad_eq_four hab hca.symm (Ne.symm ht_not.1) hcb.symm (Ne.symm ht_not.2.1)
          (Ne.symm ht_not.2.2) ▸
          Cardinal.mk_le_mk_of_subset (fun w hw => by
            rcases hw with rfl | rfl | rfl | rfl <;> assumption)
      rw [hBcard] at h4le; exact not_lt_of_ge h4le (by norm_num)
    rw [hB_eq] at hPB
    have hc_not_ab : c ∉ line a b := by
      intro hc_ab
      have hsub : flatHull ({a, b, c} : Set X) ⊆ line a b :=
        flatHull_minimal (isFlat_line a b) (by
          rintro t (rfl | rfl | rfl)
          · exact refl_left t b
          · exact refl_right a t
          · exact hc_ab)
      have hle2 : rank P ≤ 2 := by
        calc rank P ≤ rank (flatHull ({a, b, c} : Set X)) := rank_mono hPB
          _ ≤ rank (line a b) := rank_mono hsub
          _ = 2 := (isLine_iff_isFlat_and_rank_eq_two (line a b)).mp ⟨a, b, hab, rfl⟩ |>.2
      rw [hPrank] at hle2; exact not_lt_of_ge hle2 (by norm_num)
    have hB9 : #(flatHull ({a, b, c} : Set X)) = 9 :=
      mk_flatHull_triple_eq_nine_of_isMoufang hS (hM a) hab hc_not_ab
    rcases exists_line_and_point_not_mem_of_isPlane ⟨hPflat, hPrank⟩ with
      ⟨L, ⟨p, q, hpq, rfl⟩, hLP, r, hrP, hrL⟩
    have hPQR_sub : flatHull ({p, q, r} : Set X) ⊆ P :=
      flatHull_minimal hPflat (by
        rintro t (rfl | rfl | rfl)
        · exact hLP (refl_left t q)
        · exact hLP (refl_right p t)
        · exact hrP)
    have hPQR9 : #(flatHull ({p, q, r} : Set X)) = 9 :=
      mk_flatHull_triple_eq_nine_of_isMoufang hS (hM p) hpq hrL
    exact le_antisymm
      (hB9 ▸ Cardinal.mk_le_mk_of_subset hPB)
      (hPQR9 ▸ Cardinal.mk_le_mk_of_subset hPQR_sub)
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 1 := h31
  tfae_finish

/-! ### Regularity of Hall liners (Theorem 4.4.5 & Claim 4.4.6) -/

/-- Helper: in a Hall liner `X`, any flat `F` of rank `< 4` has cardinality `≤ 9`. -/
private lemma mk_le_nine_of_rank_lt_four_of_isHall (hH : IsHall X) {F : Set X}
    (hF : IsFlat F) (hr : rank F < 4) : #F ≤ 9 := by
  by_cases h0 : rank F = 0
  · have hFe : F = ∅ := by
      by_contra hne
      exact rank_ne_zero_of_nonempty (Set.nonempty_iff_ne_empty.mpr hne) h0
    rw [hFe]; simp
  by_cases h1 : rank F = 1
  · rw [isKBalancedWith_one F hF h1]; norm_num
  by_cases h2 : rank F = 2
  · rw [hH.1 F hF h2]; norm_num
  · have h3 : rank F = 3 := by
      have hfin : rank F < ℵ₀ := lt_trans hr Cardinal.natCast_lt_aleph0
      rcases Cardinal.lt_aleph0.mp hfin with ⟨n, hn⟩
      rw [hn] at hr h0 h1 h2 ⊢
      have hn4 : n < 4 := by exact_mod_cast hr
      have hn0 : n ≠ 0 := fun h => h0 (by exact_mod_cast h)
      have hn1 : n ≠ 1 := fun h => h1 (by exact_mod_cast h)
      have hn2 : n ≠ 2 := fun h => h2 (by exact_mod_cast h)
      exact_mod_cast (by omega : n = 3)
    rw [hH.2 F hF h3]

/-- **Claim 4.4.6**: In a Hall liner `X` that is `4`-ranked or `4`-balanced, every
4-generated flat `flatHull {e, a, b, c}` of rank `4` has cardinality `27`. -/
theorem mk_flatHull_quad_eq_27_of_isHall (hH : IsHall X)
    (h4 : IsKRanked X 4 ∨ IsKBalanced X 4) {e a b c : X}
    (hr : rank ({e, a, b, c} : Set X) = 4) :
    #(flatHull ({e, a, b, c} : Set X)) = 27 := by
  have hS := hH.1
  set op := steinerLoopOp hS e
  have hCLE := steinerLoopOp_isCommLoop_exp3 hS e
  have hC : IsCommOp op := hCLE.1
  have hL : IsLoopOp op e := hCLE.2.1
  have hE : HasExpThreeOp op e := hCLE.2.2
  have hHall_moufang : IsHall X ↔ ∀ e : X, IsMoufangOp (steinerLoopOp hS e) :=
    (hall_steiner_tfae hS).out 1 3
  have hM : IsMoufangOp op := hHall_moufang.mp hH e
  set H := flatHull ({e, a, b, c} : Set X)
  set S := subloopGen op ({a, b, c} : Set X)
  have hS_sub : IsSubloop op S := isSubloop_subloopGen hL _
  have haS : a ∈ S := subset_subloopGen _ (Or.inl rfl)
  have hbS : b ∈ S := subset_subloopGen _ (Or.inr (Or.inl rfl))
  have hcS : c ∈ S := subset_subloopGen _ (Or.inr (Or.inr rfl))
  have heS : e ∈ S := mem_subloop_e hL hS_sub haS
  have hS_flat : IsFlat S := (isFlat_iff_isSubloop hS heS).mpr hS_sub
  have hH_sub : IsSubloop op H :=
    (isFlat_iff_isSubloop hS (subset_flatHull _ (Or.inl rfl))).mp (isFlat_flatHull _)
  have hHS : H = S := by
    apply Subset.antisymm
    · refine flatHull_minimal hS_flat ?_
      rintro t (rfl | rfl | rfl | rfl) <;> assumption
    · refine subloopGen_min ?_ hH_sub
      rintro t (rfl | rfl | rfl)
      · exact subset_flatHull _ (Or.inr (Or.inl rfl))
      · exact subset_flatHull _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact subset_flatHull _ (Or.inr (Or.inr (Or.inr rfl)))
  have hrS : rank S = 4 := by rw [← hHS, rank_flatHull, hr]
  -- Associator [a, b, c] must be e
  have hassoc_e : associator hL a b c = e := by
    by_contra hne
    have ⟨hS81, hG27⟩ := commMoufang_exp3_three_gen_card hC hL hM hE hne
    have hab : a ≠ b := by
      intro h; subst h
      exact hne ((associator_eq_e_iff hL hM a a c).mpr
        (commMoufang_assoc_of_two hC hL hM (Or.inl rfl)))
    set G := subloopGen op ({a, b, associator hL a b c} : Set X)
    have hG_sub : IsSubloop op G := isSubloop_subloopGen hL _
    have heG : e ∈ G := mem_subloop_e hL hG_sub (subset_subloopGen _ (Or.inl rfl))
    have hG_flat : IsFlat G := (isFlat_iff_isSubloop hS heG).mpr hG_sub
    have hGS : G ⊆ S := subloopGen_min (by
      rintro t (rfl | rfl | rfl)
      · exact haS
      · exact hbS
      · exact hS_sub.1 _ (hS_sub.1 _ (hS_sub.1 _ haS _ hbS) _ hcS) _
          (mem_subloop_inv hL hS_sub (hS_sub.1 _ haS _ (hS_sub.1 _ hbS _ hcS)))) hS_sub
    have hG_card : #G = 27 := hG27 a (Or.inl rfl) b (Or.inr (Or.inl rfl)) hab
    have hrG : rank G = 4 := by
      apply le_antisymm (hrS ▸ rank_mono hGS)
      by_contra hlt; push Not at hlt
      have hle9 := mk_le_nine_of_rank_lt_four_of_isHall hH hG_flat hlt
      rw [hG_card] at hle9; exact not_lt_of_ge hle9 (by norm_num)
    rcases h4 with h4rk | ⟨μ, h4bal⟩
    · have hEq : G = S := h4rk G S hG_flat hS_flat hGS (hrG.trans hrS.symm)
        (hrG ▸ Cardinal.natCast_lt_aleph0) (le_of_eq hrG)
      rw [hEq, hS81] at hG_card; norm_num at hG_card
    · have h27 : (27 : Cardinal.{u}) = 81 :=
        hG_card.symm.trans ((h4bal G hG_flat hrG).trans ((h4bal S hS_flat hrS).symm.trans hS81))
      norm_num at h27
  -- Now S is an associative commutative loop of exponent 3; decompose as P ∪ cP ∪ c²P
  have hS_assoc : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, op (op x y) z = op x (op y z) :=
    moufang_theorem hC hL hM ((associator_eq_e_iff hL hM a b c).mp hassoc_e)
  set P := flatHull ({e, a, b} : Set X)
  have hP_sub_H : P ⊆ H := flatHull_mono (by
    rintro t (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl)))
  have hP_sub_S : P ⊆ S := hHS ▸ hP_sub_H
  have hea : e ≠ a := by
    intro h; subst h
    have hle3 : rank ({e, e, b, c} : Set X) ≤ 3 :=
      (rank_le_mk _).trans (by
        have : ({e, e, b, c} : Set X) = {e, b, c} := by ext; simp
        rw [this]; exact mk_triple_le_three e b c)
    rw [hr] at hle3; exact not_lt_of_ge hle3 (by norm_num)
  have hb_not_ea : b ∉ line e a := by
    intro hb_ea
    have hsub : ({e, a, b, c} : Set X) ⊆ flatHull ({e, a, c} : Set X) := by
      rintro t (rfl | rfl | rfl | rfl)
      · exact subset_flatHull _ (Or.inl rfl)
      · exact subset_flatHull _ (Or.inr (Or.inl rfl))
      · exact flatHull_minimal (isFlat_flatHull _) (by
          rintro w (rfl | rfl)
          · exact subset_flatHull _ (Or.inl rfl)
          · exact subset_flatHull _ (Or.inr (Or.inl rfl))) (flatHull_pair e a ▸ hb_ea)
      · exact subset_flatHull _ (Or.inr (Or.inr rfl))
    have hle3 : rank ({e, a, b, c} : Set X) ≤ 3 :=
      (rank_le_mk_of_subset_flatHull hsub).trans (mk_triple_le_three e a c)
    rw [hr] at hle3; exact not_lt_of_ge hle3 (by norm_num)
  have hc_not_P : c ∉ P := by
    intro hcP
    have hsub : ({e, a, b, c} : Set X) ⊆ P := by
      rintro t (rfl | rfl | rfl | rfl)
      · exact subset_flatHull _ (Or.inl rfl)
      · exact subset_flatHull _ (Or.inr (Or.inl rfl))
      · exact subset_flatHull _ (Or.inr (Or.inr rfl))
      · exact hcP
    have hle3 : rank ({e, a, b, c} : Set X) ≤ 3 :=
      (rank_le_mk_of_subset_flatHull hsub).trans (mk_triple_le_three e a b)
    rw [hr] at hle3; exact not_lt_of_ge hle3 (by norm_num)
  have hP9 : #P = 9 := mk_flatHull_triple_eq_nine_of_isMoufang hS hM hea hb_not_ea
  have hP_subloop : IsSubloop op P :=
    (isFlat_iff_isSubloop hS (subset_flatHull _ (Or.inl rfl))).mp (isFlat_flatHull _)
  -- Bijection P × Fin 3 ≃ S via (p, k) ↦ op p (powFin3 op e c k)
  let φ : P × Fin 3 → S := fun ⟨p, k⟩ =>
    ⟨op p.1 (powFin3 op e c k), hS_sub.1 p.1 (hP_sub_S p.2) _ (by
      rcases k with ⟨k, hk⟩; interval_cases k
      · exact heS
      · exact hcS
      · exact hS_sub.1 c hcS c hcS)⟩
  have hpow_c_S : ∀ k : Fin 3, powFin3 op e c k ∈ S := fun ⟨k, hk⟩ => by
    interval_cases k
    · exact heS
    · exact hcS
    · exact hS_sub.1 c hcS c hcS
  have hpow_c_add : ∀ i j : Fin 3,
      op (powFin3 op e c i) (powFin3 op e c j) = powFin3 op e c (i + j) := by
    have hR : ∀ x, op x e = x := fun x => (hL.1 x).1
    have hL' : ∀ x, op e x = x := fun x => (hL.1 x).2
    have hE1 : op (op c c) c = e := (hE c).1
    have hE2 : op c (op c c) = e := (hE c).2
    have h22 : op (op c c) (op c c) = c := by
      have hass : op (op c c) (op c c) = op c (op c (op c c)) :=
        commMoufang_assoc_of_two hC hL hM (Or.inl rfl)
      rw [hass, hE2, hR]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
      simp [powFin3, hR, hL', hE1, hE2, h22]
  have hφ_surj : Function.Surjective φ := by
    have hrange_sub : IsSubloop op (Subtype.val '' Set.range φ) := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨_, ⟨⟨p₁, k₁⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨⟨p₂, k₂⟩, rfl⟩, rfl⟩
        have hmul : op (op p₁.1 (powFin3 op e c k₁)) (op p₂.1 (powFin3 op e c k₂)) =
            op (op p₁.1 p₂.1) (powFin3 op e c (k₁ + k₂)) := by
          rw [hS_assoc _ (hP_sub_S p₁.2) _ (hpow_c_S k₁) _ (hS_sub.1 _ (hP_sub_S p₂.2) _
                (hpow_c_S k₂)),
            ← hS_assoc _ (hpow_c_S k₁) _ (hP_sub_S p₂.2) _ (hpow_c_S k₂),
            hC (powFin3 op e c k₁) p₂.1,
            hS_assoc _ (hP_sub_S p₂.2) _ (hpow_c_S k₁) _ (hpow_c_S k₂),
            hpow_c_add k₁ k₂,
            ← hS_assoc _ (hP_sub_S p₁.2) _ (hP_sub_S p₂.2) _ (hpow_c_S (k₁ + k₂))]
        let q : P × Fin 3 := (⟨op p₁.1 p₂.1, hP_subloop.1 _ p₁.2 _ p₂.2⟩, k₁ + k₂)
        exact ⟨φ q, ⟨q, rfl⟩, hmul.symm⟩
      · rintro _ ⟨_, ⟨⟨p₁, k₁⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨⟨p₂, k₂⟩, rfl⟩, rfl⟩
        rcases (hP_subloop.2 p₁.1 p₁.2 p₂.1 p₂.2).1 with ⟨p₃, hp₃, hp13⟩
        have hfin3 : ∀ i j : Fin 3, i + (j - i) = j := by decide
        have hsol : op (op p₁.1 (powFin3 op e c k₁)) (op p₃ (powFin3 op e c (k₂ - k₁))) =
            op p₂.1 (powFin3 op e c k₂) := by
          rw [hS_assoc _ (hP_sub_S p₁.2) _ (hpow_c_S k₁) _ (hS_sub.1 _ (hP_sub_S hp₃) _
                (hpow_c_S (k₂ - k₁))),
            ← hS_assoc _ (hpow_c_S k₁) _ (hP_sub_S hp₃) _ (hpow_c_S (k₂ - k₁)),
            hC (powFin3 op e c k₁) p₃,
            hS_assoc _ (hP_sub_S hp₃) _ (hpow_c_S k₁) _ (hpow_c_S (k₂ - k₁)),
            hpow_c_add k₁ (k₂ - k₁), hfin3 k₁ k₂,
            ← hS_assoc _ (hP_sub_S p₁.2) _ (hP_sub_S hp₃) _ (hpow_c_S k₂), hp13]
        let q : P × Fin 3 := (⟨p₃, hp₃⟩, k₂ - k₁)
        exact ⟨⟨(φ q).1, ⟨φ q, ⟨q, rfl⟩, rfl⟩, hsol⟩,
          ⟨(φ q).1, ⟨φ q, ⟨q, rfl⟩, rfl⟩, (hC _ _).trans hsol⟩⟩
    have hgen_sub : ({a, b, c} : Set X) ⊆ Subtype.val '' Set.range φ := by
      rintro t (rfl | rfl | rfl)
      · let q : P × Fin 3 := (⟨t, subset_flatHull _ (Or.inr (Or.inl rfl))⟩, 0)
        exact ⟨φ q, ⟨q, rfl⟩, (hL.1 t).1⟩
      · let q : P × Fin 3 := (⟨t, subset_flatHull _ (Or.inr (Or.inr rfl))⟩, 0)
        exact ⟨φ q, ⟨q, rfl⟩, (hL.1 t).1⟩
      · let q : P × Fin 3 := (⟨e, subset_flatHull _ (Or.inl rfl)⟩, 1)
        exact ⟨φ q, ⟨q, rfl⟩, (hL.1 t).2⟩
    intro s
    rcases subloopGen_min hgen_sub hrange_sub s.2 with ⟨s', ⟨pk, rfl⟩, hval⟩
    exact ⟨pk, Subtype.ext hval⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨p₁, k₁⟩ ⟨p₂, k₂⟩ heq
    have hval : op p₁.1 (powFin3 op e c k₁) = op p₂.1 (powFin3 op e c k₂) :=
      congrArg Subtype.val heq
    have hk : k₁ = k₂ := by
      by_contra hkne
      rcases (hP_subloop.2 p₂.1 p₂.2 p₁.1 p₁.2).1 with ⟨p₃, hp₃, hp23⟩
      have hdiff : powFin3 op e c (k₂ - k₁) = p₃ := by
        have hfin3 : ∀ i j : Fin 3, i + (j - i) = j := by decide
        have h1 : op (op p₂.1 (powFin3 op e c k₁)) (powFin3 op e c (k₂ - k₁)) =
            op (op p₂.1 (powFin3 op e c k₁)) p₃ := by
          rw [hS_assoc _ (hP_sub_S p₂.2) _ (hpow_c_S k₁) _ (hpow_c_S (k₂ - k₁)),
            hpow_c_add k₁ (k₂ - k₁), hfin3 k₁ k₂, ← hval,
            hC p₂.1 (powFin3 op e c k₁),
            hS_assoc _ (hpow_c_S k₁) _ (hP_sub_S p₂.2) _ (hP_sub_S hp₃),
            hp23, hC (powFin3 op e c k₁) p₁.1]
        exact hL.2.left_cancel h1
      have hsub_ne : k₂ - k₁ ≠ 0 := by
        intro h0
        exact hkne ((by decide : ∀ i j : Fin 3, j - i = 0 → i = j) k₁ k₂ h0)
      rcases hk' : k₂ - k₁ with ⟨m, hm⟩
      rw [hk'] at hdiff hsub_ne
      interval_cases m
      · exact hsub_ne rfl
      · dsimp only [powFin3] at hdiff
        exact hc_not_P (hdiff ▸ hp₃)
      · dsimp only [powFin3] at hdiff
        have hc2 : op c c ∈ P := hdiff ▸ hp₃
        have hc_in : c ∈ P := by
          have : op (op c c) (op c c) = c := by
            rw [commMoufang_assoc_of_two hC hL hM (Or.inl rfl), (hE c).2, (hL.1 c).1]
          exact this ▸ hP_subloop.1 _ hc2 _ hc2
        exact hc_not_P hc_in
    subst hk
    exact Prod.ext (Subtype.ext (hL.2.right_cancel hval)) rfl
  rw [hHS]
  calc #S = #(P × Fin 3) := (Cardinal.mk_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)).symm
    _ = 9 * 3 := by simp [Cardinal.mk_prod, hP9]
    _ = 27 := by norm_num

/-- **Theorem 4.4.5**: For a Hall liner `X`, the following are equivalent:
(1) `X` is regular;
(2) `X` is weakly regular;
(3) `X` is `4`-regular;
(4) `X` is `4`-ranked;
(5) `X` is `4`-balanced;
(6) `X` is `4`-balanced with `|X|₄ = 27`;
(7) `X` contains no flat `F` of rank `4` and cardinality `81`;
(8) for every `e : X`, the loop `X_e` is associative. -/
theorem hall_regular_tfae (hH : IsHall X) :
    List.TFAE
      [ IsRegular X
      , IsWeaklyRegular X
      , IsKRegular X 4
      , IsKRanked X 4
      , IsKBalanced X 4
      , IsKBalancedWith X 4 27
      , ¬ ∃ F : Set X, IsFlat F ∧ rank F = 4 ∧ #F = 81
      , ∀ e : X, IsAssocOp (steinerLoopOp hH.1 e) ] := by
  have hS := hH.1
  have hPlay : IsPlayfair X := (isHall_iff_isSteiner_and_isPlayfair.mp hH).2
  have h3Rk : IsKRanked X 3 :=
    isKRanked_three_of_isKParallel_finite (isPlayfair_iff_isKParallel_one.mp hPlay)
      Cardinal.natCast_lt_aleph0
  have h12 : IsRegular X → IsWeaklyRegular X := fun h =>
    (isProregular_and_isWeaklyRegular_of_isRegular h).2
  have h13 : IsRegular X → IsKRegular X 4 := fun h =>
    isRegular_iff_forall_isKRegular.mp h 4
  have h34 : IsKRegular X 4 → IsKRanked X 4 := fun h =>
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_of_isKRegular h)).1
  have h24 : IsWeaklyRegular X → IsKRanked X 4 := fun hW => by
    have hEx3 : HasKExchange X 3 := (isKRanked_iff_hasKExchange 3).mp h3Rk
    have hEx : HasExchange X := (hasExchange_iff_hasKExchange_three_of_isWeaklyRegular hW).mpr hEx3
    exact (isRanked_iff_hasExchange.mpr hEx).isKRanked 4
  have h45_6 : (IsKRanked X 4 ∨ IsKBalanced X 4) → IsKBalancedWith X 4 27 := by
    intro h45 F hFflat hFrank
    rcases exists_set_mk_eq_rank F with ⟨B, hFB, hBcard⟩
    rw [hFrank] at hBcard
    rcases exists_pair_ne_of_two_le_mk (by rw [hBcard]; norm_num) with ⟨e, heB, a, haB, hea⟩
    rcases exists_third_ne_of_two_lt_mk (by rw [hBcard]; norm_num) e a with ⟨b, hbB, hbe, hba⟩
    have h4le : (4 : Cardinal.{u}) ≤ #B := le_of_eq hBcard.symm
    have hB_ex : ∃ c ∈ B, c ≠ e ∧ c ≠ a ∧ c ≠ b := by
      by_contra h; push Not at h
      have hsub : B ⊆ ({e, a, b} : Set X) := fun t ht => by
        by_cases hte : t = e
        · exact Or.inl hte
        by_cases hta : t = a
        · exact Or.inr (Or.inl hta)
        · exact Or.inr (Or.inr (h t ht hte hta))
      exact not_lt_of_ge
        (h4le.trans ((Cardinal.mk_le_mk_of_subset hsub).trans (mk_triple_le_three e a b)))
        (by norm_num)
    rcases hB_ex with ⟨c, hcB, hce, hca, hcb⟩
    have hB_eq : B = {e, a, b, c} := by
      apply Subset.antisymm _ (fun t ht => by rcases ht with rfl | rfl | rfl | rfl <;> assumption)
      intro t htB
      by_contra ht_not
      have hfin : B.Finite :=
        Cardinal.lt_aleph0_iff_set_finite.mp (hBcard ▸ Cardinal.natCast_lt_aleph0)
      have hsub' : ({e, a, b, c} : Set X) ⊆ B \ {t} := by
        rintro w (rfl | rfl | rfl | rfl)
        · exact ⟨heB, fun h => ht_not (h ▸ Or.inl rfl)⟩
        · exact ⟨haB, fun h => ht_not (h ▸ Or.inr (Or.inl rfl))⟩
        · exact ⟨hbB, fun h => ht_not (h ▸ Or.inr (Or.inr (Or.inl rfl)))⟩
        · exact ⟨hcB, fun h => ht_not (h ▸ Or.inr (Or.inr (Or.inr rfl)))⟩
      have h4le' : (4 : Cardinal.{u}) ≤ #(B \ {t} : Set X) :=
        mk_quad_eq_four hea hbe.symm hce.symm hba.symm hca.symm hcb.symm ▸
          Cardinal.mk_le_mk_of_subset hsub'
      exact not_lt_of_ge h4le' (hBcard ▸ mk_diff_singleton_lt htB hfin)
    rw [hB_eq] at hFB
    have hrB : rank ({e, a, b, c} : Set X) = 4 :=
      le_antisymm ((rank_le_mk _).trans (mk_quad_le_four e a b c))
        (by rw [← hFrank, ← rank_flatHull ({e, a, b, c} : Set X)]; exact rank_mono hFB)
    have hB27 : #(flatHull ({e, a, b, c} : Set X)) = 27 :=
      mk_flatHull_quad_eq_27_of_isHall hH h45 hrB
    -- Find 4-element subset {x, y, z, u} ⊆ F of rank 4
    rcases exists_line_and_point_not_mem_of_three_le_rank hFflat (by rw [hFrank]; norm_num) with
      ⟨L, ⟨x, y, hxy, rfl⟩, hLF, z, hzF, hzL⟩
    have hP : IsPlane (flatHull (insert z (line x y))) :=
      isPlane_flatHull_insert ⟨x, y, hxy, rfl⟩ hzL
    have hP_eq : flatHull (insert z (line x y)) = flatHull ({x, y, z} : Set X) := by
      rw [← flatHull_pair x y, flatHull_insert_flatHull]
      congr 1; ext; simp [or_comm, or_left_comm]
    have hPF : flatHull ({x, y, z} : Set X) ⊆ F :=
      flatHull_minimal hFflat (by
        rintro t (rfl | rfl | rfl)
        · exact hLF (refl_left t y)
        · exact hLF (refl_right x t)
        · exact hzF)
    have hu_ex : ∃ u ∈ F, u ∉ flatHull ({x, y, z} : Set X) := by
      by_contra h; push Not at h
      have hEq : F = flatHull ({x, y, z} : Set X) := Subset.antisymm h hPF
      have : rank F = 3 := by rw [hEq, ← hP_eq]; exact hP.2
      rw [hFrank] at this; norm_num at this
    rcases hu_ex with ⟨u, huF, huP⟩
    have hQ_sub : flatHull ({x, y, z, u} : Set X) ⊆ F :=
      flatHull_minimal hFflat (by
        rintro t (rfl | rfl | rfl | rfl)
        · exact hLF (refl_left t y)
        · exact hLF (refl_right x t)
        · exact hzF
        · exact huF)
    have hrQ : rank ({x, y, z, u} : Set X) = 4 := by
      apply le_antisymm ((rank_le_mk _).trans (mk_quad_le_four x y z u))
      by_contra hlt; push Not at hlt
      have hge3 : (3 : Cardinal.{u}) ≤ rank ({x, y, z, u} : Set X) := by
        rw [← hP.2, hP_eq, rank_flatHull]
        exact rank_mono (by rintro t (rfl | rfl | rfl) <;> simp)
      have h3 : rank (flatHull ({x, y, z, u} : Set X)) = 3 := by
        rw [rank_flatHull]
        exact cardinal_eq_nat_of_le_of_lt hge3 (by simpa using hlt)
      have hEq := h3Rk (flatHull ({x, y, z} : Set X)) (flatHull ({x, y, z, u} : Set X))
        (isFlat_flatHull _) (isFlat_flatHull _)
        (flatHull_mono (by rintro t (rfl | rfl | rfl) <;> simp))
        (by rw [← hP_eq, hP.2, h3]) (by rw [← hP_eq, hP.2]; exact Cardinal.natCast_lt_aleph0)
        (by rw [← hP_eq, hP.2])
      exact huP (hEq ▸ subset_flatHull _ (Or.inr (Or.inr (Or.inr rfl))))
    have hQ27 : #(flatHull ({x, y, z, u} : Set X)) = 27 :=
      mk_flatHull_quad_eq_27_of_isHall hH h45 hrQ
    exact le_antisymm
      (hB27 ▸ Cardinal.mk_le_mk_of_subset hFB)
      (hQ27 ▸ Cardinal.mk_le_mk_of_subset hQ_sub)
  have h65 : IsKBalancedWith X 4 27 → IsKBalanced X 4 := fun h => ⟨27, h⟩
  have h64 : IsKBalancedWith X 4 27 → IsKRanked X 4 := by
    intro h6 A B hA hB hAB hrEq _ hrLe
    have hcardEq : #A = #B ∧ #B < ℵ₀ := by
      by_cases hlt4 : rank A < 4
      · have hA_eq : A = B := by
          have hrLe3 : rank A ≤ 3 := by
            have hfin : rank A < ℵ₀ := lt_trans hlt4 Cardinal.natCast_lt_aleph0
            rcases Cardinal.lt_aleph0.mp hfin with ⟨n, hn⟩
            rw [hn] at hlt4 ⊢
            have : n < 4 := by exact_mod_cast hlt4
            exact_mod_cast (by omega : n ≤ 3)
          exact h3Rk A B hA hB hAB hrEq (lt_trans hlt4 Cardinal.natCast_lt_aleph0) hrLe3
        exact ⟨hA_eq ▸ rfl,
          lt_of_le_of_lt (mk_le_nine_of_rank_lt_four_of_isHall hH hB (hrEq ▸ hlt4))
            Cardinal.natCast_lt_aleph0⟩
      · have hr4 : rank A = 4 := le_antisymm hrLe (le_of_not_gt hlt4)
        rw [h6 A hA hr4, h6 B hB (hrEq.symm.trans hr4)]
        exact ⟨rfl, Cardinal.natCast_lt_aleph0⟩
    apply Subset.antisymm hAB
    intro x hxB
    by_contra hxA
    have hfinB : B.Finite := Cardinal.lt_aleph0_iff_set_finite.mp hcardEq.2
    have hsub : A ⊆ B \ {x} := fun y hy => ⟨hAB hy, fun h => hxA (h ▸ hy)⟩
    exact not_lt_of_ge (hcardEq.1 ▸ Cardinal.mk_le_mk_of_subset hsub)
      (mk_diff_singleton_lt hxB hfinB)
  have h67 : IsKBalancedWith X 4 27 → ¬ ∃ F : Set X, IsFlat F ∧ rank F = 4 ∧ #F = 81 := by
    rintro h6 ⟨F, hF, hr4, h81⟩
    have := (h6 F hF hr4).symm.trans h81
    norm_num at this
  have h78 : (¬ ∃ F : Set X, IsFlat F ∧ rank F = 4 ∧ #F = 81) →
      ∀ e : X, IsAssocOp (steinerLoopOp hS e) := by
    intro h7 e a b c
    set op := steinerLoopOp hS e
    have ⟨hC, hL, hE⟩ : IsCommOp op ∧ IsLoopOp op e ∧ HasExpThreeOp op e :=
      steinerLoopOp_isCommLoop_exp3 hS e
    have hHall_moufang : IsHall X ↔ ∀ e : X, IsMoufangOp (steinerLoopOp hS e) :=
      (hall_steiner_tfae hS).out 1 3
    have hM : IsMoufangOp op := hHall_moufang.mp hH e
    rw [← associator_eq_e_iff hL hM]
    by_contra hne
    have hS81 := (commMoufang_exp3_three_gen_card hC hL hM hE hne).1
    set S := subloopGen op ({a, b, c} : Set X)
    have hS_sub : IsSubloop op S := isSubloop_subloopGen hL _
    have heS : e ∈ S := mem_subloop_e hL hS_sub (subset_subloopGen _ (Or.inl rfl))
    have hS_flat : IsFlat S := ((steiner_isFlat_tfae hS heS).out 1 2).mpr hS_sub
    have hS_eq : S = flatHull ({e, a, b, c} : Set X) := by
      apply Subset.antisymm
      · refine subloopGen_min ?_
          (((steiner_isFlat_tfae hS (subset_flatHull _ (Or.inl rfl))).out 1 2).mp
            (isFlat_flatHull _))
        rintro t (rfl | rfl | rfl)
        · exact subset_flatHull _ (Or.inr (Or.inl rfl))
        · exact subset_flatHull _ (Or.inr (Or.inr (Or.inl rfl)))
        · exact subset_flatHull _ (Or.inr (Or.inr (Or.inr rfl)))
      · refine flatHull_minimal hS_flat ?_
        rintro t (rfl | rfl | rfl | rfl)
        · exact heS
        · exact subset_subloopGen _ (Or.inl rfl)
        · exact subset_subloopGen _ (Or.inr (Or.inl rfl))
        · exact subset_subloopGen _ (Or.inr (Or.inr rfl))
    have hrS : rank S = 4 := by
      apply le_antisymm (by
        rw [hS_eq, rank_flatHull]; exact (rank_le_mk _).trans (mk_quad_le_four ..))
      by_contra hlt; push Not at hlt
      have hle9 := mk_le_nine_of_rank_lt_four_of_isHall hH hS_flat hlt
      rw [hS81] at hle9; exact not_lt_of_ge hle9 (by norm_num)
    exact h7 ⟨S, hS_flat, hrS, hS81⟩
  have h81 : (∀ e : X, IsAssocOp (steinerLoopOp hS e)) → IsRegular X := by
    intro hAssoc A hA e he b _
    set op := steinerLoopOp hS e
    have hCLE := steinerLoopOp_isCommLoop_exp3 hS e
    have hC : IsCommOp op := hCLE.1
    have hL : IsLoopOp op e := hCLE.2.1
    have hE : HasExpThreeOp op e := hCLE.2.2
    have hAss : IsAssocOp op := hAssoc e
    have hA_sub : IsSubloop op A := ((steiner_isFlat_tfae hS he).out 1 2).mp hA
    have hpow_add : ∀ i j : Fin 3,
        op (powFin3 op e b i) (powFin3 op e b j) = powFin3 op e b (i + j) := by
      have hR : ∀ x, op x e = x := fun x => (hL.1 x).1
      have hL' : ∀ x, op e x = x := fun x => (hL.1 x).2
      have hE1 : op (op b b) b = e := (hE b).1
      have hE2 : op b (op b b) = e := (hE b).2
      have h22 : op (op b b) (op b b) = b := by
        rw [hAss, hE2, hR]
      intro ⟨i, hi⟩ ⟨j, hj⟩
      interval_cases i <;> interval_cases j <;>
        simp [powFin3, hR, hL', hE1, hE2, h22]
    set U : Set X := {w | ∃ a ∈ A, ∃ k : Fin 3, w = op a (powFin3 op e b k)}
    have hU_submagma : IsSubmagma op U := by
      rintro _ ⟨a₁, ha₁, k₁, rfl⟩ _ ⟨a₂, ha₂, k₂, rfl⟩
      refine ⟨op a₁ a₂, hA_sub.1 a₁ ha₁ a₂ ha₂, k₁ + k₂, ?_⟩
      rw [hAss, ← hAss (powFin3 op e b k₁), hC (powFin3 op e b k₁) a₂,
        hAss a₂, hpow_add k₁ k₂, ← hAss a₁]
    have heU : e ∈ U := ⟨e, he, 0, ((hL.1 e).1).symm⟩
    have hU_flat : IsFlat U := ((steiner_isFlat_tfae hS heU).out 1 3).mpr hU_submagma
    have hU_sub_lu : U ⊆ lineUnion A (line e b) := by
      rintro _ ⟨a, ha, ⟨k, hk⟩, rfl⟩
      have hsq_mid : ∀ u v : X, op (op u u) (op v v) = midpoint hS u v := fun u v => by
        have h1 : op (op u v) (op u v) = midpoint hS u v := by
          simp only [op, steinerLoopOp, midpoint_self hS, midpoint_invol hS]
        rw [← h1, hAss u u (op v v), ← hAss u v v, hC (op u v) v, ← hAss u v (op u v)]
      have ha2 : op a a ∈ A := hA_sub.1 a ha a ha
      have hb2 : op b b ∈ line e b := by
        change midpoint hS e (midpoint hS b b) ∈ line e b
        rw [midpoint_self hS]; exact midpoint_mem_line hS e b
      interval_cases k
      · exact mem_lineUnion.mpr ⟨a, ha, e, refl_left e b, (hL.1 a).1.symm ▸ refl_left a e⟩
      · have heq : op a b = midpoint hS (op a a) (op b b) := by
          rw [← hsq_mid (op a a) (op b b)]
          have ha4 : op (op a a) (op a a) = a := by rw [hAss, (hE a).2, (hL.1 a).1]
          have hb4 : op (op b b) (op b b) = b := by rw [hAss, (hE b).2, (hL.1 b).1]
          rw [ha4, hb4]
        exact mem_lineUnion.mpr ⟨op a a, ha2, op b b, hb2,
          heq.symm ▸ midpoint_mem_line hS (op a a) (op b b)⟩
      · have heq : op a (op b b) = midpoint hS (op a a) b := by
          rw [← hsq_mid (op a a) b]
          have ha4 : op (op a a) (op a a) = a := by rw [hAss, (hE a).2, (hL.1 a).1]
          rw [ha4]
        exact mem_lineUnion.mpr ⟨op a a, ha2, b, refl_right e b,
          heq.symm ▸ midpoint_mem_line hS (op a a) b⟩
    apply Subset.antisymm
    · refine (flatHull_minimal hU_flat ?_).trans hU_sub_lu
      rintro t (rfl | htA)
      · exact ⟨e, he, 1, ((hL.1 t).2).symm⟩
      · exact ⟨t, htA, 0, ((hL.1 t).1).symm⟩
    · exact lineUnion_line_subset_flatHull_insert he
  tfae_have 1 → 2 := h12
  tfae_have 1 → 3 := h13
  tfae_have 3 → 4 := h34
  tfae_have 2 → 4 := h24
  tfae_have 4 → 6 := fun h => h45_6 (Or.inl h)
  tfae_have 5 → 6 := fun h => h45_6 (Or.inr h)
  tfae_have 6 → 4 := h64
  tfae_have 6 → 5 := h65
  tfae_have 6 → 7 := h67
  tfae_have 7 → 8 := h78
  tfae_have 8 → 1 := h81
  tfae_finish

end HallLiners

end Liner
