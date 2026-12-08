import LeanGeom.Liner.Axioms.Regularity

/-!
# Parallelity Postulates and Axioms (§3.2)

Parallelity postulates (`IsProclus`, `IsPlayfair`, `IsBolyai`, `IsLobachevsky`,
`IsKHypoparallel`, `IsKParallel`, `IsKHyperparallel`), first-order parallelity axioms
(`IsProjective`, `IsProaffine`, `IsAffine`, `IsHyperaffine`, `IsHyperbolic`, `IsInjective`),
the implication diagram (Exercise 3.2.7), Propositions 3.2.8–3.2.9, and isomorphism invariance
(`parallelity_invariance`).
-/

open Set Cardinal

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-! ## 3.2. Parallelity Postulates and Axioms -/

/-- The family of lines in a plane `P` through `x` that are disjoint from `L`. -/
def parallelLines (P L : Set X) (x : X) : Set (Set X) :=
  {Λ : Set X | IsLine Λ ∧ x ∈ Λ ∧ Λ ⊆ P \ L}

lemma line_mem_parallelLines {P L : Set X} (hP : IsPlane P) {v p : X}
    (hvP : v ∈ P) (hpP : p ∈ P) (hvp : v ≠ p) (hdisj : line v p ∩ L = ∅) :
    line v p ∈ parallelLines P L p :=
  ⟨⟨v, p, hvp, rfl⟩, refl_right v p, fun _ hz =>
    ⟨hP.1 v hvP p hpP hz, not_mem_of_inter_eq_empty hdisj hz⟩⟩

lemma parallelLines.inter_eq_empty {P L Λ : Set X} {p : X}
    (hΛ : Λ ∈ parallelLines P L p) : Λ ∩ L = ∅ := by
  ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
  rintro ⟨hzΛ, hzL⟩; exact (hΛ.2.2 hzΛ).2 hzL

/-- Definition 3.2.1 (1): Proclus Parallel Postulate. -/
def IsProclus (X : Type u) [Liner X] : Prop :=
  ∀ P L : Set X, IsPlane P → IsLine L → L ⊆ P → ∀ x ∈ P \ L,
    (parallelLines P L x).Subsingleton

/-- Definition 3.2.1 (2): Playfair Parallel Postulate. -/
def IsPlayfair (X : Type u) [Liner X] : Prop :=
  ∀ P L : Set X, IsPlane P → IsLine L → L ⊆ P → ∀ x ∈ P \ L,
    ∃! Λ : Set X, Λ ∈ parallelLines P L x

/-- Definition 3.2.1 (3): Bolyai Parallel Postulate. -/
def IsBolyai (X : Type u) [Liner X] : Prop :=
  ∀ P L : Set X, IsPlane P → IsLine L → L ⊆ P → ∀ x ∈ P \ L,
    (parallelLines P L x).Nonempty

/-- Definition 3.2.1 (4): Lobachevsky Parallel Postulate. -/
def IsLobachevsky (X : Type u) [Liner X] : Prop :=
  ∀ P L : Set X, IsPlane P → IsLine L → L ⊆ P → ∀ x ∈ P \ L,
    ∃ Λ₁ Λ₂ : Set X, Λ₁ ∈ parallelLines P L x ∧ Λ₂ ∈ parallelLines P L x ∧ Λ₁ ≠ Λ₂

/-- Definition 3.2.2 (1): `κ`-hypoparallel liner. -/
def IsKHypoparallel (X : Type u) [Liner X] (κ : Cardinal.{u}) : Prop :=
  ∀ P L : Set X, IsPlane P → IsLine L → L ⊆ P → ∀ x ∈ P \ L,
    #(parallelLines P L x) ≤ κ

/-- Definition 3.2.2 (2): `κ`-parallel liner. -/
def IsKParallel (X : Type u) [Liner X] (κ : Cardinal.{u}) : Prop :=
  ∀ P L : Set X, IsPlane P → IsLine L → L ⊆ P → ∀ x ∈ P \ L,
    #(parallelLines P L x) = κ

/-- Definition 3.2.2 (3): `κ`-hyperparallel liner. -/
def IsKHyperparallel (X : Type u) [Liner X] (κ : Cardinal.{u}) : Prop :=
  ∀ P L : Set X, IsPlane P → IsLine L → L ⊆ P → ∀ x ∈ P \ L,
    κ ≤ #(parallelLines P L x)

lemma isKParallel_iff_hypo_and_hyper (κ : Cardinal.{u}) :
    IsKParallel X κ ↔ IsKHypoparallel X κ ∧ IsKHyperparallel X κ := by
  constructor
  · intro h
    exact ⟨fun P L hP hL hLP x hx => le_of_eq (h P L hP hL hLP x hx),
           fun P L hP hL hLP x hx => le_of_eq (h P L hP hL hLP x hx).symm⟩
  · rintro ⟨h1, h2⟩ P L hP hL hLP x hx
    exact le_antisymm (h1 P L hP hL hLP x hx) (h2 P L hP hL hLP x hx)

lemma isProclus_iff_isKHypoparallel_one :
    IsProclus X ↔ IsKHypoparallel X 1 := by
  constructor <;> intro h P L hP hL hLP x hx
  · exact Cardinal.mk_le_one_iff_set_subsingleton.mpr (h P L hP hL hLP x hx)
  · exact Cardinal.mk_le_one_iff_set_subsingleton.mp (h P L hP hL hLP x hx)

lemma isPlayfair_iff_isKParallel_one :
    IsPlayfair X ↔ IsKParallel X 1 := by
  constructor <;> intro h P L hP hL hLP x hx
  · rcases h P L hP hL hLP x hx with ⟨Λ, hΛ, huniq⟩
    have heq : parallelLines P L x = {Λ} :=
      Set.ext fun Λ' => ⟨fun h' => huniq Λ' h', fun h' => h' ▸ hΛ⟩
    rw [heq, Cardinal.mk_singleton]
  · have h1 := h P L hP hL hLP x hx
    have hne : (parallelLines P L x).Nonempty := by
      rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, h1]
      exact one_ne_zero
    rcases hne with ⟨Λ, hΛ⟩
    exact ⟨Λ, hΛ, fun Λ' hΛ' =>
      Cardinal.mk_le_one_iff_set_subsingleton.mp (le_of_eq h1) hΛ' hΛ⟩

lemma isBolyai_iff_isKHyperparallel_one :
    IsBolyai X ↔ IsKHyperparallel X 1 := by
  constructor <;> intro h P L hP hL hLP x hx
  · rcases h P L hP hL hLP x hx with ⟨Λ, hΛ⟩
    exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨Λ, hΛ⟩)
  · exact Set.nonempty_coe_sort.mp
      (Cardinal.mk_ne_zero_iff.mp (Cardinal.one_le_iff_ne_zero.mp (h P L hP hL hLP x hx)))

lemma isLobachevsky_iff_isKHyperparallel_two :
    IsLobachevsky X ↔ IsKHyperparallel X 2 := by
  constructor <;> intro h P L hP hL hLP x hx
  · rcases h P L hP hL hLP x hx with ⟨Λ₁, Λ₂, h₁, h₂, hne⟩
    have hsub : ({Λ₁, Λ₂} : Set (Set X)) ⊆ parallelLines P L x := by
      intro Λ hΛ; rcases hΛ with rfl | rfl <;> assumption
    calc (2 : Cardinal.{u}) = #({Λ₁, Λ₂} : Set (Set X)) := (mk_pair_eq_two hne).symm
      _ ≤ #(parallelLines P L x) := Cardinal.mk_le_mk_of_subset hsub
  · have h2 := h P L hP hL hLP x hx
    by_contra hnot
    push Not at hnot
    have hsub : (parallelLines P L x).Subsingleton := fun a ha b hb => hnot a b ha hb
    have hle1 : #(parallelLines P L x) ≤ 1 := Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub
    exact not_lt_of_ge (le_trans h2 hle1) (by norm_num)

/-- Definition 3.2.3 (1): Projective liner (Veblen's axiom). -/
def IsProjective (X : Type u) [Liner X] : Prop :=
  ∀ o x y : X, ∀ p ∈ line x y, ∀ v ∈ line o y \ {p}, (line v p ∩ line o x).Nonempty

/-- Definition 3.2.3 (2): Proaffine liner. -/
def IsProaffine (X : Type u) [Liner X] : Prop :=
  ∀ o x y : X, ∀ p ∈ line x y \ line o x,
    ∃ u ∈ line o y, ∀ v ∈ line o y \ {u}, (line v p ∩ line o x).Nonempty

/-- Definition 3.2.3 (3): Affine liner. -/
def IsAffine (X : Type u) [Liner X] : Prop :=
  ∀ o x y : X, ∀ p ∈ line x y \ line o x,
    ∃ u ∈ line o y, ∀ v ∈ line o y, u = v ↔ line v p ∩ line o x = ∅

/-- Definition 3.2.3 (4): Hyperaffine liner. -/
def IsHyperaffine (X : Type u) [Liner X] : Prop :=
  ∀ o x y : X, ∀ p ∈ line x y \ line o x,
    ∃ u ∈ line o y, line u p ∩ line o x = ∅

/-- Definition 3.2.3 (5): Hyperbolic liner. -/
def IsHyperbolic (X : Type u) [Liner X] : Prop :=
  ∀ o x y : X, ∀ p ∈ line x y \ (line o x ∪ line o y),
    ∃ u ∈ line o y, ∃ v ∈ line o y, u ≠ v ∧
      line u p ∩ line o x = ∅ ∧ line v p ∩ line o x = ∅

/-- Definition 3.2.3 (6): Injective liner (absence of O'Nan / Pasch configurations). -/
def IsInjective (X : Type u) [Liner X] : Prop :=
  ∀ o x y : X, ∀ p ∈ line x y \ (line o x ∪ line o y),
    ∀ u ∈ line o y \ ({o, y} : Set X), line u p ∩ line o x = ∅

/-- Exercise 3.2.6 (1): Every 3-long injective liner is hyperaffine. -/
theorem isHyperaffine_of_isLong_three_and_isInjective
    (h3 : IsLong X 3) (hInj : IsInjective X) : IsHyperaffine X := by
  intro o x y p ⟨hpxy, hpox⟩
  by_cases hpoy : p ∈ line o y
  · exact ⟨p, hpoy, line_self_inter_eq_empty hpox⟩
  · have hoy : o ≠ y := fun h => by subst h; exact hpox (line_comm x o ▸ hpxy)
    rcases h3.exists_third_point hoy with ⟨u, huoy, huo, huy⟩
    exact ⟨u, huoy, hInj o x y p ⟨hpxy, fun h => h.elim hpox hpoy⟩ u
      ⟨huoy, fun h => h.elim huo huy⟩⟩

/-- Exercise 3.2.6 (2): Every 4-long injective liner is hyperbolic. -/
theorem isHyperbolic_of_isLong_four_and_isInjective
    (h4 : IsLong X 4) (hInj : IsInjective X) : IsHyperbolic X := by
  intro o x y p hp
  have hpox : p ∉ line o x := fun h => hp.2 (Or.inl h)
  have hpoy : p ∉ line o y := fun h => hp.2 (Or.inr h)
  have hoy : o ≠ y := by
    intro h; subst h
    exact hpox (line_comm x o ▸ hp.1)
  have hcard : 4 ≤ #(line o y) := h4 (line o y) ⟨o, y, hoy, rfl⟩
  have hex : ∃ u ∈ line o y \ ({o, y} : Set X), ∃ v ∈ line o y \ ({o, y} : Set X), u ≠ v := by
    by_contra h
    push Not at h
    have hsub_ss : (line o y \ ({o, y} : Set X)).Subsingleton := fun u hu v hv => h u hu v hv
    have hle1 : #(line o y \ ({o, y} : Set X) : Set X) ≤ 1 :=
      Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub_ss
    have hle2 : #({o, y} : Set X) ≤ 2 := mk_pair_le_two o y
    have hle3 : #(line o y) ≤ 3 := by
      have hunion : line o y ⊆ (line o y \ ({o, y} : Set X)) ∪ ({o, y} : Set X) :=
        subset_sdiff_union _ _
      calc #(line o y) ≤ #((line o y \ ({o, y} : Set X)) ∪ ({o, y} : Set X) : Set X) :=
            Cardinal.mk_le_mk_of_subset hunion
        _ ≤ #(line o y \ ({o, y} : Set X) : Set X) + #({o, y} : Set X) := Cardinal.mk_union_le _ _
        _ ≤ 1 + 2 := add_le_add hle1 hle2
        _ = 3 := by norm_num
    exact not_lt_of_ge (le_trans hcard hle3) (by norm_num)
  rcases hex with ⟨u, hu, v, hv, huv⟩
  exact ⟨u, hu.1, v, hv.1, huv, hInj o x y p hp u hu, hInj o x y p hp v hv⟩

/-! ### Exercise 3.2.7: Implication diagram between parallelity postulates and axioms -/

theorem isKHypoparallel_zero_iff_isKParallel_zero :
    IsKHypoparallel X 0 ↔ IsKParallel X 0 := by
  constructor <;> intro h P L hP hL hLP x hx
  · exact le_antisymm (h P L hP hL hLP x hx) zero_le
  · exact le_of_eq (h P L hP hL hLP x hx)

theorem isProclus_of_isKHypoparallel_zero (h : IsKHypoparallel X 0) : IsProclus X := by
  rw [isProclus_iff_isKHypoparallel_one]
  intro P L hP hL hLP x hx
  exact le_trans (h P L hP hL hLP x hx) zero_le

theorem isProclus_of_isPlayfair (h : IsPlayfair X) : IsProclus X := by
  rw [isProclus_iff_isKHypoparallel_one]
  rw [isPlayfair_iff_isKParallel_one, isKParallel_iff_hypo_and_hyper] at h
  exact h.1

theorem isBolyai_of_isPlayfair (h : IsPlayfair X) : IsBolyai X := by
  rw [isBolyai_iff_isKHyperparallel_one]
  rw [isPlayfair_iff_isKParallel_one, isKParallel_iff_hypo_and_hyper] at h
  exact h.2

theorem isBolyai_of_isLobachevsky (h : IsLobachevsky X) : IsBolyai X := by
  rw [isBolyai_iff_isKHyperparallel_one]
  rw [isLobachevsky_iff_isKHyperparallel_two] at h
  intro P L hP hL hLP x hx
  exact le_trans (by norm_num) (h P L hP hL hLP x hx)

theorem isProaffine_of_isProjective (h : IsProjective X) : IsProaffine X := by
  intro o x y p hp
  by_cases hpoy : p ∈ line o y
  · exact ⟨p, hpoy, fun v hv => h o x y p hp.1 v hv⟩
  · refine ⟨o, refl_left o y, fun v ⟨hvoy, _⟩ => ?_⟩
    exact h o x y p hp.1 v ⟨hvoy, fun hvp => hpoy (hvp ▸ hvoy)⟩

theorem isProaffine_of_isAffine (h : IsAffine X) : IsProaffine X := by
  intro o x y p hp
  rcases h o x y p hp with ⟨u, hu, hiff⟩
  refine ⟨u, hu, fun v ⟨hvoy, hvu⟩ => ?_⟩
  rw [Set.nonempty_iff_ne_empty]
  exact fun hempty => hvu ((hiff v hvoy).mpr hempty).symm

theorem isHyperaffine_of_isAffine (h : IsAffine X) : IsHyperaffine X := by
  intro o x y p hp
  rcases h o x y p hp with ⟨u, hu, hiff⟩
  exact ⟨u, hu, (hiff u hu).mp rfl⟩

theorem isHyperaffine_of_isHyperbolic (h : IsHyperbolic X) : IsHyperaffine X := by
  intro o x y p ⟨hpxy, hpox⟩
  by_cases hpoy : p ∈ line o y
  · exact ⟨p, hpoy, line_self_inter_eq_empty hpox⟩
  · rcases h o x y p ⟨hpxy, fun h' => h'.elim hpox hpoy⟩ with ⟨u, hu, _, _, _, hdisj, _⟩
    exact ⟨u, hu, hdisj⟩

/-- Helper (Theorem 3.4.1, `(4) ⇒ (5)`): Every projective liner is strongly regular. -/
theorem isStronglyRegular_of_isProjective (hProj : IsProjective X) : IsStronglyRegular X := by
  intro A hA ⟨a₀, ha₀⟩ b hb
  apply Subset.antisymm
  · have hflat : IsFlat (lineUnion A {b}) := by
      intro x hx y hy z hz
      rcases mem_lineUnion.mp hx with ⟨p, hp, _, hb₁, hxpb⟩
      rw [mem_singleton_iff.mp hb₁] at hxpb
      rcases mem_lineUnion.mp hy with ⟨q, hq, _, hb₂, hyqb⟩
      rw [mem_singleton_iff.mp hb₂] at hyqb
      by_cases hzb : z = b
      · exact mem_lineUnion.mpr ⟨a₀, ha₀, b, rfl, hzb ▸ refl_right a₀ b⟩
      have hside : ∀ {x y q : X}, x ∈ A → q ∈ A → y ∈ line q b → y ≠ q → z ∈ line x y →
          z ∈ lineUnion A {b} := by
        intro x y q hxA hqA hyqb hyq hzxy
        rcases hProj q x y z hzxy b ⟨mem_line_right_of_mem hyqb (Ne.symm hyq), Ne.symm hzb⟩ with
          ⟨a, habz, haqx⟩
        have haA : a ∈ A := hA q hqA x hxA haqx
        have hab : a ≠ b := fun h => hb (h ▸ haA)
        exact mem_lineUnion.mpr ⟨a, haA, b, rfl,
          line_comm b a ▸ mem_line_right_of_mem habz hab.symm⟩
      by_cases hxp : x = p
      · subst hxp
        by_cases hyq : y = q
        · subst hyq
          exact mem_lineUnion.mpr ⟨z, hA x hp y hq hz, b, rfl, refl_left z b⟩
        · exact hside hp hq hyqb hyq hz
      · by_cases hyq : y = q
        · subst hyq
          exact hside hq hp hxpb hxp (line_comm x y ▸ hz)
        · rcases hProj p y x z (line_comm x y ▸ hz) b
            ⟨mem_line_right_of_mem hxpb (Ne.symm hxp), Ne.symm hzb⟩ with ⟨w, hwbz, hwpy⟩
          by_cases hwb : w = b
          · rw [hwb] at hwpy
            have hpb : p ≠ b := fun h => hb (h ▸ hp)
            exact mem_lineUnion.mpr ⟨p, hp, b, rfl,
              isFlat_line p b x hxpb y (mem_line_right_of_mem hwpy hpb) hz⟩
          · rcases hProj q p y w (line_comm p y ▸ hwpy) b
              ⟨mem_line_right_of_mem hyqb (Ne.symm hyq), Ne.symm hwb⟩ with ⟨a, habw, haqp⟩
            have haA : a ∈ A := hA q hq p hp haqp
            have hab : a ≠ b := fun h => hb (h ▸ haA)
            refine mem_lineUnion.mpr ⟨a, haA, b, rfl, ?_⟩
            rw [line_comm,
              line_eq_of_mem (refl_left b w) habw hab.symm,
              line_eq_of_mem (refl_left b z) hwbz (Ne.symm hwb)]
            exact refl_right b z
    refine flatHull_minimal hflat ?_
    intro u hu
    rcases hu with rfl | hu
    · exact mem_lineUnion.mpr ⟨a₀, ha₀, u, rfl, refl_right a₀ u⟩
    · exact mem_lineUnion.mpr ⟨u, hu, b, rfl, refl_left u b⟩
  · intro z hz
    rcases mem_lineUnion.mp hz with ⟨a, ha, _, hb₁, hzab⟩
    rw [mem_singleton_iff.mp hb₁] at hzab
    exact isFlat_flatHull _ a (subset_flatHull _ (Or.inr ha))
      b (subset_flatHull _ (Or.inl rfl)) hzab

/-- Helper (Theorem 3.4.1, `(5) ⇒ (1)`): Every strongly regular liner is `0`-hypoparallel. -/
theorem isKHypoparallel_zero_of_isStronglyRegular (hSR : IsStronglyRegular X) :
    IsKHypoparallel X 0 := by
  have hRk : IsRanked X :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular
        (isRegular_of_isStronglyRegular hSR)).1).1
  intro P L hP hL hLP x ⟨hxP, hxL⟩
  refine le_of_eq ?_
  rw [Cardinal.mk_eq_zero_iff, isEmpty_coe_sort]
  ext Λ
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨hΛ, hxΛ, hΛsub⟩
  rcases hΛ.exists_ne x with ⟨y, hyΛ, hyx⟩
  have hPeq : P = flatHull (insert x L) :=
    plane_eq_flatHull_insert_of_isKRanked_three (hRk.isKRanked 3) hP hL hLP hxP hxL
  have hLne : L.Nonempty := by
    rcases hL with ⟨a, b, _, rfl⟩
    exact ⟨a, refl_left a b⟩
  have hyP : y ∈ lineUnion L {x} := by
    rw [← hSR L (isFlat_of_isLine hL) hLne x hxL, ← hPeq]
    exact (hΛsub hyΛ).1
  simp only [lineUnion, mem_iUnion, mem_singleton_iff] at hyP
  rcases hyP with ⟨a, haL, _, hx₁, hyax⟩
  rw [hx₁] at hyax
  have hline_eq : line a x = Λ :=
    (line_eq_of_mem (refl_right a x) hyax hyx.symm).symm.trans
      (hΛ.line_eq hxΛ hyΛ hyx.symm)
  exact (hΛsub (hline_eq ▸ refl_left a x)).2 haL

private lemma triangle_plane_setup {o x y p : X} (hpxy : p ∈ line x y)
    (hpox : p ∉ line o x) (hox : o ≠ x) :
    let P := flatHull (insert p (line o x))
    IsPlane P ∧ line o x ⊆ P ∧ p ∈ P ∧ line o y ⊆ P := by
  have hL : IsLine (line o x) := ⟨o, x, hox, rfl⟩
  have hsub : line o x ⊆ flatHull (insert p (line o x)) :=
    Subset.trans (subset_insert p (line o x)) (subset_flatHull _)
  have hpP : p ∈ flatHull (insert p (line o x)) := subset_flatHull _ (Or.inl rfl)
  have hxp : x ≠ p := fun h => hpox (h ▸ refl_right o x)
  have hyP : y ∈ flatHull (insert p (line o x)) :=
    isFlat_flatHull _ x (hsub (refl_right o x)) p hpP
      (mem_line_right_of_mem hpxy hxp)
  exact ⟨isPlane_flatHull_insert hL hpox, hsub, hpP,
    isFlat_flatHull _ o (hsub (refl_left o x)) y hyP⟩

/-- Exercise 3.2.7 (Non-trivial vertical equivalence): `0`-parallel ↔ projective. -/
theorem isKParallel_zero_iff_isProjective : IsKParallel X 0 ↔ IsProjective X := by
  constructor
  · intro hPar o x y p hpxy v ⟨hvoy, hvp⟩
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    have hpox : p ∉ line o x := not_mem_of_inter_eq_empty hnot (refl_right v p)
    have hox : o ≠ x := fun h => by
      subst h
      exact not_mem_of_inter_eq_empty hnot
        (line_eq_of_mem hvoy hpxy hvp ▸ refl_left o y) (refl_left o o)
    rcases triangle_plane_setup hpxy hpox hox with ⟨hP, hLP, hpP, hoyP⟩
    exact Cardinal.mk_ne_zero_iff.mpr
      ⟨line v p, line_mem_parallelLines hP (hoyP hvoy) hpP hvp hnot⟩
      (hPar _ (line o x) hP ⟨o, x, hox, rfl⟩ hLP p ⟨hpP, hpox⟩)
  · intro hProj
    exact isKHypoparallel_zero_iff_isKParallel_zero.mp
      (isKHypoparallel_zero_of_isStronglyRegular (isStronglyRegular_of_isProjective hProj))

lemma IsProjective.inter_nonempty_of_subset_plane (hProj : IsProjective X)
    {P L₁ L₂ : Set X} (hP : IsPlane P) (hL₁ : IsLine L₁) (hL₂ : IsLine L₂)
    (h₁P : L₁ ⊆ P) (h₂P : L₂ ⊆ P) : (L₁ ∩ L₂).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  rcases hL₁.exists_two_ne with ⟨a, ha₁, _⟩
  have hmem : L₁ ∈ parallelLines P L₂ a :=
    ⟨hL₁, ha₁, fun _ hw => ⟨h₁P hw, not_mem_of_inter_eq_empty hempty hw⟩⟩
  exact Cardinal.mk_ne_zero_iff.mpr ⟨L₁, hmem⟩
    (isKParallel_zero_iff_isProjective.mpr hProj P L₂ hP hL₂ h₂P a
      ⟨h₁P ha₁, not_mem_of_inter_eq_empty hempty ha₁⟩)

/-- Exercise 3.2.7 (Non-trivial vertical implication, Claim 3.6.2):
    Every Proclus (`1`-hypoparallel) liner is proaffine. -/
theorem isProaffine_of_isKHypoparallel_one (h : IsKHypoparallel X 1) : IsProaffine X := by
  have hProclus : IsProclus X := isProclus_iff_isKHypoparallel_one.mpr h
  intro o x y p ⟨hpxy, hpox⟩
  by_contra hnot
  push Not at hnot
  have htwo : ∃ v ∈ line o y, ∃ w ∈ line o y, v ≠ w ∧
      line v p ∩ line o x = ∅ ∧ line w p ∩ line o x = ∅ := by
    rcases hnot o (refl_left o y) with ⟨v, ⟨hvoy, _⟩, hv⟩
    rcases hnot v hvoy with ⟨w, ⟨hwoy, hwv⟩, hw⟩
    exact ⟨v, hvoy, w, hwoy, fun h => hwv (mem_singleton_iff.mpr h.symm), hv, hw⟩
  rcases htwo with ⟨v, hvoy, w, hwoy, hvw, hvdisj, hwdisj⟩
  have hpoy : p ∉ line o y := fun hpoy => by
    have hvp : v ≠ p := fun h =>
      not_mem_of_inter_eq_empty hwdisj
        (line_eq_of_mem hwoy hpoy (fun hwp => hvw (h.trans hwp.symm)) ▸ refl_left o y)
        (refl_left o x)
    exact not_mem_of_inter_eq_empty hvdisj
      (line_eq_of_mem hvoy hpoy hvp ▸ refl_left o y) (refl_left o x)
  have hox : o ≠ x := fun h => hpoy (h ▸ hpxy)
  rcases triangle_plane_setup hpxy hpox hox with ⟨hP, hLP, hpP, hoyP⟩
  have hv_mem := line_mem_parallelLines hP (hoyP hvoy) hpP (fun h => hpoy (h ▸ hvoy)) hvdisj
  have hw_mem := line_mem_parallelLines hP (hoyP hwoy) hpP (fun h => hpoy (h ▸ hwoy)) hwdisj
  have heq : line v p = line w p :=
    hProclus _ (line o x) hP ⟨o, x, hox, rfl⟩ hLP p ⟨hpP, hpox⟩ hv_mem hw_mem
  have hwvp : w ∈ line v p := heq ▸ refl_left w p
  have hoy_eq : line o y = line v p := by
    rw [← line_eq_of_mem hvoy hwoy hvw, line_eq_of_mem (refl_left v p) hwvp hvw]
  exact hpoy (hoy_eq ▸ refl_right v p)

lemma isAffine_of_isProaffine_and_isHyperaffine
    (hProaff : IsProaffine X) (hHyp : IsHyperaffine X) : IsAffine X := by
  intro o x y p hp
  rcases hProaff o x y p hp with ⟨u₀, _, hall⟩
  rcases hHyp o x y p hp with ⟨u, huoy, hdisj⟩
  refine ⟨u, huoy, fun v hvoy => ⟨fun h => h ▸ hdisj, fun hvdisj => ?_⟩⟩
  by_contra huv
  by_cases hu0 : u = u₀
  · subst hu0
    rcases hall v ⟨hvoy, Ne.symm huv⟩ with ⟨w, hw⟩
    rw [hvdisj] at hw; exact hw
  · rcases hall u ⟨huoy, hu0⟩ with ⟨w, hw⟩
    rw [hdisj] at hw; exact hw

lemma isHyperaffine_of_isProclus_and_exists_parallel (hProclus : IsProclus X)
    (hex : ∀ {L : Set X} {p : X}, IsLine L → p ∉ L → flatHull (insert p L) ≠ insert p L →
      (parallelLines (flatHull (insert p L)) L p).Nonempty) : IsHyperaffine X := by
  intro o x y p ⟨hpxy, hpox⟩
  by_cases hpoy : p ∈ line o y
  · exact ⟨p, hpoy, line_self_inter_eq_empty hpox⟩
  · have hox : o ≠ x := fun h => hpoy (h ▸ hpxy)
    have hoy : o ≠ y := fun h => by rw [← h, line_comm] at hpxy; exact hpox hpxy
    have hL : IsLine (line o x) := ⟨o, x, hox, rfl⟩
    rcases triangle_plane_setup hpxy hpox hox with ⟨hP, hLP, hpP, hoyP⟩
    have hPne : flatHull (insert p (line o x)) ≠ insert p (line o x) := fun h => by
      have hy : y ∈ insert p (line o x) := h ▸ hoyP (refl_right o y)
      rcases hy with rfl | hyL
      · exact hpoy (refl_right o y)
      · exact hpox (isFlat_of_isLine hL x (refl_right o x) y hyL hpxy)
    rcases hex hL hpox hPne with ⟨Λ, hΛ, hpΛ, hΛsub⟩
    have hnonempty : (Λ ∩ line o y).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hoΛ : o ∉ Λ := fun ho => (hΛsub ho).2 (refl_left o x)
      have hox_mem : line o x ∈ parallelLines (flatHull (insert p (line o x))) Λ o :=
        ⟨hL, refl_left o x, fun _ hz => ⟨hLP hz, fun hzΛ => (hΛsub hzΛ).2 hz⟩⟩
      have hoy_mem : line o y ∈ parallelLines (flatHull (insert p (line o x))) Λ o :=
        ⟨⟨o, y, hoy, rfl⟩, refl_left o y, fun _ hz =>
          ⟨hoyP hz, fun hzΛ => not_mem_of_inter_eq_empty hempty hzΛ hz⟩⟩
      have heq : line o x = line o y :=
        hProclus _ Λ hP hΛ (fun _ hz => (hΛsub hz).1) o
          ⟨hLP (refl_left o x), hoΛ⟩ hox_mem hoy_mem
      have hyox : y ∈ line o x := heq ▸ refl_right o y
      exact hpox (isFlat_of_isLine hL x (refl_right o x) y hyox hpxy)
    rcases hnonempty with ⟨u, huΛ, huoy⟩
    have hΛeq : Λ = line u p := (hΛ.line_eq huΛ hpΛ (fun h => hpoy (h ▸ huoy))).symm
    exact ⟨u, huoy, hΛeq ▸ parallelLines.inter_eq_empty ⟨hΛ, hpΛ, hΛsub⟩⟩

/-- Exercise 3.2.7 (Non-trivial vertical implication):
    Every Playfair (`1`-parallel) liner is affine. -/
theorem isAffine_of_isKParallel_one (h : IsKParallel X 1) : IsAffine X := by
  have hProclus : IsProclus X := isProclus_of_isPlayfair (isPlayfair_iff_isKParallel_one.mpr h)
  exact isAffine_of_isProaffine_and_isHyperaffine
    (isProaffine_of_isKHypoparallel_one (isProclus_iff_isKHypoparallel_one.mp hProclus))
    (isHyperaffine_of_isProclus_and_exists_parallel hProclus fun hL hpL _ =>
      (isPlayfair_iff_isKParallel_one.mpr h _ _ (isPlane_flatHull_insert hL hpL) hL
        (Subset.trans (subset_insert _ _) (subset_flatHull _)) _
        ⟨subset_flatHull _ (Or.inl rfl), hpL⟩).exists)

private lemma exists_aux_point_for_parallel_in_plane (h3 : IsLong X 3)
    {P : Set X} (hP : IsPlane P) {o a x : X} (hoa : o ≠ a)
    (hLP : line o a ⊆ P) (hxP : x ∈ P) (hxL : x ∉ line o a) :
    ∃ y ∈ P, x ∈ line a y ∧ x ∉ line o y := by
  have hax : a ≠ x := fun h => hxL (h ▸ refl_right o a)
  rcases h3.exists_third_point hax with ⟨y, hyax, hya, hyx⟩
  have hxay : x ∈ line a y := mem_line_right_of_mem hyax hya.symm
  have hxoy : x ∉ line o y := fun hxoy => by
    have h1 : line y x = line o y :=
      line_eq_of_mem (refl_right o y) hxoy hyx
    have h2 : line y x = line a x :=
      line_eq_of_mem hyax (refl_right a x) hyx
    have ho_ax : o ∈ line a x := h2 ▸ h1 ▸ refl_left o y
    have h3' : line o a = line a x :=
      line_eq_of_mem ho_ax (refl_left a x) hoa
    exact hxL (h3' ▸ refl_right a x)
  exact ⟨y, hP.1 a (hLP (refl_right o a)) x hxP hyax, hxay, hxoy⟩

/-- Exercise 3.2.7 (Non-trivial vertical implication):
    Every 3-long hyperaffine liner is Bolyai (`1`-hyperparallel). -/
theorem isBolyai_of_isLong_three_and_isHyperaffine
    (h3 : IsLong X 3) (hHyp : IsHyperaffine X) : IsBolyai X := by
  intro P L hP hL hLP x ⟨hxP, hxL⟩
  rcases hL with ⟨o, a, hoa, rfl⟩
  rcases exists_aux_point_for_parallel_in_plane h3 hP hoa hLP hxP hxL with ⟨y, hyP, hxay, hxoy⟩
  rcases hHyp o a y x ⟨hxay, hxL⟩ with ⟨u, huoy, hdisj⟩
  have huP : u ∈ P := hP.1 o (hLP (refl_left o a)) y hyP huoy
  have hux : u ≠ x := fun h => hxoy (h ▸ huoy)
  exact ⟨line u x, line_mem_parallelLines hP huP hxP hux hdisj⟩

/-- Exercise 3.2.7 (Non-trivial vertical implication):
    Every 3-long hyperbolic liner is Lobachevsky (`2`-hyperparallel). -/
theorem isLobachevsky_of_isLong_three_and_isHyperbolic
    (h3 : IsLong X 3) (hHyp : IsHyperbolic X) : IsLobachevsky X := by
  intro P L hP hL hLP x ⟨hxP, hxL⟩
  rcases hL with ⟨o, a, hoa, rfl⟩
  rcases exists_aux_point_for_parallel_in_plane h3 hP hoa hLP hxP hxL with ⟨y, hyP, hxay, hxoy⟩
  rcases hHyp o a y x ⟨hxay, fun h => h.elim hxL hxoy⟩ with
    ⟨u, huoy, v, hvoy, huv, hudisj, hvdisj⟩
  have hmem : ∀ {w : X}, w ∈ line o y → line w x ∩ line o a = ∅ →
      line w x ∈ parallelLines P (line o a) x := fun {w} hwoy hwdisj =>
    line_mem_parallelLines hP (hP.1 o (hLP (refl_left o a)) y hyP hwoy)
      hxP (fun h => hxoy (h ▸ hwoy)) hwdisj
  refine ⟨line u x, line v x, hmem huoy hudisj, hmem hvoy hvdisj, fun heq => ?_⟩
  have hvux : v ∈ line u x := heq ▸ refl_left v x
  have huv_ux : line u v = line u x :=
    line_eq_of_mem (refl_left u x) hvux huv
  have huv_oy : line u v = line o y := line_eq_of_mem huoy hvoy huv
  exact not_mem_of_inter_eq_empty hudisj (huv_ux ▸ huv_oy.symm ▸ refl_left o y) (refl_left o a)

/-- Proposition 3.2.8: If `X` is `κ`-parallel for some finite cardinal `κ`,
    then `X` is 3-ranked. -/
theorem isKRanked_three_of_isKParallel_finite {κ : Cardinal.{u}}
    (hPar : IsKParallel X κ) (hfin : κ < ℵ₀) : IsKRanked X 3 := by
  intro P Q hP hQ hPQ hrank hrank_fin hrank_le
  by_cases h2 : rank P ≤ 2
  · exact isKRanked_two P Q hP hQ hPQ hrank hrank_fin h2
  · have hrank3 : rank P = 3 := by
      simpa using cardinal_eq_succ_of_lt_of_le (n := 2) (by norm_num; exact lt_of_not_ge h2)
        (by norm_num; exact hrank_le)
    have hPlaneP : IsPlane P := ⟨hP, hrank3⟩
    have hPlaneQ : IsPlane Q := ⟨hQ, hrank ▸ hrank3⟩
    by_contra hne
    have hdiff : (Q \ P).Nonempty := Set.sdiff_nonempty.mpr fun h => hne (Subset.antisymm hPQ h)
    rcases hdiff with ⟨y, hyQ, hyP⟩
    rcases exists_line_and_point_not_mem_of_isPlane hPlaneP with ⟨Λ, hΛ, hΛP, x, hxP, hxΛ⟩
    have hsub : parallelLines P Λ x ⊆ parallelLines Q Λ x :=
      fun _ ⟨hL, hxL, hLP⟩ => ⟨hL, hxL, Subset.trans hLP (sdiff_subset_sdiff_left hPQ)⟩
    have hcardP : #(parallelLines P Λ x) = κ := hPar P Λ hPlaneP hΛ hΛP x ⟨hxP, hxΛ⟩
    have hcardQ : #(parallelLines Q Λ x) = κ :=
      hPar Q Λ hPlaneQ hΛ (Subset.trans hΛP hPQ) x ⟨hPQ hxP, hxΛ⟩
    have hfinQ : (parallelLines Q Λ x).Finite := by
      rw [← Cardinal.lt_aleph0_iff_set_finite, hcardQ]; exact hfin
    have hxy_ne : x ≠ y := fun h => hyP (h ▸ hxP)
    have hxy_mem : line x y ∈ parallelLines Q Λ x := by
      refine ⟨⟨x, y, hxy_ne, rfl⟩, refl_left x y, fun z hz =>
        ⟨hQ x (hPQ hxP) y hyQ hz, fun hzΛ => ?_⟩⟩
      have hzx : z ≠ x := fun h => hxΛ (h ▸ hzΛ)
      exact hyP (hP x hxP z (hΛP hzΛ) (mem_line_right_of_mem hz hzx.symm))
    have hxy_not : line x y ∉ parallelLines P Λ x := fun h =>
      hyP (h.2.2 (refl_right x y)).1
    have hlt : #(parallelLines P Λ x) < #(parallelLines Q Λ x) :=
      lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (subset_sdiff_singleton hsub hxy_not))
        (mk_diff_singleton_lt hxy_mem hfinQ)
    rw [hcardP, hcardQ] at hlt
    exact lt_irrefl κ hlt

/-- Proposition 3.2.9: A liner is injective iff it contains no four pairwise intersecting lines
    with no three concurrent. -/
theorem isInjective_iff_no_four_pairwise_concurrent :
    IsInjective X ↔
      ∀ L₁ L₂ L₃ L₄ : Set X, IsLine L₁ → IsLine L₂ → IsLine L₃ → IsLine L₄ →
        L₁ ≠ L₂ → L₁ ≠ L₃ → L₁ ≠ L₄ → L₂ ≠ L₃ → L₂ ≠ L₄ → L₃ ≠ L₄ →
        L₁ ∩ L₂ ∩ L₃ = ∅ → L₁ ∩ L₂ ∩ L₄ = ∅ → L₁ ∩ L₃ ∩ L₄ = ∅ → L₂ ∩ L₃ ∩ L₄ = ∅ →
        Disjoint L₁ L₂ ∨ Disjoint L₁ L₃ ∨ Disjoint L₁ L₄ ∨
        Disjoint L₂ L₃ ∨ Disjoint L₂ L₄ ∨ Disjoint L₃ L₄ := by
  constructor
  · intro hInj L₁ L₂ L₃ L₄ hL₁ hL₂ hL₃ hL₄ _ _ _ _ _ _ h123 h124 h134 h234
    by_contra hnot
    simp only [not_or, Set.not_disjoint_iff] at hnot
    rcases hnot with ⟨⟨o, ho1, ho2⟩, ⟨x, hx1, hx3⟩, ⟨v, hv1, hv4⟩,
      ⟨y, hy2, hy3⟩, ⟨u, hu2, hu4⟩, ⟨p, hp3, hp4⟩⟩
    have hox : o ≠ x := fun h => not_mem_of_inter_eq_empty h123 ⟨ho1, ho2⟩ (h ▸ hx3)
    have hoy : o ≠ y := fun h => not_mem_of_inter_eq_empty h123 ⟨ho1, ho2⟩ (h ▸ hy3)
    have hxy : x ≠ y := fun h => not_mem_of_inter_eq_empty h123 ⟨hx1, h ▸ hy2⟩ hx3
    have hup : u ≠ p := fun h => not_mem_of_inter_eq_empty h234 ⟨hu2, h ▸ hp3⟩ hu4
    have hL₁_eq : L₁ = line o x := (hL₁.line_eq ho1 hx1 hox).symm
    have hL₂_eq : L₂ = line o y := (hL₂.line_eq ho2 hy2 hoy).symm
    have hL₃_eq : L₃ = line x y := (hL₃.line_eq hx3 hy3 hxy).symm
    have hL₄_eq : L₄ = line u p := (hL₄.line_eq hu4 hp4 hup).symm
    have hp : p ∈ line x y \ (line o x ∪ line o y) :=
      ⟨hL₃_eq ▸ hp3, fun h => h.elim
        (fun hp1 => not_mem_of_inter_eq_empty h134 ⟨hL₁_eq.symm ▸ hp1, hp3⟩ hp4)
        (fun hp2 => not_mem_of_inter_eq_empty h234 ⟨hL₂_eq.symm ▸ hp2, hp3⟩ hp4)⟩
    have hu : u ∈ line o y \ ({o, y} : Set X) :=
      ⟨hL₂_eq ▸ hu2, by rintro (rfl | rfl)
                        · exact not_mem_of_inter_eq_empty h124 ⟨ho1, hu2⟩ hu4
                        · exact not_mem_of_inter_eq_empty h234 ⟨hu2, hy3⟩ hu4⟩
    exact not_mem_of_inter_eq_empty (hInj o x y p hp u hu) (hL₄_eq ▸ hv4) (hL₁_eq ▸ hv1)
  · intro h o x y p ⟨hpxy, hpn⟩ u ⟨huoy, hun⟩
    have hpox : p ∉ line o x := fun h => hpn (Or.inl h)
    have hpoy : p ∉ line o y := fun h => hpn (Or.inr h)
    have huo : u ≠ o := fun h => hun (Or.inl h)
    have huy : u ≠ y := fun h => hun (Or.inr h)
    have hox : o ≠ x := fun h => hpoy (h ▸ hpxy)
    have hoy : o ≠ y := fun h => huo (by simpa [h, line_self] using huoy)
    have hxy : x ≠ y := fun h => by
      rw [h, line_self, mem_singleton_iff] at hpxy
      exact hpox (hpxy ▸ h ▸ refl_right o x)
    have hup : u ≠ p := fun h => hpoy (h ▸ huoy)
    have hL₁ : IsLine (line o x) := ⟨o, x, hox, rfl⟩
    have hL₂ : IsLine (line o y) := ⟨o, y, hoy, rfl⟩
    have hL₃ : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
    have hL₄ : IsLine (line u p) := ⟨u, p, hup, rfl⟩
    have h12 : line o x ≠ line o y := fun h =>
      hpox (line_eq_of_mem (refl_right o x) (h ▸ refl_right o y) hxy ▸ hpxy)
    have h13 : line o x ≠ line x y := fun h => hpox (h ▸ hpxy)
    have h14 : line o x ≠ line u p := fun h => hpox (h ▸ refl_right u p)
    have h23 : line o y ≠ line x y := fun h => hpoy (h ▸ hpxy)
    have h24 : line o y ≠ line u p := fun h => hpoy (h ▸ refl_right u p)
    have h34 : line x y ≠ line u p := fun h =>
      h23 ((line_eq_of_mem huoy (refl_right o y) huy).symm.trans
        (line_eq_of_mem (h ▸ refl_left u p) (refl_right x y) huy))
    have hinter3 : ∀ {A B C : Set X} {q₀ : X}, IsLine A → IsLine B → A ≠ B →
        q₀ ∈ A → q₀ ∈ B → q₀ ∉ C → A ∩ B ∩ C = ∅ :=
      fun {A B C q₀} hA hB hAB hqA hqB hqC => by
        ext q; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
        rintro ⟨⟨hqA', hqB'⟩, hqC'⟩
        by_cases hqq : q = q₀
        · exact hqC (hqq ▸ hqC')
        · exact hAB (hA.eq_of_mem_two hB hqA' hqA hqB' hqB hqq)
    have hdisj := h (line o x) (line o y) (line x y) (line u p)
      hL₁ hL₂ hL₃ hL₄ h12 h13 h14 h23 h24 h34
      (hinter3 hL₁ hL₂ h12 (refl_left o x) (refl_left o y) fun ho3 =>
        h13 (hL₁.eq_of_mem_two hL₃ (refl_left o x) (refl_right o x) ho3 (refl_left x y) hox))
      (hinter3 hL₁ hL₂ h12 (refl_left o x) (refl_left o y) fun ho4 =>
        h24 (hL₂.eq_of_mem_two hL₄ huoy (refl_left o y) (refl_left u p) ho4 huo))
      (hinter3 hL₁ hL₃ h13 (refl_right o x) (refl_left x y) fun hx4 =>
        h34 (hL₃.eq_of_mem_two hL₄ (refl_left x y) hpxy hx4 (refl_right u p)
          fun h => hpox (h ▸ refl_right o x)))
      (hinter3 hL₂ hL₃ h23 (refl_right o y) (refl_right x y) fun hy4 =>
        h24 (hL₂.eq_of_mem_two hL₄ huoy (refl_right o y) (refl_left u p) hy4 huy))
    rcases hdisj with hd | hd | hd | hd | hd | hd
    · exact (Set.not_disjoint_iff.mpr ⟨o, refl_left o x, refl_left o y⟩ hd).elim
    · exact (Set.not_disjoint_iff.mpr ⟨x, refl_right o x, refl_left x y⟩ hd).elim
    · rw [Set.disjoint_iff_inter_eq_empty, inter_comm] at hd; exact hd
    · exact (Set.not_disjoint_iff.mpr ⟨y, refl_right o y, refl_right x y⟩ hd).elim
    · exact (Set.not_disjoint_iff.mpr ⟨u, huoy, refl_left u p⟩ hd).elim
    · exact (Set.not_disjoint_iff.mpr ⟨p, hpxy, refl_right u p⟩ hd).elim

section Invariance32

variable {Y : Type u} [Liner Y]

lemma LinerEquiv.mk_parallelLines_image (e : LinerEquiv X Y) (P L : Set X) (x : X) :
    #(parallelLines (e '' P) (e '' L) (e x)) = #(parallelLines P L x) := by
  have heq : (e '' ·) '' parallelLines P L x = parallelLines (e '' P) (e '' L) (e x) := by
    ext Λ; obtain ⟨Λ₀, rfl⟩ : ∃ Λ₀, e '' Λ₀ = Λ := ⟨e.symm '' Λ, e.image_symm_image Λ⟩
    simp only [parallelLines, mem_ofPred_eq,
      (Set.image_injective.mpr e.injective).mem_set_image,
      e.isLine_image_iff, e.injective.mem_set_image,
      ← Set.image_sdiff e.injective, Set.image_subset_image_iff e.injective]
  rw [← heq]
  exact Cardinal.mk_image_eq (f := (e '' ·)) (Set.image_injective.mpr e.injective)

/-- Exercise 3.2.16: All parallelity axioms and postulates are preserved by liner isomorphisms. -/
theorem parallelity_invariance (e : LinerEquiv X Y) (κ : Cardinal.{u}) :
    (IsProjective X ↔ IsProjective Y) ∧
    (IsProaffine X ↔ IsProaffine Y) ∧
    (IsAffine X ↔ IsAffine Y) ∧
    (IsHyperaffine X ↔ IsHyperaffine Y) ∧
    (IsHyperbolic X ↔ IsHyperbolic Y) ∧
    (IsInjective X ↔ IsInjective Y) ∧
    (IsProclus X ↔ IsProclus Y) ∧
    (IsPlayfair X ↔ IsPlayfair Y) ∧
    (IsBolyai X ↔ IsBolyai Y) ∧
    (IsLobachevsky X ↔ IsLobachevsky Y) ∧
    (IsKHypoparallel X κ ↔ IsKHypoparallel Y κ) ∧
    (IsKParallel X κ ↔ IsKParallel Y κ) ∧
    (IsKHyperparallel X κ ↔ IsKHyperparallel Y κ) := by
  have hHypo : ∀ μ : Cardinal.{u}, IsKHypoparallel X μ ↔ IsKHypoparallel Y μ := fun μ => by
    unfold IsKHypoparallel; simp_rw [e.forall_set, e.forall_pt]
    simp only [e.isPlane_image_iff, e.isLine_image_iff, Set.image_subset_image_iff e.injective,
      mem_sdiff, e.injective.mem_set_image, e.mk_parallelLines_image]
  have hHyper : ∀ μ : Cardinal.{u}, IsKHyperparallel X μ ↔ IsKHyperparallel Y μ := fun μ => by
    unfold IsKHyperparallel; simp_rw [e.forall_set, e.forall_pt]
    simp only [e.isPlane_image_iff, e.isLine_image_iff, Set.image_subset_image_iff e.injective,
      mem_sdiff, e.injective.mem_set_image, e.mk_parallelLines_image]
  have hPar : ∀ μ : Cardinal.{u}, IsKParallel X μ ↔ IsKParallel Y μ := fun μ => by
    rw [isKParallel_iff_hypo_and_hyper, isKParallel_iff_hypo_and_hyper, hHypo μ, hHyper μ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hHypo κ, hPar κ, hHyper κ⟩
  · unfold IsProjective; simp_rw [e.forall_pt]
    simp only [mem_sdiff, mem_singleton_iff, e.mem_line_iff,
      e.inter_line_nonempty_iff, e.injective.eq_iff]
  · unfold IsProaffine; simp_rw [e.forall_pt, e.exists_pt]
    simp only [mem_sdiff, mem_singleton_iff, e.mem_line_iff,
      e.inter_line_nonempty_iff, e.injective.eq_iff]
  · unfold IsAffine; simp_rw [e.forall_pt, e.exists_pt]
    simp only [mem_sdiff, e.mem_line_iff, e.inter_line_eq_empty_iff, e.injective.eq_iff]
  · unfold IsHyperaffine; simp_rw [e.forall_pt, e.exists_pt]
    simp only [mem_sdiff, e.mem_line_iff, e.inter_line_eq_empty_iff]
  · unfold IsHyperbolic; simp_rw [e.forall_pt, e.exists_pt]
    simp only [mem_sdiff, mem_union, ne_eq, e.mem_line_iff,
      e.inter_line_eq_empty_iff, e.injective.eq_iff]
  · unfold IsInjective; simp_rw [e.forall_pt]
    simp only [mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff,
      e.mem_line_iff, e.inter_line_eq_empty_iff, e.injective.eq_iff]
  · rw [isProclus_iff_isKHypoparallel_one, isProclus_iff_isKHypoparallel_one]; exact hHypo 1
  · rw [isPlayfair_iff_isKParallel_one, isPlayfair_iff_isKParallel_one]; exact hPar 1
  · rw [isBolyai_iff_isKHyperparallel_one, isBolyai_iff_isKHyperparallel_one]; exact hHyper 1
  · rw [isLobachevsky_iff_isKHyperparallel_two, isLobachevsky_iff_isKHyperparallel_two]
    exact hHyper 2

end Invariance32

end Liner
