import LeanGeom.Liner.ParallelProjections

/-!
# Translation Equivalence of Pairs (Chapter 14, §14.1)

Formalization of §14.1 of *Liner Geometry*:
- Definition 14.1.1 (`TraEquiv`): translation equivalence `ab # xy` of pairs in an affine space.
- Proposition 14.1.2 / Exercise 14.1.3 (`TraEquiv.refl`, `TraEquiv.symm`, `TraEquiv.trans`,
  `TraEquiv.swap`, `TraEquiv.diag`, `TraEquiv.eq_of_eq`).
- Theorem 14.1.4 & Claim 14.1.5 (`traEquiv_iff_traChain`, `traEquiv_iff_traChain_le_two`).
- Exercise 14.1.6 (`LinerEquiv.traEquiv_iff`): invariance under affine space isomorphisms.
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- Definition 14.1.1: Two pairs `(a, b)` and `(x, y)` in an affine space `X` are
translation equivalent (`ab # xy`) if there exists a line translation `T` with
`(a, x) ∈ T` and `(b, y) ∈ T`. -/
def TraEquiv (a b x y : X) : Prop :=
  ∃ T : Set (X × X), IsLineTranslation T ∧ (a, x) ∈ T ∧ (b, y) ∈ T

/-- Helper: in an affine space, any two points lie on some line. -/
lemma exists_line_containing_two (hAffSp : IsAffineSpace X) (a b : X) :
    ∃ L : Set X, IsLine L ∧ a ∈ L ∧ b ∈ L := by
  by_cases hab : a = b
  · subst hab
    obtain ⟨Λ, hΛ, _, x, _, hxΛ⟩ :=
      exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hAffSp.three_le_rank
    by_cases haΛ : a ∈ Λ
    · exact ⟨Λ, hΛ, haΛ, haΛ⟩
    · obtain ⟨y, hyΛ, _⟩ := hΛ.exists_two_ne
      have hay : a ≠ y := fun h => haΛ (h ▸ hyΛ)
      exact ⟨line a y, ⟨a, y, hay, rfl⟩, refl_left a y, refl_left a y⟩
  · exact ⟨line a b, ⟨a, b, hab, rfl⟩, refl_left a b, refl_right a b⟩

/-- Helper: every line shift is a line translation. -/
lemma IsLineShift.isLineTranslation (hAffSp : IsAffineSpace X) {S : Set (X × X)}
    (hS : IsLineShift S) : IsLineTranslation S :=
  ⟨hS.1.isPartialInj hAffSp, hS.1.2.1, hS.1.2.2, InLineTraMonoid.of_lineShift hS⟩

/-- Helper: the identity relation on a line is a line translation. -/
lemma idRel_isLineTranslation (hAffSp : IsAffineSpace X) {L : Set X} (hL : IsLine L) :
    IsLineTranslation (idRel L) :=
  (idRel_isLineShift hAffSp hL).isLineTranslation hAffSp

/-- Helper: the inverse of a line translation is a line translation. -/
lemma IsLineTranslation.relInv (hAffSp : IsAffineSpace X) {T : Set (X × X)}
    (hT : IsLineTranslation T) : IsLineTranslation (relInv T) := by
  refine ⟨⟨fun x y₁ y₂ h₁ h₂ => hT.1.2 y₁ y₂ x h₁ h₂,
    fun x₁ x₂ y h₁ h₂ => hT.1.1 y x₁ x₂ h₁ h₂⟩, ?_, ?_, hT.2.2.2.relInv hAffSp⟩
  · rw [relInv_fst_image]; exact hT.2.2.1
  · rw [relInv_snd_image]; exact hT.2.1

/-! ### Proposition 14.1.2 / Exercise 14.1.3 -/

/-- Proposition 14.1.2 (1): Reflexivity of translation equivalence (`ab # ab`). -/
theorem TraEquiv.refl (hAffSp : IsAffineSpace X) (a b : X) : TraEquiv a b a b := by
  obtain ⟨L, hL, haL, hbL⟩ := exists_line_containing_two hAffSp a b
  exact ⟨idRel L, idRel_isLineTranslation hAffSp hL, ⟨haL, rfl⟩, ⟨hbL, rfl⟩⟩

/-- Proposition 14.1.2 (2): Symmetry of translation equivalence (`ab # uv → uv # ab`). -/
theorem TraEquiv.symm (hAffSp : IsAffineSpace X) {a b u v : X} (h : TraEquiv a b u v) :
    TraEquiv u v a b := by
  obtain ⟨T, hT, hau, hbv⟩ := h
  exact ⟨relInv T, hT.relInv hAffSp, hau, hbv⟩

/-- Proposition 14.1.2 (4): Swapping components (`ab # uv → ba # vu`). -/
theorem TraEquiv.swap {a b u v : X} (h : TraEquiv a b u v) : TraEquiv b a v u := by
  obtain ⟨T, hT, hau, hbv⟩ := h
  exact ⟨T, hT, hbv, hau⟩

/-- Proposition 14.1.2 (5): Diagonal pairs are translation equivalent (`aa # xx`). -/
theorem TraEquiv.diag (hAffSp : IsAffineSpace X) (a x : X) : TraEquiv a a x x := by
  obtain ⟨L, hL, haL, _⟩ := exists_line_containing_two hAffSp a a
  have hL' : ∃ L' : Set X, IsLine L' ∧ x ∈ L' ∧ IsParallel L L' := by
    by_cases hxL : x ∈ L
    · exact ⟨L, hL, hxL, isParallel_refl L⟩
    · obtain ⟨L', ⟨hL', hxL', hpar⟩, _⟩ :=
        existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hL hxL
      exact ⟨L', hL', hxL', isParallel_symm hpar⟩
  obtain ⟨L', hL', hxL', hpar⟩ := hL'
  obtain ⟨S₁, S₂, _, _, hT, _, _, hax⟩ :=
    exists_lineTranslation_two_shifts hAffSp hL hL' hpar haL hxL'
  exact ⟨relComp S₂ S₁, hT, hax, hax⟩

/-- Proposition 14.1.2 (6): If `ab # uv` and `a = b`, then `u = v`. -/
theorem TraEquiv.eq_of_eq {a b u v : X} (h : TraEquiv a b u v) (hab : a = b) : u = v := by
  obtain ⟨T, hT, hau, hbv⟩ := h
  subst hab
  exact hT.1.1 a u v hau hbv

/-- Proposition 14.1.2 (3): Transitivity of translation equivalence. -/
theorem TraEquiv.trans (hAffSp : IsAffineSpace X) {a b u v x y : X}
    (h₁ : TraEquiv a b u v) (h₂ : TraEquiv u v x y) : TraEquiv a b x y := by
  by_cases hab : a = b
  · have huv : u = v := h₁.eq_of_eq hab
    have hxy : x = y := h₂.eq_of_eq huv
    subst hab; subst hxy
    exact TraEquiv.diag hAffSp a x
  · have huv : u ≠ v := fun h => hab ((h₁.symm hAffSp).eq_of_eq h)
    obtain ⟨T₁, hT₁, hau, hbv⟩ := h₁
    obtain ⟨T₂, hT₂, hux, hvy⟩ := h₂
    have hmid : Prod.snd '' T₁ = Prod.fst '' T₂ := by
      have h1 : line u v = Prod.snd '' T₁ :=
        hT₁.2.2.1.line_eq ⟨(a, u), hau, rfl⟩ ⟨(b, v), hbv, rfl⟩ huv
      have h2 : line u v = Prod.fst '' T₂ :=
        hT₂.2.1.line_eq ⟨(u, x), hux, rfl⟩ ⟨(v, y), hvy, rfl⟩ huv
      exact h1.symm.trans h2
    have hdom_rng := relComp_dom_rng_of_eq hmid
    refine ⟨relComp T₂ T₁, ⟨isPartialInj_relComp hT₂.1 hT₁.1, ?_, ?_,
      InLineTraMonoid.comp hT₂.2.2.2 hT₁.2.2.2⟩, ⟨u, hau, hux⟩, ⟨v, hbv, hvy⟩⟩
    · rw [hdom_rng.1]; exact hT₁.2.1
    · rw [hdom_rng.2]; exact hT₂.2.2.1

/-! ### Theorem 14.1.4 & Claim 14.1.5 -/

/-- A chain of `n` parallel-disjoint steps from `(a, b)` to `(u, v)` (Theorem 14.1.4). -/
def TraChain (n : ℕ) (a b u v : X) : Prop :=
  ∃ x y : ℕ → X, x 0 = a ∧ y 0 = b ∧ x n = u ∧ y n = v ∧
    ∀ i : ℕ, 0 < i → i ≤ n →
      IsParallel (line (x (i - 1)) (x i)) (line (y (i - 1)) (y i)) ∧
      line (x (i - 1)) (y (i - 1)) ∩ line (x i) (y i) = ∅

private lemma traChain_zero (a b : X) : TraChain 0 a b a b :=
  ⟨fun _ => a, fun _ => b, rfl, rfl, rfl, rfl, fun i hi h0 =>
    absurd (Nat.lt_of_lt_of_le hi h0) (by omega)⟩

private lemma traChain_append {n₁ n₂ : ℕ} {a b c d u v : X}
    (h₁ : TraChain n₁ a b c d) (h₂ : TraChain n₂ c d u v) :
    TraChain (n₁ + n₂) a b u v := by
  obtain ⟨x₁, y₁, hx₁0, hy₁0, hx₁n, hy₁n, hstep₁⟩ := h₁
  obtain ⟨x₂, y₂, hx₂0, hy₂0, hx₂n, hy₂n, hstep₂⟩ := h₂
  refine ⟨fun i => if i ≤ n₁ then x₁ i else x₂ (i - n₁),
    fun i => if i ≤ n₁ then y₁ i else y₂ (i - n₁), ?_, ?_, ?_, ?_, ?_⟩
  · simp [hx₁0]
  · simp [hy₁0]
  · by_cases h0 : n₂ = 0
    · subst h0; simp [hx₁n, hx₂0.symm.trans hx₂n]
    · have hlt : ¬ n₁ + n₂ ≤ n₁ := by omega
      simp [hlt, hx₂n]
  · by_cases h0 : n₂ = 0
    · subst h0; simp [hy₁n, hy₂0.symm.trans hy₂n]
    · have hlt : ¬ n₁ + n₂ ≤ n₁ := by omega
      simp [hlt, hy₂n]
  · intro i hi hle
    by_cases h1 : i ≤ n₁
    · have h1' : i - 1 ≤ n₁ := by omega
      simp only [h1, h1', ↓reduceIte]
      exact hstep₁ i hi h1
    · have hgt : n₁ < i := by omega
      by_cases h2 : i - 1 ≤ n₁
      · have heq : i - 1 = n₁ := by omega
        have hsub : i - n₁ = 1 := by omega
        simp only [h1, ↓reduceIte, heq, hsub, hx₁n, hy₁n, le_refl]
        have := hstep₂ 1 (by omega) (by omega)
        simpa only [Nat.sub_self, hx₂0, hy₂0] using this
      · have hsub : i - 1 - n₁ = (i - n₁) - 1 := by omega
        simp only [h1, h2, ↓reduceIte, hsub]
        exact hstep₂ (i - n₁) (by omega) (by omega)

private lemma traChain_of_isLineShift {S : Set (X × X)} (hS : IsLineShift S)
    {a b u v : X} (hau : (a, u) ∈ S) (hbv : (b, v) ∈ S) :
    ∃ n ≤ 1, TraChain n a b u v := by
  obtain ⟨d, hd⟩ := hS.1.1
  by_cases heq : Prod.fst '' S = Prod.snd '' S
  · have hid := hd.eq_idRel_of_dom_eq_rng heq
    rw [hid] at hau hbv
    have hua : u = a := hau.2
    have hvb : v = b := hbv.2
    subst hua; subst hvb
    exact ⟨0, by omega, traChain_zero u v⟩
  · have hdisj : (Prod.fst '' S) ∩ (Prod.snd '' S) = ∅ := by
      by_contra hne
      exact heq ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hS.1.2.1)
        (isFlat_of_isLine hS.1.2.2) (Set.nonempty_iff_ne_empty.mpr hne)).mp hS.2)
    have hdom_flat : IsFlat (Prod.fst '' S) := isFlat_of_isLine hS.1.2.1
    have hrng_flat : IsFlat (Prod.snd '' S) := isFlat_of_isLine hS.1.2.2
    have ha_dom : a ∈ Prod.fst '' S := ⟨(a, u), hau, rfl⟩
    have hb_dom : b ∈ Prod.fst '' S := ⟨(b, v), hbv, rfl⟩
    have hu_rng : u ∈ Prod.snd '' S := ⟨(a, u), hau, rfl⟩
    have hv_rng : v ∈ Prod.snd '' S := ⟨(b, v), hbv, rfl⟩
    have hab_sub : line a b ⊆ Prod.fst '' S := hdom_flat a ha_dom b hb_dom
    have huv_sub : line u v ⊆ Prod.snd '' S := hrng_flat u hu_rng v hv_rng
    have hline_disj : line a b ∩ line u v = ∅ :=
      Set.eq_empty_of_subset_empty (hdisj ▸ Set.inter_subset_inter hab_sub huv_sub)
    have hau_ne : a ≠ u := fun h => not_mem_of_inter_eq_empty hdisj ha_dom (h ▸ hu_rng)
    have hbv_ne : b ≠ v := fun h => not_mem_of_inter_eq_empty hdisj hb_dom (h ▸ hv_rng)
    rw [hd.2] at hau hbv
    have hline_au : line a u = dirLine a d :=
      (dirLine_isLine a d).line_eq (mem_dirLine a d) (hau.2.2 ▸ mem_dirLine u d) hau_ne
    have hline_bv : line b v = dirLine b d :=
      (dirLine_isLine b d).line_eq (mem_dirLine b d) (hbv.2.2 ▸ mem_dirLine v d) hbv_ne
    refine ⟨1, le_rfl, fun i => if i = 0 then a else u, fun i => if i = 0 then b else v,
      rfl, rfl, rfl, rfl, fun i hi hle => ?_⟩
    have hi1 : i = 1 := by omega
    subst hi1
    simp only [Nat.sub_self, ↓reduceIte, one_ne_zero, hline_au, hline_bv]
    exact ⟨dirLine_isParallel a b d, hline_disj⟩

private lemma traChain_of_inLineTraMonoid {F : Set (X × X)} (hF : InLineTraMonoid F) :
    ∀ {a b u v : X}, (a, u) ∈ F → (b, v) ∈ F → ∃ n : ℕ, TraChain n a b u v := by
  induction hF with
  | id =>
    intro a b u v hau hbv
    have hua : u = a := hau.2
    have hvb : v = b := hbv.2
    subst hua; subst hvb
    exact ⟨0, traChain_zero u v⟩
  | of_lineShift hS =>
    intro a b u v hau hbv
    obtain ⟨n, _, hch⟩ := traChain_of_isLineShift hS hau hbv
    exact ⟨n, hch⟩
  | comp _ _ ihF ihG =>
    intro a b u v ⟨c, hac, hcu⟩ ⟨d, hbd, hdv⟩
    obtain ⟨n₁, h₁⟩ := ihG hac hbd
    obtain ⟨n₂, h₂⟩ := ihF hcu hdv
    exact ⟨n₁ + n₂, traChain_append h₁ h₂⟩

/-- Claim 14.1.5: In a single step of a translation chain, `x₀ = y₀ ↔ x₁ = y₁`. -/
lemma claim_14_1_5 {x₀ y₀ x₁ y₁ : X}
    (hpar : IsParallel (line x₀ x₁) (line y₀ y₁))
    (hdisj : line x₀ y₀ ∩ line x₁ y₁ = ∅) : x₀ = y₀ ↔ x₁ = y₁ := by
  have haux : ∀ {p₀ q₀ p₁ q₁ : X}, IsParallel (line p₀ p₁) (line q₀ q₁) →
      line p₀ q₀ ∩ line p₁ q₁ = ∅ → p₀ = q₀ → p₁ = q₁ := by
    intro p₀ q₀ p₁ q₁ hp hd heq
    subst heq
    have hline_eq : line p₀ p₁ = line p₀ q₁ :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line p₀ p₁) (isFlat_line p₀ q₁)
        ⟨p₀, refl_left p₀ p₁, refl_left p₀ q₁⟩).mp hp
    by_contra hne
    have hsub : line p₁ q₁ = line p₀ p₁ :=
      line_eq_of_mem (refl_right p₀ p₁) (hline_eq ▸ refl_right p₀ q₁) hne
    exact not_mem_of_inter_eq_empty hd (refl_left p₀ p₀) (hsub.symm ▸ refl_left p₀ p₁)
  refine ⟨haux hpar hdisj, fun h => ?_⟩
  rw [line_comm x₀ x₁, line_comm y₀ y₁] at hpar
  rw [Set.inter_comm] at hdisj
  exact haux hpar hdisj h

private lemma traEquiv_of_single_step (hAffSp : IsAffineSpace X) {x₀ y₀ x₁ y₁ : X}
    (hne₀ : x₀ ≠ y₀) (hpar : IsParallel (line x₀ x₁) (line y₀ y₁))
    (hdisj : line x₀ y₀ ∩ line x₁ y₁ = ∅) : TraEquiv x₀ y₀ x₁ y₁ := by
  have hne₁ : x₁ ≠ y₁ := fun h => hne₀ ((claim_14_1_5 hpar hdisj).mpr h)
  have hx₀x₁ : x₀ ≠ x₁ := fun h =>
    not_mem_of_inter_eq_empty hdisj (refl_left x₀ y₀) (h ▸ refl_left x₁ y₁)
  have hy₀y₁ : y₀ ≠ y₁ := fun h =>
    not_mem_of_inter_eq_empty hdisj (refl_right x₀ y₀) (h ▸ refl_right x₁ y₁)
  have hx₁_not : x₁ ∉ line x₀ y₀ := fun h =>
    not_mem_of_inter_eq_empty hdisj h (refl_left x₁ y₁)
  have hL₀ : IsLine (line x₀ y₀) := ⟨x₀, y₀, hne₀, rfl⟩
  have hL₁ : IsLine (line x₁ y₁) := ⟨x₁, y₁, hne₁, rfl⟩
  have hLx : IsLine (line x₀ x₁) := ⟨x₀, x₁, hx₀x₁, rfl⟩
  have hLy : IsLine (line y₀ y₁) := ⟨y₀, y₁, hy₀y₁, rfl⟩
  have hpar_01 : IsParallel (line x₀ y₀) (line x₁ y₁) := by
    have hrk_xy : rank (line x₀ x₁ ∪ line y₀ y₁) ≤ 3 :=
      ((isParallel_lines_iff hAffSp.isKRanked_three hLx hLy).mp hpar).1
    have hsub : line x₀ y₀ ∪ line x₁ y₁ ⊆ flatHull (line x₀ x₁ ∪ line y₀ y₁) := by
      have hf := isFlat_flatHull (line x₀ x₁ ∪ line y₀ y₁)
      have hx₀_m : x₀ ∈ flatHull (line x₀ x₁ ∪ line y₀ y₁) :=
        subset_flatHull _ (Or.inl (refl_left x₀ x₁))
      have hx₁_m : x₁ ∈ flatHull (line x₀ x₁ ∪ line y₀ y₁) :=
        subset_flatHull _ (Or.inl (refl_right x₀ x₁))
      have hy₀_m : y₀ ∈ flatHull (line x₀ x₁ ∪ line y₀ y₁) :=
        subset_flatHull _ (Or.inr (refl_left y₀ y₁))
      have hy₁_m : y₁ ∈ flatHull (line x₀ x₁ ∪ line y₀ y₁) :=
        subset_flatHull _ (Or.inr (refl_right y₀ y₁))
      exact Set.union_subset (hf x₀ hx₀_m y₀ hy₀_m) (hf x₁ hx₁_m y₁ hy₁_m)
    have hrk_01 : rank (line x₀ y₀ ∪ line x₁ y₁) ≤ 3 :=
      (rank_mono hsub).trans (by rw [rank_flatHull]; exact hrk_xy)
    exact (isParallel_lines_iff hAffSp.isKRanked_three hL₀ hL₁).mpr ⟨hrk_01, Or.inr hdisj⟩
  obtain ⟨S, ⟨hS, hSdom, hx₀x₁_S⟩, _⟩ :=
    existsUnique_lineShift_of_not_mem hAffSp hL₀ (refl_left x₀ y₀) hx₁_not
  have hSrng : Prod.snd '' S = line x₁ y₁ := by
    obtain ⟨Λ, _, huniq⟩ :=
      existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hL₀ hx₁_not
    have h1 := huniq (Prod.snd '' S)
      ⟨hS.1.2.2, ⟨(x₀, x₁), hx₀x₁_S, rfl⟩, hSdom ▸ isParallel_symm hS.2⟩
    have h2 := huniq (line x₁ y₁) ⟨hL₁, refl_left x₁ y₁, isParallel_symm hpar_01⟩
    exact h1.trans h2.symm
  obtain ⟨d, hd⟩ := hS.1.1
  obtain ⟨L, hLd, hS_eq⟩ :=
    (isParallelProjIn_iff_exists_line hAffSp hd.isPartialFun d).mp hd
  have hL : IsLine L := boundary_isLine_of_mem hLd
  have hx_sub : IsSubparallel (line x₀ x₁) L := by
    have := hx₀x₁_S; rw [hS_eq] at this; exact this.2.2
  have hx_par : IsParallel (line x₀ x₁) L := by
    refine ⟨hx_sub, ?_⟩
    have h2 : rank (line x₀ x₁) = 2 := (isLine_iff_isFlat_and_rank_eq_two _).mp hLx |>.2
    have h2L : rank L = 2 := (isLine_iff_isFlat_and_rank_eq_two _).mp hL |>.2
    exact (isSubparallel_comm_of_rank_eq hAffSp.isKRanked_three (by norm_num)
      (isFlat_of_isLine hLx) (isFlat_of_isLine hL) (h2.trans h2L.symm)
      (by rw [h2L]; norm_num)).mp hx_sub
  have hy_par : IsParallel (line y₀ y₁) L :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
      hLy hLx hL (isParallel_symm hpar) hx_par
  have hy₀y₁_S : (y₀, y₁) ∈ S := by
    rw [hS_eq]
    exact ⟨hSdom ▸ refl_right x₀ y₀, hSrng ▸ refl_right x₁ y₁, hy_par.1⟩
  exact ⟨S, hS.isLineTranslation hAffSp, hx₀x₁_S, hy₀y₁_S⟩

private lemma traEquiv_of_traChain (hAffSp : IsAffineSpace X) {n : ℕ} {a b u v : X}
    (hch : TraChain n a b u v) : TraEquiv a b u v := by
  obtain ⟨x, y, hx0, hy0, hxn, hyn, hstep⟩ := hch
  by_cases hab : a = b
  · have hall : ∀ k ≤ n, x k = y k := by
      intro k hk
      induction k with
      | zero => exact hx0.trans (hab.trans hy0.symm)
      | succ k ih =>
        have hst := hstep (k + 1) (Nat.succ_pos k) hk
        exact (claim_14_1_5 hst.1 hst.2).mp (ih (Nat.le_of_succ_le hk))
    have huv : u = v := hxn ▸ hyn ▸ hall n le_rfl
    subst hab; subst huv
    exact TraEquiv.diag hAffSp a u
  · have hne : ∀ k ≤ n, x k ≠ y k := by
      intro k hk
      induction k with
      | zero => exact hx0.symm ▸ hy0.symm ▸ hab
      | succ k ih =>
        have hst := hstep (k + 1) (Nat.succ_pos k) hk
        exact fun h => ih (Nat.le_of_succ_le hk) ((claim_14_1_5 hst.1 hst.2).mpr h)
    have htr : ∀ k ≤ n, TraEquiv (x 0) (y 0) (x k) (y k) := by
      intro k hk
      induction k with
      | zero => exact TraEquiv.refl hAffSp (x 0) (y 0)
      | succ k ih =>
        have hst := hstep (k + 1) (Nat.succ_pos k) hk
        have h1 := traEquiv_of_single_step hAffSp (hne k (Nat.le_of_succ_le hk)) hst.1 hst.2
        exact (ih (Nat.le_of_succ_le hk)).trans hAffSp h1
    simpa only [hx0, hy0, hxn, hyn] using htr n le_rfl

/-- Theorem 14.1.4 (general affine space): Two pairs `ab` and `uv` are translation equivalent
iff there is a finite chain of parallel-disjoint steps from `ab` to `uv`. -/
theorem traEquiv_iff_traChain (hAffSp : IsAffineSpace X) (a b u v : X) :
    TraEquiv a b u v ↔ ∃ n : ℕ, TraChain n a b u v :=
  ⟨fun ⟨_, hT, hau, hbv⟩ => traChain_of_inLineTraMonoid hT.2.2.2 hau hbv,
   fun ⟨_, hch⟩ => traEquiv_of_traChain hAffSp hch⟩

/-- Theorem 14.1.4 (Thalesian affine space): In a Thalesian affine space, two pairs `ab` and `uv`
are translation equivalent iff they are connected by a chain of length `n ≤ 2`. -/
theorem traEquiv_iff_traChain_le_two (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    (a b u v : X) : TraEquiv a b u v ↔ ∃ n ≤ 2, TraChain n a b u v := by
  constructor
  · rintro ⟨T, hT, hau, hbv⟩
    obtain ⟨S₁, S₂, hS₁, hS₂, rfl⟩ := hT.eq_comp_two_lineShifts hAffSp hTh
    obtain ⟨c, hac, hcu⟩ := hau
    obtain ⟨d, hbd, hdv⟩ := hbv
    obtain ⟨n₁, hn₁, hch₁⟩ := traChain_of_isLineShift hS₁ hac hbd
    obtain ⟨n₂, hn₂, hch₂⟩ := traChain_of_isLineShift hS₂ hcu hdv
    exact ⟨n₁ + n₂, by omega, traChain_append hch₁ hch₂⟩
  · rintro ⟨_, _, hch⟩
    exact traEquiv_of_traChain hAffSp hch

/-! ### Exercise 14.1.6 -/

/-- Helper: conjugating a line translation by a liner isomorphism gives a line translation. -/
lemma LinerEquiv.isLineTranslation_relConj {Y : Type u} [Liner Y] (e : LinerEquiv X Y)
    {T : Set (X × X)} (hT : IsLineTranslation T) : IsLineTranslation (relConj e T) := by
  refine ⟨⟨fun x y₁ y₂ h₁ h₂ => e.symm.injective (hT.1.1 (e.symm x) (e.symm y₁) (e.symm y₂) h₁ h₂),
    fun x₁ x₂ y h₁ h₂ => e.symm.injective (hT.1.2 (e.symm x₁) (e.symm x₂) (e.symm y) h₁ h₂)⟩,
    ?_, ?_, e.inLineTraMonoid_relConj hT.2.2.2⟩
  · rw [relConj_fst_image]; exact (e.isLine_image_iff _).mpr hT.2.1
  · rw [relConj_snd_image]; exact (e.isLine_image_iff _).mpr hT.2.2.1

/-- Exercise 14.1.6: Liner isomorphisms preserve translation equivalence of pairs. -/
theorem LinerEquiv.traEquiv_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) (a b u v : X) :
    TraEquiv (e a) (e b) (e u) (e v) ↔ TraEquiv a b u v := by
  constructor
  · rintro ⟨T, hT, hau, hbv⟩
    exact ⟨relConj e.symm T, e.symm.isLineTranslation_relConj hT, hau, hbv⟩
  · rintro ⟨T, hT, hau, hbv⟩
    refine ⟨relConj e T, e.isLineTranslation_relConj hT, ?_, ?_⟩
    · change (e.toEquiv.symm (e.toEquiv a), e.toEquiv.symm (e.toEquiv u)) ∈ T
      simpa only [Equiv.symm_apply_apply] using hau
    · change (e.toEquiv.symm (e.toEquiv b), e.toEquiv.symm (e.toEquiv v)) ∈ T
      simpa only [Equiv.symm_apply_apply] using hbv

end Liner
