import LeanGeom.Liner.Axioms.Balanced
import LeanGeom.Liner.Axioms.Proclus

/-!
# Affine and Playfair Liners (§3.7)

Characterization of affine 3-regular liners (`affine_regular_tfae`, Theorem 3.7.1),
Playfair liners (`playfair_tfae`, Theorem 3.7.2), cardinality of finite-dimensional
3-long affine regular liners (Corollary 3.7.3 & Exercise 3.3.20),
balanced characterization of Playfair liners (Corollary 3.7.4),
Playfair planes (Proposition 3.7.5), and first-order axiomatization
(`Axiom3Regular`, `isKRegular_three_iff_axiom3Regular`, `isPlayfair_iff_firstOrder`,
Proposition 3.7.6).
-/

open Set Cardinal

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-! ## 3.7. Affine and Playfair liners -/

/-! ### Helper lemmas for Theorem 3.7.1 -/

/-- Helper 1 for `(4) → (1)` in Theorem 3.7.1:
    Under condition `(4)`, if `y ∈ flatHull (insert x L) \ L` fails exchange
    (`x ∉ flatHull (insert y L)`), then `flatHull (insert y L) = insert y L`. -/
lemma flatHull_insert_eq_insert_of_cond4
    (h4 : ∀ L : Set X, IsLine L → ∀ p ∉ L, flatHull (insert p L) ≠ insert p L →
      ∃! Λ : Set X, IsLine Λ ∧ p ∈ Λ ∧ Λ ⊆ flatHull (insert p L) \ L)
    {L : Set X} (hL : IsLine L) {x y : X} (hxL : x ∉ L)
    (hyP : y ∈ flatHull (insert x L)) (hyL : y ∉ L)
    (hxQ : x ∉ flatHull (insert y L)) :
    flatHull (insert y L) = insert y L := by
  set P : Set X := flatHull (insert x L)
  set Q : Set X := flatHull (insert y L)
  have hyx : y ≠ x := fun h => hxQ (h ▸ subset_flatHull _ (Or.inl rfl))
  have hLP : L ⊆ P := Subset.trans (subset_insert x L) (subset_flatHull _)
  have hxP : x ∈ P := subset_flatHull _ (Or.inl rfl)
  have hQP : Q ⊆ P := flatHull_minimal (isFlat_flatHull _) (insert_subset hyP hLP)
  have hPne : P ≠ insert x L := fun h => by
    have : y ∈ insert x L := h ▸ hyP
    exact this.elim hyx hyL
  rcases h4 L hL x hxL hPne with ⟨Λ, hΛ, huniq⟩
  have hsub_Λ : Q \ L ⊆ Λ := by
    intro q ⟨hqQ, hqL⟩
    have hxq : x ≠ q := fun h => hxQ (h ▸ hqQ)
    have hdisj : line x q ∩ L = ∅ := by
      ext c
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hcxq, hcL⟩
      have hcq : c ≠ q := fun h => hqL (h ▸ hcL)
      have hx_cq : x ∈ line c q := mem_line_left_of_mem' hcxq hcq
      exact hxQ (isFlat_flatHull _ c (subset_flatHull _ (Or.inr hcL)) q hqQ hx_cq)
    have hline_eq : line x q = Λ :=
      huniq (line x q) ⟨⟨x, q, hxq, rfl⟩, refl_left x q, fun _ hw =>
        ⟨isFlat_flatHull _ x hxP q (hQP hqQ) hw, not_mem_of_inter_eq_empty hdisj hw⟩⟩
    exact hline_eq ▸ refl_right x q
  apply Subset.antisymm _ (subset_flatHull _)
  intro q hqQ
  by_cases hqL : q ∈ L
  · exact Or.inr hqL
  · by_cases hqy : q = y
    · exact Or.inl hqy
    · exfalso
      have hqΛ : q ∈ Λ := hsub_Λ ⟨hqQ, hqL⟩
      have hyΛ : y ∈ Λ := hsub_Λ ⟨subset_flatHull _ (Or.inl rfl), hyL⟩
      have hline_eq : line q y = Λ := hΛ.1.line_eq hqΛ hyΛ hqy
      exact hxQ (isFlat_flatHull _ q hqQ y (subset_flatHull _ (Or.inl rfl))
        (hline_eq.symm ▸ hΛ.2.1))

/-- Helper 2 for `(4) → (1)` in Theorem 3.7.1:
    Condition `(4)` implies the 3-Exchange Property (and hence 3-rankedness). -/
lemma hasKExchange_three_of_cond4
    (h4 : ∀ L : Set X, IsLine L → ∀ p ∉ L, flatHull (insert p L) ≠ insert p L →
      ∃! Λ : Set X, IsLine Λ ∧ p ∈ Λ ∧ Λ ⊆ flatHull (insert p L) \ L) :
    HasKExchange X 3 := by
  have hpar_eq : ∀ {F Λ₁ Λ₂ : Set X} {q : X}, IsLine F → q ∉ F →
      flatHull (insert q F) ≠ insert q F →
      Λ₁ ∈ parallelLines (flatHull (insert q F)) F q →
      Λ₂ ∈ parallelLines (flatHull (insert q F)) F q → Λ₁ = Λ₂ :=
    fun hF hqF hne h1 h2 => by
      rcases h4 _ hF _ hqF hne with ⟨_, _, huniq⟩
      exact (huniq _ h1).trans (huniq _ h2).symm
  intro A hA x y hy hyA
  by_cases hA2 : #A < 2
  · exact hasKExchange_two A hA2 x y hy hyA
  · push Not at hA2
    rcases exists_pair_eq_of_two_le_mk_lt_three hA2 hA with ⟨u₁, u₂, hu₁₂, rfl⟩
    set L : Set X := line u₁ u₂
    have hL : IsLine L := ⟨u₁, u₂, hu₁₂, rfl⟩
    rw [flatHull_pair] at hyA
    rw [← flatHull_insert_flatHull, flatHull_pair] at hy ⊢
    have hxL : x ∉ L := fun hxL =>
      hyA (flatHull_minimal (isFlat_of_isLine hL) (insert_subset hxL Subset.rfl) hy)
    by_contra hxQ
    set P : Set X := flatHull (insert x L)
    have hLP : L ⊆ P := Subset.trans (subset_insert x L) (subset_flatHull _)
    have hQ : flatHull (insert y L) = insert y L :=
      flatHull_insert_eq_insert_of_cond4 h4 hL hxL hy hyA hxQ
    have hline_par : ∀ {F : Set X} {u v : X}, flatHull (insert u F) = P →
        u ∈ P → v ∈ P → u ≠ v → line u v ∩ F = ∅ →
        line u v ∈ parallelLines (flatHull (insert u F)) F u :=
      fun {F u v} hEq huP hvP huv hdisj =>
        ⟨⟨u, v, huv, rfl⟩, refl_left u v, fun _ hw =>
          ⟨hEq.symm ▸ isFlat_flatHull _ u huP v hvP hw, not_mem_of_inter_eq_empty hdisj hw⟩⟩
    have hline_cy : ∀ {F : Set X}, IsLine F → ∀ {q : X}, q ∉ F →
        flatHull (insert q F) = insert q F → ∀ c ∈ F, line c q = {c, q} := by
      intro F hF q hqF hFq c hcF
      apply Subset.antisymm _ (pair_subset_line c q)
      intro w hw
      have hwQ : w ∈ insert q F := hFq ▸ isFlat_flatHull _ c
        (subset_flatHull _ (Or.inr hcF)) q (subset_flatHull _ (Or.inl rfl)) hw
      rcases hwQ with rfl | hwF
      · exact Or.inr rfl
      · by_cases hwc : w = c
        · exact Or.inl hwc
        · exact (hqF (isFlat_of_isLine hF c hcF w hwF
            (mem_line_right_of_mem hw (Ne.symm hwc)))).elim
    have hyx : y ≠ x := fun h => hxQ (h ▸ subset_flatHull _ (Or.inl rfl))
    have hnot_flat : ¬ IsFlat (P \ {y}) := fun hflat =>
      (flatHull_minimal hflat (insert_subset ⟨subset_flatHull _ (Or.inl rfl), hyx.symm⟩
        fun _ hw => ⟨hLP hw, fun h => hyA (h ▸ hw)⟩) hy).2 rfl
    unfold IsFlat at hnot_flat; push Not at hnot_flat
    rcases hnot_flat with ⟨p₁, ⟨hp₁P, hp₁y⟩, p₂, ⟨hp₂P, hp₂y⟩, hnot_sub⟩
    rw [Set.not_subset] at hnot_sub
    rcases hnot_sub with ⟨z, hzp₁₂, hz_not⟩
    have hzy : z = y := by_contra fun hne => hz_not ⟨isFlat_flatHull _ p₁ hp₁P p₂ hp₂P hzp₁₂, hne⟩
    subst hzy
    have hp₁₂ : p₁ ≠ p₂ := by
      rintro rfl; rw [line_self] at hzp₁₂; exact hp₁y (mem_singleton_iff.mp hzp₁₂).symm
    have hp_not_L : ∀ {u v : X}, u ≠ v → u ≠ z → v ≠ z → z ∈ line u v → u ∉ L :=
      fun {u v} huv huz hvz hzv huL => by
        have hv_in : v ∈ ({u, z} : Set X) := by
          rw [← hline_cy hL hyA hQ u huL, line_eq_of_mem (refl_left u v) hzv huz]
          exact refl_right u v
        exact hv_in.elim huv.symm hvz
    have hp₁L : p₁ ∉ L := hp_not_L hp₁₂ hp₁y hp₂y hzp₁₂
    have hp₂L : p₂ ∉ L := hp_not_L hp₁₂.symm hp₂y hp₁y (line_comm p₁ p₂ ▸ hzp₁₂)
    set M : Set X := line p₁ p₂
    have hM : IsLine M := ⟨p₁, p₂, hp₁₂, rfl⟩
    have hzM : z ∈ M := hzp₁₂
    have hMP : M ⊆ P := isFlat_flatHull _ p₁ hp₁P p₂ hp₂P
    have hML : Disjoint M L := by
      rw [Set.disjoint_left]
      intro c hcM hcL
      have hline : line c z = M := line_eq_of_mem hcM hzM (fun h => hyA (h ▸ hcL))
      have hp₁_in : p₁ ∈ ({c, z} : Set X) := hline_cy hL hyA hQ c hcL ▸ hline ▸ refl_left p₁ p₂
      rcases hp₁_in with rfl | rfl
      · exact hp₁L hcL
      · exact hp₁y rfl
    have hx'_ex : ∃ x' ∈ P, x' ∉ L ∧ x' ∉ M ∧ flatHull (insert x' L) = P := by
      by_cases hxM : x ∈ M
      · have hw_ex : ∃ c ∈ L, line c x ≠ {c, x} := by
          by_contra hall; push Not at hall
          have hP_ins : P = insert x L :=
            flatHull_eq_self (isFlat_insert_of_line_eq_pair (isFlat_of_isLine hL) hall)
          exact (hP_ins ▸ hy).elim hyx hyA
        rcases hw_ex with ⟨c, hcL, hne_cx⟩
        rcases exists_third_point_of_line_ne_pair hne_cx with ⟨w, hwcx, hwc, hwx⟩
        have hwL : w ∉ L := fun hwL =>
          hxL (isFlat_of_isLine hL c hcL w hwL (mem_line_right_of_mem hwcx hwc.symm))
        have hwP : w ∈ P :=
          isFlat_flatHull _ c (hLP hcL) x (subset_flatHull _ (Or.inl rfl)) hwcx
        have hwM : w ∉ M := fun hwM =>
          Set.disjoint_left.mp hML (isFlat_of_isLine hM w hwM x hxM
            (mem_line_left_of_mem' (line_comm c x ▸ hwcx) hwx)) hcL
        have hPw : flatHull (insert w L) = P := Subset.antisymm
          (flatHull_minimal (isFlat_flatHull _) (insert_subset hwP hLP))
          (flatHull_minimal (isFlat_flatHull _)
            (insert_subset (isFlat_flatHull _ c (subset_flatHull _ (Or.inr hcL))
              w (subset_flatHull _ (Or.inl rfl)) (mem_line_right_of_mem hwcx hwc.symm))
              (Subset.trans (subset_insert w L) (subset_flatHull _))))
        exact ⟨w, hwP, hwL, hwM, hPw⟩
      · exact ⟨x, subset_flatHull _ (Or.inl rfl), hxL, hxM, rfl⟩
    rcases hx'_ex with ⟨x', hx'P, hx'L, hx'M, hPx'⟩
    have hx'z : x' ≠ z := fun h => hx'M (h ▸ hzM)
    have hPne_x' : flatHull (insert x' L) ≠ insert x' L := fun h =>
      (h ▸ hPx'.symm ▸ hy).elim hx'z.symm hyA
    have hx'z_disj : line x' z ∩ L = ∅ := by
      ext c; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hcx'z, hcL⟩
      have hx'_cz : x' ∈ ({c, z} : Set X) := by
        rw [← hline_cy hL hyA hQ c hcL,
          line_eq_of_mem hcx'z (refl_right x' z) (fun h => hyA (h ▸ hcL))]
        exact refl_left x' z
      rcases hx'_cz with rfl | rfl
      · exact hx'L hcL
      · exact hx'z rfl
    have hx'z_mem := hline_par hPx' hx'P hy hx'z hx'z_disj
    have hxm_inter : ∀ m ∈ M, m ≠ z → (line x' m ∩ L).Nonempty := by
      intro m hmM hmz
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have heq : line x' m = line x' z := hpar_eq hL hx'L hPne_x'
        (hline_par hPx' hx'P (hMP hmM) (fun h => hx'M (h ▸ hmM)) hempty) hx'z_mem
      exact hx'M (isFlat_of_isLine hM z hzM m hmM
        (mem_line_left_of_mem (heq ▸ refl_right x' m) hmz.symm))
    rcases hxm_inter p₁ (refl_left p₁ p₂) hp₁y with ⟨a₁, ha₁_x'p₁, ha₁L⟩
    rcases hxm_inter p₂ (refl_right p₁ p₂) hp₂y with ⟨a₂, ha₂_x'p₂, ha₂L⟩
    have ha₁x' : a₁ ≠ x' := fun h => hx'L (h ▸ ha₁L)
    have ha₁₂ : a₁ ≠ a₂ := by
      rintro rfl
      have hM_eq : M = line x' a₁ := line_eq_of_mem
        (mem_line_right_of_mem ha₁_x'p₁ ha₁x'.symm)
        (mem_line_right_of_mem ha₂_x'p₂ ha₁x'.symm) hp₁₂
      exact Set.disjoint_left.mp hML (hM_eq ▸ refl_right x' a₁) ha₁L
    have hPx'M : flatHull (insert x' M) = P := Subset.antisymm
      (flatHull_minimal (isFlat_flatHull _) (insert_subset hx'P hMP))
      (hPx' ▸ flatHull_minimal (isFlat_flatHull _)
        (insert_subset (subset_flatHull _ (Or.inl rfl)) <|
          (hL.line_eq ha₁L ha₂L ha₁₂).symm ▸ isFlat_flatHull _
            a₁ (isFlat_flatHull _ x' (subset_flatHull _ (Or.inl rfl)) p₁
              (subset_flatHull _ (Or.inr (refl_left p₁ p₂))) ha₁_x'p₁)
            a₂ (isFlat_flatHull _ x' (subset_flatHull _ (Or.inl rfl)) p₂
              (subset_flatHull _ (Or.inr (refl_right p₁ p₂))) ha₂_x'p₂)))
    have hPne_M : flatHull (insert x' M) ≠ insert x' M := fun h =>
      (h ▸ hPx'M.symm ▸ hLP ha₁L).elim ha₁x' (fun ha₁M => Set.disjoint_left.mp hML ha₁M ha₁L)
    rcases h4 M hM x' hx'M hPne_M with ⟨Λ, ⟨hΛ, hx'Λ, hΛsub⟩, _⟩
    have hΛL_ne : (Λ ∩ L).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hΛ_mem : Λ ∈ parallelLines (flatHull (insert x' L)) L x' :=
        ⟨hΛ, hx'Λ, fun _ hw =>
          ⟨hPx'.symm ▸ hPx'M ▸ (hΛsub hw).1, not_mem_of_inter_eq_empty hempty hw⟩⟩
      exact (hΛsub (hpar_eq hL hx'L hPne_x' hΛ_mem hx'z_mem ▸ refl_right x' z)).2 hzM
    rcases hΛL_ne with ⟨a, haΛ, haL⟩
    have hax' : a ≠ x' := fun h => hx'L (h ▸ haL)
    have hΛ_eq : Λ = line a x' := (hΛ.line_eq haΛ hx'Λ hax').symm
    have haM : a ∉ M := fun haM => Set.disjoint_left.mp hML haM haL
    have ha_ne_a₂ : a ≠ a₂ := by
      rintro rfl
      exact (hΛsub (hΛ_eq ▸ line_comm x' a ▸ mem_line_right_of_mem ha₂_x'p₂ hax'.symm)).2
        (refl_right p₁ p₂)
    by_cases hx'_in : x' ∈ flatHull (insert a M)
    · have hPaM : flatHull (insert a M) = P := Subset.antisymm
        (flatHull_minimal (isFlat_flatHull _) (insert_subset (hLP haL) hMP))
        (hPx'M ▸ flatHull_minimal (isFlat_flatHull _)
          (insert_subset hx'_in (Subset.trans (subset_insert a M) (subset_flatHull _))))
      have hPne_aM : flatHull (insert a M) ≠ insert a M := fun h =>
        (h ▸ hPaM.symm ▸ hx'P).elim hax'.symm hx'M
      have hL_mem : L ∈ parallelLines (flatHull (insert a M)) M a :=
        ⟨hL, haL, fun _ hw => ⟨hPaM.symm ▸ hLP hw, fun hwM => Set.disjoint_left.mp hML hwM hw⟩⟩
      have hΛ_mem : Λ ∈ parallelLines (flatHull (insert a M)) M a :=
        ⟨hΛ, haΛ, fun _ hw => ⟨hPaM.symm ▸ hPx'M ▸ (hΛsub hw).1, (hΛsub hw).2⟩⟩
      exact hx'L (hpar_eq hM haM hPne_aM hL_mem hΛ_mem ▸ hx'Λ)
    · have h_aM : flatHull (insert a M) = insert a M :=
        flatHull_insert_eq_insert_of_cond4 h4 hM hx'M (hPx'M.symm ▸ hLP haL) haM hx'_in
      have hap₂ : a ≠ p₂ := fun h => haM (h ▸ refl_right p₁ p₂)
      set K : Set X := line a p₂
      have hK : IsLine K := ⟨a, p₂, hap₂, rfl⟩
      have hK_eq : K = {a, p₂} := by
        change line a p₂ = {a, p₂}
        rw [line_comm, hline_cy hM haM h_aM p₂ (refl_right p₁ p₂), Set.pair_comm]
      have ha₂p₂ : a₂ ≠ p₂ := fun h => Set.disjoint_left.mp hML (h ▸ refl_right p₁ p₂) ha₂L
      have ha₂K : a₂ ∉ K := hK_eq ▸ fun h => h.elim ha_ne_a₂.symm ha₂p₂
      have hPa₂K : flatHull (insert a₂ K) = P := Subset.antisymm
        (flatHull_minimal (isFlat_flatHull _) (insert_subset (hLP ha₂L)
          (isFlat_flatHull _ a (hLP haL) p₂ (hMP (refl_right p₁ p₂)))))
        (hPx' ▸ flatHull_minimal (isFlat_flatHull _)
          (insert_subset
            (isFlat_flatHull _ a₂ (subset_flatHull _ (Or.inl rfl))
              p₂ (subset_flatHull _ (Or.inr (refl_right a p₂)))
              (mem_line_left_of_mem' ha₂_x'p₂ ha₂p₂))
            ((hL.line_eq haL ha₂L ha_ne_a₂).symm ▸
              isFlat_flatHull _ a (subset_flatHull _ (Or.inr (refl_left a p₂)))
                a₂ (subset_flatHull _ (Or.inl rfl)))))
      have hPne_a₂K : flatHull (insert a₂ K) ≠ insert a₂ K := fun h => by
        rcases (h ▸ hPa₂K.symm ▸ hx'P : x' ∈ insert a₂ K) with rfl | hx'K
        · exact hx'L ha₂L
        · exact (hK_eq ▸ hx'K).elim (fun h' => hx'L (h' ▸ haL))
            (fun h' => hx'M (h' ▸ refl_right p₁ p₂))
      have ha₂z : a₂ ≠ z := fun h => hyA (h ▸ ha₂L)
      have ha₂p₁ : a₂ ≠ p₁ := fun h => Set.disjoint_left.mp hML (h ▸ refl_left p₁ p₂) ha₂L
      have hline1 : line a₂ z ∈ parallelLines (flatHull (insert a₂ K)) K a₂ := by
        refine ⟨⟨a₂, z, ha₂z, rfl⟩, refl_left a₂ z, fun w hw => ?_⟩
        rw [hline_cy hL hyA hQ a₂ ha₂L] at hw
        refine ⟨hPa₂K.symm ▸ hw.elim (fun h => h ▸ hLP ha₂L) (fun h => h ▸ hy), fun hwK => ?_⟩
        rw [hK_eq] at hwK
        rcases hw with rfl | rfl
        · exact hwK.elim ha_ne_a₂.symm ha₂p₂
        · exact hwK.elim (fun h => hyA (h ▸ haL)) (fun h => hp₂y h.symm)
      have hline2 : line a₂ p₁ ∈ parallelLines (flatHull (insert a₂ K)) K a₂ := by
        refine ⟨⟨a₂, p₁, ha₂p₁, rfl⟩, refl_left a₂ p₁, fun w hw =>
          ⟨hPa₂K.symm ▸ isFlat_flatHull _ a₂ (hLP ha₂L) p₁ hp₁P hw, fun hwK => ?_⟩⟩
        rw [hK_eq] at hwK
        rcases hwK with hwa | hwp₂
        · rw [hwa] at hw
          exact hp₁L (isFlat_of_isLine hL a haL a₂ ha₂L
            (line_comm a₂ a ▸ mem_line_right_of_mem hw ha_ne_a₂.symm))
        · rw [hwp₂] at hw
          exact Set.disjoint_left.mp hML (mem_line_left_of_mem hw hp₁₂) ha₂L
      have hp₁_in : p₁ ∈ ({a₂, z} : Set X) :=
        hline_cy hL hyA hQ a₂ ha₂L ▸ hpar_eq hK ha₂K hPne_a₂K hline1 hline2 ▸ refl_right a₂ p₁
      exact hp₁_in.elim ha₂p₁.symm hp₁y

/-! ### Theorem 3.7.1 & Theorem 3.7.2 -/

/-- Theorem 3.7.1: Characterization of affine 3-regular liners.
    For a liner `X`, the following conditions are equivalent:
    (1) `X` is affine and 3-proregular;
    (2) `X` is affine and 3-regular;
    (3) for every line `L`, `o ∈ L`, `y ∉ L`, and `z ∈ flatHull (insert y L) \ L`,
        there exists a unique `u ∈ line o y` with `line u z ∩ L = ∅`;
    (4) for every line `L` and `p ∉ L` with `flatHull (insert p L) ≠ insert p L`,
        there exists a unique line `Λ` with `p ∈ Λ ⊆ flatHull (insert p L) \ L`. -/
theorem affine_regular_tfae :
    List.TFAE
      [ IsAffine X ∧ IsKProregular X 3
      , IsAffine X ∧ IsKRegular X 3
      , ∀ L : Set X, IsLine L → ∀ o ∈ L, ∀ y ∉ L, ∀ z ∈ flatHull (insert y L) \ L,
          ∃! u : X, u ∈ line o y ∧ line u z ∩ L = ∅
      , ∀ L : Set X, IsLine L → ∀ p ∉ L, flatHull (insert p L) ≠ insert p L →
          ∃! Λ : Set X, IsLine Λ ∧ p ∈ Λ ∧ Λ ⊆ flatHull (insert p L) \ L ] := by
  have h12 : IsAffine X ∧ IsKProregular X 3 → IsAffine X ∧ IsKRegular X 3 := by
    rintro ⟨hAff, h3Pro⟩
    refine ⟨hAff, ?_⟩
    by_cases h3long : IsLong X 3
    · exact (isKRegular_iff_isKProregular_of_isLong_three h3long 3).mpr h3Pro
    · have hline_pair :=
        line_eq_pair_of_isKBalanced_two_of_not_isLong_three
          (isKBalanced_two_of_isAffine hAff) h3long
      have hSR : IsStronglyRegular X := by
        intro A _ ⟨a₀, ha₀⟩ b _
        rw [flatHull_eq_self (isFlat_of_forall_line_eq_pair hline_pair (insert b A))]
        ext z
        simp only [mem_insert_iff, mem_lineUnion, mem_singleton_iff]
        constructor
        · rintro (rfl | hzA)
          · exact ⟨a₀, ha₀, z, rfl, refl_right a₀ z⟩
          · exact ⟨z, hzA, b, rfl, refl_left z b⟩
        · rintro ⟨a, haA, y, hy, hzab⟩
          rw [hy, hline_pair a b] at hzab
          rcases hzab with rfl | rfl
          · exact Or.inr haA
          · exact Or.inl rfl
      exact isRegular_iff_forall_isKRegular.mp (isRegular_of_isStronglyRegular hSR) 3
  have h23 : IsAffine X ∧ IsKRegular X 3 →
      ∀ L : Set X, IsLine L → ∀ o ∈ L, ∀ y ∉ L, ∀ z ∈ flatHull (insert y L) \ L,
        ∃! u : X, u ∈ line o y ∧ line u z ∩ L = ∅ := by
    rintro ⟨hAff, h3Reg⟩ L hL o ho y hyL z ⟨hz, hzL⟩
    have h23_p : (IsProaffine X ∧ IsKProregular X 3) ↔
        (∀ L : Set X, IsLine L → ∀ o ∈ L, ∀ x ∉ L, ∀ y ∈ flatHull (insert x L),
          {u : X | u ∈ line o x ∧ line u y ∩ L = ∅}.Subsingleton) :=
      (proclus_tfae (X := X)).out 2 3
    have hSub : {u : X | u ∈ line o y ∧ line u z ∩ L = ∅}.Subsingleton :=
      h23_p.mp ⟨isProaffine_of_isAffine hAff, isKProregular_of_isKRegular h3Reg⟩
        L hL o ho y hyL z hz
    suffices hex : ∃ u : X, u ∈ line o y ∧ line u z ∩ L = ∅ by
      rcases hex with ⟨u, hu⟩
      exact ⟨u, hu, fun v hv => hSub hv hu⟩
    by_cases hzoy : z ∈ line o y
    · exact ⟨z, hzoy, line_self_inter_eq_empty hzL⟩
    · have hoy : o ≠ y := fun h => hyL (h ▸ ho)
      rcases hL with ⟨a, b, hab, rfl⟩
      have hcard : #({a, b} : Set X) < 3 := lt_of_le_of_lt (mk_pair_le_two a b) (by norm_num)
      have ho' : o ∈ flatHull ({a, b} : Set X) := by rwa [flatHull_pair]
      have hy' : y ∉ flatHull ({a, b} : Set X) := by rwa [flatHull_pair]
      have hz' : z ∈ flatHull (insert y ({a, b} : Set X)) := by
        rwa [← flatHull_insert_flatHull, flatHull_pair]
      rw [h3Reg ({a, b} : Set X) hcard o ho' y hy', flatHull_pair] at hz'
      rcases mem_lineUnion.mp hz' with ⟨x, hxL, v, hvoy, hzxv⟩
      have hxo : x ≠ o := by
        rintro rfl
        exact hzoy (isFlat_line x y x (refl_left x y) v hvoy hzxv)
      have hox_eq : line o x = line a b := line_eq_of_mem ho hxL hxo.symm
      have hvo : v ≠ o := by
        rintro rfl
        exact hzL (hox_eq ▸ line_comm x v ▸ hzxv)
      have hov_eq : line o v = line o y := line_eq_of_mem (refl_left o y) hvoy hvo.symm
      rcases hAff o x v z ⟨hzxv, hox_eq.symm ▸ hzL⟩ with ⟨u, huov, hiff⟩
      exact ⟨u, hov_eq ▸ huov, hox_eq ▸ (hiff u huov).mp rfl⟩
  have h34 : (∀ L : Set X, IsLine L → ∀ o ∈ L, ∀ y ∉ L, ∀ z ∈ flatHull (insert y L) \ L,
        ∃! u : X, u ∈ line o y ∧ line u z ∩ L = ∅) →
      ∀ L : Set X, IsLine L → ∀ p ∉ L, flatHull (insert p L) ≠ insert p L →
        ∃! Λ : Set X, IsLine Λ ∧ p ∈ Λ ∧ Λ ⊆ flatHull (insert p L) \ L := by
    intro h3
    have hProclus3 : ∀ L : Set X, IsLine L → ∀ o ∈ L, ∀ x ∉ L, ∀ y ∈ flatHull (insert x L),
        {u : X | u ∈ line o x ∧ line u y ∩ L = ∅}.Subsingleton := by
      intro L hL o ho x hxL y hy
      by_cases hyL : y ∈ L
      · exact fun u₁ ⟨_, hu₁⟩ => (not_mem_of_inter_eq_empty hu₁ (refl_right u₁ y) hyL).elim
      · rcases h3 L hL o ho x hxL y ⟨hy, hyL⟩ with ⟨u₀, _, huniq⟩
        intro u₁ hu₁ u₂ hu₂
        exact (huniq u₁ hu₁).trans (huniq u₂ hu₂).symm
    have hProclus : IsProclus X := ((proclus_tfae (X := X)).out 1 3).mpr hProclus3
    intro L hL p hpL hne
    have hP : IsPlane (flatHull (insert p L)) := isPlane_flatHull_insert hL hpL
    have hLP : L ⊆ flatHull (insert p L) := Subset.trans (subset_insert p L) (subset_flatHull _)
    have hpP : p ∈ flatHull (insert p L) := subset_flatHull _ (Or.inl rfl)
    suffices hex : ∃ Λ : Set X, IsLine Λ ∧ p ∈ Λ ∧ Λ ⊆ flatHull (insert p L) \ L by
      rcases hex with ⟨Λ, hΛ⟩
      exact ⟨Λ, hΛ, fun Λ' hΛ' => hProclus _ L hP hL hLP p ⟨hpP, hpL⟩ hΛ' hΛ⟩
    rcases Set.sdiff_nonempty.mpr (fun h => hne (Subset.antisymm h (subset_flatHull _))) with
      ⟨z, hzP, hz_not⟩
    have hzp : z ≠ p := fun h => hz_not (Or.inl h)
    have hzL : z ∉ L := fun h => hz_not (Or.inr h)
    by_cases hdisj : line z p ∩ L = ∅
    · exact ⟨line z p, line_mem_parallelLines hP hzP hpP hzp hdisj⟩
    · have hinter : (line z p ∩ L).Nonempty := Set.nonempty_iff_ne_empty.mpr hdisj
      rcases hinter with ⟨x, hxzp, hxL⟩
      rcases hL.exists_ne x with ⟨o, hoL, hox⟩
      have hzx : z ≠ x := fun h => hzL (h ▸ hxL)
      have hzx_eq : line z x = line z p := line_eq_of_mem (refl_left z p) hxzp hzx
      have hp_zx : p ∈ line z x := hzx_eq.symm ▸ refl_right z p
      have hp_hull : p ∈ flatHull (insert z L) :=
        isFlat_flatHull _ z (subset_flatHull _ (Or.inl rfl))
          x (subset_flatHull _ (Or.inr hxL)) hp_zx
      rcases h3 L hL o hoL z hzL p ⟨hp_hull, hpL⟩ with ⟨u, ⟨huoz, hudisj⟩, _⟩
      have hup : u ≠ p := by
        rintro rfl
        have h1 : line z u = line o z := line_eq_of_mem (refl_right o z) huoz hzp
        have h2 : line o x = line z x := by
          have ho_zx : o ∈ line z x := hzx_eq ▸ h1.symm ▸ refl_left o z
          exact line_eq_of_mem ho_zx (refl_right z x) hox
        have hz_ox : z ∈ line o x := h2 ▸ refl_left z x
        exact hzL (isFlat_of_isLine hL o hoL x hxL hz_ox)
      exact ⟨line u p, line_mem_parallelLines hP
        (isFlat_flatHull _ o (hLP hoL) z hzP huoz) hpP hup hudisj⟩
  have h41 : (∀ L : Set X, IsLine L → ∀ p ∉ L, flatHull (insert p L) ≠ insert p L →
        ∃! Λ : Set X, IsLine Λ ∧ p ∈ Λ ∧ Λ ⊆ flatHull (insert p L) \ L) →
      IsAffine X ∧ IsKProregular X 3 := by
    intro h4
    have h3rk : IsKRanked X 3 :=
      (isKRanked_iff_hasKExchange 3).mpr (hasKExchange_three_of_cond4 h4)
    have hProclus3 : ∀ L : Set X, IsLine L → ∀ o ∈ L, ∀ x ∉ L, ∀ y ∈ flatHull (insert x L),
        {u : X | u ∈ line o x ∧ line u y ∩ L = ∅}.Subsingleton := by
      intro L hL o ho x hxL y hy u₁ ⟨hu₁ox, hu₁disj⟩ u₂ ⟨hu₂ox, hu₂disj⟩
      by_cases hyL : y ∈ L
      · exact (not_mem_of_inter_eq_empty hu₁disj (refl_right u₁ y) hyL).elim
      · by_contra hu₁₂
        have hu₁o : u₁ ≠ o := fun h => not_mem_of_inter_eq_empty hu₁disj (h ▸ refl_left u₁ y) ho
        have hu₁y : u₁ ≠ y := fun h =>
          not_mem_of_inter_eq_empty hu₂disj
            (line_eq_of_mem hu₂ox (h ▸ hu₁ox) (Ne.symm (h ▸ hu₁₂)) ▸ refl_left o x) ho
        have hu₂y : u₂ ≠ y := fun h =>
          not_mem_of_inter_eq_empty hu₁disj
            (line_eq_of_mem hu₁ox (h ▸ hu₂ox) (h ▸ hu₁₂) ▸ refl_left o x) ho
        have hPeq : flatHull (insert x L) = flatHull (insert y L) :=
          plane_eq_flatHull_insert_of_isKRanked_three h3rk (isPlane_flatHull_insert hL hxL) hL
            (Subset.trans (subset_insert x L) (subset_flatHull _)) hy hyL
        have hu₁P : u₁ ∈ flatHull (insert y L) := by
          rw [← hPeq]
          exact isFlat_flatHull _ o (subset_flatHull _ (Or.inr ho))
            x (subset_flatHull _ (Or.inl rfl)) hu₁ox
        have hu₂P : u₂ ∈ flatHull (insert y L) := by
          rw [← hPeq]
          exact isFlat_flatHull _ o (subset_flatHull _ (Or.inr ho))
            x (subset_flatHull _ (Or.inl rfl)) hu₂ox
        have hu₁L : u₁ ∉ L := fun hu₁L => not_mem_of_inter_eq_empty hu₁disj (refl_left u₁ y) hu₁L
        have hPne : flatHull (insert y L) ≠ insert y L := fun h =>
          (h ▸ hu₁P).elim hu₁y hu₁L
        have hPy := isPlane_flatHull_insert hL hyL
        have hΛ₁ := line_mem_parallelLines hPy hu₁P (subset_flatHull _ (Or.inl rfl)) hu₁y hu₁disj
        have hΛ₂ := line_mem_parallelLines hPy hu₂P (subset_flatHull _ (Or.inl rfl)) hu₂y hu₂disj
        rcases h4 L hL y hyL hPne with ⟨_, _, huniq⟩
        have heq : line u₁ y = line u₂ y := (huniq _ hΛ₁).trans (huniq _ hΛ₂).symm
        have hu₂_u₁y : u₂ ∈ line u₁ y := heq ▸ refl_left u₂ y
        have h1 : line u₁ u₂ = line u₁ y := line_eq_of_mem (refl_left u₁ y) hu₂_u₁y hu₁₂
        have h2 : line u₁ u₂ = line o x := line_eq_of_mem hu₁ox hu₂ox hu₁₂
        exact not_mem_of_inter_eq_empty hu₁disj (h1 ▸ h2.symm ▸ refl_left o x) ho
    have hProclus : IsProclus X := ((proclus_tfae (X := X)).out 1 3).mpr hProclus3
    rcases ((proclus_tfae (X := X)).out 2 3).mpr hProclus3 with ⟨hProaff, h3Pro⟩
    exact ⟨isAffine_of_isProaffine_and_isHyperaffine hProaff
      (isHyperaffine_of_isProclus_and_exists_parallel hProclus fun hL hpL hne =>
        (h4 _ hL _ hpL hne).exists), h3Pro⟩
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 4 := h34
  tfae_have 4 → 1 := h41
  tfae_finish

/-- Theorem 3.7.2: For a liner `X` of cardinality `2 < #X`, the following are equivalent:
    (1) `X` is Playfair;
    (2) `X` is affine, 3-regular, and 3-long;
    (3) for every line `L` and point `x ∉ L`, there exists a unique line `Λ`
        such that `x ∈ Λ ⊆ flatHull (insert x L) \ L`. -/
theorem playfair_tfae (hcard : (2 : Cardinal.{u}) < #X) :
    List.TFAE
      [ IsPlayfair X
      , IsAffine X ∧ IsKRegular X 3 ∧ IsLong X 3
      , ∀ L : Set X, IsLine L → ∀ x ∉ L,
          ∃! Λ : Set X, IsLine Λ ∧ x ∈ Λ ∧ Λ ⊆ flatHull (insert x L) \ L ] := by
  have h12 : IsPlayfair X → IsAffine X ∧ IsKRegular X 3 ∧ IsLong X 3 := by
    intro hPlay
    have hProclus : IsProclus X := isProclus_of_isPlayfair hPlay
    have hPro_12 : IsProclus X ↔ IsProaffine X ∧ IsKProregular X 3 :=
      (proclus_tfae (X := X)).out 1 2
    have h3Pro : IsKProregular X 3 := (hPro_12.mp hProclus).2
    have hAff : IsAffine X :=
      isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPlay)
    have hAff_12 : (IsAffine X ∧ IsKProregular X 3) ↔ (IsAffine X ∧ IsKRegular X 3) :=
      (affine_regular_tfae (X := X)).out 1 2
    have h3Reg : IsKRegular X 3 := (hAff_12.mp ⟨hAff, h3Pro⟩).2
    refine ⟨hAff, h3Reg, ?_⟩
    by_contra hnot3
    have hline_pair :=
      line_eq_pair_of_isKBalanced_two_of_not_isLong_three (isKBalanced_two_of_isAffine hAff) hnot3
    have hcard_univ : (2 : Cardinal.{u}) < #(Set.univ : Set X) := by rwa [Cardinal.mk_univ]
    rcases exists_pair_ne_of_two_le_mk (le_of_lt hcard_univ) with ⟨a, _, b, _, hab⟩
    rcases exists_third_ne_of_two_lt_mk hcard_univ a b with ⟨c, _, hca, hcb⟩
    have hL : IsLine (line a b) := ⟨a, b, hab, rfl⟩
    have hcL : c ∉ line a b := by
      rw [hline_pair a b]
      exact fun h => h.elim hca hcb
    have hP : IsPlane (insert c (line a b)) := by
      have := isPlane_flatHull_insert hL hcL
      rwa [flatHull_eq_self (isFlat_of_forall_line_eq_pair hline_pair _)] at this
    rcases hPlay (insert c (line a b)) (line a b) hP hL (subset_insert c (line a b))
      c ⟨Or.inl rfl, hcL⟩ with ⟨Λ, ⟨⟨u, v, huv, rfl⟩, _, hΛsub⟩, _⟩
    have hu_c : u = c := by
      rcases (hΛsub (refl_left u v)).1 with rfl | huL
      · rfl
      · exact ((hΛsub (refl_left u v)).2 huL).elim
    have hv_c : v = c := by
      rcases (hΛsub (refl_right u v)).1 with rfl | hvL
      · rfl
      · exact ((hΛsub (refl_right u v)).2 hvL).elim
    exact huv (hu_c.trans hv_c.symm)
  have h23 : IsAffine X ∧ IsKRegular X 3 ∧ IsLong X 3 →
      ∀ L : Set X, IsLine L → ∀ x ∉ L,
        ∃! Λ : Set X, IsLine Λ ∧ x ∈ Λ ∧ Λ ⊆ flatHull (insert x L) \ L := by
    rintro ⟨hAff, h3Reg, h3long⟩ L hL x hxL
    have hAff_24 : (IsAffine X ∧ IsKRegular X 3) ↔
        (∀ L : Set X, IsLine L → ∀ p ∉ L, flatHull (insert p L) ≠ insert p L →
          ∃! Λ : Set X, IsLine Λ ∧ p ∈ Λ ∧ Λ ⊆ flatHull (insert p L) \ L) :=
      (affine_regular_tfae (X := X)).out 2 4
    apply hAff_24.mp ⟨hAff, h3Reg⟩ L hL x hxL
    rcases hL with ⟨o, o', hoo', rfl⟩
    have hoL : o ∈ line o o' := refl_left o o'
    have hox : o ≠ x := fun h => hxL (h ▸ hoL)
    rcases h3long.exists_third_point hox with ⟨y, hyox, hyo, hyx⟩
    have hyP : y ∈ flatHull (insert x (line o o')) :=
      isFlat_flatHull _ o (subset_flatHull _ (Or.inr hoL)) x (subset_flatHull _ (Or.inl rfl)) hyox
    have hyL : y ∉ line o o' := fun hyL => by
      have hline : line o y = line o x := line_eq_of_mem (refl_left o x) hyox hyo.symm
      exact hxL (isFlat_of_isLine ⟨o, o', hoo', rfl⟩ o hoL y hyL (hline.symm ▸ refl_right o x))
    intro heq
    exact (heq ▸ hyP).elim hyx hyL
  have h31 : (∀ L : Set X, IsLine L → ∀ x ∉ L,
        ∃! Λ : Set X, IsLine Λ ∧ x ∈ Λ ∧ Λ ⊆ flatHull (insert x L) \ L) →
      IsPlayfair X := by
    intro h3
    have hAff_14 : (IsAffine X ∧ IsKProregular X 3) ↔
        (∀ L : Set X, IsLine L → ∀ p ∉ L, flatHull (insert p L) ≠ insert p L →
          ∃! Λ : Set X, IsLine Λ ∧ p ∈ Λ ∧ Λ ⊆ flatHull (insert p L) \ L) :=
      (affine_regular_tfae (X := X)).out 1 4
    rcases hAff_14.mpr (fun L hL p hpL _ => h3 L hL p hpL) with ⟨hAff, h3Pro⟩
    have hPro_12 : IsProclus X ↔ IsProaffine X ∧ IsKProregular X 3 :=
      (proclus_tfae (X := X)).out 1 2
    have hProclus : IsProclus X := hPro_12.mpr ⟨isProaffine_of_isAffine hAff, h3Pro⟩
    intro P L hP hL hLP x ⟨hxP, hxL⟩
    rcases h3 L hL x hxL with ⟨Λ, ⟨hΛ, hxΛ, hΛsub⟩, _⟩
    have hsubP : flatHull (insert x L) ⊆ P :=
      flatHull_minimal hP.1 (insert_subset hxP hLP)
    have hΛ_mem : Λ ∈ parallelLines P L x :=
      ⟨hΛ, hxΛ, fun w hw => ⟨hsubP (hΛsub hw).1, (hΛsub hw).2⟩⟩
    exact ⟨Λ, hΛ_mem, fun Λ' hΛ' => hProclus P L hP hL hLP x ⟨hxP, hxL⟩ hΛ' hΛ_mem⟩
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 1 := h31
  tfae_finish

/-! ### Corollary 3.7.3 & Exercise 3.3.20 -/

private lemma rank_eq_succ_of_dim_eq_nat {A : Set X} {d : ℕ}
    (hdim : dim A = (d : Cardinal.{u})) :
    rank A = ((d + 1 : ℕ) : Cardinal.{u}) := by
  by_cases hfin : rank A < ℵ₀
  · rcases Cardinal.lt_aleph0.mp hfin with ⟨m, hm⟩
    cases m with
    | zero =>
      have hbot : dim A = ⊥ := by simp [dim, cardPred, hm]
      rw [hbot] at hdim
      exact absurd hdim WithBot.bot_ne_coe
    | succ k =>
      rw [dim, hm, cardPred_nat_succ] at hdim
      have hkd : k = d := by exact_mod_cast WithBot.coe_injective hdim
      rw [hm, hkd]
  · push Not at hfin
    rw [dim, cardPred_of_aleph0_le hfin] at hdim
    have hEq : rank A = (d : Cardinal.{u}) := WithBot.coe_injective hdim
    exact absurd (hEq ▸ Cardinal.natCast_lt_aleph0) (not_lt_of_ge hfin)

private lemma cardinal_one_add_subOne_mul_geom_sum {μ : Cardinal.{u}} (hμ : 1 ≤ μ) (m : ℕ) :
    (1 : Cardinal.{u}) + cardSubOne μ * ∑ r ∈ Finset.range m, μ ^ r = μ ^ m := by
  have h1sub : (1 : Cardinal.{u}) + cardSubOne μ = μ := by
    rw [add_comm]; exact cardSubOne_add_one hμ
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih]
    calc μ ^ m + cardSubOne μ * μ ^ m
        = 1 * μ ^ m + cardSubOne μ * μ ^ m := by rw [one_mul]
      _ = (1 + cardSubOne μ) * μ ^ m := (add_mul _ _ _).symm
      _ = μ * μ ^ m := by rw [h1sub]
      _ = μ ^ (m + 1) := (pow_succ' μ m).symm

private lemma isKParallel_one_of_isAffine_isRegular
    (hAff : IsAffine X) (hReg : IsRegular X) (h3long : IsLong X 3) : IsKParallel X 1 := by
  have h12 : IsProclus X ↔ IsProaffine X ∧ IsKProregular X 3 := (proclus_tfae (X := X)).out 1 2
  have hProclus : IsProclus X :=
    h12.mpr ⟨isProaffine_of_isAffine hAff,
      isKProregular_of_isKRegular (isRegular_iff_forall_isKRegular.mp hReg 3)⟩
  have hBolyai : IsBolyai X :=
    isBolyai_of_isLong_three_and_isHyperaffine h3long (isHyperaffine_of_isAffine hAff)
  exact (isKParallel_iff_hypo_and_hyper 1).mpr
    ⟨isProclus_iff_isKHypoparallel_one.mp hProclus,
     isBolyai_iff_isKHyperparallel_one.mp hBolyai⟩

/-- Corollary 3.7.3: Every 3-long affine regular liner `X` of finite dimension `d ≥ 1`
    is 2-balanced and has cardinality `#X = μ ^ d` where `μ = |X|₂`. -/
theorem isKBalanced_two_and_mk_eq_pow_dim_of_isLong_three_isAffine_isRegular
    (h3long : IsLong X 3) (hAff : IsAffine X) (hReg : IsRegular X)
    {d : ℕ} (hd : 1 ≤ d) (hdim : dim (Set.univ : Set X) = (d : Cardinal.{u})) :
    ∃ μ : Cardinal.{u}, IsKBalancedWith X 2 μ ∧ #X = μ ^ d := by
  have hrank : rank (Set.univ : Set X) = ((d + 1 : ℕ) : Cardinal.{u}) :=
    rank_eq_succ_of_dim_eq_nat hdim
  have h2le : (2 : Cardinal.{u}) ≤ #(Set.univ : Set X) :=
    le_trans (by rw [hrank]; exact_mod_cast (by omega : 2 ≤ d + 1)) (rank_le_mk _)
  rcases exists_pair_ne_of_two_le_mk h2le with ⟨a, _, b, _, hab⟩
  rcases isKBalanced_two_of_isAffine hAff with ⟨μ, h2⟩
  refine ⟨μ, h2, ?_⟩
  have hμ1 : (1 : Cardinal.{u}) ≤ μ :=
    le_trans (by norm_num)
      ((isKBalancedWith_two_iff μ).mp h2 _ ⟨a, b, hab, rfl⟩ ▸ h3long _ ⟨a, b, hab, rfl⟩)
  have h1sub : (1 : Cardinal.{u}) + cardSubOne μ = μ := by
    rw [add_comm]; exact cardSubOne_add_one hμ1
  have hPar1 : IsKParallel X 1 := isKParallel_one_of_isAffine_isRegular hAff hReg h3long
  have ⟨hPro, hW⟩ := isProregular_and_isWeaklyRegular_of_isRegular hReg
  have ⟨_, hEx⟩ := isRanked_and_hasExchange_of_isProregular hPro
  have h3rk : IsKRanked X 3 :=
    (isKRanked_iff_hasKExchange 3).mpr (hasKExchange_of_hasExchange hEx 3)
  have hbal :=
    (isBalanced_of_isWeaklyRegular_isKRanked_three_isKBalanced_two_isKParallel
      hW h3rk h2 hPar1).2 (d + 1) (by omega)
      Set.univ isFlat_univ hrank
  rw [Cardinal.mk_univ, Nat.add_sub_cancel, h1sub] at hbal
  exact hbal.trans (cardinal_one_add_subOne_mul_geom_sum hμ1 d)

/-- Exercise 3.3.20: Every affine regular liner of order `n ≥ 3` and finite dimension `d`
    contains exactly `n ^ d` points. -/
theorem mk_eq_pow_dim_of_isAffine_isRegular (hAff : IsAffine X) (hReg : IsRegular X)
    {n d : ℕ} (hn : 3 ≤ n) (h2 : IsKBalancedWith X 2 (n : Cardinal.{u}))
    (hdim : dim (Set.univ : Set X) = (d : Cardinal.{u})) :
    #X = ((n ^ d : ℕ) : Cardinal.{u}) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [pow_zero, Nat.cast_one, ← Cardinal.mk_univ]
    exact isKBalancedWith_one Set.univ isFlat_univ (by simpa using rank_eq_succ_of_dim_eq_nat hdim)
  · have h3long : IsLong X 3 := fun S hS => by
      rw [(isKBalancedWith_two_iff _).mp h2 S hS]; exact_mod_cast hn
    rcases isKBalanced_two_and_mk_eq_pow_dim_of_isLong_three_isAffine_isRegular
        h3long hAff hReg hd hdim with ⟨μ, h2μ, hXμ⟩
    have hrank : rank (Set.univ : Set X) = ((d + 1 : ℕ) : Cardinal.{u}) :=
      rank_eq_succ_of_dim_eq_nat hdim
    rcases exists_pair_ne_of_two_le_mk
      (le_trans (by rw [hrank]; exact_mod_cast (by omega : 2 ≤ d + 1)) (rank_le_mk _)) with
      ⟨a, _, b, _, hab⟩
    have hμn : μ = (n : Cardinal.{u}) := (h2μ.mk_line_pair hab).symm.trans (h2.mk_line_pair hab)
    rw [hXμ, hμn, Nat.cast_pow]

/-! ### Corollary 3.7.4 & Proposition 3.7.5 -/

/-- Corollary 3.7.4: Every Playfair liner `X` is 2-balanced and 3-balanced with
    `|X|₃ = |X|₂ ^ 2`; conversely, a line-finite liner with this property is Playfair. -/
theorem isPlayfair_iff_balanced23 :
    (IsPlayfair X →
      ∃ μ : Cardinal.{u}, IsKBalancedWith X 2 μ ∧ IsKBalancedWith X 3 (μ ^ 2)) ∧
    (LineFinite X →
      (IsPlayfair X ↔
        ∃ μ : Cardinal.{u}, IsKBalancedWith X 2 μ ∧ IsKBalancedWith X 3 (μ ^ 2))) := by
  have hnat_sq : ∀ k : ℕ, 1 ≤ k → 1 + (1 + k) * (k - 1) = k ^ 2 := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_two]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have hfwd : IsPlayfair X →
      ∃ μ : Cardinal.{u}, IsKBalancedWith X 2 μ ∧ IsKBalancedWith X 3 (μ ^ 2) := by
    intro hPlay
    by_cases hrank3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)
    · have hcard2 : (2 : Cardinal.{u}) < #X := by
        calc (2 : Cardinal.{u}) < 3 := by norm_num
          _ ≤ rank (Set.univ : Set X) := hrank3
          _ ≤ #(Set.univ : Set X) := rank_le_mk _
          _ = #X := Cardinal.mk_univ
      have hPlay12 : IsPlayfair X ↔ IsAffine X ∧ IsKRegular X 3 ∧ IsLong X 3 :=
        (playfair_tfae (X := X) hcard2).out 1 2
      rcases hPlay12.mp hPlay with ⟨hAff, _, h3long⟩
      rcases isKBalanced_two_of_isAffine hAff with ⟨μ, h2⟩
      have hPar1 : IsKParallel X 1 := isPlayfair_iff_isKParallel_one.mp hPlay
      have h3 := isKBalancedWith_three_of_isKBalancedWith_two_and_isKParallel h2 hPar1
      rcases exists_plane_of_three_le_rank_univ hrank3 with ⟨P₀, hP₀⟩
      rcases exists_line_and_point_not_mem_of_isPlane hP₀ with ⟨L₀, hL₀, _, _, _, _⟩
      have hμ3 : (3 : Cardinal.{u}) ≤ μ := by
        rw [← (isKBalancedWith_two_iff μ).mp h2 L₀ hL₀]
        exact h3long L₀ hL₀
      have hsq : (1 : Cardinal.{u}) + (1 + μ) * cardSubOne μ = μ ^ 2 := by
        by_cases hfin : μ < ℵ₀
        · rcases Cardinal.lt_aleph0.mp hfin with ⟨k, rfl⟩
          have hk3 : 3 ≤ k := by exact_mod_cast hμ3
          rw [cardSubOne_nat, ← Nat.cast_pow]
          exact_mod_cast hnat_sq k (by omega)
        · push Not at hfin
          rw [cardSubOne_of_aleph0_le hfin, add_comm 1 μ,
            Cardinal.add_one_of_aleph0_le hfin, Cardinal.mul_eq_self hfin,
            add_comm 1 μ, Cardinal.add_one_of_aleph0_le hfin,
            pow_two, Cardinal.mul_eq_self hfin]
      exact ⟨μ, h2, hsq ▸ h3⟩
    · push Not at hrank3
      have hno3 : ∀ A : Set X, rank A ≠ 3 := fun A hA =>
        ne_of_lt (lt_of_le_of_lt (rank_mono (subset_univ A)) hrank3) hA
      by_cases hexL : ∃ L : Set X, IsLine L
      · rcases hexL with ⟨L₀, hL₀⟩
        refine ⟨#X, fun A hA hrankA => ?_, fun A _ hrankA => (hno3 A hrankA).elim⟩
        have hrank_ge2 : (2 : Cardinal.{u}) ≤ rank (Set.univ : Set X) :=
          hrankA ▸ rank_mono (subset_univ A)
        have hrank_univ : rank (Set.univ : Set X) = 2 := by
          simpa using cardinal_eq_nat_of_le_of_lt (n := 2)
            (by norm_num; exact hrank_ge2) (by norm_num; exact hrank3)
        have hAuniv : A = Set.univ :=
          isKRanked_two A Set.univ hA isFlat_univ (subset_univ A)
            (hrankA.trans hrank_univ.symm)
            (by rw [hrankA]; exact Cardinal.natCast_lt_aleph0)
            (by rw [hrankA])
        rw [hAuniv, Cardinal.mk_univ]
      · push Not at hexL
        refine ⟨0, fun A hA hrankA => ?_, fun A _ hrankA => (hno3 A hrankA).elim⟩
        exact (hexL A ((isLine_iff_isFlat_and_rank_eq_two A).mpr ⟨hA, hrankA⟩)).elim
  refine ⟨hfwd, fun hFin => ⟨hfwd, ?_⟩⟩
  rintro ⟨μ, h2, h3⟩
  by_cases hrank3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)
  · rcases exists_plane_of_three_le_rank_univ hrank3 with ⟨P₀, hP₀⟩
    rcases exists_line_and_point_not_mem_of_isPlane hP₀ with ⟨Λ₀, hΛ₀, _, _, _, _⟩
    have hμfin : μ < ℵ₀ := by
      rw [← (isKBalancedWith_two_iff μ).mp h2 Λ₀ hΛ₀]
      exact Cardinal.lt_aleph0_iff_set_finite.mpr (hFin Λ₀ hΛ₀)
    rcases Cardinal.lt_aleph0.mp hμfin with ⟨k, rfl⟩
    have hk2 : 2 ≤ k := by exact_mod_cast two_le_of_isKBalancedWith_two_of_isLine h2 hΛ₀
    have hk3 : 3 ≤ k := by
      by_contra hlt
      have hk_eq2 : k = 2 := by omega
      subst hk_eq2
      have hline_pair := line_eq_pair_of_isKBalancedWith_two_lt_three h2 (by norm_num)
      rcases exists_set_mk_eq_rank P₀ with ⟨B, hP₀B, hBmk⟩
      rw [flatHull_eq_self (isFlat_of_forall_line_eq_pair hline_pair B)] at hP₀B
      have hle3 : #P₀ ≤ 3 :=
        le_trans (Cardinal.mk_le_mk_of_subset hP₀B) (by rw [hBmk, hP₀.2])
      have hP₀4 : #P₀ = 4 := by
        rw [h3 P₀ hP₀.1 hP₀.2, ← Nat.cast_pow]
        exact_mod_cast (by decide : 2 ^ 2 = 4)
      rw [hP₀4] at hle3
      exact not_lt_of_ge hle3 (by norm_num)
    have hcard_sq : (1 : Cardinal.{u}) + (1 + (k : Cardinal.{u})) * cardSubOne (k : Cardinal.{u}) =
        (k : Cardinal.{u}) ^ 2 := by
      rw [cardSubOne_nat, ← Nat.cast_pow]
      exact_mod_cast hnat_sq k (by omega)
    have hlt : (k : Cardinal.{u}) < (k : Cardinal.{u}) ^ 2 := by
      rw [← Nat.cast_pow]
      have hk_lt : k < k ^ 2 := by
        rw [pow_two]
        calc k = k * 1 := (Nat.mul_one k).symm
          _ < k * k := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      exact_mod_cast hk_lt
    rcases (balanced2_balanced3_structure hrank3 h2 h3).2.1 hlt with ⟨κ, ⟨hParκ, hνκ⟩, _⟩
    rcases (balanced2_balanced3_structure hrank3 h2 h3).1 with ⟨lam, _, huniq⟩
    have h1 : κ + (k : Cardinal.{u}) = lam := huniq _ ⟨le_add_self, hνκ⟩
    have h2' : (1 : Cardinal.{u}) + (k : Cardinal.{u}) = lam :=
      huniq _ ⟨le_add_self, hcard_sq.symm⟩
    have hκ1 : κ = 1 :=
      cardinal_add_right_cancel (h1.trans h2'.symm) (Or.inl Cardinal.natCast_lt_aleph0)
    exact isPlayfair_iff_isKParallel_one.mpr (hκ1 ▸ hParκ)
  · push Not at hrank3
    intro P _ hP
    exact (ne_of_lt (lt_of_le_of_lt (rank_mono (subset_univ P)) hrank3) hP.2).elim

/-- Proposition 3.7.5: A liner `X` is a Playfair plane iff `X` is 3-long,
    `2 < rank Set.univ`, and for every line `L` and `x ∉ L`, there exists a unique
    line `Λ` with `x ∈ Λ ⊆ Set.univ \ L`. -/
theorem isPlayfair_and_isPlaneLiner_iff :
    (IsPlayfair X ∧ IsPlaneLiner X) ↔
      IsLong X 3 ∧ (2 : Cardinal.{u}) < rank (Set.univ : Set X) ∧
      ∀ L : Set X, IsLine L → ∀ x ∉ L,
        ∃! Λ : Set X, IsLine Λ ∧ x ∈ Λ ∧ Λ ⊆ (Set.univ : Set X) \ L := by
  constructor
  · rintro ⟨hPlay, hPlane⟩
    have hgt2 : (2 : Cardinal.{u}) < rank (Set.univ : Set X) := by
      rw [hPlane]
      exact_mod_cast (by decide : 2 < 3)
    have hcard2 : (2 : Cardinal.{u}) < #X :=
      lt_of_lt_of_le hgt2 (by rw [← Cardinal.mk_univ]; exact rank_le_mk _)
    have hPlay12 : IsPlayfair X ↔ IsAffine X ∧ IsKRegular X 3 ∧ IsLong X 3 :=
      (playfair_tfae (X := X) hcard2).out 1 2
    have h3long : IsLong X 3 := (hPlay12.mp hPlay).2.2
    refine ⟨h3long, hgt2, fun L hL x hxL => ?_⟩
    exact hPlay Set.univ L ⟨fun _ _ _ _ _ _ => mem_univ _, hPlane⟩
      hL (subset_univ L) x ⟨mem_univ x, hxL⟩
  · rintro ⟨h3long, hgt2, huniq_par⟩
    have hplane_univ : ∀ P : Set X, IsPlane P → P = Set.univ := by
      intro P hP
      by_contra hPne
      rcases exists_line_and_point_not_mem_of_isPlane hP with ⟨L, hL, hLP, x, hxP, hxL⟩
      rcases huniq_par L hL x hxL with ⟨Lx, ⟨hLx, hxLx, hLx_sub⟩, huniq⟩
      have hz_ex : ∃ z : X, z ∉ P := by
        by_contra hall; push Not at hall
        exact hPne (Set.ext fun w => ⟨fun _ => mem_univ w, fun _ => hall w⟩)
      rcases hz_ex with ⟨z, hzP⟩
      have hy_ex : ∃ y : X, y ∉ P ∧ y ∉ Lx := by
        by_cases hzLx : z ∈ Lx
        · rcases hL with ⟨a, b, _, hLab⟩
          have haL : a ∈ L := hLab ▸ refl_left a b
          have haP : a ∈ P := hLP haL
          have haz : a ≠ z := fun h => hzP (h ▸ haP)
          rcases h3long.exists_third_point haz with ⟨y, hyaz, hya, hyz⟩
          refine ⟨y, fun hyP => ?_, fun hyLx => ?_⟩
          · have hline : line a y = line a z := line_eq_of_mem (refl_left a z) hyaz hya.symm
            exact hzP (hP.1 a haP y hyP (hline.symm ▸ refl_right a z))
          · have hline : line y z = line a z := line_eq_of_mem hyaz (refl_right a z) hyz
            have haLx : a ∈ Lx := isFlat_of_isLine hLx y hyLx z hzLx (hline.symm ▸ refl_left a z)
            exact (hLx_sub haLx).2 haL
        · exact ⟨z, hzP, hzLx⟩
      rcases hy_ex with ⟨y, hyP, hyLx⟩
      have hxy : x ≠ y := fun h => hyP (h ▸ hxP)
      have hxy_mem : IsLine (line x y) ∧ x ∈ line x y ∧ line x y ⊆ (Set.univ : Set X) \ L := by
        refine ⟨⟨x, y, hxy, rfl⟩, refl_left x y, fun w hw => ⟨mem_univ w, fun hwL => ?_⟩⟩
        have hwx : w ≠ x := fun h => hxL (h ▸ hwL)
        have hline : line x w = line x y := line_eq_of_mem (refl_left x y) hw hwx.symm
        exact hyP (hP.1 x hxP w (hLP hwL) (hline.symm ▸ refl_right x y))
      have heq : line x y = Lx := huniq (line x y) hxy_mem
      exact hyLx (heq ▸ refl_right x y)
    have hrank3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := by
      have h3eq : (3 : Cardinal.{u}) = 2 + 1 := by norm_num
      rw [h3eq]
      exact cardinal_add_one_le_of_lt (Cardinal.natCast_lt_aleph0 (n := 2)) hgt2
    rcases exists_plane_of_three_le_rank_univ hrank3 with ⟨P₀, hP₀⟩
    have hPlane : IsPlaneLiner X := by
      rw [IsPlaneLiner, ← hplane_univ P₀ hP₀]
      exact hP₀.2
    refine ⟨?_, hPlane⟩
    intro P L hP hL hLP x ⟨_, hxL⟩
    rw [hplane_univ P hP]
    exact huniq_par L hL x hxL

/-! ### Proposition 3.7.6 -/

/-- The first-order 3-regularity axiom from Proposition 3.7.6 (3). -/
def Axiom3Regular (X : Type u) [Liner X] : Prop :=
  ∀ o a b u v x y z : X,
    (L o v u ∧ L a x u ∧ L o b a ∧ L b y v ∧ L x z y) →
    ∃ s w : X, L o s a ∧ L o w u ∧ L s z w

/-- A liner is 3-regular iff it satisfies the first-order 3-regularity axiom. -/
theorem isKRegular_three_iff_axiom3Regular :
    IsKRegular X 3 ↔ Axiom3Regular X := by
  constructor
  · intro h3Reg o a b u v x y z ⟨hovu, haxu, hoba, hbyv, hxzy⟩
    by_cases hu_oa : u ∈ line o a
    · have hflat : IsFlat (line o a) := by
        rw [← flatHull_pair]; exact isFlat_flatHull _
      have ho_oa : o ∈ line o a := refl_left o a
      have ha_oa : a ∈ line o a := refl_right o a
      have hv_oa : v ∈ line o a := hflat o ho_oa u hu_oa hovu
      have hx_oa : x ∈ line o a := hflat a ha_oa u hu_oa haxu
      have hy_oa : y ∈ line o a := hflat b hoba v hv_oa hbyv
      have hz_oa : z ∈ line o a := hflat x hx_oa y hy_oa hxzy
      exact ⟨z, o, hz_oa, refl_left o u, refl_left z o⟩
    · have hcard : #({o, a} : Set X) < 3 := lt_of_le_of_lt (mk_pair_le_two o a) (by norm_num)
      have ho_in : o ∈ flatHull ({o, a} : Set X) := subset_flatHull _ (Or.inl rfl)
      have hu_not : u ∉ flatHull ({o, a} : Set X) := by rwa [flatHull_pair]
      have ho' : o ∈ flatHull (insert u ({o, a} : Set X)) :=
        subset_flatHull _ (Or.inr (Or.inl rfl))
      have ha' : a ∈ flatHull (insert u ({o, a} : Set X)) :=
        subset_flatHull _ (Or.inr (Or.inr rfl))
      have hu' : u ∈ flatHull (insert u ({o, a} : Set X)) :=
        subset_flatHull _ (Or.inl rfl)
      have hv' : v ∈ flatHull (insert u ({o, a} : Set X)) :=
        isFlat_flatHull _ o ho' u hu' hovu
      have hx' : x ∈ flatHull (insert u ({o, a} : Set X)) :=
        isFlat_flatHull _ a ha' u hu' haxu
      have hb' : b ∈ flatHull (insert u ({o, a} : Set X)) :=
        isFlat_flatHull _ o ho' a ha' hoba
      have hy' : y ∈ flatHull (insert u ({o, a} : Set X)) :=
        isFlat_flatHull _ b hb' v hv' hbyv
      have hz' : z ∈ flatHull (insert u ({o, a} : Set X)) :=
        isFlat_flatHull _ x hx' y hy' hxzy
      rw [h3Reg ({o, a} : Set X) hcard o ho_in u hu_not, flatHull_pair] at hz'
      rcases mem_lineUnion.mp hz' with ⟨s, hsoa, w, hwo, hzsw⟩
      exact ⟨s, w, hsoa, hwo, hzsw⟩
  · intro hAx A hA o ho p hp
    by_cases hA2 : #A < 2
    · exact isKRegular_two A hA2 o ho p hp
    · push Not at hA2
      rcases exists_pair_eq_of_two_le_mk_lt_three hA2 hA with ⟨a₁, a₂, ha₁₂, rfl⟩
      have hflatA : flatHull ({a₁, a₂} : Set X) = line a₁ a₂ := flatHull_pair a₁ a₂
      apply Subset.antisymm
      · have hflat_lu : IsFlat (lineUnion (flatHull ({a₁, a₂} : Set X)) (line o p)) := by
          intro x hx y hy z hz
          rcases mem_lineUnion.mp hx with ⟨b₁, hb₁, v₁, hv₁, hxb₁v₁⟩
          rcases mem_lineUnion.mp hy with ⟨b₂, hb₂, v₂, hv₂, hyb₂v₂⟩
          have hmain : ∀ {b₁ b₂ v₁ v₂ x y : X},
              b₁ ∈ flatHull ({a₁, a₂} : Set X) → b₂ ∈ flatHull ({a₁, a₂} : Set X) →
              v₁ ∈ line o p → v₂ ∈ line o p →
              x ∈ line b₁ v₁ → y ∈ line b₂ v₂ → z ∈ line x y →
              b₁ ≠ o → v₁ ≠ o →
              z ∈ lineUnion (flatHull ({a₁, a₂} : Set X)) (line o p) := by
            intro b₁ b₂ v₁ v₂ x y hb₁ hb₂ hv₁ hv₂ hxb₁v₁ hyb₂v₂ hzxy hb₁o hv₁o
            have hline_b₁ : line o b₁ = flatHull ({a₁, a₂} : Set X) := by
              rw [hflatA]
              exact line_eq_of_mem (hflatA ▸ ho) (hflatA ▸ hb₁) hb₁o.symm
            have hline_v₁ : line o v₁ = line o p := line_eq_of_mem (refl_left o p) hv₁ hv₁o.symm
            have hobs : L o b₂ b₁ := by
              change b₂ ∈ line o b₁
              rwa [hline_b₁]
            have hovs : L o v₂ v₁ := by
              change v₂ ∈ line o v₁
              rwa [hline_v₁]
            rcases hAx o b₁ b₂ v₁ v₂ x y z ⟨hovs, hxb₁v₁, hobs, hyb₂v₂, hzxy⟩ with
              ⟨s, w, hosb₁, howv₁, hszw⟩
            exact mem_lineUnion.mpr
              ⟨s, hline_b₁ ▸ (hosb₁ : s ∈ line o b₁),
               w, hline_v₁ ▸ (howv₁ : w ∈ line o v₁), hszw⟩
          by_cases hv₁o : v₁ = o
          · subst v₁
            have hxA : x ∈ flatHull ({a₁, a₂} : Set X) := isFlat_flatHull _ b₁ hb₁ o ho hxb₁v₁
            by_cases hv₂o : v₂ = o
            · subst v₂
              have hyA : y ∈ flatHull ({a₁, a₂} : Set X) := isFlat_flatHull _ b₂ hb₂ o ho hyb₂v₂
              have hzA : z ∈ flatHull ({a₁, a₂} : Set X) := isFlat_flatHull _ x hxA y hyA hz
              exact mem_lineUnion.mpr ⟨z, hzA, o, refl_left o p, refl_left z o⟩
            · by_cases hb₂o : b₂ = o
              · subst b₂
                have hy_op : y ∈ line o p :=
                  isFlat_of_isLine ⟨o, p, fun h => hp (h ▸ ho), rfl⟩ o (refl_left o p) v₂ hv₂ hyb₂v₂
                exact mem_lineUnion.mpr ⟨x, hxA, y, hy_op, hz⟩
              · exact hmain hb₂ hb₁ hv₂ hv₁ hyb₂v₂ hxb₁v₁ (line_comm x y ▸ hz) hb₂o hv₂o
          · by_cases hb₁o : b₁ = o
            · subst b₁
              have hx_op : x ∈ line o p :=
                isFlat_of_isLine ⟨o, p, fun h => hp (h ▸ ho), rfl⟩ o (refl_left o p) v₁ hv₁ hxb₁v₁
              by_cases hb₂o : b₂ = o
              · subst b₂
                have hy_op : y ∈ line o p :=
                  isFlat_of_isLine ⟨o, p, fun h => hp (h ▸ ho), rfl⟩ o (refl_left o p) v₂ hv₂ hyb₂v₂
                have hz_op : z ∈ line o p :=
                  isFlat_of_isLine ⟨o, p, fun h => hp (h ▸ ho), rfl⟩ x hx_op y hy_op hz
                exact mem_lineUnion.mpr ⟨o, ho, z, hz_op, refl_right o z⟩
              · by_cases hv₂o : v₂ = o
                · subst v₂
                  have hyA : y ∈ flatHull ({a₁, a₂} : Set X) := isFlat_flatHull _ b₂ hb₂ o ho hyb₂v₂
                  exact mem_lineUnion.mpr ⟨y, hyA, x, hx_op, line_comm x y ▸ hz⟩
                · exact hmain hb₂ hb₁ hv₂ hv₁ hyb₂v₂ hxb₁v₁ (line_comm x y ▸ hz) hb₂o hv₂o
            · exact hmain hb₁ hb₂ hv₁ hv₂ hxb₁v₁ hyb₂v₂ hz hb₁o hv₁o
        refine flatHull_minimal hflat_lu ?_
        intro q hq
        rcases hq with rfl | hqA
        · exact mem_lineUnion.mpr ⟨o, ho, q, refl_right o q, refl_right o q⟩
        · exact mem_lineUnion.mpr ⟨q, subset_flatHull _ hqA, o, refl_left o p, refl_left q o⟩
      · rw [← flatHull_insert_flatHull ({a₁, a₂} : Set X) p]
        exact lineUnion_line_subset_flatHull_insert ho

/-- Proposition 3.7.6: A liner `(X, L)` is Playfair iff it satisfies the three first-order
    axioms (3-Long, Affine, and 3-Regular). -/
theorem isPlayfair_iff_firstOrder :
    IsPlayfair X ↔
      (∀ x y : X, (x ≠ y ∧ ∃ z : X, x ≠ z ∧ z ≠ y) →
        ∃ z : X, L x z y ∧ x ≠ z ∧ z ≠ y) ∧
      (∀ o x y p : X, (L x p y ∧ ¬ L o p x) →
        ∃ u : X, L o u y ∧ ∀ v : X, L o v y → (u ≠ v ↔ ∃ t : X, L v t p ∧ L o t x)) ∧
      Axiom3Regular X := by
  have hAff_iff : IsAffine X ↔
      ∀ o x y p : X, (L x p y ∧ ¬ L o p x) →
        ∃ u : X, L o u y ∧ ∀ v : X, L o v y → (u ≠ v ↔ ∃ t : X, L v t p ∧ L o t x) := by
    constructor
    · intro hAff o x y p hp
      rcases hAff o x y p hp with ⟨u, huoy, hiff⟩
      refine ⟨u, huoy, fun v hvoy => ?_⟩
      rw [ne_eq, hiff v hvoy, ← ne_eq, ← Set.nonempty_iff_ne_empty]
      rfl
    · intro h o x y p hp
      rcases h o x y p hp with ⟨u, huoy, hiff⟩
      refine ⟨u, huoy, fun v hvoy => ?_⟩
      have h' := not_iff_not.mpr (hiff v hvoy)
      push Not at h'
      rw [h', Set.eq_empty_iff_forall_notMem]
      exact ⟨fun h1 t ⟨ht1, ht2⟩ => h1 t ht1 ht2, fun h1 t ht1 ht2 => h1 t ⟨ht1, ht2⟩⟩
  by_cases hcard : (2 : Cardinal.{u}) < #X
  · have hPlay12 : IsPlayfair X ↔ IsAffine X ∧ IsKRegular X 3 ∧ IsLong X 3 :=
      (playfair_tfae (X := X) hcard).out 1 2
    have hLong_iff : IsLong X 3 ↔
        ∀ x y : X, (x ≠ y ∧ ∃ z : X, x ≠ z ∧ z ≠ y) →
          ∃ z : X, L x z y ∧ x ≠ z ∧ z ≠ y := by
      constructor
      · intro h3long x y ⟨hxy, _⟩
        rcases h3long.exists_third_point hxy with ⟨z, hzxy, hzx, hzy⟩
        exact ⟨z, hzxy, hzx.symm, hzy⟩
      · rintro h _ ⟨x, y, hxy, rfl⟩
        rcases exists_third_ne_of_two_lt_mk (Cardinal.mk_univ.symm ▸ hcard) x y with
          ⟨z₀, _, hz₀x, hz₀y⟩
        rcases h x y ⟨hxy, z₀, hz₀x.symm, hz₀y⟩ with ⟨z, hzxy, hxz, hzy⟩
        have hsub : ({x, y, z} : Set X) ⊆ line x y := by
          intro w hw
          rcases hw with rfl | rfl | rfl
          · exact refl_left w y
          · exact refl_right x w
          · exact hzxy
        exact mk_triple_eq_three hxy hxz hzy.symm ▸ Cardinal.mk_le_mk_of_subset hsub
    rw [hPlay12, hAff_iff, isKRegular_three_iff_axiom3Regular, hLong_iff]
    tauto
  · push Not at hcard
    have hno3 : ∀ x y z : X, ¬ (x ≠ y ∧ x ≠ z ∧ z ≠ y) := by
      rintro x y z ⟨hxy, hxz, hzy⟩
      have h3 : (3 : Cardinal.{u}) ≤ #X := by
        rw [← Cardinal.mk_univ]
        exact mk_triple_eq_three hxy hxz hzy.symm ▸ Cardinal.mk_le_mk_of_subset (subset_univ _)
      exact not_lt_of_ge (le_trans h3 hcard) (by norm_num)
    have hPlay : IsPlayfair X := by
      intro P _ hP
      exfalso
      have h3 : (3 : Cardinal.{u}) ≤ #X := by
        rw [← Cardinal.mk_univ, ← hP.2]
        exact le_trans (rank_le_mk P) (Cardinal.mk_le_mk_of_subset (subset_univ P))
      exact not_lt_of_ge (le_trans h3 hcard) (by norm_num)
    have h1 : ∀ x y : X, (x ≠ y ∧ ∃ z : X, x ≠ z ∧ z ≠ y) →
        ∃ z : X, L x z y ∧ x ≠ z ∧ z ≠ y := by
      rintro x y ⟨hxy, z, hxz, hzy⟩
      exact (hno3 x y z ⟨hxy, hxz, hzy⟩).elim
    have h2 : ∀ o x y p : X, (L x p y ∧ ¬ L o p x) →
        ∃ u : X, L o u y ∧ ∀ v : X, L o v y → (u ≠ v ↔ ∃ t : X, L v t p ∧ L o t x) := by
      intro o x y p ⟨hxpy, hnopx⟩
      have hpo : p ≠ o := fun h => hnopx (h ▸ refl_left o x)
      have hpx : p ≠ x := fun h => hnopx (h ▸ refl_right o x)
      have hox : o = x := by
        by_contra hne
        exact hno3 o x p ⟨hne, hpo.symm, hpx⟩
      subst hox
      have hpy : p = y := by
        by_contra hne
        exact hno3 o y p ⟨fun h => hpo (identity (h ▸ hxpy)).symm, hpo.symm, hne⟩
      subst hpy
      refine ⟨p, refl_right o p, fun v _ => ?_⟩
      constructor
      · intro hpv
        have hvo : v = o := by
          by_contra hne
          exact hno3 o p v ⟨hpo.symm, Ne.symm hne, hpv.symm⟩
        rw [hvo]
        exact ⟨o, refl_left o p, refl_left o o⟩
      · rintro ⟨t, hvtp, hoto⟩
        have hto : t = o := (identity hoto).symm
        subst hto
        rintro rfl
        exact hpo (identity hvtp)
    have h3 : Axiom3Regular X := by
      rw [← isKRegular_three_iff_axiom3Regular]
      intro A hA o ho p hp
      have hA2 : #A < 2 := by
        by_contra hge2; push Not at hge2
        have hAs : A = Set.univ := by
          ext z; simp only [mem_univ, iff_true]
          by_contra hzA
          have hfin : (Set.univ : Set X).Finite :=
            Cardinal.lt_aleph0_iff_set_finite.mp
              (lt_of_le_of_lt (by rwa [Cardinal.mk_univ]) (Cardinal.natCast_lt_aleph0 (n := 2)))
          have hlt : #A < #X := by
            calc #A ≤ #((Set.univ : Set X) \ {z} : Set X) :=
                  Cardinal.mk_le_mk_of_subset (subset_sdiff_singleton (subset_univ A) hzA)
              _ < #(Set.univ : Set X) := mk_diff_singleton_lt (mem_univ z) hfin
              _ = #X := Cardinal.mk_univ
          exact not_lt_of_ge hcard (lt_of_le_of_lt hge2 hlt)
        exact hp (subset_flatHull A (hAs ▸ mem_univ p))
      exact isKRegular_two A hA2 o ho p hp
    exact ⟨fun _ => ⟨h1, h2, h3⟩, fun _ => hPlay⟩

end Liner
