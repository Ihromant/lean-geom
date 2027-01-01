import LeanGeom.Liner.ProjectivePlanes.CentralAxial

/-!
# Desarguesian Point-Line Pairs and Transitivity (Chapter 34, §34.5, Part 1)

Formalizes `(p, L)`-transitivity (Definition 34.5.1), its invariance under automorphisms
(Proposition 34.5.2), Desarguesian point-line pairs (Definition 34.5.3), Baer's Theorem
(Theorem 34.5.5, with Claims 34.5.6–34.5.8), and duality of `(p, L)`-transitivity
(Theorem 34.5.9).
-/

namespace Liner

open scoped Cardinal

universe u

section PointLineTransitivity

variable {P : Type u} [Liner P]

/-- Definition 34.5.1: A projective plane `P` is `(p, L)`-transitive if for every
`x ∉ {p} ∪ L` and `y ∈ line p x \ ({p} ∪ L)`, there exists `A ∈ Aut_{p, L}(P)` with `A x = y`. -/
def IsPointLineTransitive (P : Type u) [Liner P] (p : P) (L : Set P) : Prop :=
  ∀ x y : P, x ∉ insert p L → y ∈ line p x → y ∉ insert p L →
    ∃ A ∈ autCentralAxial P p L, A x = y

/-- Proposition 34.5.2: `(p, L)`-transitivity is preserved by automorphisms. -/
theorem IsPointLineTransitive.map_equiv {p : P} {L : Set P}
    (h : IsPointLineTransitive P p L) (A : LinerEquiv P P) :
    IsPointLineTransitive P (A p) (A '' L) := by
  intro x y hx hyx hy
  let x' := A.symm x
  let y' := A.symm y
  have hx' : x' ∉ insert p L := by
    rintro (h1 | h1)
    · exact hx (Or.inl (by rw [← A.apply_symm_apply x]; exact congrArg A h1))
    · exact hx (Or.inr ⟨x', h1, A.apply_symm_apply x⟩)
  have hy' : y' ∉ insert p L := by
    rintro (h1 | h1)
    · exact hy (Or.inl (by rw [← A.apply_symm_apply y]; exact congrArg A h1))
    · exact hy (Or.inr ⟨y', h1, A.apply_symm_apply y⟩)
  have hy'x' : y' ∈ line p x' := by
    have h1 := A.symm.mem_line_iff.mpr hyx
    rwa [A.symm_apply_apply] at h1
  obtain ⟨Φ, hΦ, hΦx⟩ := h x' y' hx' hy'x' hy'
  refine ⟨A * Φ * A⁻¹, ⟨?_, ?_⟩, ?_⟩
  · intro z
    rw [LinerEquiv.mul_image, LinerEquiv.mul_image, LinerEquiv.inv_eq_symm,
      A.symm.image_line, A.symm_apply_apply, hΦ.1 (A.symm z), A.image_line, A.apply_symm_apply]
  · rintro z ⟨w, hwL, rfl⟩
    change A (Φ (A.symm (A w))) = A w
    rw [A.symm_apply_apply, hΦ.2 hwL]
  · change A (Φ (A.symm x)) = y
    rw [hΦx]
    exact A.apply_symm_apply y

/-- Definition 34.5.3: A point-line pair `(p, L)` is Desarguesian if for any three distinct
lines `A, B, C` through `p` other than `L` and distinct points `a, a' ∈ A \ ({p} ∪ L)`,
`b, b' ∈ B \ ({p} ∪ L)`, `c, c' ∈ C \ ({p} ∪ L)`,
`line a b ∩ line a' b' ⊆ L` and `line b c ∩ line b' c' ⊆ L` imply `line a c ∩ line a' c' ⊆ L`. -/
def IsDesarguesianPair (P : Type u) [Liner P] (p : P) (L : Set P) : Prop :=
  ∀ A B C : Set P, IsLine A → IsLine B → IsLine C →
    p ∈ A → p ∈ B → p ∈ C → A ≠ L → B ≠ L → C ≠ L →
    A ≠ B → A ≠ C → B ≠ C →
    ∀ a a' b b' c c' : P,
      a ∈ A → a' ∈ A → a ≠ a' → a ∉ insert p L → a' ∉ insert p L →
      b ∈ B → b' ∈ B → b ≠ b' → b ∉ insert p L → b' ∉ insert p L →
      c ∈ C → c' ∈ C → c ≠ c' → c ∉ insert p L → c' ∉ insert p L →
      line a b ∩ line a' b' ⊆ L → line b c ∩ line b' c' ⊆ L →
      line a c ∩ line a' c' ⊆ L

/-- Helper for the `|P|₂ = 3` case of Baer's Theorem 34.5.5: in a projective plane of order 2
(every line has size 3), every point-line pair `(p, L)` is `(p, L)`-transitive. -/
lemma isPointLineTransitive_of_not_isLong_four (hPP : IsProjectivePlane P)
    (hnot4 : ¬ IsLong P 4) {p : P} {L : Set P} (hL : IsLine L) :
    IsPointLineTransitive P p L := by
  -- Every line has cardinality 3
  obtain ⟨μ, hμ⟩ := isKBalanced_two_of_isLong_three_and_isProjective hPP.isLong_three
    hPP.isProjective
  have hμ3 : μ = 3 := by
    have hge : (3 : Cardinal.{u}) ≤ μ := by
      have := hPP.isLong_three L hL
      rwa [hμ.mk_line hL] at this
    have hlt : μ < 4 := by
      by_contra h4
      push Not at h4
      exact hnot4 (fun S hS => by rw [hμ.mk_line hS]; exact h4)
    exact cardinal_eq_nat_of_le_of_lt hge (by simpa using hlt)
  have hline3 : ∀ S : Set P, IsLine S → #S = 3 := fun S hS => by
    rw [hμ.mk_line hS, hμ3]
  have hline_eq_triple : ∀ {S : Set P} {x y z : P}, IsLine S →
      x ∈ S → y ∈ S → z ∈ S → x ≠ y → x ≠ z → y ≠ z → S = {x, y, z} := by
    intro S x y z hS hx hy hz hxy hxz hyz
    have hsub : ({x, y, z} : Set P) ⊆ S := by
      intro w hw; rcases hw with rfl | rfl | rfl <;> assumption
    have hcard_S : #S = 3 := hline3 S hS
    have hcard_t : #({x, y, z} : Set P) = 3 := mk_triple_eq_three hxy hxz hyz
    have hfin : S.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (by rw [hcard_S]; exact by simp)
    classical
    have hle : hfin.toFinset.card = 3 := by
      have h1 : (hfin.toFinset.card : Cardinal.{u}) = #S := by
        rw [← Cardinal.mk_coe_finset]
        exact Cardinal.mk_congr (Equiv.subtypeEquivRight (fun _ => hfin.mem_toFinset))
      rw [hcard_S] at h1; exact_mod_cast h1
    have hsub_fin : ({x, y, z} : Finset P) ⊆ hfin.toFinset := by
      intro w hw
      rw [Set.Finite.mem_toFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hcard_fin : ({x, y, z} : Finset P).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hyz]
      · simp [hxy, hxz]
    have heq_fin : ({x, y, z} : Finset P) = hfin.toFinset :=
      Finset.eq_of_subset_of_card_le hsub_fin (by omega)
    ext w
    rw [← Set.Finite.mem_toFinset hfin, ← heq_fin]
    simp
  intro a a' ha ha'p ha'
  by_cases haa' : a = a'
  · exact ⟨1, (autCentralAxial P p L).one_mem, haa'⟩
  have hap : a ≠ p := fun h => ha (Or.inl h)
  have ha'p_ne : a' ≠ p := fun h => ha' (Or.inl h)
  have hline_ap : line p a = {p, a, a'} :=
    hline_eq_triple ⟨p, a, hap.symm, rfl⟩ (refl_left p a) (refl_right p a) ha'p
      hap.symm ha'p_ne.symm haa'
  have hne_ap_L : line p a ≠ L := fun h => ha (Or.inr (h ▸ refl_right p a))
  obtain ⟨q, ⟨hq_ap, hq_L⟩, -⟩ :=
    hPP.existsUnique_inter ⟨p, a, hap.symm, rfl⟩ hL hne_ap_L
  have hpL : p ∈ L := by
    rw [hline_ap] at hq_ap
    rcases hq_ap with rfl | rfl | rfl
    · exact hq_L
    · exact absurd (Or.inr hq_L) ha
    · exact absurd (Or.inr hq_L) ha'
  -- Pick a point `b ∉ L ∪ line p a`
  obtain ⟨b, hbL, hb_ap⟩ : ∃ b : P, b ∉ L ∧ b ∉ line p a := by
    classical
    by_contra hcov; push Not at hcov
    let ℱ : Finset (Set P) := {L, line p a}
    have hcard : ℱ.card ≤ 2 := by
      calc ℱ.card ≤ ({L} : Finset (Set P)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by norm_num
    have hlong : IsLong P ((ℱ.card + 1 : ℕ) : Cardinal.{u}) := fun S hS =>
      le_trans (by exact_mod_cast Nat.add_le_add_right hcard 1) (hPP.isLong_three S hS)
    obtain ⟨F, hF, hFsub⟩ := exists_subset_of_subset_biUnion_flats isFlat_univ
      ⟨L, by simp [ℱ]⟩ (by
        intro F hF; simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hF
        rcases hF with rfl | rfl
        · exact isFlat_of_isLine hL
        · exact isFlat_line p a)
      (by
        intro z _; simp only [Set.mem_iUnion, exists_prop]
        by_cases hzL : z ∈ L
        · exact ⟨L, by simp [ℱ], hzL⟩
        · exact ⟨line p a, by simp [ℱ], hcov z hzL⟩) hlong
    simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl
    · obtain ⟨w, hw⟩ := hPP.exists_not_mem_line hL; exact hw (hFsub (Set.mem_univ w))
    · obtain ⟨w, hw⟩ := hPP.exists_not_mem_line ⟨p, a, hap.symm, rfl⟩
      exact hw (hFsub (Set.mem_univ w))
  have hbp : b ≠ p := fun h => hbL (h ▸ hpL)
  obtain ⟨b', hb'_bp, hb'p, hb'b⟩ := hPP.isLong_three.exists_third_point hbp.symm
  have hline_pb : line p b = {p, b, b'} :=
    hline_eq_triple ⟨p, b, hbp.symm, rfl⟩ (refl_left p b) (refl_right p b) hb'_bp
      hbp.symm hb'p.symm hb'b.symm
  have hb'L : b' ∉ L := by
    intro h
    have hne : line p b ≠ L := fun h1 => hbL (h1 ▸ refl_right p b)
    have heq := (hPP.existsUnique_inter ⟨p, b, hbp.symm, rfl⟩ hL hne).unique
      ⟨hb'_bp, h⟩ ⟨refl_left p b, hpL⟩
    exact hb'p heq
  have hb'_ap : b' ∉ line p a := by
    intro h
    have hne : line p b ≠ line p a := fun h1 => hb_ap (h1 ▸ refl_right p b)
    have heq := (hPP.existsUnique_inter ⟨p, b, hbp.symm, rfl⟩ ⟨p, a, hap.symm, rfl⟩ hne).unique
      ⟨hb'_bp, h⟩ ⟨refl_left p b, refl_left p a⟩
    exact hb'p heq
  -- Every point of `P` lies in `L ∪ line p a ∪ line p b`
  have hcov_all : ∀ x : P, x ∈ L ∨ x = a ∨ x = a' ∨ x = b ∨ x = b' := by
    intro x
    by_cases hxL : x ∈ L
    · exact Or.inl hxL
    by_cases hx_ap : x ∈ line p a
    · rw [hline_ap] at hx_ap
      rcases hx_ap with rfl | rfl | rfl
      · exact Or.inl hpL
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    by_cases hx_pb : x ∈ line p b
    · rw [hline_pb] at hx_pb
      rcases hx_pb with rfl | rfl | rfl
      · exact Or.inl hpL
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    -- Otherwise `line a x` meets `L` in some `l ≠ p`,
    -- and `line a x = {a, x, l}` can't meet `line p b`!
    have hax : a ≠ x := fun h => hx_ap (h ▸ refl_right p a)
    have hne1 : line a x ≠ line p b := fun h => hx_pb (h ▸ refl_right a x)
    obtain ⟨w, ⟨hw_ax, hw_pb⟩, -⟩ :=
      hPP.existsUnique_inter ⟨a, x, hax, rfl⟩ ⟨p, b, hbp.symm, rfl⟩ hne1
    have hne2 : line a x ≠ L := fun h => hxL (h ▸ refl_right a x)
    obtain ⟨l, ⟨hl_ax, hl_L⟩, -⟩ := hPP.existsUnique_inter ⟨a, x, hax, rfl⟩ hL hne2
    have hwa : w ≠ a := fun h => hb_ap (by
      rw [h] at hw_pb; rw [hline_pb] at hw_pb
      rcases hw_pb with h1 | h1 | h1
      · exact absurd h1 hap
      · exact h1 ▸ refl_right p a
      · exact absurd (h1 ▸ refl_right p a) hb'_ap)
    have hwx : w ≠ x := fun h => hx_pb (h ▸ hw_pb)
    have hline_ax : line a x = {a, x, w} :=
      hline_eq_triple ⟨a, x, hax, rfl⟩ (refl_left a x) (refl_right a x) hw_ax hax hwa.symm hwx.symm
    rw [hline_ax] at hl_ax
    rcases hl_ax with rfl | rfl | rfl
    · exact absurd (Or.inr hl_L) ha
    · exact absurd hl_L hxL
    · rw [hline_pb] at hw_pb
      rcases hw_pb with rfl | rfl | rfl
      · exact absurd (mem_line_right_of_mem hw_ax hap) (fun h => hx_ap (by
          rw [line_comm] at h; exact h))
      · exact absurd hl_L hbL
      · exact absurd hl_L hb'L
  -- Define the involution `f` swapping `a ↔ a'`, `b ↔ b'`, and fixing `L`
  classical
  let f : P → P := fun x =>
    if x = a then a'
    else if x = a' then a
    else if x = b then b'
    else if x = b' then b
    else x
  have hba : b ≠ a := fun h => hb_ap (h ▸ refl_right p a)
  have hba' : b ≠ a' := fun h => hb_ap (h ▸ ha'p)
  have hb'a : b' ≠ a := fun h => hb'_ap (h ▸ refl_right p a)
  have hb'a' : b' ≠ a' := fun h => hb'_ap (h ▸ ha'p)
  have hfa : f a = a' := ite_eq_left rfl
  have hfa' : f a' = a := by simp [f, Ne.symm haa']
  have hfb : f b = b' := by simp [f, hba, hba']
  have hfb' : f b' = b := by simp [f, hb'a, hb'a', hb'b]
  have hfL : ∀ x ∈ L, f x = x := by
    intro x hxL
    have h1 : x ≠ a := fun h => ha (Or.inr (h ▸ hxL))
    have h2 : x ≠ a' := fun h => ha' (Or.inr (h ▸ hxL))
    have h3 : x ≠ b := fun h => hbL (h ▸ hxL)
    have h4 : x ≠ b' := fun h => hb'L (h ▸ hxL)
    simp [f, h1, h2, h3, h4]
  have hfinv : Function.Involutive f := by
    intro x
    rcases hcov_all x with hxL | rfl | rfl | rfl | rfl
    · rw [hfL x hxL, hfL x hxL]
    · rw [hfa, hfa']
    · rw [hfa', hfa]
    · rw [hfb, hfb']
    · rw [hfb', hfb]
  have hfbij : Function.Bijective f := hfinv.bijective
  -- Show `f` maps every line to a line
  have hf_lines : ∀ Λ : Set P, IsLine Λ → IsLine (f '' Λ) := by
    intro Λ hΛ
    by_cases hΛL : Λ = L
    · rw [hΛL]; convert hL using 1
      ext x; simp only [Set.mem_image]
      exact ⟨fun ⟨y, hy, hyx⟩ => by rwa [← hyx, hfL y hy], fun hx => ⟨x, hx, hfL x hx⟩⟩
    by_cases hΛ_ap : Λ = line p a
    · rw [hΛ_ap, hline_ap]
      suffices heq : f '' {p, a, a'} = {p, a, a'} by
        rw [heq, ← hline_ap]; exact ⟨p, a, hap.symm, rfl⟩
      ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, rfl | rfl | rfl, rfl⟩
        · exact Or.inl (hfL y hpL)
        · exact Or.inr (Or.inr hfa)
        · exact Or.inr (Or.inl hfa')
      · rintro (rfl | rfl | rfl)
        · exact ⟨x, Or.inl rfl, hfL x hpL⟩
        · exact ⟨a', Or.inr (Or.inr rfl), hfa'⟩
        · exact ⟨a, Or.inr (Or.inl rfl), hfa⟩
    by_cases hΛ_pb : Λ = line p b
    · rw [hΛ_pb, hline_pb]
      suffices heq : f '' {p, b, b'} = {p, b, b'} by
        rw [heq, ← hline_pb]; exact ⟨p, b, hbp.symm, rfl⟩
      ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, rfl | rfl | rfl, rfl⟩
        · exact Or.inl (hfL y hpL)
        · exact Or.inr (Or.inr hfb)
        · exact Or.inr (Or.inl hfb')
      · rintro (rfl | rfl | rfl)
        · exact ⟨x, Or.inl rfl, hfL x hpL⟩
        · exact ⟨b', Or.inr (Or.inr rfl), hfb'⟩
        · exact ⟨b, Or.inr (Or.inl rfl), hfb⟩
    -- Otherwise `p ∉ Λ`, so `Λ` meets `L` in `l ≠ p`, `line p a` in `u ∈ {a, a'}`,
    -- and `line p b` in `v ∈ {b, b'}`
    obtain ⟨l, ⟨hlΛ, hlL⟩, -⟩ := hPP.existsUnique_inter hΛ hL hΛL
    obtain ⟨u, ⟨huΛ, hu_ap⟩, -⟩ :=
      hPP.existsUnique_inter hΛ ⟨p, a, hap.symm, rfl⟩ hΛ_ap
    obtain ⟨v, ⟨hvΛ, hv_pb⟩, -⟩ :=
      hPP.existsUnique_inter hΛ ⟨p, b, hbp.symm, rfl⟩ hΛ_pb
    have hpΛ : p ∉ Λ := by
      intro hpΛ
      -- `Λ` is a 4th line through `p`, impossible since `P = L ∪ line p a ∪ line p b`
      obtain ⟨w, hwΛ, hwp⟩ := hΛ.exists_ne p
      rcases hcov_all w with hwL | rfl | rfl | rfl | rfl
      · exact hΛL ((hΛ.line_eq hpΛ hwΛ hwp.symm).symm.trans (hL.line_eq hpL hwL hwp.symm))
      · exact hΛ_ap ((hΛ.line_eq hpΛ hwΛ hap.symm).symm)
      · exact hΛ_ap ((hΛ.line_eq hpΛ hwΛ ha'p_ne.symm).symm.trans
          (line_eq_of_mem (refl_left p a) ha'p ha'p_ne.symm))
      · exact hΛ_pb ((hΛ.line_eq hpΛ hwΛ hbp.symm).symm)
      · exact hΛ_pb ((hΛ.line_eq hpΛ hwΛ hb'p.symm).symm.trans
          (line_eq_of_mem (refl_left p b) hb'_bp hb'p.symm))
    have hlp : l ≠ p := fun h => hpΛ (h ▸ hlΛ)
    have hup : u ≠ p := fun h => hpΛ (h ▸ huΛ)
    have hvp : v ≠ p := fun h => hpΛ (h ▸ hvΛ)
    have hlu : l ≠ u := fun h => by
      have : u ∈ L := h ▸ hlL
      rw [hline_ap] at hu_ap
      rcases hu_ap with rfl | rfl | rfl
      · exact hup rfl
      · exact ha (Or.inr this)
      · exact ha' (Or.inr this)
    have hlv : l ≠ v := fun h => by
      have : v ∈ L := h ▸ hlL
      rw [hline_pb] at hv_pb
      rcases hv_pb with rfl | rfl | rfl
      · exact hvp rfl
      · exact hbL this
      · exact hb'L this
    have huv : u ≠ v := fun h => by
      have heq := (hPP.existsUnique_inter ⟨p, a, hap.symm, rfl⟩ ⟨p, b, hbp.symm, rfl⟩
        (fun h1 => hb_ap (h1 ▸ refl_right p b))).unique
        ⟨hu_ap, h ▸ hv_pb⟩ ⟨refl_left p a, refl_left p b⟩
      exact hup heq
    have hΛ_eq : Λ = {l, u, v} := hline_eq_triple hΛ hlΛ huΛ hvΛ hlu hlv huv
    -- Now `line l (f u)` meets `line p b` in a point `w ∈ {b, b'}` with `w ≠ v`, hence `w = f v`!
    have hfu_ne_l : f u ≠ l := fun h => by
      rw [← hfL l hlL] at h; exact hlu (hfbij.1 h).symm
    have hne_lfu_pb : line l (f u) ≠ line p b := fun h => hlp (by
      have hl_pb : l ∈ line p b := h ▸ refl_left l (f u)
      rw [hline_pb] at hl_pb
      rcases hl_pb with rfl | rfl | rfl
      · rfl
      · exact absurd hlL hbL
      · exact absurd hlL hb'L)
    obtain ⟨w, ⟨hw_lfu, hw_pb⟩, -⟩ :=
      hPP.existsUnique_inter ⟨l, f u, hfu_ne_l.symm, rfl⟩ ⟨p, b, hbp.symm, rfl⟩ hne_lfu_pb
    have hwp : w ≠ p := by
      intro hwp; rw [hwp] at hw_lfu
      have hfu_ap : f u ∈ line p a := by
        rw [hline_ap] at hu_ap ⊢
        rcases hu_ap with rfl | rfl | rfl
        · exact absurd rfl hup
        · rw [hfa]; exact Or.inr (Or.inr rfl)
        · rw [hfa']; exact Or.inr (Or.inl rfl)
      have hfu_ne_p : f u ≠ p := fun h => by
        rw [← hfL p hpL] at h; exact hup (hfbij.1 h)
      have hline_eq : line l (f u) = line p a :=
        (line_eq_of_mem (refl_left p a) hfu_ap hfu_ne_p.symm).symm.trans
          (line_eq_of_mem hw_lfu (refl_right l (f u)) hfu_ne_p.symm) |>.symm
      have hl_ap : l ∈ line p a := hline_eq ▸ refl_left l (f u)
      exact hlp ((hPP.existsUnique_inter ⟨p, a, hap.symm, rfl⟩ hL hne_ap_L).unique
        ⟨hl_ap, hlL⟩ ⟨refl_left p a, hpL⟩)
    have hwv : w ≠ v := by
      intro hwv; rw [hwv] at hw_lfu
      have hline_eq : line l (f u) = Λ :=
        (hΛ.line_eq hlΛ hvΛ hlv).symm ▸ (line_eq_of_mem (refl_left l (f u)) hw_lfu hlv).symm
      have hfu_Λ : f u ∈ Λ := hline_eq ▸ refl_right l (f u)
      have hfu_ap : f u ∈ line p a := by
        rw [hline_ap] at hu_ap ⊢
        rcases hu_ap with rfl | rfl | rfl
        · exact absurd rfl hup
        · rw [hfa]; exact Or.inr (Or.inr rfl)
        · rw [hfa']; exact Or.inr (Or.inl rfl)
      have hfu_eq_u := (hPP.existsUnique_inter hΛ ⟨p, a, hap.symm, rfl⟩ hΛ_ap).unique
        ⟨hfu_Λ, hfu_ap⟩ ⟨huΛ, hu_ap⟩
      rw [hline_ap] at hu_ap
      rcases hu_ap with rfl | rfl | rfl
      · exact hup rfl
      · rw [hfa] at hfu_eq_u; exact haa' hfu_eq_u.symm
      · rw [hfa'] at hfu_eq_u; exact haa' hfu_eq_u
    have hw_eq_fv : w = f v := by
      rw [hline_pb] at hv_pb hw_pb
      rcases hv_pb with rfl | rfl | rfl
      · exact absurd rfl hvp
      · rw [hfb]
        rcases hw_pb with rfl | rfl | rfl
        · exact absurd rfl hwp
        · exact absurd rfl hwv
        · rfl
      · rw [hfb']
        rcases hw_pb with rfl | rfl | rfl
        · exact absurd rfl hwp
        · rfl
        · exact absurd rfl hwv
    have hwl : l ≠ w := fun h => by
      rw [← h] at hw_pb; rw [hline_pb] at hw_pb
      rcases hw_pb with rfl | rfl | rfl
      · exact hlp rfl
      · exact hbL hlL
      · exact hb'L hlL
    have hwfu : f u ≠ w := fun h => by
      rw [hw_eq_fv] at h; exact huv (hfbij.1 h)
    have hline_lfu : line l (f u) = {l, f u, f v} := by
      rw [← hw_eq_fv]
      exact hline_eq_triple ⟨l, f u, hfu_ne_l.symm, rfl⟩ (refl_left l (f u)) (refl_right l (f u))
        hw_lfu hfu_ne_l.symm hwl hwfu
    have himg : f '' Λ = line l (f u) := by
      rw [hΛ_eq, hline_lfu]
      ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, rfl | rfl | rfl, rfl⟩
        · exact Or.inl (hfL y hlL)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨x, Or.inl rfl, hfL x hlL⟩
        · exact ⟨u, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨v, Or.inr (Or.inr rfl), rfl⟩
    rw [himg]
    exact ⟨l, f u, hfu_ne_l.symm, rfl⟩
  have hf_L : ∀ x y z : P, Liner.L (f x) (f y) (f z) ↔ Liner.L x y z :=
    ((isFlatFun_tfae_of_bijective hfbij).out 3 2).mp hf_lines
  let F : LinerEquiv P P :=
    { Equiv.ofBijective f hfbij with map_L_iff := fun {x y z} => hf_L x y z }
  refine ⟨F, ⟨?_, fun x hx => hfL x hx⟩, hfa⟩
  intro x
  rcases hcov_all x with hxL | rfl | hx | rfl | hx
  · by_cases hxp : x = p
    · rw [hxp, line_self, Set.image_singleton]; exact congrArg singleton (hfL p hpL)
    · rw [hL.line_eq hxL hpL hxp]
      ext y; simp only [Set.mem_image]
      exact ⟨fun ⟨z, hz, hzy⟩ => by rw [← hzy]; change f z ∈ L; rwa [hfL z hz],
        fun hy => ⟨y, hy, hfL y hy⟩⟩
  · rw [line_comm, hline_ap]
    ext y; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, rfl | rfl | rfl, rfl⟩
      · exact Or.inl (hfL z hpL)
      · exact Or.inr (Or.inr hfa)
      · exact Or.inr (Or.inl hfa')
    · rintro (rfl | rfl | rfl)
      · exact ⟨y, Or.inl rfl, hfL y hpL⟩
      · exact ⟨a', Or.inr (Or.inr rfl), hfa'⟩
      · exact ⟨x, Or.inr (Or.inl rfl), hfa⟩
  · rw [hx]
    have hline_a'p : line a' p = {p, a, a'} := by
      rw [← hline_ap, line_comm]; exact line_eq_of_mem (refl_left p a) ha'p ha'p_ne.symm
    rw [hline_a'p]
    ext y; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, rfl | rfl | rfl, rfl⟩
      · exact Or.inl (hfL z hpL)
      · exact Or.inr (Or.inr hfa)
      · exact Or.inr (Or.inl hfa')
    · rintro (rfl | rfl | rfl)
      · exact ⟨y, Or.inl rfl, hfL y hpL⟩
      · exact ⟨a', Or.inr (Or.inr rfl), hfa'⟩
      · exact ⟨a, Or.inr (Or.inl rfl), hfa⟩
  · rw [line_comm, hline_pb]
    ext y; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, rfl | rfl | rfl, rfl⟩
      · exact Or.inl (hfL z hpL)
      · exact Or.inr (Or.inr hfb)
      · exact Or.inr (Or.inl hfb')
    · rintro (rfl | rfl | rfl)
      · exact ⟨y, Or.inl rfl, hfL y hpL⟩
      · exact ⟨b', Or.inr (Or.inr rfl), hfb'⟩
      · exact ⟨x, Or.inr (Or.inl rfl), hfb⟩
  · rw [hx]
    have hline_b'p : line b' p = {p, b, b'} := by
      rw [← hline_pb, line_comm]; exact line_eq_of_mem (refl_left p b) hb'_bp hb'p.symm
    rw [hline_b'p]
    ext y; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, rfl | rfl | rfl, rfl⟩
      · exact Or.inl (hfL z hpL)
      · exact Or.inr (Or.inr hfb)
      · exact Or.inr (Or.inl hfb')
    · rintro (rfl | rfl | rfl)
      · exact ⟨y, Or.inl rfl, hfL y hpL⟩
      · exact ⟨b', Or.inr (Or.inr rfl), hfb'⟩
      · exact ⟨b, Or.inr (Or.inl rfl), hfb⟩

/-- Theorem 34.5.5 (Baer, 1942): A point-line pair `(p, L)` in a projective plane `P` is
Desarguesian if and only if `P` is `(p, L)`-transitive. -/
theorem isDesarguesianPair_iff_isPointLineTransitive (hPP : IsProjectivePlane P)
    {p : P} {L : Set P} (hL : IsLine L) :
    IsDesarguesianPair P p L ↔ IsPointLineTransitive P p L := by
  constructor
  · -- "only if" direction
    intro hDes
    by_cases h4 : IsLong P 4
    · intro a a' ha ha'p ha'
      by_cases haa' : a = a'
      · exact ⟨1, (autCentralAxial P p L).one_mem, haa'⟩
      have hap : a ≠ p := fun h => ha (Or.inl h)
      have ha'p_ne : a' ≠ p := fun h => ha' (Or.inl h)
      have haL : a ∉ L := fun h => ha (Or.inr h)
      have ha'L : a' ∉ L := fun h => ha' (Or.inr h)
      have hline_ap : line a p = line p a := line_comm a p
      have hline_a'p : line a' p = line a p := by
        rw [line_comm, hline_ap]; exact line_eq_of_mem (refl_left p a) ha'p ha'p_ne.symm
      have hne_ap_L : line a p ≠ L := fun h => haL (h ▸ refl_left a p)
      -- Helper: for any `b ∉ L ∪ line a p`, define `lam b ∈ L ∩ line a b` and
      -- `img b ∈ line p b ∩ line (lam b) a'`
      have hlam_ex : ∀ b : P, b ∉ L → b ∉ line a p →
          ∃! l : P, l ∈ L ∩ line a b := by
        intro b hbL hbap
        have hab : a ≠ b := fun h => hbap (h ▸ refl_left a p)
        have hne : L ≠ line a b := fun h => haL (h ▸ refl_left a b)
        exact hPP.existsUnique_inter hL ⟨a, b, hab, rfl⟩ hne
      let lam : ∀ b : P, b ∉ L → b ∉ line a p → P := fun b hbL hbap =>
        Classical.choose (hlam_ex b hbL hbap).exists
      have hlam_spec : ∀ (b : P) (hbL : b ∉ L) (hbap : b ∉ line a p),
          lam b hbL hbap ∈ L ∧ lam b hbL hbap ∈ line a b := fun b hbL hbap =>
        Classical.choose_spec (hlam_ex b hbL hbap).exists
      have hlam_uniq : ∀ (b : P) (hbL : b ∉ L) (hbap : b ∉ line a p) {l : P},
          l ∈ L → l ∈ line a b → l = lam b hbL hbap := fun b hbL hbap l h1 h2 =>
        (hlam_ex b hbL hbap).unique ⟨h1, h2⟩ (hlam_spec b hbL hbap)
      have hlam_ne_a' : ∀ (b : P) (hbL : b ∉ L) (hbap : b ∉ line a p),
          lam b hbL hbap ≠ a' := fun b hbL hbap h => ha'L (h ▸ (hlam_spec b hbL hbap).1)
      have himg_ex : ∀ (b : P) (hbL : b ∉ L) (hbap : b ∉ line a p),
          ∃! b' : P, b' ∈ line p b ∩ line (lam b hbL hbap) a' := by
        intro b hbL hbap
        have hbp : p ≠ b := fun h => hbap (h ▸ refl_right a p)
        have hne : line p b ≠ line (lam b hbL hbap) a' := by
          intro h
          have ha'_pb : a' ∈ line p b := h ▸ refl_right _ _
          have hne2 : line p b ≠ line a p := fun h2 => hbap (h2 ▸ refl_right p b)
          have heq := (hPP.existsUnique_inter ⟨p, b, hbp, rfl⟩ ⟨a, p, hap, rfl⟩ hne2).unique
            ⟨ha'_pb, hline_ap ▸ ha'p⟩ ⟨refl_left p b, refl_right a p⟩
          exact ha'p_ne heq
        exact hPP.existsUnique_inter ⟨p, b, hbp, rfl⟩
          ⟨lam b hbL hbap, a', hlam_ne_a' b hbL hbap, rfl⟩ hne
      let img : ∀ b : P, b ∉ L → b ∉ line a p → P := fun b hbL hbap =>
        Classical.choose (himg_ex b hbL hbap).exists
      have himg_spec : ∀ (b : P) (hbL : b ∉ L) (hbap : b ∉ line a p),
          img b hbL hbap ∈ line p b ∧ img b hbL hbap ∈ line (lam b hbL hbap) a' :=
        fun b hbL hbap => Classical.choose_spec (himg_ex b hbL hbap).exists
      have himg_uniq : ∀ (b : P) (hbL : b ∉ L) (hbap : b ∉ line a p) {b' : P},
          b' ∈ line p b → b' ∈ line (lam b hbL hbap) a' → b' = img b hbL hbap :=
        fun b hbL hbap b' h1 h2 => (himg_ex b hbL hbap).unique ⟨h1, h2⟩ (himg_spec b hbL hbap)
      have himg_ne_b : ∀ (b : P) (hbL : b ∉ L) (hbap : b ∉ line a p),
          img b hbL hbap ≠ b := by
        intro b hbL hbap heq
        have hb_la' : b ∈ line (lam b hbL hbap) a' := by
          have h1 := (himg_spec b hbL hbap).2
          rwa [heq] at h1
        have hlb : lam b hbL hbap ≠ b := fun h => hbL (h ▸ (hlam_spec b hbL hbap).1)
        have hline1 : line (lam b hbL hbap) a' = line (lam b hbL hbap) b :=
          line_eq_of_mem (refl_left _ _) hb_la' hlb |>.symm
        have hline2 : line (lam b hbL hbap) b = line a b :=
          line_eq_of_mem (hlam_spec b hbL hbap).2 (refl_right a b) hlb
        have ha'_ab : a' ∈ line a b := by
          rw [← hline2, ← hline1]; exact refl_right _ _
        have hne_ab_ap : line a b ≠ line a p := fun h => hbap (h ▸ refl_right a b)
        have heq2 := (hPP.existsUnique_inter ⟨a, b, fun h => hbap (h ▸ refl_left a p), rfl⟩
          ⟨a, p, hap, rfl⟩ hne_ab_ap).unique ⟨ha'_ab, hline_ap ▸ ha'p⟩
          ⟨refl_left a b, refl_left a p⟩
        exact haa' heq2.symm
      have himg_not_mem : ∀ (b : P) (hbL : b ∉ L) (hbap : b ∉ line a p),
          img b hbL hbap ∉ insert p L := by
        intro b hbL hbap hmem
        rcases hmem with hp_eq | hL_mem
        · have hp_la' : p ∈ line (lam b hbL hbap) a' := hp_eq ▸ (himg_spec b hbL hbap).2
          have hline1 : line (lam b hbL hbap) a' = line a p := by
            rw [← hline_a'p]
            exact (line_eq_of_mem (refl_right _ _) hp_la' ha'p_ne).symm
          have hlam_ap : lam b hbL hbap ∈ line a p := hline1 ▸ refl_left _ _
          have hne_ab_ap : line a b ≠ line a p := fun h => hbap (h ▸ refl_right a b)
          have hlam_a := (hPP.existsUnique_inter ⟨a, b, fun h => hbap (h ▸ refl_left a p), rfl⟩
            ⟨a, p, hap, rfl⟩ hne_ab_ap).unique ⟨(hlam_spec b hbL hbap).2, hlam_ap⟩
            ⟨refl_left a b, refl_left a p⟩
          exact haL (hlam_a ▸ (hlam_spec b hbL hbap).1)
        · have hne : L ≠ line (lam b hbL hbap) a' := fun h => ha'L (h ▸ refl_right _ _)
          have heq := (hPP.existsUnique_inter hL
            ⟨lam b hbL hbap, a', hlam_ne_a' b hbL hbap, rfl⟩ hne).unique
            ⟨hL_mem, (himg_spec b hbL hbap).2⟩ ⟨(hlam_spec b hbL hbap).1, refl_left _ _⟩
          have hlam_pb : lam b hbL hbap ∈ line p b := heq ▸ (himg_spec b hbL hbap).1
          have hne2 : line a b ≠ line p b := fun h => hbap (by
            have ha_pb : a ∈ line p b := h ▸ refl_left a b
            rw [line_comm]; exact mem_line_right_of_mem ha_pb hap.symm)
          have hlam_b := (hPP.existsUnique_inter ⟨a, b, fun h => hbap (h ▸ refl_left a p), rfl⟩
            ⟨p, b, fun h => hbap (h ▸ refl_right a p), rfl⟩ hne2).unique
            ⟨(hlam_spec b hbL hbap).2, hlam_pb⟩ ⟨refl_right a b, refl_right p b⟩
          exact hbL (hlam_b ▸ (hlam_spec b hbL hbap).1)
      -- Now for `x ∈ line a p \ ({p} ∪ L)` and `b ∉ L ∪ line a p`, define `mu x b` and `xb x b`
      have hmu_ex : ∀ (x : P) (hxL : x ∉ L) (b : P) (hbL : b ∉ L) (hbap : b ∉ line a p),
          x ∈ line a p → ∃! m : P, m ∈ L ∩ line x b := by
        intro x hxL b hbL hbap hxap
        have hxb : x ≠ b := fun h => hbap (h ▸ hxap)
        have hne : L ≠ line x b := fun h => hxL (h ▸ refl_left x b)
        exact hPP.existsUnique_inter hL ⟨x, b, hxb, rfl⟩ hne
      let mu : ∀ (x : P) (_ : x ∉ L) (b : P) (_ : b ∉ L) (_ : b ∉ line a p),
          x ∈ line a p → P := fun x hxL b hbL hbap hxap =>
        Classical.choose (hmu_ex x hxL b hbL hbap hxap).exists
      have hmu_spec : ∀ (x : P) (hxL : x ∉ L) (b : P) (hbL : b ∉ L) (hbap : b ∉ line a p)
          (hxap : x ∈ line a p),
          mu x hxL b hbL hbap hxap ∈ L ∧ mu x hxL b hbL hbap hxap ∈ line x b :=
        fun x hxL b hbL hbap hxap => Classical.choose_spec (hmu_ex x hxL b hbL hbap hxap).exists
      have hmu_ne_img : ∀ (x : P) (hxL : x ∉ L) (b : P) (hbL : b ∉ L) (hbap : b ∉ line a p)
          (hxap : x ∈ line a p), mu x hxL b hbL hbap hxap ≠ img b hbL hbap :=
        fun x hxL b hbL hbap hxap h =>
          himg_not_mem b hbL hbap (Or.inr (h ▸ (hmu_spec x hxL b hbL hbap hxap).1))
      have hxb_ex : ∀ (x : P) (hxL : x ∉ L) (b : P) (hbL : b ∉ L) (hbap : b ∉ line a p)
          (hxap : x ∈ line a p),
          ∃! y : P, y ∈ line a p ∩ line (mu x hxL b hbL hbap hxap) (img b hbL hbap) := by
        intro x hxL b hbL hbap hxap
        have hne : line a p ≠ line (mu x hxL b hbL hbap hxap) (img b hbL hbap) := fun h => by
          have hb'_ap : img b hbL hbap ∈ line a p := h ▸ refl_right _ _
          have hne2 : line p b ≠ line a p := fun h2 => hbap (h2 ▸ refl_right p b)
          have heq := (hPP.existsUnique_inter ⟨p, b, fun h2 => hbap (h2 ▸ refl_right a p), rfl⟩
            ⟨a, p, hap, rfl⟩ hne2).unique ⟨(himg_spec b hbL hbap).1, hb'_ap⟩
            ⟨refl_left p b, refl_right a p⟩
          exact himg_not_mem b hbL hbap (Or.inl heq)
        exact hPP.existsUnique_inter ⟨a, p, hap, rfl⟩
          ⟨mu x hxL b hbL hbap hxap, img b hbL hbap, hmu_ne_img x hxL b hbL hbap hxap, rfl⟩ hne
      let xb : ∀ (x : P) (_ : x ∉ L) (b : P) (_ : b ∉ L) (_ : b ∉ line a p),
          x ∈ line a p → P := fun x hxL b hbL hbap hxap =>
        Classical.choose (hxb_ex x hxL b hbL hbap hxap).exists
      have hxb_spec : ∀ (x : P) (hxL : x ∉ L) (b : P) (hbL : b ∉ L) (hbap : b ∉ line a p)
          (hxap : x ∈ line a p),
          xb x hxL b hbL hbap hxap ∈ line a p ∧
          xb x hxL b hbL hbap hxap ∈ line (mu x hxL b hbL hbap hxap) (img b hbL hbap) :=
        fun x hxL b hbL hbap hxap => Classical.choose_spec (hxb_ex x hxL b hbL hbap hxap).exists
      have hxb_uniq : ∀ (x : P) (hxL : x ∉ L) (b : P) (hbL : b ∉ L) (hbap : b ∉ line a p)
          (hxap : x ∈ line a p) {y : P},
          y ∈ line a p → y ∈ line (mu x hxL b hbL hbap hxap) (img b hbL hbap) →
          y = xb x hxL b hbL hbap hxap :=
        fun x hxL b hbL hbap hxap y h1 h2 =>
          (hxb_ex x hxL b hbL hbap hxap).unique ⟨h1, h2⟩ (hxb_spec x hxL b hbL hbap hxap)
      have hxb_ne_x : ∀ (x : P) (hxL : x ∉ L) (hxp : x ≠ p) (b : P) (hbL : b ∉ L)
          (hbap : b ∉ line a p) (hxap : x ∈ line a p),
          xb x hxL b hbL hbap hxap ≠ x := by
        intro x hxL hxp b hbL hbap hxap heq
        have hx_mb' : x ∈ line (mu x hxL b hbL hbap hxap) (img b hbL hbap) := by
          have h1 := (hxb_spec x hxL b hbL hbap hxap).2
          rwa [heq] at h1
        have hmx : mu x hxL b hbL hbap hxap ≠ x :=
          fun h => hxL (h ▸ (hmu_spec x hxL b hbL hbap hxap).1)
        have hline1 : line (mu x hxL b hbL hbap hxap) (img b hbL hbap) =
            line (mu x hxL b hbL hbap hxap) x :=
          line_eq_of_mem (refl_left _ _) hx_mb' hmx |>.symm
        have hline2 : line (mu x hxL b hbL hbap hxap) x = line x b :=
          line_eq_of_mem (hmu_spec x hxL b hbL hbap hxap).2 (refl_left x b) hmx
        have hb'_xb : img b hbL hbap ∈ line x b := by
          rw [← hline2, ← hline1]; exact refl_right _ _
        have hne_xb_pb : line x b ≠ line p b := fun h => hxp (by
          have hx_pb : x ∈ line p b := h ▸ refl_left x b
          have hne2 : line p b ≠ line a p := fun h2 => hbap (h2 ▸ refl_right p b)
          exact (hPP.existsUnique_inter ⟨p, b, fun h2 => hbap (h2 ▸ refl_right a p), rfl⟩
            ⟨a, p, hap, rfl⟩ hne2).unique ⟨hx_pb, hxap⟩ ⟨refl_left p b, refl_right a p⟩)
        have heq2 := (hPP.existsUnique_inter ⟨x, b, fun h => hbap (h ▸ hxap), rfl⟩
          ⟨p, b, fun h => hbap (h ▸ refl_right a p), rfl⟩ hne_xb_pb).unique
          ⟨hb'_xb, (himg_spec b hbL hbap).1⟩ ⟨refl_right x b, refl_right p b⟩
        exact himg_ne_b b hbL hbap heq2
      have hxb_not_mem : ∀ (x : P) (hxL : x ∉ L) (hxp : x ≠ p) (b : P) (hbL : b ∉ L)
          (hbap : b ∉ line a p) (hxap : x ∈ line a p),
          xb x hxL b hbL hbap hxap ∉ insert p L := by
        intro x hxL hxp b hbL hbap hxap hmem
        rcases hmem with hp_eq | hL_mem
        · have hp_mb' : p ∈ line (mu x hxL b hbL hbap hxap) (img b hbL hbap) :=
            hp_eq ▸ (hxb_spec x hxL b hbL hbap hxap).2
          have hb'_ne_p : img b hbL hbap ≠ p := fun h => himg_not_mem b hbL hbap (Or.inl h)
          have hline1 : line (mu x hxL b hbL hbap hxap) (img b hbL hbap) = line p b := by
            have h1 : line p (img b hbL hbap) = line p b :=
              line_eq_of_mem (refl_left p b) (himg_spec b hbL hbap).1 hb'_ne_p.symm
            rw [← h1]
            exact (line_eq_of_mem hp_mb' (refl_right _ _) hb'_ne_p.symm).symm
          have hm_pb : mu x hxL b hbL hbap hxap ∈ line p b := hline1 ▸ refl_left _ _
          have hne_xb_pb : line x b ≠ line p b := fun h => hxp (by
            have hx_pb : x ∈ line p b := h ▸ refl_left x b
            have hne2 : line p b ≠ line a p := fun h2 => hbap (h2 ▸ refl_right p b)
            exact (hPP.existsUnique_inter ⟨p, b, fun h2 => hbap (h2 ▸ refl_right a p), rfl⟩
              ⟨a, p, hap, rfl⟩ hne2).unique ⟨hx_pb, hxap⟩ ⟨refl_left p b, refl_right a p⟩)
          have hm_b := (hPP.existsUnique_inter ⟨x, b, fun h => hbap (h ▸ hxap), rfl⟩
            ⟨p, b, fun h => hbap (h ▸ refl_right a p), rfl⟩ hne_xb_pb).unique
            ⟨(hmu_spec x hxL b hbL hbap hxap).2, hm_pb⟩ ⟨refl_right x b, refl_right p b⟩
          exact hbL (hm_b ▸ (hmu_spec x hxL b hbL hbap hxap).1)
        · have hne : L ≠ line (mu x hxL b hbL hbap hxap) (img b hbL hbap) :=
            fun h => himg_not_mem b hbL hbap (Or.inr (h ▸ refl_right _ _))
          have heq := (hPP.existsUnique_inter hL
            ⟨mu x hxL b hbL hbap hxap, img b hbL hbap, hmu_ne_img x hxL b hbL hbap hxap, rfl⟩
            hne).unique ⟨hL_mem, (hxb_spec x hxL b hbL hbap hxap).2⟩
            ⟨(hmu_spec x hxL b hbL hbap hxap).1, refl_left _ _⟩
          have hm_ap : mu x hxL b hbL hbap hxap ∈ line a p :=
            heq ▸ (hxb_spec x hxL b hbL hbap hxap).1
          have hne2 : line x b ≠ line a p := fun h => hbap (h ▸ refl_right x b)
          have hm_x := (hPP.existsUnique_inter ⟨x, b, fun h => hbap (h ▸ hxap), rfl⟩
            ⟨a, p, hap, rfl⟩ hne2).unique
            ⟨(hmu_spec x hxL b hbL hbap hxap).2, hm_ap⟩ ⟨refl_left x b, hxap⟩
          exact hxL (hm_x ▸ (hmu_spec x hxL b hbL hbap hxap).1)
      -- Helper: Desargues application for two points `b, c ∉ L ∪ line a p` with `c ∉ line p b`
      have hbc_inter_L : ∀ (b : P) (hbL : b ∉ L) (hbap : b ∉ line a p)
          (c : P) (hcL : c ∉ L) (hcap : c ∉ line a p),
          c ∉ line p b →
          line b c ∩ line (img b hbL hbap) (img c hcL hcap) ⊆ L := by
        intro b hbL hbap c hcL hcap hcpb
        have hbp : p ≠ b := fun h => hbap (h ▸ refl_right a p)
        have hcp : p ≠ c := fun h => hcap (h ▸ refl_right a p)
        have hne_ab_a'b' : line a b ∩ line a' (img b hbL hbap) ⊆ L := by
          intro z ⟨hz1, hz2⟩
          have hne : line a b ≠ line a' (img b hbL hbap) := fun h => by
            have ha'_ab : a' ∈ line a b := h ▸ refl_left _ _
            have hne2 : line a b ≠ line a p := fun h2 => hbap (h2 ▸ refl_right a b)
            exact haa' ((hPP.existsUnique_inter ⟨a, b, fun h2 => hbap (h2 ▸ refl_left a p), rfl⟩
              ⟨a, p, hap, rfl⟩ hne2).unique ⟨ha'_ab, hline_ap ▸ ha'p⟩
              ⟨refl_left a b, refl_left a p⟩).symm
          have hlam_in : lam b hbL hbap ∈ line a' (img b hbL hbap) := by
            have h1 := (himg_spec b hbL hbap).2
            have hne3 : a' ≠ img b hbL hbap := fun h => hbap (by
              have ha'_pb : a' ∈ line p b := h ▸ (himg_spec b hbL hbap).1
              have hne4 : line p b ≠ line a p := fun h2 => hbap (h2 ▸ refl_right p b)
              exact absurd ((hPP.existsUnique_inter ⟨p, b, hbp, rfl⟩ ⟨a, p, hap, rfl⟩ hne4).unique
                ⟨ha'_pb, hline_ap ▸ ha'p⟩ ⟨refl_left p b, refl_right a p⟩) ha'p_ne)
            exact mem_line_left_of_mem h1 hne3
          have heq := (hPP.existsUnique_inter ⟨a, b, fun h => hbap (h ▸ refl_left a p), rfl⟩
            ⟨a', img b hbL hbap, fun h => hbap (by
              have ha'_pb : a' ∈ line p b := h ▸ (himg_spec b hbL hbap).1
              have hne4 : line p b ≠ line a p := fun h2 => hbap (h2 ▸ refl_right p b)
              exact absurd ((hPP.existsUnique_inter ⟨p, b, hbp, rfl⟩ ⟨a, p, hap, rfl⟩ hne4).unique
                ⟨ha'_pb, hline_ap ▸ ha'p⟩ ⟨refl_left p b, refl_right a p⟩) ha'p_ne), rfl⟩
            hne).unique ⟨hz1, hz2⟩ ⟨(hlam_spec b hbL hbap).2, hlam_in⟩
          exact heq ▸ (hlam_spec b hbL hbap).1
        have hne_ac_a'c' : line a c ∩ line a' (img c hcL hcap) ⊆ L := by
          intro z ⟨hz1, hz2⟩
          have hne : line a c ≠ line a' (img c hcL hcap) := fun h => by
            have ha'_ac : a' ∈ line a c := h ▸ refl_left _ _
            have hne2 : line a c ≠ line a p := fun h2 => hcap (h2 ▸ refl_right a c)
            exact haa' ((hPP.existsUnique_inter ⟨a, c, fun h2 => hcap (h2 ▸ refl_left a p), rfl⟩
              ⟨a, p, hap, rfl⟩ hne2).unique ⟨ha'_ac, hline_ap ▸ ha'p⟩
              ⟨refl_left a c, refl_left a p⟩).symm
          have hlam_in : lam c hcL hcap ∈ line a' (img c hcL hcap) := by
            have h1 := (himg_spec c hcL hcap).2
            have hne3 : a' ≠ img c hcL hcap := fun h => hcap (by
              have ha'_pc : a' ∈ line p c := h ▸ (himg_spec c hcL hcap).1
              have hne4 : line p c ≠ line a p := fun h2 => hcap (h2 ▸ refl_right p c)
              exact absurd ((hPP.existsUnique_inter ⟨p, c, hcp, rfl⟩ ⟨a, p, hap, rfl⟩ hne4).unique
                ⟨ha'_pc, hline_ap ▸ ha'p⟩ ⟨refl_left p c, refl_right a p⟩) ha'p_ne)
            exact mem_line_left_of_mem h1 hne3
          have heq := (hPP.existsUnique_inter ⟨a, c, fun h => hcap (h ▸ refl_left a p), rfl⟩
            ⟨a', img c hcL hcap, fun h => hcap (by
              have ha'_pc : a' ∈ line p c := h ▸ (himg_spec c hcL hcap).1
              have hne4 : line p c ≠ line a p := fun h2 => hcap (h2 ▸ refl_right p c)
              exact absurd ((hPP.existsUnique_inter ⟨p, c, hcp, rfl⟩ ⟨a, p, hap, rfl⟩ hne4).unique
                ⟨ha'_pc, hline_ap ▸ ha'p⟩ ⟨refl_left p c, refl_right a p⟩) ha'p_ne), rfl⟩
            hne).unique ⟨hz1, hz2⟩ ⟨(hlam_spec c hcL hcap).2, hlam_in⟩
          exact heq ▸ (hlam_spec c hcL hcap).1
        exact hDes (line p b) (line a p) (line p c)
          ⟨p, b, hbp, rfl⟩ ⟨a, p, hap, rfl⟩ ⟨p, c, hcp, rfl⟩
          (refl_left p b) (refl_right a p) (refl_left p c)
          (fun h => hbL (h ▸ refl_right p b)) hne_ap_L (fun h => hcL (h ▸ refl_right p c))
          (fun h => hbap (h ▸ refl_right p b)) (fun h => hcpb (h.symm ▸ refl_right p c))
          (fun h => hcap (h.symm ▸ refl_right p c))
          b (img b hbL hbap) a a' c (img c hcL hcap)
          (refl_right p b) (himg_spec b hbL hbap).1 (himg_ne_b b hbL hbap).symm
          (fun | Or.inl h => hbp h.symm | Or.inr h => hbL h) (himg_not_mem b hbL hbap)
          (refl_left a p) (hline_ap ▸ ha'p) haa' ha ha'
          (refl_right p c) (himg_spec c hcL hcap).1 (himg_ne_b c hcL hcap).symm
          (fun | Or.inl h => hcp h.symm | Or.inr h => hcL h) (himg_not_mem c hcL hcap)
          (by rw [line_comm b a, line_comm (img b hbL hbap) a']; exact hne_ab_a'b')
          hne_ac_a'c'
      -- Claim 34.5.6: `xb x b = xb x c` when `c ∉ line p b`
      have hclaim6 : ∀ (x : P) (hxL : x ∉ L) (hxp : x ≠ p) (hxap : x ∈ line a p)
          (b : P) (hbL : b ∉ L) (hbap : b ∉ line a p)
          (c : P) (hcL : c ∉ L) (hcap : c ∉ line a p),
          c ∉ line p b →
          xb x hxL b hbL hbap hxap = xb x hxL c hcL hcap hxap := by
        intro x hxL hxp hxap b hbL hbap c hcL hcap hcpb
        have hbp : p ≠ b := fun h => hbap (h ▸ refl_right a p)
        have hcp : p ≠ c := fun h => hcap (h ▸ refl_right a p)
        have hbc := hbc_inter_L b hbL hbap c hcL hcap hcpb
        have hbx : line b x ∩ line (img b hbL hbap) (xb x hxL b hbL hbap hxap) ⊆ L := by
          intro z ⟨hz1, hz2⟩
          have hne : line b x ≠ line (img b hbL hbap) (xb x hxL b hbL hbap hxap) := fun h => by
            have hb'_bx : img b hbL hbap ∈ line b x := h ▸ refl_left _ _
            have hne2 : line b x ≠ line p b := fun h2 => hxp (by
              have hx_pb : x ∈ line p b := h2 ▸ refl_right b x
              have hne3 : line p b ≠ line a p := fun h3 => hbap (h3 ▸ refl_right p b)
              exact (hPP.existsUnique_inter ⟨p, b, hbp, rfl⟩ ⟨a, p, hap, rfl⟩ hne3).unique
                ⟨hx_pb, hxap⟩ ⟨refl_left p b, refl_right a p⟩)
            exact himg_ne_b b hbL hbap ((hPP.existsUnique_inter
              ⟨b, x, fun h2 => hbap (h2.symm ▸ hxap), rfl⟩ ⟨p, b, hbp, rfl⟩ hne2).unique
              ⟨hb'_bx, (himg_spec b hbL hbap).1⟩ ⟨refl_left b x, refl_right p b⟩)
          have hmu_in : mu x hxL b hbL hbap hxap ∈
              line (img b hbL hbap) (xb x hxL b hbL hbap hxap) := by
            have h1 := (hxb_spec x hxL b hbL hbap hxap).2
            have hne3 : img b hbL hbap ≠ xb x hxL b hbL hbap hxap := fun h => by
              have hb'_ap : img b hbL hbap ∈ line a p := h ▸ (hxb_spec x hxL b hbL hbap hxap).1
              have hne4 : line p b ≠ line a p := fun h2 => hbap (h2 ▸ refl_right p b)
              exact himg_not_mem b hbL hbap (Or.inl ((hPP.existsUnique_inter
                ⟨p, b, hbp, rfl⟩ ⟨a, p, hap, rfl⟩ hne4).unique
                ⟨(himg_spec b hbL hbap).1, hb'_ap⟩ ⟨refl_left p b, refl_right a p⟩))
            exact mem_line_left_of_mem h1 hne3
          have heq := (hPP.existsUnique_inter ⟨b, x, fun h => hbap (h.symm ▸ hxap), rfl⟩
            ⟨img b hbL hbap, xb x hxL b hbL hbap hxap, fun h => by
              have hb'_ap : img b hbL hbap ∈ line a p := h ▸ (hxb_spec x hxL b hbL hbap hxap).1
              have hne4 : line p b ≠ line a p := fun h2 => hbap (h2 ▸ refl_right p b)
              exact himg_not_mem b hbL hbap (Or.inl ((hPP.existsUnique_inter
                ⟨p, b, hbp, rfl⟩ ⟨a, p, hap, rfl⟩ hne4).unique
                ⟨(himg_spec b hbL hbap).1, hb'_ap⟩ ⟨refl_left p b, refl_right a p⟩)), rfl⟩
            hne).unique ⟨hz1, hz2⟩ ⟨by rw [line_comm]; exact (hmu_spec x hxL b hbL hbap hxap).2,
              hmu_in⟩
          exact heq ▸ (hmu_spec x hxL b hbL hbap hxap).1
        have hcx : line c x ∩ line (img c hcL hcap) (xb x hxL b hbL hbap hxap) ⊆ L :=
          hDes (line p c) (line p b) (line a p)
            ⟨p, c, hcp, rfl⟩ ⟨p, b, hbp, rfl⟩ ⟨a, p, hap, rfl⟩
            (refl_left p c) (refl_left p b) (refl_right a p)
            (fun h => hcL (h ▸ refl_right p c)) (fun h => hbL (h ▸ refl_right p b)) hne_ap_L
            (fun h => hcpb (h ▸ refl_right p c)) (fun h => hcap (h ▸ refl_right p c))
            (fun h => hbap (h ▸ refl_right p b))
            c (img c hcL hcap) b (img b hbL hbap) x (xb x hxL b hbL hbap hxap)
            (refl_right p c) (himg_spec c hcL hcap).1 (himg_ne_b c hcL hcap).symm
            (fun | Or.inl h => hcp h.symm | Or.inr h => hcL h) (himg_not_mem c hcL hcap)
            (refl_right p b) (himg_spec b hbL hbap).1 (himg_ne_b b hbL hbap).symm
            (fun | Or.inl h => hbp h.symm | Or.inr h => hbL h) (himg_not_mem b hbL hbap)
            hxap (hxb_spec x hxL b hbL hbap hxap).1 (hxb_ne_x x hxL hxp b hbL hbap hxap).symm
            (fun | Or.inl h => hxp h | Or.inr h => hxL h)
            (hxb_not_mem x hxL hxp b hbL hbap hxap)
            (by rw [line_comm c b, line_comm (img c hcL hcap) (img b hbL hbap)]; exact hbc) hbx
        -- The intersection `line c x ∩ line (img c) (xb x b)` is a point on `L ∩ line x c`,
        -- hence equals `mu x c`!
        have hne_cx : line c x ≠ line (img c hcL hcap) (xb x hxL b hbL hbap hxap) := fun h => by
          have hc'_cx : img c hcL hcap ∈ line c x := h ▸ refl_left _ _
          have hne2 : line c x ≠ line p c := fun h2 => hxp (by
            have hx_pc : x ∈ line p c := h2 ▸ refl_right c x
            have hne3 : line p c ≠ line a p := fun h3 => hcap (h3 ▸ refl_right p c)
            exact (hPP.existsUnique_inter ⟨p, c, hcp, rfl⟩ ⟨a, p, hap, rfl⟩ hne3).unique
              ⟨hx_pc, hxap⟩ ⟨refl_left p c, refl_right a p⟩)
          exact himg_ne_b c hcL hcap ((hPP.existsUnique_inter
            ⟨c, x, fun h2 => hcap (h2.symm ▸ hxap), rfl⟩ ⟨p, c, hcp, rfl⟩ hne2).unique
            ⟨hc'_cx, (himg_spec c hcL hcap).1⟩ ⟨refl_left c x, refl_right p c⟩)
        obtain ⟨m, ⟨hm1, hm2⟩, -⟩ := hPP.existsUnique_inter
          ⟨c, x, fun h => hcap (h.symm ▸ hxap), rfl⟩
          ⟨img c hcL hcap, xb x hxL b hbL hbap hxap, fun h => by
            have hc'_ap : img c hcL hcap ∈ line a p := h ▸ (hxb_spec x hxL b hbL hbap hxap).1
            have hne4 : line p c ≠ line a p := fun h2 => hcap (h2 ▸ refl_right p c)
            exact himg_not_mem c hcL hcap (Or.inl ((hPP.existsUnique_inter
              ⟨p, c, hcp, rfl⟩ ⟨a, p, hap, rfl⟩ hne4).unique
              ⟨(himg_spec c hcL hcap).1, hc'_ap⟩ ⟨refl_left p c, refl_right a p⟩)), rfl⟩ hne_cx
        have hmL : m ∈ L := hcx ⟨hm1, hm2⟩
        have hmeq : m = mu x hxL c hcL hcap hxap :=
          (hmu_ex x hxL c hcL hcap hxap).unique ⟨hmL, by rwa [line_comm]⟩
            (hmu_spec x hxL c hcL hcap hxap)
        have hxb_in : xb x hxL b hbL hbap hxap ∈
            line (mu x hxL c hcL hcap hxap) (img c hcL hcap) := by
          rw [← hmeq, line_comm]
          exact mem_line_right_of_mem hm2 (fun h =>
            himg_not_mem c hcL hcap (Or.inr (h ▸ hmL)))
        exact hxb_uniq x hxL c hcL hcap hxap (hxb_spec x hxL b hbL hbap hxap).1 hxb_in
      -- Claim 34.5.7 & 34.5.8 combined: `xb x b = xb x c` for ALL `b, c ∉ L ∪ line a p`!
      have hclaim8 : ∀ (x : P) (hxL : x ∉ L) (hxp : x ≠ p) (hxap : x ∈ line a p)
          (b : P) (hbL : b ∉ L) (hbap : b ∉ line a p)
          (c : P) (hcL : c ∉ L) (hcap : c ∉ line a p),
          xb x hxL b hbL hbap hxap = xb x hxL c hcL hcap hxap := by
        intro x hxL hxp hxap b hbL hbap c hcL hcap
        by_cases hcpb : c ∉ line p b
        · exact hclaim6 x hxL hxp hxap b hbL hbap c hcL hcap hcpb
        · push Not at hcpb
          -- Pick a point `d ∉ L ∪ line a p ∪ line p b` using Proposition 1.4.3 and `IsLong P 4`
          obtain ⟨d, hdL, hdap, hdpb⟩ : ∃ d : P, d ∉ L ∧ d ∉ line a p ∧ d ∉ line p b := by
            classical
            by_contra hcov; push Not at hcov
            let ℱ : Finset (Set P) := {L, line a p, line p b}
            have hcard : ℱ.card ≤ 3 := by
              calc ℱ.card ≤ ({line a p, line p b} : Finset (Set P)).card + 1 :=
                    Finset.card_insert_le _ _
                _ ≤ ({line p b} : Finset (Set P)).card + 1 + 1 :=
                    Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                _ = 3 := by norm_num
            have hlong : IsLong P ((ℱ.card + 1 : ℕ) : Cardinal.{u}) := fun S hS =>
              le_trans (by exact_mod_cast Nat.add_le_add_right hcard 1) (h4 S hS)
            obtain ⟨F, hF, hFsub⟩ := exists_subset_of_subset_biUnion_flats isFlat_univ
              ⟨L, by simp [ℱ]⟩ (by
                intro F hF; simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hF
                rcases hF with rfl | rfl | rfl
                · exact isFlat_of_isLine hL
                · exact isFlat_line a p
                · exact isFlat_line p b)
              (by
                intro z _; simp only [Set.mem_iUnion, exists_prop]
                by_cases hzL : z ∈ L
                · exact ⟨L, by simp [ℱ], hzL⟩
                by_cases hzap : z ∈ line a p
                · exact ⟨line a p, by simp [ℱ], hzap⟩
                · exact ⟨line p b, by simp [ℱ], hcov z hzL hzap⟩) hlong
            simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hF
            rcases hF with rfl | rfl | rfl
            · obtain ⟨w, hw⟩ := hPP.exists_not_mem_line hL; exact hw (hFsub (Set.mem_univ w))
            · obtain ⟨w, hw⟩ := hPP.exists_not_mem_line ⟨a, p, hap, rfl⟩
              exact hw (hFsub (Set.mem_univ w))
            · obtain ⟨w, hw⟩ := hPP.exists_not_mem_line
                ⟨p, b, fun h => hbap (h ▸ refl_right a p), rfl⟩
              exact hw (hFsub (Set.mem_univ w))
          have hdpc : d ∉ line p c := by
            intro h
            have hcp : p ≠ c := fun h1 => hcap (h1 ▸ refl_right a p)
            have hline : line p c = line p b := line_eq_of_mem (refl_left p b) hcpb hcp
            exact hdpb (hline ▸ h)
          exact (hclaim6 x hxL hxp hxap b hbL hbap d hdL hdap hdpb).trans
            (hclaim6 x hxL hxp hxap c hcL hcap d hdL hdap hdpc).symm
      -- Pick a fixed basepoint `b₀ ∉ L ∪ line a p`
      obtain ⟨b₀, hb₀L, hb₀ap⟩ : ∃ b₀ : P, b₀ ∉ L ∧ b₀ ∉ line a p := by
        classical
        by_contra hcov; push Not at hcov
        let ℱ : Finset (Set P) := {L, line a p}
        have hcard : ℱ.card ≤ 2 := by
          calc ℱ.card ≤ ({L} : Finset (Set P)).card + 1 := Finset.card_insert_le _ _
            _ = 2 := by norm_num
        have hlong : IsLong P ((ℱ.card + 1 : ℕ) : Cardinal.{u}) := fun S hS =>
          le_trans (by exact_mod_cast Nat.add_le_add_right hcard 1) (hPP.isLong_three S hS)
        obtain ⟨F, hF, hFsub⟩ := exists_subset_of_subset_biUnion_flats isFlat_univ
          ⟨L, by simp [ℱ]⟩ (by
            intro F hF; simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hF
            rcases hF with rfl | rfl
            · exact isFlat_of_isLine hL
            · exact isFlat_line a p)
          (by
            intro z _; simp only [Set.mem_iUnion, exists_prop]
            by_cases hzL : z ∈ L
            · exact ⟨L, by simp [ℱ], hzL⟩
            · exact ⟨line a p, by simp [ℱ], hcov z hzL⟩) hlong
        simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hF
        rcases hF with rfl | rfl
        · obtain ⟨w, hw⟩ := hPP.exists_not_mem_line hL; exact hw (hFsub (Set.mem_univ w))
        · obtain ⟨w, hw⟩ := hPP.exists_not_mem_line ⟨a, p, hap, rfl⟩
          exact hw (hFsub (Set.mem_univ w))
      -- Define `F : P → P`
      classical
      let f : P → P := fun x =>
        if hxL : x ∈ L then x
        else if hxp : x = p then p
        else if hxap : x ∈ line a p then xb x hxL b₀ hb₀L hb₀ap hxap
        else img x hxL hxap
      have hfL : ∀ x ∈ L, f x = x := fun x hxL => dite_eq_left hxL
      have hfp : f p = p := by
        by_cases hpL : p ∈ L
        · exact hfL p hpL
        · simp [f, hpL]
      have hf_ap : ∀ (x : P) (hxL : x ∉ L) (hxp : x ≠ p) (hxap : x ∈ line a p),
          f x = xb x hxL b₀ hb₀L hb₀ap hxap := fun x hxL hxp hxap => by
        simp [f, hxL, hxp, hxap]
      have hf_out : ∀ (x : P) (hxL : x ∉ L) (hxap : x ∉ line a p),
          f x = img x hxL hxap := fun x hxL hxap => by
        have hxp : x ≠ p := fun h => hxap (h ▸ refl_right a p)
        simp [f, hxL, hxp, hxap]
      have hfa : f a = a' := by
        rw [hf_ap a haL hap (refl_left a p)]
        symm
        apply hxb_uniq a haL b₀ hb₀L hb₀ap (refl_left a p) (hline_ap ▸ ha'p)
        have hmu_eq : mu a haL b₀ hb₀L hb₀ap (refl_left a p) = lam b₀ hb₀L hb₀ap :=
          (hlam_ex b₀ hb₀L hb₀ap).unique (hmu_spec a haL b₀ hb₀L hb₀ap (refl_left a p))
            (hlam_spec b₀ hb₀L hb₀ap)
        rw [hmu_eq]
        have hne : lam b₀ hb₀L hb₀ap ≠ img b₀ hb₀L hb₀ap :=
          fun h => himg_not_mem b₀ hb₀L hb₀ap (Or.inr (h ▸ (hlam_spec b₀ hb₀L hb₀ap).1))
        exact mem_line_right_of_mem (himg_spec b₀ hb₀L hb₀ap).2 hne
      -- Show `f` is injective and surjective (by reversing the construction, or directly)
      -- First show `f x ∈ line p x` for all `x`
      have hf_line_px : ∀ x : P, f x ∈ line p x := by
        intro x
        by_cases hxL : x ∈ L
        · rw [hfL x hxL]; exact refl_right p x
        by_cases hxp : x = p
        · rw [hxp, hfp]; exact refl_left p p
        by_cases hxap : x ∈ line a p
        · rw [hf_ap x hxL hxp hxap]
          have h1 : line p x = line a p := by
            rw [hline_ap]; exact line_eq_of_mem (refl_left p a) (hline_ap ▸ hxap) (Ne.symm hxp)
          rw [h1]; exact (hxb_spec x hxL b₀ hb₀L hb₀ap hxap).1
        · rw [hf_out x hxL hxap]; exact (himg_spec x hxL hxap).1
      -- Show `f` maps every line `Λ` to a subset of a line `Λ'`
      have hf_map_line : ∀ Λ : Set P, IsLine Λ → ∃ Λ' : Set P, IsLine Λ' ∧ f '' Λ ⊆ Λ' := by
        intro Λ hΛ
        by_cases hΛL : Λ = L
        · refine ⟨L, hL, ?_⟩
          rintro _ ⟨x, hx, rfl⟩; rw [hΛL] at hx; rwa [hfL x hx]
        by_cases hpΛ : p ∈ Λ
        · refine ⟨Λ, hΛ, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          by_cases hxp : x = p
          · rw [hxp, hfp]; exact hpΛ
          · rw [← hΛ.line_eq hpΛ hx (Ne.symm hxp)]; exact hf_line_px x
        obtain ⟨l, ⟨hlΛ, hlL⟩, -⟩ := hPP.existsUnique_inter hΛ hL hΛL
        by_cases hl_ap : l ∉ line a p
        · have hne_Λ_ap : Λ ≠ line a p := fun h => hpΛ (h ▸ refl_right a p)
          obtain ⟨x, ⟨hxΛ, hxap⟩, -⟩ := hPP.existsUnique_inter hΛ ⟨a, p, hap, rfl⟩ hne_Λ_ap
          have hxL : x ∉ L := fun h => hl_ap (by
            have hxl := (hPP.existsUnique_inter hΛ hL hΛL).unique ⟨hxΛ, h⟩ ⟨hlΛ, hlL⟩
            exact hxl ▸ hxap)
          have hxp : x ≠ p := fun h => hpΛ (h ▸ hxΛ)
          have hfx_ne_l : f x ≠ l := fun h => by
            rw [hf_ap x hxL hxp hxap] at h
            exact hxb_not_mem x hxL hxp b₀ hb₀L hb₀ap hxap (Or.inr (h ▸ hlL))
          refine ⟨line l (f x), ⟨l, f x, hfx_ne_l.symm, rfl⟩, ?_⟩
          rintro _ ⟨b, hbΛ, rfl⟩
          by_cases hbl : b = l
          · rw [hbl, hfL l hlL]; exact refl_left l (f x)
          by_cases hbx : b = x
          · rw [hbx]; exact refl_right l (f x)
          have hbL : b ∉ L := fun h => hbl ((hPP.existsUnique_inter hΛ hL hΛL).unique
            ⟨hbΛ, h⟩ ⟨hlΛ, hlL⟩)
          have hbap : b ∉ line a p := fun h => hbx ((hPP.existsUnique_inter hΛ ⟨a, p, hap, rfl⟩
            hne_Λ_ap).unique ⟨hbΛ, h⟩ ⟨hxΛ, hxap⟩)
          rw [hf_out b hbL hbap, hf_ap x hxL hxp hxap,
            hclaim8 x hxL hxp hxap b₀ hb₀L hb₀ap b hbL hbap]
          have hmu_eq : mu x hxL b hbL hbap hxap = l :=
            (hmu_ex x hxL b hbL hbap hxap).unique (hmu_spec x hxL b hbL hbap hxap)
              ⟨hlL, by rw [hΛ.line_eq hxΛ hbΛ (Ne.symm hbx)]; exact hlΛ⟩
          have hxb_in := (hxb_spec x hxL b hbL hbap hxap).2
          rw [hmu_eq] at hxb_in
          have hne_lxb : l ≠ xb x hxL b hbL hbap hxap := fun h =>
            hxb_not_mem x hxL hxp b hbL hbap hxap (Or.inr (h ▸ hlL))
          exact mem_line_right_of_mem hxb_in hne_lxb
        · push Not at hl_ap
          obtain ⟨b, hbΛ, hbl⟩ := hΛ.exists_ne l
          have hbL : b ∉ L := fun h => hbl ((hPP.existsUnique_inter hΛ hL hΛL).unique
            ⟨hbΛ, h⟩ ⟨hlΛ, hlL⟩)
          have hbap : b ∉ line a p := fun h => hpΛ (by
            have hline_eq : Λ = line a p := (hΛ.line_eq hlΛ hbΛ hbl.symm).symm.trans
              (line_eq_of_mem hl_ap h hbl.symm)
            rw [hline_eq]; exact refl_right a p)
          have hfb_ne_l : f b ≠ l := fun h => by
            rw [hf_out b hbL hbap] at h
            exact himg_not_mem b hbL hbap (Or.inr (h ▸ hlL))
          refine ⟨line l (f b), ⟨l, f b, hfb_ne_l.symm, rfl⟩, ?_⟩
          rintro _ ⟨c, hcΛ, rfl⟩
          by_cases hcl : c = l
          · rw [hcl, hfL l hlL]; exact refl_left l (f b)
          by_cases hcb : c = b
          · rw [hcb]; exact refl_right l (f b)
          have hcL : c ∉ L := fun h => hcl ((hPP.existsUnique_inter hΛ hL hΛL).unique
            ⟨hcΛ, h⟩ ⟨hlΛ, hlL⟩)
          have hcap : c ∉ line a p := fun h => hpΛ (by
            have hline_eq : Λ = line a p := (hΛ.line_eq hlΛ hcΛ (Ne.symm hcl)).symm.trans
              (line_eq_of_mem hl_ap h (Ne.symm hcl))
            rw [hline_eq]; exact refl_right a p)
          have hcpb : c ∉ line p b := fun h => hpΛ (by
            have hline_eq : Λ = line p b := (hΛ.line_eq hbΛ hcΛ (Ne.symm hcb)).symm.trans
              (line_eq_of_mem (refl_right p b) h (Ne.symm hcb))
            rw [hline_eq]; exact refl_left p b)
          rw [hf_out b hbL hbap, hf_out c hcL hcap]
          have hbc := hbc_inter_L b hbL hbap c hcL hcap hcpb
          have hne_bc : line b c ≠ line (img b hbL hbap) (img c hcL hcap) := fun h => by
            have hb'_bc : img b hbL hbap ∈ line b c := h ▸ refl_left _ _
            have hne2 : line b c ≠ line p b := fun h2 => hpΛ (by
              rw [← hΛ.line_eq hbΛ hcΛ (Ne.symm hcb), h2]; exact refl_left p b)
            exact himg_ne_b b hbL hbap ((hPP.existsUnique_inter
              ⟨b, c, Ne.symm hcb, rfl⟩ ⟨p, b, fun h2 => hbap (h2 ▸ refl_right a p), rfl⟩
              hne2).unique ⟨hb'_bc, (himg_spec b hbL hbap).1⟩ ⟨refl_left b c, refl_right p b⟩)
          have hne_b'c' : img b hbL hbap ≠ img c hcL hcap := fun h => by
            have hne2 : line p b ≠ line p c := fun h2 => hcpb (h2 ▸ refl_right p c)
            exact himg_not_mem b hbL hbap (Or.inl ((hPP.existsUnique_inter
              ⟨p, b, fun h2 => hbap (h2 ▸ refl_right a p), rfl⟩
              ⟨p, c, fun h2 => hcap (h2 ▸ refl_right a p), rfl⟩ hne2).unique
              ⟨(himg_spec b hbL hbap).1, h ▸ (himg_spec c hcL hcap).1⟩
              ⟨refl_left p b, refl_left p c⟩))
          obtain ⟨q, ⟨hq1, hq2⟩, -⟩ := hPP.existsUnique_inter ⟨b, c, Ne.symm hcb, rfl⟩
            ⟨img b hbL hbap, img c hcL hcap, hne_b'c', rfl⟩ hne_bc
          have hqL : q ∈ L := hbc ⟨hq1, hq2⟩
          have hql : q = l := (hPP.existsUnique_inter hΛ hL hΛL).unique
            ⟨by rw [← hΛ.line_eq hbΛ hcΛ (Ne.symm hcb)]; exact hq1, hqL⟩ ⟨hlΛ, hlL⟩
          rw [hql] at hq2
          rw [line_comm]
          exact mem_line_right_of_mem hq2
            (fun h => himg_not_mem b hbL hbap (Or.inr (h ▸ hlL)))
      -- Show `f` is bijective: injectivity + surjectivity
      have hf_inj : Function.Injective f := by
        intro x y hxy
        by_contra hne
        -- If `f x = f y`, consider `line x y`:
        -- its image is contained in a line, and `f x ∈ line p x ∩ line p y`.
        -- Case 1: `y ∉ line p x`. Then `line p x ≠ line p y`, so `f x = p`,
        -- hence `x = p` or `y = p`...
        by_cases hy_px : y ∈ line p x
        · -- `x, y` lie on the same line through `p`
          by_cases hxL : x ∈ L
          · by_cases hyL : y ∈ L
            · rw [hfL x hxL, hfL y hyL] at hxy; exact hne hxy
            · rw [hfL x hxL] at hxy
              by_cases hyp : y = p
              · rw [hyp, hfp] at hxy; exact hne (hxy.trans hyp.symm)
              · by_cases hyap : y ∈ line a p
                · rw [hf_ap y hyL hyp hyap] at hxy
                  exact hxb_not_mem y hyL hyp b₀ hb₀L hb₀ap hyap (Or.inr (hxy ▸ hxL))
                · rw [hf_out y hyL hyap] at hxy
                  exact himg_not_mem y hyL hyap (Or.inr (hxy ▸ hxL))
          · by_cases hyL : y ∈ L
            · rw [hfL y hyL] at hxy
              by_cases hxp : x = p
              · rw [hxp, hfp] at hxy; exact hne (hxp.trans hxy)
              · by_cases hxap : x ∈ line a p
                · rw [hf_ap x hxL hxp hxap] at hxy
                  exact hxb_not_mem x hxL hxp b₀ hb₀L hb₀ap hxap (Or.inr (hxy.symm ▸ hyL))
                · rw [hf_out x hxL hxap] at hxy
                  exact himg_not_mem x hxL hxap (Or.inr (hxy.symm ▸ hyL))
            · by_cases hxp : x = p
              · rw [hxp, hfp] at hxy
                have hyp : y ≠ p := fun h => hne (hxp.trans h.symm)
                by_cases hyap : y ∈ line a p
                · rw [hf_ap y hyL hyp hyap] at hxy
                  exact hxb_not_mem y hyL hyp b₀ hb₀L hb₀ap hyap (Or.inl hxy.symm)
                · rw [hf_out y hyL hyap] at hxy
                  exact himg_not_mem y hyL hyap (Or.inl hxy.symm)
              · by_cases hyp : y = p
                · rw [hyp, hfp] at hxy
                  by_cases hxap : x ∈ line a p
                  · rw [hf_ap x hxL hxp hxap] at hxy
                    exact hxb_not_mem x hxL hxp b₀ hb₀L hb₀ap hxap (Or.inl hxy)
                  · rw [hf_out x hxL hxap] at hxy
                    exact himg_not_mem x hxL hxap (Or.inl hxy)
                · by_cases hxap : x ∈ line a p
                  · have hyap : y ∈ line a p := by
                      have h1 : line p x = line a p := by
                        rw [hline_ap]; exact line_eq_of_mem (refl_left p a)
                          (hline_ap ▸ hxap) (Ne.symm hxp)
                      rwa [h1] at hy_px
                    rw [hf_ap x hxL hxp hxap, hf_ap y hyL hyp hyap] at hxy
                    have hne_mb' : line (mu x hxL b₀ hb₀L hb₀ap hxap) (img b₀ hb₀L hb₀ap) =
                        line (mu y hyL b₀ hb₀L hb₀ap hyap) (img b₀ hb₀L hb₀ap) := by
                      have h1 := (hxb_spec x hxL b₀ hb₀L hb₀ap hxap).2
                      have h2 := (hxb_spec y hyL b₀ hb₀L hb₀ap hyap).2
                      have hne3 : img b₀ hb₀L hb₀ap ≠ xb x hxL b₀ hb₀L hb₀ap hxap := fun h => by
                        have hb'_ap : img b₀ hb₀L hb₀ap ∈ line a p :=
                          h ▸ (hxb_spec x hxL b₀ hb₀L hb₀ap hxap).1
                        have hne4 : line p b₀ ≠ line a p := fun h3 => hb₀ap (h3 ▸ refl_right p b₀)
                        exact himg_not_mem b₀ hb₀L hb₀ap (Or.inl ((hPP.existsUnique_inter
                          ⟨p, b₀, fun h3 => hb₀ap (h3 ▸ refl_right a p), rfl⟩
                          ⟨a, p, hap, rfl⟩ hne4).unique
                          ⟨(himg_spec b₀ hb₀L hb₀ap).1, hb'_ap⟩ ⟨refl_left p b₀, refl_right a p⟩))
                      rw [← line_eq_of_mem (refl_right _ _) h1 hne3,
                        hxy, line_eq_of_mem (refl_right _ _) h2 (hxy ▸ hne3)]
                    have hm_eq : mu x hxL b₀ hb₀L hb₀ap hxap = mu y hyL b₀ hb₀L hb₀ap hyap := by
                      have hne4 : L ≠ line (mu x hxL b₀ hb₀L hb₀ap hxap) (img b₀ hb₀L hb₀ap) :=
                        fun h => himg_not_mem b₀ hb₀L hb₀ap (Or.inr (h ▸ refl_right _ _))
                      exact (hPP.existsUnique_inter hL
                        ⟨_, _, hmu_ne_img x hxL b₀ hb₀L hb₀ap hxap, rfl⟩ hne4).unique
                        ⟨(hmu_spec x hxL b₀ hb₀L hb₀ap hxap).1, refl_left _ _⟩
                        ⟨(hmu_spec y hyL b₀ hb₀L hb₀ap hyap).1, hne_mb' ▸ refl_left _ _⟩
                    have hline_xb : line x b₀ = line y b₀ := by
                      have h1 := (hmu_spec x hxL b₀ hb₀L hb₀ap hxap).2
                      have h2 := (hmu_spec y hyL b₀ hb₀L hb₀ap hyap).2
                      have hmb₀ : mu x hxL b₀ hb₀L hb₀ap hxap ≠ b₀ :=
                        fun h => hb₀L (h ▸ (hmu_spec x hxL b₀ hb₀L hb₀ap hxap).1)
                      rw [← line_eq_of_mem h1 (refl_right x b₀) hmb₀, hm_eq,
                        line_eq_of_mem h2 (refl_right y b₀) (hm_eq ▸ hmb₀)]
                    have hne_xb_ap : line x b₀ ≠ line a p := fun h => hb₀ap (h ▸ refl_right x b₀)
                    exact hne ((hPP.existsUnique_inter
                      ⟨x, b₀, fun h => hb₀ap (h ▸ hxap), rfl⟩ ⟨a, p, hap, rfl⟩ hne_xb_ap).unique
                      ⟨refl_left x b₀, hxap⟩ ⟨hline_xb ▸ refl_left y b₀, hyap⟩)
                  · have hyap : y ∉ line a p := fun h => hxap (by
                      have h1 : line p x = line p y :=
                        line_eq_of_mem (refl_left p x) hy_px (Ne.symm hyp) |>.symm
                      have h2 : line p y = line a p := by
                        rw [hline_ap]; exact line_eq_of_mem (refl_left p a)
                          (hline_ap ▸ h) (Ne.symm hyp)
                      rw [← h2, ← h1]; exact refl_right p x)
                    rw [hf_out x hxL hxap, hf_out y hyL hyap] at hxy
                    have hne_la' : line (lam x hxL hxap) a' = line (lam y hyL hyap) a' := by
                      have h1 := (himg_spec x hxL hxap).2
                      have h2 := (himg_spec y hyL hyap).2
                      have hne3 : a' ≠ img x hxL hxap := fun h => hxap (by
                        have ha'_px : a' ∈ line p x := h ▸ (himg_spec x hxL hxap).1
                        have hne4 : line p x ≠ line a p := fun h3 => hxap (h3 ▸ refl_right p x)
                        exact absurd ((hPP.existsUnique_inter ⟨p, x, (Ne.symm hxp), rfl⟩
                          ⟨a, p, hap, rfl⟩ hne4).unique
                          ⟨ha'_px, hline_ap ▸ ha'p⟩ ⟨refl_left p x, refl_right a p⟩) ha'p_ne)
                      rw [← line_eq_of_mem (refl_right _ _) h1 hne3,
                        hxy, line_eq_of_mem (refl_right _ _) h2 (hxy ▸ hne3)]
                    have hl_eq : lam x hxL hxap = lam y hyL hyap := by
                      have hne4 : L ≠ line (lam x hxL hxap) a' :=
                        fun h => ha'L (h ▸ refl_right _ _)
                      exact (hPP.existsUnique_inter hL ⟨_, _, hlam_ne_a' x hxL hxap, rfl⟩
                        hne4).unique ⟨(hlam_spec x hxL hxap).1, refl_left _ _⟩
                        ⟨(hlam_spec y hyL hyap).1, hne_la' ▸ refl_left _ _⟩
                    have hline_ax : line a x = line a y := by
                      have h1 := (hlam_spec x hxL hxap).2
                      have h2 := (hlam_spec y hyL hyap).2
                      have hla : lam x hxL hxap ≠ a := fun h => haL (h ▸ (hlam_spec x hxL hxap).1)
                      rw [← line_eq_of_mem h1 (refl_left a x) hla, hl_eq,
                        line_eq_of_mem h2 (refl_left a y) (hl_eq ▸ hla)]
                    have hne_ax_px : line a x ≠ line p x := fun h => hxap (by
                      have ha_px : a ∈ line p x := h ▸ refl_left a x
                      rw [hline_ap]; exact mem_line_right_of_mem ha_px hap.symm)
                    exact hne ((hPP.existsUnique_inter
                      ⟨a, x, fun h => hxap (h ▸ refl_left a p), rfl⟩ ⟨p, x, (Ne.symm hxp), rfl⟩
                      hne_ax_px).unique ⟨refl_right a x, refl_right p x⟩
                      ⟨hline_ax ▸ refl_right a y, hy_px⟩)
        · -- `y ∉ line p x`
          have hyp : y ≠ p := fun h => hy_px (h ▸ refl_left p x)
          by_cases hxp : x = p
          · rw [hxp, hfp] at hxy
            by_cases hyL : y ∈ L
            · rw [hfL y hyL] at hxy; exact hyp hxy.symm
            · by_cases hyap : y ∈ line a p
              · rw [hf_ap y hyL hyp hyap] at hxy
                exact hxb_not_mem y hyL hyp b₀ hb₀L hb₀ap hyap (Or.inl hxy.symm)
              · rw [hf_out y hyL hyap] at hxy
                exact himg_not_mem y hyL hyap (Or.inl hxy.symm)
          · have hne_px_py : line p x ≠ line p y := fun h => hy_px (h ▸ refl_right p y)
            have hfxp : f x = p := (hPP.existsUnique_inter ⟨p, x, (Ne.symm hxp), rfl⟩
              ⟨p, y, hyp.symm, rfl⟩ hne_px_py).unique
              ⟨hf_line_px x, hxy ▸ hf_line_px y⟩ ⟨refl_left p x, refl_left p y⟩
            by_cases hxL : x ∈ L
            · rw [hfL x hxL] at hfxp; exact hxp hfxp
            · by_cases hxap : x ∈ line a p
              · rw [hf_ap x hxL hxp hxap] at hfxp
                exact hxb_not_mem x hxL hxp b₀ hb₀L hb₀ap hxap (Or.inl hfxp)
              · rw [hf_out x hxL hxap] at hfxp
                exact himg_not_mem x hxL hxap (Or.inl hfxp)
      -- Surjectivity of `f`
      have hf_surj : Function.Surjective f := by
        intro y
        by_cases hyL : y ∈ L
        · exact ⟨y, hfL y hyL⟩
        by_cases hyp : y = p
        · exact ⟨p, hyp ▸ hfp⟩
        by_cases hyap : y ∈ line a p
        · -- Invert `xb · b₀`
          have hne_y_b' : y ≠ img b₀ hb₀L hb₀ap := fun h => hb₀ap (by
            have hb'_ap : img b₀ hb₀L hb₀ap ∈ line a p := h ▸ hyap
            have hne2 : line p b₀ ≠ line a p := fun h2 => hb₀ap (h2 ▸ refl_right p b₀)
            exact absurd ((hPP.existsUnique_inter
              ⟨p, b₀, fun h2 => hb₀ap (h2 ▸ refl_right a p), rfl⟩
              ⟨a, p, hap, rfl⟩ hne2).unique ⟨(himg_spec b₀ hb₀L hb₀ap).1, hb'_ap⟩
              ⟨refl_left p b₀, refl_right a p⟩) (fun h2 => himg_not_mem b₀ hb₀L hb₀ap (Or.inl h2)))
          have hne_yb'_L : line y (img b₀ hb₀L hb₀ap) ≠ L := fun h => hyL (h ▸ refl_left _ _)
          obtain ⟨m, ⟨hm_yb', hmL⟩, -⟩ :=
            hPP.existsUnique_inter ⟨y, img b₀ hb₀L hb₀ap, hne_y_b', rfl⟩ hL hne_yb'_L
          have hmb₀ : m ≠ b₀ := fun h => hb₀L (h ▸ hmL)
          have hne_mb₀_ap : line m b₀ ≠ line a p := fun h => hb₀ap (h ▸ refl_right m b₀)
          obtain ⟨x, ⟨hx_mb₀, hxap⟩, -⟩ :=
            hPP.existsUnique_inter ⟨m, b₀, hmb₀, rfl⟩ ⟨a, p, hap, rfl⟩ hne_mb₀_ap
          have hxL : x ∉ L := fun h => by
            have hxm : x = m := (hPP.existsUnique_inter ⟨m, b₀, hmb₀, rfl⟩ hL
              (fun h1 => hb₀L (h1 ▸ refl_right m b₀))).unique ⟨hx_mb₀, h⟩ ⟨refl_left m b₀, hmL⟩
            have hm_ap : m ∈ line a p := hxm ▸ hxap
            have hmy : m = y := (hPP.existsUnique_inter ⟨y, img b₀ hb₀L hb₀ap, hne_y_b', rfl⟩
              ⟨a, p, hap, rfl⟩ (fun h1 => hb₀ap (by
                have hb'_ap : img b₀ hb₀L hb₀ap ∈ line a p := h1 ▸ refl_right _ _
                have hne2 : line p b₀ ≠ line a p := fun h2 => hb₀ap (h2 ▸ refl_right p b₀)
                exact absurd ((hPP.existsUnique_inter
                  ⟨p, b₀, fun h2 => hb₀ap (h2 ▸ refl_right a p), rfl⟩
                  ⟨a, p, hap, rfl⟩ hne2).unique ⟨(himg_spec b₀ hb₀L hb₀ap).1, hb'_ap⟩
                  ⟨refl_left p b₀, refl_right a p⟩)
                  (fun h2 => himg_not_mem b₀ hb₀L hb₀ap (Or.inl h2))))).unique
              ⟨hm_yb', hm_ap⟩ ⟨refl_left _ _, hyap⟩
            exact hyL (hmy ▸ hmL)
          have hxp : x ≠ p := fun h => by
            have hp_mb₀ : p ∈ line m b₀ := h ▸ hx_mb₀
            have hline : line m b₀ = line p b₀ := line_eq_of_mem hp_mb₀ (refl_right m b₀)
              (fun h1 => hb₀ap (h1 ▸ refl_right a p)) |>.symm
            have hm_pb₀ : m ∈ line p b₀ := hline ▸ refl_left m b₀
            have hmb' : m ≠ img b₀ hb₀L hb₀ap := fun h1 =>
              himg_not_mem b₀ hb₀L hb₀ap (Or.inr (h1 ▸ hmL))
            have hline2 : line y (img b₀ hb₀L hb₀ap) = line p b₀ :=
              (line_eq_of_mem hm_yb' (refl_right _ _) hmb').symm.trans
                (line_eq_of_mem hm_pb₀ (himg_spec b₀ hb₀L hb₀ap).1 hmb')
            have hy_pb₀ : y ∈ line p b₀ := hline2 ▸ refl_left _ _
            have hne2 : line p b₀ ≠ line a p := fun h2 => hb₀ap (h2 ▸ refl_right p b₀)
            exact hyp ((hPP.existsUnique_inter
              ⟨p, b₀, fun h2 => hb₀ap (h2 ▸ refl_right a p), rfl⟩ ⟨a, p, hap, rfl⟩ hne2).unique
              ⟨hy_pb₀, hyap⟩ ⟨refl_left p b₀, refl_right a p⟩)
          refine ⟨x, ?_⟩
          rw [hf_ap x hxL hxp hxap]
          symm
          apply hxb_uniq x hxL b₀ hb₀L hb₀ap hxap hyap
          have hm_eq : m = mu x hxL b₀ hb₀L hb₀ap hxap :=
            (hmu_ex x hxL b₀ hb₀L hb₀ap hxap).unique ⟨hmL,
              mem_line_left_of_mem' hx_mb₀ (fun h => hb₀ap (h ▸ hxap))⟩
              (hmu_spec x hxL b₀ hb₀L hb₀ap hxap)
          rw [← hm_eq]
          exact mem_line_left_of_mem' hm_yb'
            (fun h => himg_not_mem b₀ hb₀L hb₀ap (Or.inr (h ▸ hmL)))
        · -- Invert `img`
          have hne_y_a' : y ≠ a' := fun h => hyap (h ▸ hline_ap ▸ ha'p)
          have hne_ya'_L : line y a' ≠ L := fun h => hyL (h ▸ refl_left y a')
          obtain ⟨l, ⟨hl_ya', hlL⟩, -⟩ :=
            hPP.existsUnique_inter ⟨y, a', hne_y_a', rfl⟩ hL hne_ya'_L
          have hla : l ≠ a := fun h => haL (h ▸ hlL)
          have hne_py_la : line p y ≠ line l a := fun h => by
            have ha_py : a ∈ line p y := h ▸ refl_right l a
            have hne2 : line p y ≠ line a p := fun h2 => hyap (h2 ▸ refl_right p y)
            exact hap ((hPP.existsUnique_inter
              ⟨p, y, (Ne.symm hyp), rfl⟩ ⟨a, p, hap, rfl⟩ hne2).unique
              ⟨ha_py, refl_left a p⟩ ⟨refl_left p y, refl_right a p⟩)
          obtain ⟨x, ⟨hx_py, hx_la⟩, -⟩ :=
            hPP.existsUnique_inter ⟨p, y, (Ne.symm hyp), rfl⟩ ⟨l, a, hla, rfl⟩ hne_py_la
          have hxL : x ∉ L := fun h => by
            have hxl : x = l := (hPP.existsUnique_inter ⟨l, a, hla, rfl⟩ hL
              (fun h1 => haL (h1 ▸ refl_right l a))).unique ⟨hx_la, h⟩ ⟨refl_left l a, hlL⟩
            have hl_py : l ∈ line p y := hxl ▸ hx_py
            have hly : l = y :=
              (hPP.existsUnique_inter ⟨y, a', hne_y_a', rfl⟩ ⟨p, y, (Ne.symm hyp), rfl⟩
              (fun h1 => hyap (by
                have ha'_py : a' ∈ line p y := h1 ▸ refl_right y a'
                have hne2 : line p y ≠ line a p := fun h2 => hyap (h2 ▸ refl_right p y)
                exact absurd ((hPP.existsUnique_inter ⟨p, y, (Ne.symm hyp), rfl⟩ ⟨a, p, hap, rfl⟩
                  hne2).unique ⟨ha'_py, hline_ap ▸ ha'p⟩ ⟨refl_left p y, refl_right a p⟩)
                  ha'p_ne))).unique ⟨hl_ya', hl_py⟩ ⟨refl_left y a', refl_right p y⟩
            exact hyL (hly ▸ hlL)
          have hxap : x ∉ line a p := fun h => by
            have hne2 : line p y ≠ line a p := fun h2 => hyap (h2 ▸ refl_right p y)
            have hxp : x = p := (hPP.existsUnique_inter ⟨p, y, (Ne.symm hyp), rfl⟩ ⟨a, p, hap, rfl⟩
              hne2).unique ⟨hx_py, h⟩ ⟨refl_left p y, refl_right a p⟩
            have hp_la : p ∈ line l a := hxp ▸ hx_la
            have hline : line l a = line a p :=
              (line_eq_of_mem (refl_right l a) hp_la hap).symm
            have hl_ap : l ∈ line a p := hline ▸ refl_left l a
            have hne3 : line y a' ≠ line a p := fun h2 => hyap (h2 ▸ refl_left y a')
            have hla' : l = a' := (hPP.existsUnique_inter ⟨y, a', hne_y_a', rfl⟩ ⟨a, p, hap, rfl⟩
              hne3).unique ⟨hl_ya', hl_ap⟩ ⟨refl_right y a', hline_ap ▸ ha'p⟩
            exact ha'L (hla' ▸ hlL)
          refine ⟨x, ?_⟩
          rw [hf_out x hxL hxap]
          symm
          have hxp : x ≠ p := fun h => hxap (h ▸ refl_right a p)
          have hy_px : y ∈ line p x := mem_line_right_of_mem hx_py hxp.symm
          have hl_eq : l = lam x hxL hxap :=
            hlam_uniq x hxL hxap hlL (mem_line_left_of_mem hx_la
              (fun h => hxap (h ▸ refl_left a p)))
          apply himg_uniq x hxL hxap hy_px
          rw [← hl_eq]
          exact mem_line_left_of_mem' hl_ya' (fun h => ha'L (h ▸ hlL))
      have hf_bij : Function.Bijective f := ⟨hf_inj, hf_surj⟩
      -- Show `f '' Λ` is a line for every line `Λ`
      have hf_lines : ∀ Λ : Set P, IsLine Λ → IsLine (f '' Λ) := by
        intro Λ hΛ
        obtain ⟨Λ', hΛ', hsub⟩ := hf_map_line Λ hΛ
        suffices heq : f '' Λ = Λ' by rwa [heq]
        apply Set.Subset.antisymm hsub
        intro y hy
        obtain ⟨x, rfl⟩ := hf_surj y
        refine ⟨x, ?_, rfl⟩
        by_contra hxΛ
        by_cases hpΛ : p ∈ Λ
        · have hne_px : line p x ≠ Λ := fun h => hxΛ (h ▸ refl_right p x)
          -- Wait: `f '' Λ ⊆ Λ' = Λ` when `p ∈ Λ`
          have hΛ'_eq : Λ' = Λ := by
            obtain ⟨u, hu, v, hv, huv⟩ := hΛ.exists_two_ne
            have hfu : f u ∈ Λ := by
              by_cases hup : u = p
              · rw [hup, hfp]; exact hpΛ
              · rw [← hΛ.line_eq hpΛ hu (Ne.symm hup)]; exact hf_line_px u
            have hfv : f v ∈ Λ := by
              by_cases hvp : v = p
              · rw [hvp, hfp]; exact hpΛ
              · rw [← hΛ.line_eq hpΛ hv (Ne.symm hvp)]; exact hf_line_px v
            exact hΛ'.eq_of_mem_two hΛ (hsub ⟨u, hu, rfl⟩) (hsub ⟨v, hv, rfl⟩) hfu hfv
              (fun h => huv (hf_inj h))
          rw [hΛ'_eq] at hy
          have hxp : x ≠ p := fun h => hxΛ (h ▸ hpΛ)
          have hfxp : f x ≠ p := fun h => hxp (hf_inj (h.trans hfp.symm))
          have heq := (hPP.existsUnique_inter ⟨p, x, hxp.symm, rfl⟩ hΛ hne_px).unique
            ⟨hf_line_px x, hy⟩ ⟨refl_left p x, hpΛ⟩
          exact hfxp heq
        · have hpΛ' : p ∉ Λ' := by
            intro hpΛ'
            obtain ⟨u, hu, v, hv, huv⟩ := hΛ.exists_two_ne
            have hfu : f u ∈ Λ' := hsub ⟨u, hu, rfl⟩
            have hfv : f v ∈ Λ' := hsub ⟨v, hv, rfl⟩
            have hup : u ≠ p := fun h => hpΛ (h ▸ hu)
            have hvp : v ≠ p := fun h => hpΛ (h ▸ hv)
            have hfu_p : f u ≠ p := fun h => hup (hf_inj (h.trans hfp.symm))
            have hfv_p : f v ≠ p := fun h => hvp (hf_inj (h.trans hfp.symm))
            have hline1 : line p u = Λ' :=
              (line_eq_of_mem (refl_left p u) (hf_line_px u) hfu_p.symm).symm.trans
                (hΛ'.line_eq hpΛ' hfu hfu_p.symm)
            have hline2 : line p v = Λ' :=
              (line_eq_of_mem (refl_left p v) (hf_line_px v) hfv_p.symm).symm.trans
                (hΛ'.line_eq hpΛ' hfv hfv_p.symm)
            have hv_pu : v ∈ line p u := hline1 ▸ hline2 ▸ refl_right p v
            have hΛ_eq : Λ = line p u := (hΛ.line_eq hu hv huv).symm.trans
              (line_eq_of_mem (refl_right p u) hv_pu huv)
            exact hpΛ (hΛ_eq ▸ refl_left p u)
          have hxp : x ≠ p := fun h => hpΛ' (by rw [h, hfp] at hy; exact hy)
          have hne_px_Λ : line p x ≠ Λ := fun h => hpΛ (h ▸ refl_left p x)
          obtain ⟨z, ⟨hz_px, hzΛ⟩, -⟩ :=
            hPP.existsUnique_inter ⟨p, x, hxp.symm, rfl⟩ hΛ hne_px_Λ
          have hfz_px : f z ∈ line p x := by
            have hzp : z ≠ p := fun h => hpΛ (h ▸ hzΛ)
            have h1 : line p z = line p x := line_eq_of_mem (refl_left p x) hz_px hzp.symm
            rw [← h1]; exact hf_line_px z
          have hne_px_Λ' : line p x ≠ Λ' := fun h => hpΛ' (h ▸ refl_left p x)
          have hfz_eq := (hPP.existsUnique_inter ⟨p, x, hxp.symm, rfl⟩ hΛ' hne_px_Λ').unique
            ⟨hfz_px, hsub ⟨z, hzΛ, rfl⟩⟩ ⟨hf_line_px x, hy⟩
          exact hxΛ (hf_inj hfz_eq ▸ hzΛ)
      have hf_L : ∀ x y z : P, Liner.L (f x) (f y) (f z) ↔ Liner.L x y z :=
        ((isFlatFun_tfae_of_bijective hf_bij).out 3 2).mp hf_lines
      let F : LinerEquiv P P :=
        { Equiv.ofBijective f hf_bij with map_L_iff := fun {x y z} => hf_L x y z }
      refine ⟨F, ⟨?_, fun x hx => hfL x hx⟩, hfa⟩
      intro x
      by_cases hxp : x = p
      · rw [hxp, line_self, Set.image_singleton]; exact congrArg singleton hfp
      · have hline_img : IsLine (F '' line x p) :=
          (F.isLine_image_iff _).mpr ⟨x, p, hxp, rfl⟩
        have hfx_ne_p : f x ≠ p := fun h => hxp (hf_inj (h.trans hfp.symm))
        exact hline_img.eq_of_mem_two ⟨x, p, hxp, rfl⟩
          ⟨p, refl_right x p, hfp⟩ ⟨x, refl_left x p, rfl⟩
          (refl_right x p) (by rw [line_comm]; exact hf_line_px x) hfx_ne_p.symm
    · exact isPointLineTransitive_of_not_isLong_four hPP h4 hL
  · -- "if" direction
    intro hTr A B C hA hB hC hpA hpB hpC hAL hBL hCL hAB hAC hBC
      a a' b b' c c' ha ha' haa' ha_out ha'_out hb hb' hbb' hb_out hb'_out
      hc hc' hcc' hc_out hc'_out hab hbc
    have hbp : b ≠ p := fun h => hb_out (Or.inl h)
    have hline_pb : line p b = B := hB.line_eq hpB hb hbp.symm
    obtain ⟨F, hF, hFb⟩ := hTr b b' hb_out (hline_pb.symm ▸ hb') hb'_out
    have hne_ab_a'b' : line a b ≠ line a' b' := fun h => by
      have ha'_ab : a' ∈ line a b := h ▸ refl_left a' b'
      have ha_ne_b : a ≠ b := fun h1 => hAB (hA.eq_of_mem_two hB hpA ha hpB (h1 ▸ hb)
        (fun h2 => ha_out (Or.inl h2.symm)))
      have hne_ab_A : line a b ≠ A := fun h1 => hAB (hA.eq_of_mem_two hB hpA
        (h1 ▸ refl_right a b) hpB hb hbp.symm)
      exact haa' ((hPP.existsUnique_inter ⟨a, b, ha_ne_b, rfl⟩ hA hne_ab_A).unique
        ⟨ha'_ab, ha'⟩ ⟨refl_left a b, ha⟩).symm
    have hab_ne : a ≠ b := fun h => hAB (hA.eq_of_mem_two hB hpA ha hpB (h ▸ hb)
      (fun h2 => ha_out (Or.inl h2.symm)))
    have ha'b'_ne : a' ≠ b' := fun h => hAB (hA.eq_of_mem_two hB hpA ha' hpB (h ▸ hb')
      (fun h2 => ha'_out (Or.inl h2.symm)))
    obtain ⟨x, ⟨hx_ab, hx_a'b'⟩, -⟩ := hPP.existsUnique_inter ⟨a, b, hab_ne, rfl⟩
      ⟨a', b', ha'b'_ne, rfl⟩ hne_ab_a'b'
    have hxL : x ∈ L := hab ⟨hx_ab, hx_a'b'⟩
    have hFx : F x = x := hF.2 hxL
    have hxb : x ≠ b := fun h => hb_out (Or.inr (h ▸ hxL))
    have hxb' : x ≠ b' := fun h => hb'_out (Or.inr (h ▸ hxL))
    have hFA : F '' A = A := by
      have hap : a ≠ p := fun h => ha_out (Or.inl h)
      rw [← hA.line_eq ha hpA hap]; exact hF.1 a
    have hFa : F a = a' := by
      have h1 : F a ∈ A := hFA ▸ ⟨a, ha, rfl⟩
      have h2 : F a ∈ line x b' := by
        have hline_xb : line x b = line a b := line_eq_of_mem hx_ab (refl_right a b) hxb
        have ha_xb : a ∈ line x b := hline_xb ▸ refl_left a b
        have := F.mem_line_iff.mpr ha_xb
        rwa [hFx, hFb] at this
      have hne_A_xb' : A ≠ line x b' := fun h => hAB (hA.eq_of_mem_two hB hpA
        (h ▸ refl_right x b') hpB hb' (fun h1 => hb'_out (Or.inl h1.symm)))
      have ha'_xb' : a' ∈ line x b' :=
        (line_eq_of_mem hx_a'b' (refl_right a' b') hxb') ▸ refl_left a' b'
      exact (hPP.existsUnique_inter hA ⟨x, b', hxb', rfl⟩ hne_A_xb').unique
        ⟨h1, h2⟩ ⟨ha', ha'_xb'⟩
    have hbc_ne : b ≠ c := fun h => hBC (hB.eq_of_mem_two hC hpB hb hpC (h ▸ hc) hbp.symm)
    have hb'c'_ne : b' ≠ c' := fun h => hBC (hB.eq_of_mem_two hC hpB hb' hpC (h ▸ hc')
      (fun h2 => hb'_out (Or.inl h2.symm)))
    have hne_bc_b'c' : line b c ≠ line b' c' := fun h => by
      have hc'_bc : c' ∈ line b c := h ▸ refl_right b' c'
      have hne_bc_C : line b c ≠ C := fun h1 => hBC (hB.eq_of_mem_two hC hpB hb hpC
        (h1 ▸ refl_left b c) hbp.symm)
      exact hcc' ((hPP.existsUnique_inter ⟨b, c, hbc_ne, rfl⟩ hC hne_bc_C).unique
        ⟨hc'_bc, hc'⟩ ⟨refl_right b c, hc⟩).symm
    obtain ⟨y, ⟨hy_bc, hy_b'c'⟩, -⟩ := hPP.existsUnique_inter ⟨b, c, hbc_ne, rfl⟩
      ⟨b', c', hb'c'_ne, rfl⟩ hne_bc_b'c'
    have hyL : y ∈ L := hbc ⟨hy_bc, hy_b'c'⟩
    have hFy : F y = y := hF.2 hyL
    have hyb : y ≠ b := fun h => hb_out (Or.inr (h ▸ hyL))
    have hyb' : y ≠ b' := fun h => hb'_out (Or.inr (h ▸ hyL))
    have hFC : F '' C = C := by
      have hcp : c ≠ p := fun h => hc_out (Or.inl h)
      rw [← hC.line_eq hc hpC hcp]; exact hF.1 c
    have hFc : F c = c' := by
      have h1 : F c ∈ C := hFC ▸ ⟨c, hc, rfl⟩
      have h2 : F c ∈ line y b' := by
        have hline_yb : line y b = line b c := line_eq_of_mem hy_bc (refl_left b c) hyb
        have hc_yb : c ∈ line y b := hline_yb ▸ refl_right b c
        have := F.mem_line_iff.mpr hc_yb
        rwa [hFy, hFb] at this
      have hne_C_yb' : C ≠ line y b' := fun h => hBC (hB.eq_of_mem_two hC hpB hb' hpC
        (h ▸ refl_right y b') (fun h1 => hb'_out (Or.inl h1.symm)))
      have hc'_yb' : c' ∈ line y b' :=
        (line_eq_of_mem hy_b'c' (refl_left b' c') hyb') ▸ refl_right b' c'
      exact (hPP.existsUnique_inter hC ⟨y, b', hyb', rfl⟩ hne_C_yb').unique
        ⟨h1, h2⟩ ⟨hc', hc'_yb'⟩
    have hac_ne : a ≠ c := fun h => hAC (hA.eq_of_mem_two hC hpA ha hpC (h ▸ hc)
      (fun h2 => ha_out (Or.inl h2.symm)))
    have ha'c'_ne : a' ≠ c' := fun h => hAC (hA.eq_of_mem_two hC hpA ha' hpC (h ▸ hc')
      (fun h2 => ha'_out (Or.inl h2.symm)))
    have hne_ac_L : line a c ≠ L := fun h => ha_out (Or.inr (h ▸ refl_left a c))
    obtain ⟨z, ⟨hz_ac, hzL⟩, -⟩ := hPP.existsUnique_inter ⟨a, c, hac_ne, rfl⟩ hL hne_ac_L
    have hz_a'c' : z ∈ line a' c' := by
      have hFz : F z = z := hF.2 hzL
      have := F.mem_line_iff.mpr hz_ac
      rwa [hFz, hFa, hFc] at this
    intro w ⟨hw1, hw2⟩
    have hne_ac_a'c' : line a c ≠ line a' c' := fun h => by
      have ha'_ac : a' ∈ line a c := h ▸ refl_left a' c'
      have hne_ac_A : line a c ≠ A := fun h1 => hAC (hA.eq_of_mem_two hC hpA
        (h1 ▸ refl_right a c) hpC hc (fun h2 => hc_out (Or.inl h2.symm)))
      exact haa' ((hPP.existsUnique_inter ⟨a, c, hac_ne, rfl⟩ hA hne_ac_A).unique
        ⟨ha'_ac, ha'⟩ ⟨refl_left a c, ha⟩).symm
    have hwz := (hPP.existsUnique_inter ⟨a, c, hac_ne, rfl⟩ ⟨a', c', ha'c'_ne, rfl⟩
      hne_ac_a'c').unique ⟨hw1, hw2⟩ ⟨hz_ac, hz_a'c'⟩
    exact hwz ▸ hzL

/-- The induced automorphism `[F]` of `DualPlane P` for `F : LinerEquiv P P`. -/
def LinerEquiv.dualEquiv (hPP : IsProjectivePlane P) (F : LinerEquiv P P) :
    letI := dualLiner hPP
    LinerEquiv (DualPlane P) (DualPlane P) := by
  let := dualLiner hPP
  let f : DualPlane P → DualPlane P := fun M => ⟨F '' M.1, (F.isLine_image_iff M.1).mpr M.2⟩
  let g : DualPlane P → DualPlane P :=
    fun M => ⟨F.symm '' M.1, (F.symm.isLine_image_iff M.1).mpr M.2⟩
  have hfg : Function.LeftInverse g f := fun M => Subtype.ext (F.symm.image_symm_image M.1)
  have hgf : Function.RightInverse g f := fun M => Subtype.ext (F.image_symm_image M.1)
  have hbij : Function.Bijective f := ⟨hfg.injective, hgf.surjective⟩
  have hlines : ∀ S : Set (DualPlane P), IsLine S → IsLine (f '' S) := by
    intro S hS
    obtain ⟨q, rfl⟩ := (dualLiner_isLine_iff hPP S).mp hS
    have himg : f '' dualPencil q = dualPencil (F q) := by
      ext M
      simp only [Set.mem_image, mem_dualPencil_iff]
      constructor
      · rintro ⟨K, hqK, rfl⟩; exact ⟨q, hqK, rfl⟩
      · intro hFqM
        refine ⟨g M, ⟨F q, hFqM, F.symm_apply_apply q⟩, hgf M⟩
    rw [himg]
    exact dualLiner_isLine_dualPencil hPP (F q)
  have hL : ∀ x y z : DualPlane P, L (f x) (f y) (f z) ↔ L x y z :=
    ((isFlatFun_tfae_of_bijective hbij).out 3 2).mp hlines
  exact
    { toFun := f
      invFun := g
      left_inv := hfg
      right_inv := hgf
      map_L_iff := fun {x y z} => hL x y z }

/-- Forward direction of Theorem 34.5.9: `(p, L)`-transitivity of `P` implies
`(L, dualPencil p)`-transitivity of `DualPlane P`. -/
lemma IsPointLineTransitive.dual (hPP : IsProjectivePlane P) {p : P} {L : Set P} (hL : IsLine L)
    (h : IsPointLineTransitive P p L) :
    letI := dualLiner hPP
    IsPointLineTransitive (DualPlane P) ⟨L, hL⟩ (dualPencil p) := by
  let := dualLiner hPP
  intro A B hA hBA hB
  by_cases hAB : A = B
  · exact ⟨1, (autCentralAxial (DualPlane P) ⟨L, hL⟩ (dualPencil p)).one_mem, hAB⟩
  have hAL : A.1 ≠ L := fun h1 => hA (Or.inl (Subtype.ext h1))
  have hBL : B.1 ≠ L := fun h1 => hB (Or.inl (Subtype.ext h1))
  have hpA : p ∉ A.1 := fun h1 => hA (Or.inr h1)
  have hpB : p ∉ B.1 := fun h1 => hB (Or.inr h1)
  obtain ⟨o, ⟨hoA, hoL⟩, -⟩ := hPP.existsUnique_inter A.2 hL hAL
  have hline_LA : line (⟨L, hL⟩ : DualPlane P) A = dualPencil o :=
    dualLiner_line_eq hPP hoL hoA (fun h1 => hAL (congrArg Subtype.val h1).symm)
  have hoB : o ∈ B.1 := by rw [hline_LA] at hBA; exact hBA
  obtain ⟨x, hxA, hxo⟩ := A.2.exists_ne o
  have hxL : x ∉ L := fun h1 => hxo ((hPP.existsUnique_inter A.2 hL hAL).unique
    ⟨hxA, h1⟩ ⟨hoA, hoL⟩)
  have hxp : x ≠ p := fun h1 => hpA (h1 ▸ hxA)
  have hne_px_B : line p x ≠ B.1 := fun h1 => hpB (h1 ▸ refl_left p x)
  obtain ⟨y, ⟨hy_px, hyB⟩, -⟩ := hPP.existsUnique_inter ⟨p, x, hxp.symm, rfl⟩ B.2 hne_px_B
  have hyp : y ≠ p := fun h1 => hpB (h1 ▸ hyB)
  have hyL : y ∉ L := fun h1 => by
    have hyo : y = o := (hPP.existsUnique_inter B.2 hL hBL).unique ⟨hyB, h1⟩ ⟨hoB, hoL⟩
    have ho_px : o ∈ line p x := hyo ▸ hy_px
    have hline_eq : line p x = A.1 :=
      (line_eq_of_mem ho_px (refl_right p x) hxo.symm).symm.trans (A.2.line_eq hoA hxA hxo.symm)
    exact hpA (hline_eq ▸ refl_left p x)
  obtain ⟨F, hF, hFx⟩ := h x y (fun | Or.inl h => hxp h | Or.inr h => hxL h)
    hy_px (fun | Or.inl h => hyp h | Or.inr h => hyL h)
  refine ⟨F.dualEquiv hPP, ⟨?_, ?_⟩, Subtype.ext ?_⟩
  · intro M
    by_cases hML : M = ⟨L, hL⟩
    · rw [hML, line_self, Set.image_singleton]
      have hFL : F '' L = L := by
        ext z; simp only [Set.mem_image]
        exact ⟨fun ⟨w, hw, hwz⟩ => by rwa [← hwz, hF.2 hw], fun hz => ⟨z, hz, hF.2 hz⟩⟩
      exact congrArg singleton (Subtype.ext hFL)
    · obtain ⟨q, ⟨hqM, hqL⟩, -⟩ := hPP.existsUnique_inter M.2 hL (fun h1 => hML (Subtype.ext h1))
      have hline_ML : line M ⟨L, hL⟩ = dualPencil q :=
        dualLiner_line_eq hPP hqM hqL hML
      rw [hline_ML]
      ext K
      simp only [Set.mem_image, mem_dualPencil_iff]
      constructor
      · rintro ⟨N, hqN, rfl⟩
        exact ⟨q, hqN, hF.2 hqL⟩
      · intro hqK
        refine ⟨⟨F.symm '' K.1, (F.symm.isLine_image_iff K.1).mpr K.2⟩,
          ⟨q, hqK, by conv_lhs => rw [← hF.2 hqL]; exact F.symm_apply_apply q⟩,
          Subtype.ext (F.image_symm_image K.1)⟩
  · intro M hMp
    change (⟨F '' M.1, _⟩ : DualPlane P) = M
    apply Subtype.ext
    obtain ⟨q, hqM, hqp⟩ := M.2.exists_ne p
    change F '' M.1 = M.1
    rw [← M.2.line_eq hqM hMp hqp]
    exact hF.1 q
  · change F '' A.1 = B.1
    have hFo : F o = o := hF.2 hoL
    have hyo : o ≠ y := fun h1 => hxo (F.injective (by rw [hFx, hFo, h1])).symm
    rw [← A.2.line_eq hoA hxA hxo.symm, F.image_line, hFo, hFx]
    exact B.2.line_eq hoB hyB hyo

/-- Theorem 34.5.9: A projective plane `P` is `(p, L)`-transitive if and only if its dual
projective plane `DualPlane P` is `(L, dualPencil p)`-transitive. -/
theorem isPointLineTransitive_iff_dual (hPP : IsProjectivePlane P) {p : P} {L : Set P}
    (hL : IsLine L) :
    letI := dualLiner hPP
    IsPointLineTransitive P p L ↔ IsPointLineTransitive (DualPlane P) ⟨L, hL⟩ (dualPencil p) := by
  let := dualLiner hPP
  let hPP' := dualLiner_isProjectivePlane hPP
  let := dualLiner hPP'
  constructor
  · exact IsPointLineTransitive.dual hPP hL
  · intro hDual
    have hDD := IsPointLineTransitive.dual hPP' (dualLiner_isLine_dualPencil hPP p) hDual
    -- Transfer back along `doubleDualEquiv hPP`
    let e := doubleDualEquiv hPP
    intro x y hx hyx hy
    have he_p : e p = ⟨dualPencil p, dualLiner_isLine_dualPencil hPP p⟩ := rfl
    have he_L : e '' L = dualPencil (⟨L, hL⟩ : DualPlane P) := by
      ext S
      simp only [Set.mem_image, mem_dualPencil_iff]
      constructor
      · rintro ⟨q, hqL, rfl⟩; exact hqL
      · intro hLS
        obtain ⟨q, hq⟩ := (dualLiner_isLine_iff hPP S.1).mp S.2
        refine ⟨q, by rwa [hq] at hLS, Subtype.ext hq.symm⟩
    have hex : e x ∉ insert (e p) (e '' L) := by
      rintro (h1 | ⟨q, hqL, hq⟩)
      · exact hx (Or.inl (e.injective h1))
      · exact hx (Or.inr (e.injective hq ▸ hqL))
    have hey : e y ∉ insert (e p) (e '' L) := by
      rintro (h1 | ⟨q, hqL, hq⟩)
      · exact hy (Or.inl (e.injective h1))
      · exact hy (Or.inr (e.injective hq ▸ hqL))
    have he_yx : e y ∈ line (e p) (e x) := e.mem_line_iff.mpr hyx
    rw [he_p, he_L] at hex hey
    rw [he_p] at he_yx
    obtain ⟨A, hA, hAx⟩ := hDD (e x) (e y) hex he_yx hey
    let F : LinerEquiv P P :=
      { toEquiv := (e.toEquiv.trans A.toEquiv).trans e.toEquiv.symm
        map_L_iff := fun {a b c} => by
          change Liner.L (e.symm (A (e a))) (e.symm (A (e b))) (e.symm (A (e c))) ↔ Liner.L a b c
          rw [e.symm.map_L_iff, A.map_L_iff, e.map_L_iff] }
    refine ⟨F, ⟨?_, ?_⟩, ?_⟩
    · intro z
      ext w
      simp only [Set.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have h1 : A (e u) ∈ line (e z) (e p) := by
          have : A (e u) ∈ A '' line (e z) (e p) := ⟨e u, e.mem_line_iff.mpr hu, rfl⟩
          rw [he_p] at this ⊢
          rwa [hA.1 (e z)] at this
        have h2 := e.symm.mem_line_iff.mpr h1
        rwa [e.symm_apply_apply, e.symm_apply_apply] at h2
      · intro hw
        have h1 : e w ∈ A '' line (e z) (e p) := by
          rw [he_p, hA.1 (e z), ← he_p]
          exact e.mem_line_iff.mpr hw
        obtain ⟨v, hv, hvw⟩ := h1
        refine ⟨e.symm v, ?_, ?_⟩
        · have h2 := e.symm.mem_line_iff.mpr hv
          rwa [e.symm_apply_apply, e.symm_apply_apply] at h2
        · change e.symm (A (e (e.symm v))) = w
          rw [e.apply_symm_apply, hvw, e.symm_apply_apply]
    · intro z hzL
      change e.symm (A (e z)) = z
      have h1 : e z ∈ dualPencil (⟨L, hL⟩ : DualPlane P) := he_L ▸ ⟨z, hzL, rfl⟩
      rw [hA.2 h1, e.symm_apply_apply]
    · change e.symm (A (e x)) = y
      rw [hAx, e.symm_apply_apply]

end PointLineTransitivity

end Liner
