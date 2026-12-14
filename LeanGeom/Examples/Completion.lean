import LeanGeom.Liner.Completion
import Mathlib.Data.Nat.Find
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Countable.Defs

/-!
# Chapter 8 Examples

- Example 8.3.10 (`example_8_3_10`): Every 2-element set `H` in the Fano plane is proflat,
  yet `FanoPt \ H` is not 3-regular.
# An ω-Long Para-Playfair Plane Without Projective Completions (Chapter 8, §8.4)
- Lemma 8.4.4 (`exists_transversal_equiv`)
- Example 8.4.3 (`example_8_4_3`)
-/

open Cardinal

namespace Liner

/-- **Example 8.3.10**: Every 2-element set `H` in the Fano plane (`fanoLiner`) is proflat,
but the subliner `Set.univ \ H` is not 3-regular. -/
theorem example_8_3_10 {H : Set FanoPt.{u}} (hH : #H = 2) :
    letI := fanoLiner.{u}
    IsProflat H ∧ ¬ IsKRegular (Set.univ \ H : Set FanoPt.{u}) 3 := by
  let := fanoLiner.{u}
  have hProf : IsProflat H := by
    intro a ha b hb u hu v hv
    by_contra huv
    have hab : a ≠ b := by
      rintro rfl; rw [line_self] at hu hv; exact huv (hu.1.trans hv.1.symm)
    have hL3 : #(line a b) = 3 := fano_isSteiner.mk_line ⟨a, b, hab, rfl⟩
    have h4 : ({a, b, u, v} : Set FanoPt.{u}) ⊆ line a b := by
      rintro w (rfl | rfl | rfl | rfl)
      · exact pair_subset_line w b (Or.inl rfl)
      · exact pair_subset_line a w (Or.inr rfl)
      · exact hu.1
      · exact hv.1
    have hau : a ≠ u := fun h => hu.2 (h ▸ ha)
    have hav : a ≠ v := fun h => hv.2 (h ▸ ha)
    have hbu : b ≠ u := fun h => hu.2 (h ▸ hb)
    have hbv : b ≠ v := fun h => hv.2 (h ▸ hb)
    have h4le3 : (4 : Cardinal.{u}) ≤ 3 :=
      mk_quad_eq_four hab hau hav hbu hbv huv ▸
        (Cardinal.mk_le_mk_of_subset h4).trans hL3.le
    exact absurd h4le3 (by norm_num)
  refine ⟨hProf, fun h3reg => ?_⟩
  obtain ⟨p, q, hpq, rfl⟩ :=
    exists_pair_eq_of_two_le_mk_lt_three hH.ge (hH.symm ▸ by norm_num)
  let X : Set FanoPt.{u} := Set.univ \ {p, q}
  have hdiff : (Set.univ : Set FanoPt.{u}) \ X = {p, q} := by ext x; simp [X]
  have hLpq : IsLine (line p q) := ⟨p, q, hpq, rfl⟩
  have hLpq_ne : line p q ≠ Set.univ := by
    intro hEq
    have h2 : rank (Set.univ : Set FanoPt.{u}) = 2 :=
      hEq ▸ ((isLine_iff_isFlat_and_rank_eq_two _).mp hLpq).2
    rw [fano_isPlaneLiner] at h2; norm_num at h2
  have hPC : IsProjectiveCompletion X := by
    refine ⟨⟨fun S hS => (fano_isSteiner.mk_line hS).ge, ?_⟩, fano_isProjective,
      fun _ => ⟨p, hdiff.symm ▸ Or.inl rfl⟩⟩
    rw [hdiff, flatHull_pair]
    exact hLpq_ne
  -- Show `rank (Set.univ : Set X) ≤ 3` by picking a spanning triple `{r, a, c}` in `X`.
  have hLpq3 : #(line p q) = 3 := fano_isSteiner.mk_line hLpq
  obtain ⟨r, hrpq, hrp, hrq⟩ := exists_third_ne_of_two_lt_mk (by rw [hLpq3]; norm_num) p q
  have hrX : r ∈ X := ⟨Set.mem_univ r, by simp [hrp, hrq]⟩
  obtain ⟨a, hapq⟩ : ∃ a : FanoPt.{u}, a ∉ line p q := by
    by_contra h; push Not at h; exact hLpq_ne (Set.eq_univ_of_forall h)
  have haX : a ∈ X := ⟨Set.mem_univ a, fun h => hapq (pair_subset_line p q h)⟩
  have hra : r ≠ a := fun h => hapq (h ▸ hrpq)
  have hLra_ne : line r a ≠ Set.univ := by
    intro hEq
    have h2 : rank (Set.univ : Set FanoPt.{u}) = 2 :=
      hEq ▸ ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨r, a, hra, rfl⟩).2
    rw [fano_isPlaneLiner] at h2; norm_num at h2
  obtain ⟨c, hcpq, hcra⟩ := exists_not_mem_two_proper_flats
    (fun S hS => (fano_isSteiner.mk_line hS).ge) (isFlat_line p q) (isFlat_line r a)
    hLpq_ne hLra_ne
  have hcX : c ∈ X := ⟨Set.mem_univ c, fun h => hcpq (pair_subset_line p q h)⟩
  have hspan : (Set.univ : Set X) ⊆ flatHull ({⟨r, hrX⟩, ⟨a, haX⟩, ⟨c, hcX⟩} : Set X) := by
    intro z _
    by_cases hzr : z.1 = r
    · exact subset_flatHull _ (Or.inl (Subtype.ext hzr))
    · by_cases hzra : z.1 ∈ line r a
      · exact isFlat_flatHull _ ⟨r, hrX⟩ (subset_flatHull _ (Or.inl rfl))
          ⟨a, haX⟩ (subset_flatHull _ (Or.inr (Or.inl rfl))) hzra
      · have hLrz : IsLine (line r z.1) := ⟨r, z.1, Ne.symm hzr, rfl⟩
        have hLac : IsLine (line a c) :=
          ⟨a, c, fun h => hcra (h ▸ pair_subset_line r a (Or.inr rfl)), rfl⟩
        obtain ⟨w, hwrz, hwac⟩ := fano_isProjective.inter_nonempty_of_subset_plane
          ⟨isFlat_univ, fano_isPlaneLiner⟩ hLrz hLac (Set.subset_univ _) (Set.subset_univ _)
        have hwX : w ∈ X := by
          refine ⟨Set.mem_univ w, fun hwH => ?_⟩
          have hwr : w ≠ r := fun h => hrX.2 (h ▸ hwH)
          have hEq : line r z.1 = line p q :=
            (line_eq_of_mem (pair_subset_line r z.1 (Or.inl rfl)) hwrz hwr.symm).symm.trans
              (hLpq.line_eq hrpq (pair_subset_line p q hwH) hwr.symm)
          have hzpq : z.1 ∈ line p q := hEq ▸ pair_subset_line r z.1 (Or.inr rfl)
          have hz_ne_p : z.1 ≠ p := fun h => z.2.2 (Or.inl h)
          have hz_ne_q : z.1 ≠ q := fun h => z.2.2 (Or.inr h)
          have h4 : ({p, q, r, z.1} : Set FanoPt.{u}) ⊆ line p q := by
            rintro t (rfl | rfl | rfl | rfl)
            · exact pair_subset_line _ _ (Or.inl rfl)
            · exact pair_subset_line _ _ (Or.inr rfl)
            · exact hrpq
            · exact hzpq
          have h4le3 : (4 : Cardinal.{u}) ≤ 3 :=
            mk_quad_eq_four hpq hrp.symm hz_ne_p.symm hrq.symm hz_ne_q.symm (Ne.symm hzr) ▸
              (Cardinal.mk_le_mk_of_subset h4).trans hLpq3.le
          exact absurd h4le3 (by norm_num)
        have hwr : w ≠ r := by
          rintro rfl
          have hca_r : c ∈ line w a := by
            have hEq : line w a = line a c := by
              rw [line_comm w a]
              exact line_eq_of_mem (pair_subset_line a c (Or.inl rfl)) hwac hra.symm
            exact hEq ▸ pair_subset_line a c (Or.inr rfl)
          exact hcra hca_r
        have hw_in : (⟨w, hwX⟩ : X) ∈ flatHull ({⟨r, hrX⟩, ⟨a, haX⟩, ⟨c, hcX⟩} : Set X) :=
          isFlat_flatHull _ ⟨a, haX⟩ (subset_flatHull _ (Or.inr (Or.inl rfl)))
            ⟨c, hcX⟩ (subset_flatHull _ (Or.inr (Or.inr rfl))) hwac
        exact isFlat_flatHull _ ⟨r, hrX⟩ (subset_flatHull _ (Or.inl rfl)) ⟨w, hwX⟩ hw_in
          (mem_line_right_of_mem (X := FanoPt.{u}) hwrz hwr.symm)
  have hrkX_le3 : rank (Set.univ : Set X) ≤ 3 :=
    (rank_le_mk_of_subset_flatHull hspan).trans (mk_triple_le_three _ _ _)
  have hRegX : IsRegular X :=
    isRegular_iff_isKRegular_rank_univ.mpr (isKRegular_mono hrkX_le3 h3reg)
  rcases (isRegular_iff_subsingleton_or_isHyperplane_of_isSteiner hPC fano_isSteiner).mp hRegX
    with hSub | hHyp
  · rw [hdiff] at hSub
    exact hpq (hSub (Or.inl rfl) (Or.inr rfl))
  · rw [hdiff] at hHyp
    have hr_in : r ∈ ({p, q} : Set FanoPt.{u}) := hHyp.1 p (Or.inl rfl) q (Or.inr rfl) hrpq
    rcases hr_in with h | h
    · exact hrp h
    · exact hrq h

section TransversalBijections

/-- Two bijections `f, g : ℕ ≃ ℕ` are transversal if they agree at a unique point. -/
def IsTransversal (f g : ℕ ≃ ℕ) : Prop :=
  ∃! x : ℕ, f x = g x

/-- Every finite set of natural numbers has an element outside it. -/
private lemma exists_not_mem_finset (S : Finset ℕ) : ∃ m : ℕ, m ∉ S :=
  ⟨S.sup id + 1, fun h => by
    have hle : S.sup id + 1 ≤ S.sup id := Finset.le_sup (f := id) h
    omega⟩

/-- Greedy extension of a finite partial injection `(dom, val)` to `ℕ → ℕ` avoiding all
`f ∈ ℱ` outside `dom`. -/
private noncomputable def greedyExt (dom : Finset ℕ) (val : ℕ → ℕ) (ℱ : Finset (ℕ ≃ ℕ)) :
    ℕ → ℕ
  | n =>
    if _ : n ∈ dom then val n
    else
      let prev : Finset ℕ := (Finset.range n).attach.image (fun j => greedyExt dom val ℱ j.1)
      let forbidden : Finset ℕ := dom.image val ∪ prev ∪ ℱ.image (fun f => f n)
      Nat.find (exists_not_mem_finset forbidden)
termination_by n => n
decreasing_by exact Finset.mem_range.mp j.2

private lemma greedyExt_of_mem {dom : Finset ℕ} {val : ℕ → ℕ} {ℱ : Finset (ℕ ≃ ℕ)}
    {n : ℕ} (hn : n ∈ dom) : greedyExt dom val ℱ n = val n := by
  rw [greedyExt]; exact dite_eq_left hn

private lemma greedyExt_spec {dom : Finset ℕ} {val : ℕ → ℕ} {ℱ : Finset (ℕ ≃ ℕ)}
    {n : ℕ} (hn : n ∉ dom) :
    greedyExt dom val ℱ n ∉ dom.image val ∧
    (∀ j < n, greedyExt dom val ℱ n ≠ greedyExt dom val ℱ j) ∧
    (∀ f ∈ ℱ, greedyExt dom val ℱ n ≠ f n) := by
  have hdef : greedyExt dom val ℱ n =
      Nat.find (exists_not_mem_finset
        (dom.image val ∪ (Finset.range n).attach.image (fun j => greedyExt dom val ℱ j.1) ∪
          ℱ.image (fun f => f n))) := by
    rw [greedyExt]; exact dite_eq_right hn
  have hnot := Nat.find_spec (exists_not_mem_finset
    (dom.image val ∪ (Finset.range n).attach.image (fun j => greedyExt dom val ℱ j.1) ∪
      ℱ.image (fun f => f n)))
  rw [← hdef] at hnot
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range, not_or, not_exists] at hnot
  refine ⟨fun h => let ⟨x, hx⟩ := Finset.mem_image.mp h; hnot.1.1 x hx,
    fun j hj hEq => hnot.1.2 j hj hEq.symm,
    fun f hf hEq => hnot.2 f ⟨hf, hEq.symm⟩⟩

private lemma greedyExt_min {dom : Finset ℕ} {val : ℕ → ℕ} {ℱ : Finset (ℕ ≃ ℕ)}
    {n m : ℕ} (hn : n ∉ dom) (hm1 : m ∉ dom.image val)
    (hm2 : ∀ j < n, m ≠ greedyExt dom val ℱ j) (hm3 : ∀ f ∈ ℱ, m ≠ f n) :
    greedyExt dom val ℱ n ≤ m := by
  have hdef : greedyExt dom val ℱ n =
      Nat.find (exists_not_mem_finset
        (dom.image val ∪ (Finset.range n).attach.image (fun j => greedyExt dom val ℱ j.1) ∪
          ℱ.image (fun f => f n))) := by
    rw [greedyExt]; exact dite_eq_right hn
  rw [hdef]
  apply Nat.find_min'
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range, not_or, not_exists]
  exact ⟨⟨fun x ⟨hx, hEq⟩ => hm1 (Finset.mem_image.mpr ⟨x, hx, hEq⟩),
    fun j hj hEq => hm2 j hj hEq.symm⟩, fun f ⟨hf, hEq⟩ => hm3 f hf hEq.symm⟩

private lemma greedyExt_injective {dom : Finset ℕ} {val : ℕ → ℕ} {ℱ : Finset (ℕ ≃ ℕ)}
    (hinj : Set.InjOn val dom) : Function.Injective (greedyExt dom val ℱ) := by
  intro i j hEq
  by_contra hne
  wlog hij : i < j generalizing i j
  · exact this hEq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm hne))
  by_cases hj : j ∈ dom
  · by_cases hi : i ∈ dom
    · rw [greedyExt_of_mem hi, greedyExt_of_mem hj] at hEq
      exact hne (hinj hi hj hEq)
    · rw [greedyExt_of_mem hj] at hEq
      exact (greedyExt_spec hi).1 (hEq ▸ Finset.mem_image_of_mem val hj)
  · exact (greedyExt_spec hj).2.1 i hij hEq.symm

private lemma greedyExt_surjective {dom : Finset ℕ} {val : ℕ → ℕ} {ℱ : Finset (ℕ ≃ ℕ)}
    (hinj : Set.InjOn val dom) : Function.Surjective (greedyExt dom val ℱ) := by
  classical
  by_contra hnot
  unfold Function.Surjective at hnot
  push Not at hnot
  let s : ℕ := Nat.find hnot
  have hs_not : ∀ n, greedyExt dom val ℱ n ≠ s := Nat.find_spec hnot
  have hs_lt : ∀ t < s, ∃ n, greedyExt dom val ℱ n = t := by
    intro t ht
    by_contra h; push Not at h
    exact Nat.find_min hnot ht h
  let pre (t : ℕ) : ℕ := if h : t < s then (hs_lt t h).choose else 0
  let k : ℕ := max (dom.sup id + 1) (((Finset.range s).image pre).sup id + 1)
  have hhit : ∀ i ≥ k, ∃ f ∈ ℱ, f i = s := by
    intro i hik
    have hi_not : i ∉ dom := fun h => by
      have h1 : i ≤ dom.sup id := Finset.le_sup (f := id) h
      omega
    by_contra hno; push Not at hno
    have hs1 : s ∉ dom.image val := by
      intro hm; obtain ⟨a, ha, hEq⟩ := Finset.mem_image.mp hm
      exact hs_not a (by rw [greedyExt_of_mem ha]; exact hEq)
    have hle : greedyExt dom val ℱ i ≤ s :=
      greedyExt_min hi_not hs1 (fun j _ hEq => hs_not j hEq.symm)
      (fun f hf hEq => hno f hf hEq.symm)
    have hlt : greedyExt dom val ℱ i < s := lt_of_le_of_ne hle (hs_not i)
    have hpre_eq : greedyExt dom val ℱ (pre (greedyExt dom val ℱ i)) = greedyExt dom val ℱ i := by
      simp only [pre, dite_eq_left hlt]
      exact (hs_lt _ hlt).choose_spec
    have hpre_lt : pre (greedyExt dom val ℱ i) < i := by
      have h1 : pre (greedyExt dom val ℱ i) ≤ ((Finset.range s).image pre).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem pre (Finset.mem_range.mpr hlt))
      omega
    exact hpre_lt.ne (greedyExt_injective hinj hpre_eq)
  let pick (i : ℕ) : ℕ ≃ ℕ := if h : k ≤ i then (hhit i h).choose else Equiv.refl ℕ
  have hmaps : Set.MapsTo pick (Finset.Ico k (k + ℱ.card + 1) : Set ℕ) (ℱ : Set (ℕ ≃ ℕ)) := by
    intro i hi
    have hik : k ≤ i := (Finset.mem_Ico.mp hi).1
    simp only [Finset.mem_coe, pick, dite_eq_left hik]
    exact (hhit i hik).choose_spec.1
  have hcard : ℱ.card < (Finset.Ico k (k + ℱ.card + 1)).card := by
    rw [Nat.card_Ico]; omega
  obtain ⟨i, hi, j, hj, hij, hEq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hik : k ≤ i := (Finset.mem_Ico.mp hi).1
  have hjk : k ≤ j := (Finset.mem_Ico.mp hj).1
  have hi_s : pick i i = s := by
    simp only [pick, dite_eq_left hik]; exact (hhit i hik).choose_spec.2
  have hj_s : pick j j = s := by
    simp only [pick, dite_eq_left hjk]; exact (hhit j hjk).choose_spec.2
  rw [← hEq] at hj_s
  exact hij ((pick i).injective (hi_s.trans hj_s.symm))

/-- **Lemma 8.4.4**: Given a finite transversal family `ℱ` of `ℕ`-bijections and `x ≠ x'`,
`y ≠ y'`, there exists `Φ : ℕ ≃ ℕ` with `Φ x = y`, `Φ x' = y'`, such that `ℱ ∪ {Φ}` is
transversal. -/
theorem exists_transversal_equiv (ℱ : Finset (ℕ ≃ ℕ))
    (htrans : ∀ f ∈ ℱ, ∀ g ∈ ℱ, f ≠ g → IsTransversal f g)
    {x x' y y' : ℕ} (hxx' : x ≠ x') (hyy' : y ≠ y') :
    ∃ Φ : ℕ ≃ ℕ, Φ x = y ∧ Φ x' = y' ∧ ∀ f ∈ ℱ, f = Φ ∨ IsTransversal f Φ := by
  classical
  by_cases hex : ∃ f ∈ ℱ, f x = y ∧ f x' = y'
  · obtain ⟨f, hf, hfx, hfx'⟩ := hex
    exact ⟨f, hfx, hfx', fun g hg => if h : g = f then Or.inl h else Or.inr (htrans g hg f hf h)⟩
  push Not at hex
  have hpart : ∀ S : Finset (ℕ ≃ ℕ), S ⊆ ℱ →
      ∃ (dom : Finset ℕ) (val : ℕ → ℕ),
        x ∈ dom ∧ x' ∈ dom ∧ val x = y ∧ val x' = y' ∧ Set.InjOn val dom ∧
        (∀ f ∈ S, ∃! a : ℕ, a ∈ dom ∧ f a = val a) ∧
        (∀ f ∈ ℱ, f ∉ S → ∀ a ∈ dom, f a = val a → a = x ∨ a = x') := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      let val0 : ℕ → ℕ := fun n => if n = x then y else y'
      refine ⟨{x, x'}, val0, by simp, by simp, by simp [val0], by simp [val0, hxx'.symm],
        ?_, fun _ h => (Finset.notMem_empty _ h).elim, fun _ _ _ a ha _ => by simpa using ha⟩
      intro a ha b hb hEq
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · simp only [val0, ↓reduceIte, hxx'.symm] at hEq; exact (hyy' hEq).elim
      · simp only [val0, ↓reduceIte, hxx'.symm] at hEq; exact (hyy' hEq.symm).elim
      · rfl
    | @insert f S hfS ih =>
      intro hsub
      obtain ⟨dom, val, hx, hx', hvx, hvx', hinj, hS, hrest⟩ :=
        ih ((Finset.subset_insert f S).trans hsub)
      have hfℱ : f ∈ ℱ := hsub (Finset.mem_insert_self f S)
      by_cases hhit : f x = y ∨ f x' = y'
      · refine ⟨dom, val, hx, hx', hvx, hvx', hinj, ?_,
          fun g hgℱ hgnot => hrest g hgℱ (fun h => hgnot (Finset.mem_insert_of_mem h))⟩
        intro g hg
        rw [Finset.mem_insert] at hg
        rcases hg with rfl | hgS
        · rcases hhit with hfx | hfx'
          · refine ⟨x, ⟨hx, hfx.trans hvx.symm⟩, fun a ⟨ha, hfa⟩ => ?_⟩
            rcases hrest g hfℱ hfS a ha hfa with rfl | rfl
            · rfl
            · exact (hex g hfℱ hfx (hfa.trans hvx')).elim
          · refine ⟨x', ⟨hx', hfx'.trans hvx'.symm⟩, fun a ⟨ha, hfa⟩ => ?_⟩
            rcases hrest g hfℱ hfS a ha hfa with rfl | rfl
            · exact (hex g hfℱ (hfa.trans hvx) hfx').elim
            · rfl
        · exact hS g hgS
      · push Not at hhit
        let bad_g : Finset ℕ :=
          (ℱ.erase f).image (fun g =>
            if h : g ∈ ℱ ∧ g ≠ f then (htrans f hfℱ g h.1 h.2.symm).choose else 0)
        let bad : Finset ℕ := dom ∪ (dom.image val).image f.symm ∪ bad_g
        obtain ⟨a, ha_not⟩ := exists_not_mem_finset bad
        have ha_dom : a ∉ dom :=
          fun h => ha_not (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hfa_rng : f a ∉ dom.image val := fun h =>
          ha_not (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨f a, h, f.symm_apply_apply a⟩)))
        have ha_diff : ∀ g ∈ ℱ, g ≠ f → g a ≠ f a := by
          intro g hgℱ hgf hEq
          have hmem : g ∈ ℱ.erase f := Finset.mem_erase.mpr ⟨hgf, hgℱ⟩
          have huniq := (htrans f hfℱ g hgℱ hgf.symm).choose_spec.2 a hEq.symm
          have ha_bad : a ∈ bad_g := Finset.mem_image.mpr ⟨g, hmem, by
            rw [dite_eq_left ⟨hgℱ, hgf⟩]; exact huniq.symm⟩
          exact ha_not (Finset.mem_union_right _ ha_bad)
        let dom' : Finset ℕ := insert a dom
        let val' : ℕ → ℕ := fun n => if n = a then f a else val n
        have hax : x ≠ a := fun h => ha_dom (h ▸ hx)
        have hax' : x' ≠ a := fun h => ha_dom (h ▸ hx')
        refine ⟨dom', val', Finset.mem_insert_of_mem hx, Finset.mem_insert_of_mem hx',
          by simp [val', hax, hvx], by simp [val', hax', hvx'], ?_, ?_, ?_⟩
        · intro u hu v hv hEq
          simp only [dom', Finset.coe_insert, Set.mem_insert_iff] at hu hv
          rcases hu with rfl | hu <;> rcases hv with rfl | hv
          · rfl
          · have hva : v ≠ u := fun h => ha_dom (h ▸ hv)
            simp only [val', ↓reduceIte, hva] at hEq
            exact (hfa_rng (hEq ▸ Finset.mem_image_of_mem val hv)).elim
          · have hua : u ≠ v := fun h => ha_dom (h ▸ hu)
            simp only [val', ↓reduceIte, hua] at hEq
            exact (hfa_rng (hEq.symm ▸ Finset.mem_image_of_mem val hu)).elim
          · have hua : u ≠ a := fun h => ha_dom (h ▸ hu)
            have hva : v ≠ a := fun h => ha_dom (h ▸ hv)
            simp only [val', hua, hva, ↓reduceIte] at hEq
            exact hinj hu hv hEq
        · intro g hg
          rw [Finset.mem_insert] at hg
          rcases hg with rfl | hgS
          · refine ⟨a, ⟨Finset.mem_insert_self a dom, by simp [val']⟩, fun b ⟨hb, hfb⟩ => ?_⟩
            rw [Finset.mem_insert] at hb
            rcases hb with rfl | hb
            · rfl
            · have hba : b ≠ a := fun h => ha_dom (h ▸ hb)
              simp only [val', hba, ↓reduceIte] at hfb
              rcases hrest g hfℱ hfS b hb hfb with rfl | rfl
              · exact (hhit.1 (hfb.trans hvx)).elim
              · exact (hhit.2 (hfb.trans hvx')).elim
          · obtain ⟨b, ⟨hb, hgb⟩, huniq⟩ := hS g hgS
            have hgf : g ≠ f := fun h => hfS (h ▸ hgS)
            have hba : b ≠ a := fun h => ha_dom (h ▸ hb)
            refine ⟨b, ⟨Finset.mem_insert_of_mem hb, by simp [val', hba, hgb]⟩,
              fun c ⟨hc, hgc⟩ => ?_⟩
            rw [Finset.mem_insert] at hc
            rcases hc with rfl | hc
            · simp only [val', ↓reduceIte] at hgc
              exact (ha_diff g (hsub (Finset.mem_insert_of_mem hgS)) hgf hgc).elim
            · have hca : c ≠ a := fun h => ha_dom (h ▸ hc)
              simp only [val', hca, ↓reduceIte] at hgc
              exact huniq c ⟨hc, hgc⟩
        · intro g hgℱ hgnot b hb hgb
          have hgf : g ≠ f := fun h => hgnot (h ▸ Finset.mem_insert_self f S)
          rw [Finset.mem_insert] at hb
          rcases hb with rfl | hb
          · simp only [val', ↓reduceIte] at hgb
            exact (ha_diff g hgℱ hgf hgb).elim
          · have hba : b ≠ a := fun h => ha_dom (h ▸ hb)
            simp only [val', hba, ↓reduceIte] at hgb
            exact hrest g hgℱ (fun h => hgnot (Finset.mem_insert_of_mem h)) b hb hgb
  obtain ⟨dom, val, hx, hx', hvx, hvx', hinj, hℱ, _⟩ := hpart ℱ (Finset.Subset.rfl)
  let Φ : ℕ ≃ ℕ := Equiv.ofBijective (greedyExt dom val ℱ)
    ⟨greedyExt_injective hinj, greedyExt_surjective hinj⟩
  refine ⟨Φ, (greedyExt_of_mem hx).trans hvx, (greedyExt_of_mem hx').trans hvx', fun f hf => ?_⟩
  right
  obtain ⟨a, ⟨ha, hfa⟩, huniq⟩ := hℱ f hf
  refine ⟨a, hfa.trans (greedyExt_of_mem ha).symm, fun b hfb => ?_⟩
  by_cases hb : b ∈ dom
  · exact huniq b ⟨hb, hfb.trans (greedyExt_of_mem hb)⟩
  · exact ((greedyExt_spec hb).2.2 f hf hfb.symm).elim

end TransversalBijections

section Example8_4_3

/-- Pairs of points in `ℕ × ℕ` with distinct first and second coordinates. -/
private abbrev DiagPair : Type :=
  { p : (ℕ × ℕ) × (ℕ × ℕ) // p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 }

private lemma diagPair_nonempty : Nonempty DiagPair :=
  ⟨⟨((0, 0), (1, 1)), by decide, by decide⟩⟩

/-- Surjective enumeration of `DiagPair`. -/
private noncomputable def enumDiag : ℕ → DiagPair :=
  haveI : Nonempty DiagPair := diagPair_nonempty
  (exists_surjective_nat DiagPair).choose

private lemma enumDiag_surjective : Function.Surjective enumDiag :=
  haveI : Nonempty DiagPair := diagPair_nonempty
  (exists_surjective_nat DiagPair).choose_spec

/-- Inductive family of pairwise transversal `ℕ`-bijections covering every `DiagPair`. -/
private noncomputable def famRec :
    (n : ℕ) → { l : List (ℕ ≃ ℕ) //
      l.length = n ∧
      (∀ (i : ℕ) (hi : i < l.length),
        l[i] (enumDiag i).1.1.1 = (enumDiag i).1.1.2 ∧
        l[i] (enumDiag i).1.2.1 = (enumDiag i).1.2.2) ∧
      (∀ f ∈ l, ∀ g ∈ l, f ≠ g → IsTransversal f g) }
  | 0 => ⟨[], rfl, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | n + 1 =>
    letI := Classical.decEq (ℕ ≃ ℕ)
    let prev := famRec n
    let ℱ : Finset (ℕ ≃ ℕ) := prev.1.toFinset
    have htrans : ∀ f ∈ ℱ, ∀ g ∈ ℱ, f ≠ g → IsTransversal f g := by
      intro f hf g hg hne
      exact prev.2.2.2 f (List.mem_toFinset.mp hf) g (List.mem_toFinset.mp hg) hne
    let hEx := exists_transversal_equiv ℱ htrans (enumDiag n).2.1 (enumDiag n).2.2
    let Φ : ℕ ≃ ℕ := hEx.choose
    have hΦ := hEx.choose_spec
    ⟨prev.1 ++ [Φ],
      by simp [prev.2.1],
      by
        intro i hi
        by_cases hin : i < prev.1.length
        · rw [List.getElem_append_left hin]
          exact prev.2.2.1 i hin
        · have hi_eq : i = prev.1.length := by
            simp only [List.length_append, List.length_singleton] at hi; omega
          have hget : (prev.1 ++ [Φ])[i]'hi = Φ := by
            rw [List.getElem_append_right (by omega)]
            simp [hi_eq]
          rw [hget, hi_eq, prev.2.1]
          exact ⟨hΦ.1, hΦ.2.1⟩,
      by
        intro f hf g hg hne
        simp only [List.mem_append, List.mem_singleton] at hf hg
        rcases hf with hf | rfl <;> rcases hg with hg | rfl
        · exact prev.2.2.2 f hf g hg hne
        · exact (hΦ.2.2 f (List.mem_toFinset.mpr hf)).resolve_left hne
        · have h := (hΦ.2.2 g (List.mem_toFinset.mpr hg)).resolve_left hne.symm
          obtain ⟨a, ha, huniq⟩ := h
          exact ⟨a, ha.symm, fun b hb => huniq b hb.symm⟩
        · exact (hne rfl).elim⟩

private noncomputable def F843 (n : ℕ) : ℕ ≃ ℕ :=
  (famRec (n + 1)).1[n]'(by rw [(famRec (n + 1)).2.1]; omega)

private lemma F843_mem_famRec {k n : ℕ} (h : k < n) : F843 k ∈ (famRec n).1 := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    by_cases hkm : k < m
    · exact List.mem_append_left _ (ih hkm)
    · have hEq : k = m := by omega
      subst hEq
      exact List.getElem_mem _

private lemma F843_covers (n : ℕ) :
    F843 n (enumDiag n).1.1.1 = (enumDiag n).1.1.2 ∧
    F843 n (enumDiag n).1.2.1 = (enumDiag n).1.2.2 :=
  (famRec (n + 1)).2.2.1 n (by rw [(famRec (n + 1)).2.1]; omega)

private lemma F843_transversal {m n : ℕ} (hne : F843 m ≠ F843 n) :
    IsTransversal (F843 m) (F843 n) :=
  (famRec (max m n + 1)).2.2.2 _ (F843_mem_famRec (by omega)) _ (F843_mem_famRec (by omega)) hne

/-- Collinearity predicate for Example 8.4.3 on `ℕ × ℕ`. -/
private def P843 (p q r : ℕ × ℕ) : Prop :=
  (p.2 = q.2 ∧ q.2 = r.2) ∨
  (p.1 = q.1 ∧ q.1 = r.1) ∨
  (∃ n : ℕ, F843 n p.1 = p.2 ∧ F843 n q.1 = q.2 ∧ F843 n r.1 = r.2)

private lemma P843_perm {x y z : ℕ × ℕ} (h : P843 x y z) : P843 x z y ∧ P843 y x z := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨n, h1, h2, h3⟩
  · exact ⟨Or.inl ⟨h1.trans h2, h2.symm⟩, Or.inl ⟨h1.symm, h1.trans h2⟩⟩
  · exact ⟨Or.inr (Or.inl ⟨h1.trans h2, h2.symm⟩), Or.inr (Or.inl ⟨h1.symm, h1.trans h2⟩)⟩
  · exact ⟨Or.inr (Or.inr ⟨n, h1, h3, h2⟩), Or.inr (Or.inr ⟨n, h2, h1, h3⟩)⟩

private lemma P843_trans {a b x y : ℕ × ℕ} (hab : a ≠ b) (_ : x ≠ y)
    (h1 : P843 a x b) (h2 : P843 a y b) : P843 x a y ∧ P843 x b y := by
  by_cases h2eq : a.2 = b.2
  · have h1ne : a.1 ≠ b.1 := fun h => hab (Prod.ext h h2eq)
    have hx : x.2 = a.2 := by
      rcases h1 with ⟨ha, _⟩ | ⟨ha, hb⟩ | ⟨n, ha, _, hb⟩
      · exact ha.symm
      · exact (h1ne (ha.trans hb)).elim
      · exact (h1ne ((F843 n).injective (ha.trans (h2eq.trans hb.symm)))).elim
    have hy : y.2 = a.2 := by
      rcases h2 with ⟨ha, _⟩ | ⟨ha, hb⟩ | ⟨n, ha, _, hb⟩
      · exact ha.symm
      · exact (h1ne (ha.trans hb)).elim
      · exact (h1ne ((F843 n).injective (ha.trans (h2eq.trans hb.symm)))).elim
    exact ⟨Or.inl ⟨hx, hy.symm⟩, Or.inl ⟨hx.trans h2eq, (hy.trans h2eq).symm⟩⟩
  · by_cases h1eq : a.1 = b.1
    · have hx : x.1 = a.1 := by
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, _⟩ | ⟨n, ha, _, hb⟩
        · exact (h2eq (ha.trans hb)).elim
        · exact ha.symm
        · exact (h2eq (ha.symm.trans ((congrArg (F843 n) h1eq).trans hb))).elim
      have hy : y.1 = a.1 := by
        rcases h2 with ⟨ha, hb⟩ | ⟨ha, _⟩ | ⟨n, ha, _, hb⟩
        · exact (h2eq (ha.trans hb)).elim
        · exact ha.symm
        · exact (h2eq (ha.symm.trans ((congrArg (F843 n) h1eq).trans hb))).elim
      exact ⟨Or.inr (Or.inl ⟨hx, hy.symm⟩), Or.inr (Or.inl ⟨hx.trans h1eq, (hy.trans h1eq).symm⟩)⟩
    · rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨m, hma, hmx, hmb⟩
      · exact (h2eq (ha.trans hb)).elim
      · exact (h1eq (ha.trans hb)).elim
      · rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨n, hna, hny, hnb⟩
        · exact (h2eq (ha.trans hb)).elim
        · exact (h1eq (ha.trans hb)).elim
        · have hmn : F843 m = F843 n := by
            by_contra hne
            obtain ⟨_, _, huniq⟩ := F843_transversal hne
            exact h1eq ((huniq a.1 (hma.trans hna.symm)).trans
              (huniq b.1 (hmb.trans hnb.symm)).symm)
          rw [← hmn] at hny
          exact ⟨Or.inr (Or.inr ⟨m, hmx, hma, hny⟩), Or.inr (Or.inr ⟨m, hmx, hmb, hny⟩)⟩

/-- The liner of Example 8.4.3 on `ℕ × ℕ`. -/
@[instance_reducible]
noncomputable def liner843 : Liner (ℕ × ℕ) :=
  ofStrictCollinear P843 P843_perm P843_trans

private def horizLine (y : ℕ) : Set (ℕ × ℕ) := {p | p.2 = y}
private def vertLine (x : ℕ) : Set (ℕ × ℕ) := {p | p.1 = x}
private def graphLine (n : ℕ) : Set (ℕ × ℕ) := {p | F843 n p.1 = p.2}

private lemma line843_cases {a b : ℕ × ℕ} (hab : a ≠ b) :
    letI := liner843
    (a.2 = b.2 ∧ line a b = horizLine a.2) ∨
    (a.1 = b.1 ∧ line a b = vertLine a.1) ∨
    (∃ n : ℕ, F843 n a.1 = a.2 ∧ F843 n b.1 = b.2 ∧ line a b = graphLine n) := by
  let := liner843
  by_cases h2 : a.2 = b.2
  · left; refine ⟨h2, ?_⟩
    have h1 : a.1 ≠ b.1 := fun h => hab (Prod.ext h h2)
    ext p
    simp only [line, horizLine, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl | ⟨_, ⟨h, _⟩ | ⟨ha, hb⟩ | ⟨n, ha, _, hb⟩⟩)
      · rfl
      · exact h2.symm
      · exact h.symm
      · exact (h1 (ha.trans hb)).elim
      · exact (h1 ((F843 n).injective (ha.trans (h2.trans hb.symm)))).elim
    · intro hp; exact Or.inr (Or.inr ⟨hab, Or.inl ⟨hp.symm, hp.trans h2⟩⟩)
  · by_cases h1 : a.1 = b.1
    · right; left; refine ⟨h1, ?_⟩
      ext p
      simp only [line, vertLine, Set.mem_ofPred_eq]
      constructor
      · rintro (rfl | rfl | ⟨_, ⟨ha, hb⟩ | ⟨h, _⟩ | ⟨n, ha, _, hb⟩⟩)
        · rfl
        · exact h1.symm
        · exact (h2 (ha.trans hb)).elim
        · exact h.symm
        · exact (h2 (ha.symm.trans ((congrArg (F843 n) h1).trans hb))).elim
      · intro hp; exact Or.inr (Or.inr ⟨hab, Or.inr (Or.inl ⟨hp.symm, hp.trans h1⟩)⟩)
    · right; right
      obtain ⟨n, hn⟩ := enumDiag_surjective ⟨(a, b), h1, h2⟩
      have ⟨hna, hnb⟩ : F843 n a.1 = a.2 ∧ F843 n b.1 = b.2 := by
        have h := F843_covers n; rw [hn] at h; exact h
      refine ⟨n, hna, hnb, ?_⟩
      ext p
      simp only [line, graphLine, Set.mem_ofPred_eq]
      constructor
      · rintro (rfl | rfl | ⟨_, ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨m, hma, hmp, hmb⟩⟩)
        · exact hna
        · exact hnb
        · exact (h2 (ha.trans hb)).elim
        · exact (h1 (ha.trans hb)).elim
        · have hmn : F843 m = F843 n := by
            by_contra hne
            obtain ⟨_, _, huniq⟩ := F843_transversal hne
            exact h1 ((huniq a.1 (hma.trans hna.symm)).trans (huniq b.1 (hmb.trans hnb.symm)).symm)
          exact hmn ▸ hmp
      · intro hp; exact Or.inr (Or.inr ⟨hab, Or.inr (Or.inr ⟨n, hna, hp, hnb⟩)⟩)

private lemma isLine_horiz (y : ℕ) :
    letI := liner843; IsLine (horizLine y) := by
  let := liner843
  refine ⟨(0, y), (1, y), by simp, ?_⟩
  rcases line843_cases (a := (0, y)) (b := (1, y)) (by simp) with
    ⟨_, h⟩ | ⟨h, _⟩ | ⟨n, h1, h2, _⟩
  · exact h.symm
  · exact absurd h (by simp)
  · exact absurd ((F843 n).injective (h1.trans h2.symm)) (by simp)

private lemma isLine_vert (x : ℕ) :
    letI := liner843; IsLine (vertLine x) := by
  let := liner843
  refine ⟨(x, 0), (x, 1), by simp, ?_⟩
  rcases line843_cases (a := (x, 0)) (b := (x, 1)) (by simp) with
    ⟨h, _⟩ | ⟨_, h⟩ | ⟨n, h1, h2, _⟩
  · exact absurd h (by simp)
  · exact h.symm
  · exact absurd (h1.symm.trans h2) (by simp)

private lemma isLine_843_cases {L : Set (ℕ × ℕ)} (hL : @IsLine _ liner843 L) :
    (∃ y, L = horizLine y) ∨ (∃ x, L = vertLine x) ∨ (∃ n, L = graphLine n) := by
  obtain ⟨a, b, hab, rfl⟩ := hL
  rcases line843_cases hab with ⟨_, h⟩ | ⟨_, h⟩ | ⟨n, _, _, h⟩
  · exact Or.inl ⟨a.2, h⟩
  · exact Or.inr (Or.inl ⟨a.1, h⟩)
  · exact Or.inr (Or.inr ⟨n, h⟩)

/-- **Example 8.4.3**: There exists an `ℵ₀`-long para-Playfair plane having no projective
completions. -/
theorem example_8_4_3 :
    ∃ (X : Type) (_ : Liner X),
      IsLong X ℵ₀ ∧ IsParaPlayfair X ∧ IsPlaneLiner X ∧ ¬ HasProjectiveCompletion X := by
  let := liner843
  have hInfX : IsLong (ℕ × ℕ) ℵ₀ := by
    intro L hL
    have hmk : #L = ℵ₀ := by
      rcases isLine_843_cases hL with ⟨y, rfl⟩ | ⟨x, rfl⟩ | ⟨n, rfl⟩
      · have e : horizLine y ≃ ℕ :=
          { toFun := fun p => p.1.1, invFun := fun k => ⟨(k, y), rfl⟩,
            left_inv := fun ⟨⟨_, _⟩, h⟩ => Subtype.ext (Prod.ext rfl h.symm),
            right_inv := fun _ => rfl }
        rw [Cardinal.mk_congr e, Cardinal.mk_nat]
      · have e : vertLine x ≃ ℕ :=
          { toFun := fun p => p.1.2, invFun := fun k => ⟨(x, k), rfl⟩,
            left_inv := fun ⟨⟨_, _⟩, h⟩ => Subtype.ext (Prod.ext h.symm rfl),
            right_inv := fun _ => rfl }
        rw [Cardinal.mk_congr e, Cardinal.mk_nat]
      · have e : graphLine n ≃ ℕ :=
          { toFun := fun p => p.1.1, invFun := fun k => ⟨(k, F843 n k), rfl⟩,
            left_inv := fun ⟨⟨_, _⟩, h⟩ => Subtype.ext (Prod.ext rfl h),
            right_inv := fun _ => rfl }
        rw [Cardinal.mk_congr e, Cardinal.mk_nat]
    exact hmk.ge
  have hPP : IsParaPlayfair (ℕ × ℕ) := by
    have hdisj_cases : ∀ {L Λ : Set (ℕ × ℕ)}, IsLine L → IsLine Λ → Disjoint L Λ →
        (∃ y₁ y₂, L = horizLine y₁ ∧ Λ = horizLine y₂) ∨
        (∃ x₁ x₂, L = vertLine x₁ ∧ Λ = vertLine x₂) := by
      intro L Λ hL hΛ hdisj
      rcases isLine_843_cases hL with ⟨y₁, rfl⟩ | ⟨x₁, rfl⟩ | ⟨n₁, rfl⟩ <;>
        rcases isLine_843_cases hΛ with ⟨y₂, rfl⟩ | ⟨x₂, rfl⟩ | ⟨n₂, rfl⟩
      · exact Or.inl ⟨y₁, y₂, rfl, rfl⟩
      · exact (Set.disjoint_left.mp hdisj (show (x₂, y₁) ∈ horizLine y₁ from rfl) rfl).elim
      · exact (Set.disjoint_left.mp hdisj
          (show ((F843 n₂).symm y₁, y₁) ∈ horizLine y₁ from rfl)
          (show F843 n₂ ((F843 n₂).symm y₁) = y₁ from (F843 n₂).apply_symm_apply y₁)).elim
      · exact (Set.disjoint_left.mp hdisj (show (x₁, y₂) ∈ vertLine x₁ from rfl) rfl).elim
      · exact Or.inr ⟨x₁, x₂, rfl, rfl⟩
      · exact (Set.disjoint_left.mp hdisj
          (show (x₁, F843 n₂ x₁) ∈ vertLine x₁ from rfl) rfl).elim
      · exact (Set.disjoint_left.mp hdisj
          (show F843 n₁ ((F843 n₁).symm y₂) = y₂ from (F843 n₁).apply_symm_apply y₂)
          (show ((F843 n₁).symm y₂, y₂) ∈ horizLine y₂ from rfl)).elim
      · exact (Set.disjoint_left.mp hdisj
          (show F843 n₁ x₂ = F843 n₁ x₂ from rfl)
          (show (x₂, F843 n₁ x₂) ∈ vertLine x₂ from rfl)).elim
      · by_cases hEq : F843 n₁ = F843 n₂
        · exact (Set.disjoint_left.mp hdisj
            (show (0, F843 n₁ 0) ∈ graphLine n₁ from rfl)
            (show (0, F843 n₁ 0) ∈ graphLine n₂ from congrFun
            (congrArg Equiv.toFun hEq.symm) 0)).elim
        · obtain ⟨k, hk, _⟩ := F843_transversal hEq
          exact (Set.disjoint_left.mp hdisj
            (show (k, F843 n₁ k) ∈ graphLine n₁ from rfl)
            (show (k, F843 n₁ k) ∈ graphLine n₂ from hk.symm)).elim
    intro P L Λ hP hL hΛ hLP hΛP hdisj p hp
    have hPuniv : P = Set.univ := by
      apply Set.eq_univ_of_forall
      have hspan : ∀ (M : Set (ℕ × ℕ)), (∃ y, M = horizLine y) ∨ (∃ x, M = vertLine x) →
          M ⊆ P → ∀ q ∈ P, q ∉ M → ∀ z : ℕ × ℕ, z ∈ P := by
        intro M hM hMP q hqP hqM z
        rcases hM with ⟨y, rfl⟩ | ⟨x, rfl⟩
        · by_cases hzy : z.2 = y
          · exact hMP hzy
          · by_cases hzq : z = q
            · exact hzq ▸ hqP
            · by_cases hz1 : z.1 = q.1
              · exact hP.1 q hqP (z.1, y) (hMP rfl)
                  (Or.inr (Or.inr ⟨fun h => hqM (congrArg Prod.snd h),
                    Or.inr (Or.inl ⟨hz1.symm, rfl⟩)⟩))
              · by_cases hz2 : z.2 = q.2
                · have hvP : (q.1, y + z.2 + 1) ∈ P :=
                    hP.1 q hqP (q.1, y) (hMP rfl)
                      (Or.inr (Or.inr ⟨fun h => hqM (congrArg Prod.snd h),
                        Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))
                  obtain ⟨n, hn⟩ :=
                    enumDiag_surjective ⟨(z, (q.1, y + z.2 + 1)), hz1, by dsimp; omega⟩
                  have ⟨hn1, hn2⟩ : F843 n z.1 = z.2 ∧ F843 n q.1 = y + z.2 + 1 := by
                    have h := F843_covers n; rw [hn] at h; exact h
                  let w : ℕ × ℕ := ((F843 n).symm y, y)
                  exact hP.1 _ hvP w (hMP rfl) (Or.inr (Or.inr
                    ⟨fun h => by have := congrArg Prod.snd h; dsimp [w] at this; omega,
                      Or.inr (Or.inr ⟨n, hn2, hn1, (F843 n).apply_symm_apply y⟩)⟩))
                · obtain ⟨n, hn⟩ := enumDiag_surjective ⟨(z, q), hz1, hz2⟩
                  have ⟨hn1, hn2⟩ : F843 n z.1 = z.2 ∧ F843 n q.1 = q.2 := by
                    have h := F843_covers n; rw [hn] at h; exact h
                  let w : ℕ × ℕ := ((F843 n).symm y, y)
                  exact hP.1 q hqP w (hMP rfl)
                    (Or.inr (Or.inr ⟨fun h => hqM (congrArg Prod.snd h),
                      Or.inr (Or.inr ⟨n, hn2, hn1, (F843 n).apply_symm_apply y⟩)⟩))
        · by_cases hzx : z.1 = x
          · exact hMP hzx
          · by_cases hzq : z = q
            · exact hzq ▸ hqP
            · by_cases hz2 : z.2 = q.2
              · exact hP.1 q hqP (x, z.2) (hMP rfl)
                  (Or.inr (Or.inr ⟨fun h => hqM (congrArg Prod.fst h),
                    Or.inl ⟨hz2.symm, rfl⟩⟩))
              · by_cases hz1 : z.1 = q.1
                · have hvP : (x + z.1 + 1, q.2) ∈ P :=
                    hP.1 q hqP (x, q.2) (hMP rfl)
                      (Or.inr (Or.inr ⟨fun h => hqM (congrArg Prod.fst h),
                        Or.inl ⟨rfl, rfl⟩⟩))
                  obtain ⟨n, hn⟩ :=
                    enumDiag_surjective ⟨(z, (x + z.1 + 1, q.2)), by dsimp; omega, hz2⟩
                  have ⟨hn1, hn2⟩ : F843 n z.1 = z.2 ∧ F843 n (x + z.1 + 1) = q.2 := by
                    have h := F843_covers n; rw [hn] at h; exact h
                  let w : ℕ × ℕ := (x, F843 n x)
                  exact hP.1 _ hvP w (hMP rfl) (Or.inr (Or.inr
                    ⟨fun h => by have := congrArg Prod.fst h; dsimp [w] at this; omega,
                      Or.inr (Or.inr ⟨n, hn2, hn1, rfl⟩)⟩))
                · obtain ⟨n, hn⟩ := enumDiag_surjective ⟨(z, q), hz1, hz2⟩
                  have ⟨hn1, hn2⟩ : F843 n z.1 = z.2 ∧ F843 n q.1 = q.2 := by
                    have h := F843_covers n; rw [hn] at h; exact h
                  let w : ℕ × ℕ := (x, F843 n x)
                  exact hP.1 q hqP w (hMP rfl)
                    (Or.inr (Or.inr ⟨fun h => hqM (congrArg Prod.fst h),
                      Or.inr (Or.inr ⟨n, hn2, hn1, rfl⟩)⟩))
      rcases hdisj_cases hL hΛ hdisj with ⟨y₁, _, rfl, _⟩ | ⟨x₁, _, rfl, _⟩
      · exact hspan (horizLine y₁) (Or.inl ⟨y₁, rfl⟩) hLP p hp.1 hp.2
      · exact hspan (vertLine x₁) (Or.inr ⟨x₁, rfl⟩) hLP p hp.1 hp.2
    rcases hdisj_cases hL hΛ hdisj with ⟨y₁, _, rfl, _⟩ | ⟨x₁, _, rfl, _⟩
    · refine ⟨horizLine p.2, ⟨isLine_horiz p.2, rfl, fun z hz => ⟨hPuniv ▸ Set.mem_univ z, ?_⟩⟩,
        ?_⟩
      · intro hzy; exact hp.2 (hz.symm.trans hzy)
      · rintro M ⟨hMline, hpM, hMsub⟩
        have hMdisj : Disjoint M (horizLine y₁) :=
          Set.disjoint_left.mpr fun z hzM hzL => (hMsub hzM).2 hzL
        rcases hdisj_cases hMline (isLine_horiz y₁) hMdisj with
          ⟨y', _, rfl, _⟩ | ⟨_, _, _, hEq⟩
        · have : p.2 = y' := hpM; rw [this]
        · exact absurd (show (0, y₁) ∈ horizLine y₁ from rfl) (by
            rw [hEq]; intro h; exact absurd (show (1, y₁) ∈ horizLine y₁ from rfl) (by
              rw [hEq]; intro h'; change (0 : ℕ) = _ at h; change (1 : ℕ) = _ at h'; omega))
    · refine ⟨vertLine p.1, ⟨isLine_vert p.1, rfl, fun z hz => ⟨hPuniv ▸ Set.mem_univ z, ?_⟩⟩, ?_⟩
      · intro hzx; exact hp.2 (hz.symm.trans hzx)
      · rintro M ⟨hMline, hpM, hMsub⟩
        have hMdisj : Disjoint M (vertLine x₁) :=
          Set.disjoint_left.mpr fun z hzM hzL => (hMsub hzM).2 hzL
        rcases hdisj_cases hMline (isLine_vert x₁) hMdisj with
          ⟨_, _, _, hEq⟩ | ⟨x', _, rfl, _⟩
        · exact absurd (show (x₁, 0) ∈ vertLine x₁ from rfl) (by
            rw [hEq]; intro h; exact absurd (show (x₁, 1) ∈ vertLine x₁ from rfl) (by
              rw [hEq]; intro h'; change (0 : ℕ) = _ at h; change (1 : ℕ) = _ at h'; omega))
        · have : p.1 = x' := hpM; rw [this]
  have hPlaneX : IsPlaneLiner (ℕ × ℕ) := by
    change rank (Set.univ : Set (ℕ × ℕ)) = 3
    have hPl :=
      isPlane_flatHull_insert (isLine_horiz 0) (show (0, 1) ∉ horizLine 0 by simp [horizLine])
    have hEq : flatHull (insert (0, 1) (horizLine 0)) = Set.univ := by
      apply Set.eq_univ_of_forall; intro p
      by_cases hp2 : p.2 = 0
      · exact subset_flatHull _ (Set.mem_insert_of_mem _ hp2)
      · by_cases hp1 : p.1 = 0
        · exact isFlat_flatHull _ (0, 0) (subset_flatHull _ (Set.mem_insert_of_mem _ rfl))
            (0, 1) (subset_flatHull _ (Set.mem_insert _ _))
            (Or.inr (Or.inr ⟨by decide, Or.inr (Or.inl ⟨hp1.symm, hp1⟩)⟩))
        · have huP : (0, p.2 + 1) ∈ flatHull (insert (0, 1) (horizLine 0)) :=
            isFlat_flatHull _ (0, 0) (subset_flatHull _ (Set.mem_insert_of_mem _ rfl))
              (0, 1) (subset_flatHull _ (Set.mem_insert _ _))
              (Or.inr (Or.inr ⟨by decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))
          obtain ⟨n, hn⟩ := enumDiag_surjective ⟨(p, (0, p.2 + 1)), hp1, by dsimp; omega⟩
          have ⟨hn1, hn2⟩ : F843 n p.1 = p.2 ∧ F843 n 0 = p.2 + 1 := by
            have h := F843_covers n; rw [hn] at h; exact h
          let w : ℕ × ℕ := ((F843 n).symm 0, 0)
          exact isFlat_flatHull _ (0, p.2 + 1) huP w
            (subset_flatHull _ (Set.mem_insert_of_mem _ rfl))
            (Or.inr (Or.inr ⟨fun h => by have := congrArg Prod.snd h; dsimp [w] at this; omega,
              Or.inr (Or.inr ⟨n, hn2, hn1, (F843 n).apply_symm_apply 0⟩)⟩))
    rw [← hEq]; exact hPl.2
  refine ⟨ℕ × ℕ, liner843, hInfX, hPP, hPlaneX, ?_⟩
  rintro ⟨Y, instY, S, ⟨e⟩, hPC⟩
  have h3X : IsLong (ℕ × ℕ) 3 := fun L hL => le_trans (by norm_num) (hInfX L hL)
  have h3S : IsLong S 3 := fun L hL => by
    have hmk : #(e.symm '' L) = #L := Cardinal.mk_image_eq e.symm.injective
    exact hmk ▸ h3X _ ((e.symm.isLine_image_iff L).mpr hL)
  have hPPS : IsParaPlayfair S := e.isParaPlayfair_iff.mp hPP
  have hHflat : IsFlat (Set.univ \ S : Set Y) := (isParaPlayfair_iff_isFlat_horizon hPC).mp hPPS
  have hPlaneS : rank (Set.univ : Set S) = 3 := by
    have h := e.rank_image (Set.univ : Set (ℕ × ℕ))
    rw [Set.image_univ, e.surjective.range_eq] at h
    exact h.trans hPlaneX
  have hPlaneY : IsPlane (Set.univ : Set Y) :=
    ⟨isFlat_univ, (rank_eq_of_isProjectiveCompletion hPC h3S).symm.trans hPlaneS⟩
  let bar (M : Set (ℕ × ℕ)) : Set Y := flatHull (Subtype.val '' (e '' M) : Set Y)
  have hbar : ∀ {M : Set (ℕ × ℕ)}, IsLine M →
      IsLine (bar M) ∧ (Subtype.val : S → Y) ⁻¹' bar M = e '' M := fun {M} hM =>
    ambient_line_of_subliner_line ((e.isLine_image_iff M).mpr hM)
  have hbar_sub : ∀ {M : Set (ℕ × ℕ)}, IsLine M → (bar M \ S).Subsingleton := by
    intro M hM a ha b hb
    by_contra hab
    have hEq : line a b = bar M := (hbar hM).1.line_eq ha.1 hb.1 hab
    obtain ⟨p, hpM, _⟩ := hM.exists_two_ne
    have hp_in : (e p).1 ∈ Set.univ \ S :=
      hHflat a ⟨Set.mem_univ a, ha.2⟩ b ⟨Set.mem_univ b, hb.2⟩
        (hEq.symm.subset (subset_flatHull _ ⟨e p, ⟨p, hpM, rfl⟩, rfl⟩))
    exact hp_in.2 (e p).2
  obtain ⟨μ, h2bal⟩ := isKBalanced_two_of_isLong_three_and_isProjective hPC.1.1 hPC.2.1
  have hInfY : IsLong Y ℵ₀ := by
    intro L hL
    rw [h2bal.mk_line hL, ← h2bal.mk_line (hbar (isLine_horiz 0)).1]
    calc ℵ₀ ≤ #(horizLine 0) := hInfX _ (isLine_horiz 0)
      _ = #(Subtype.val '' (e '' horizLine 0) : Set Y) := by
          rw [Cardinal.mk_image_eq Subtype.val_injective, Cardinal.mk_image_eq e.injective]
      _ ≤ #(bar (horizLine 0)) := Cardinal.mk_le_mk_of_subset (subset_flatHull _)
  -- Horizontal lines all pass through a unique `h ∉ S`, vertical lines through `v ∉ S`.
  obtain ⟨h, hh0, hh1⟩ := hPC.2.1.inter_nonempty_of_subset_plane hPlaneY
    (hbar (isLine_horiz 0)).1 (hbar (isLine_horiz 1)).1 (Set.subset_univ _) (Set.subset_univ _)
  have hhnotS : h ∉ S := fun hhS => by
    obtain ⟨p, hp0, hpEq⟩ := (hbar (isLine_horiz 0)).2.subset (show (⟨h, hhS⟩ : S) ∈ _ from hh0)
    obtain ⟨q, hq1, hqEq⟩ := (hbar (isLine_horiz 1)).2.subset (show (⟨h, hhS⟩ : S) ∈ _ from hh1)
    rw [← e.injective (hpEq.trans hqEq.symm)] at hq1
    exact absurd (hp0.symm.trans hq1) (by decide)
  have hh_all : ∀ y : ℕ, h ∈ bar (horizLine y) := by
    intro y
    by_cases hy0 : y = 0
    · exact hy0 ▸ hh0
    · obtain ⟨w, hw0, hwy⟩ := hPC.2.1.inter_nonempty_of_subset_plane hPlaneY
        (hbar (isLine_horiz 0)).1 (hbar (isLine_horiz y)).1 (Set.subset_univ _) (Set.subset_univ _)
      have hwnotS : w ∉ S := fun hwS => by
        obtain ⟨p, hp0, hpEq⟩ := (hbar (isLine_horiz 0)).2.subset (show (⟨w, hwS⟩ : S) ∈ _ from hw0)
        obtain ⟨q, hqy, hqEq⟩ := (hbar (isLine_horiz y)).2.subset (show (⟨w, hwS⟩ : S) ∈ _ from hwy)
        rw [← e.injective (hpEq.trans hqEq.symm)] at hqy
        exact hy0 (hqy.symm.trans hp0)
      have hwh : w = h := hbar_sub (isLine_horiz 0) ⟨hw0, hwnotS⟩ ⟨hh0, hhnotS⟩
      exact hwh ▸ hwy
  obtain ⟨v, hv0, hv1⟩ := hPC.2.1.inter_nonempty_of_subset_plane hPlaneY
    (hbar (isLine_vert 0)).1 (hbar (isLine_vert 1)).1 (Set.subset_univ _) (Set.subset_univ _)
  have hvnotS : v ∉ S := fun hvS => by
    obtain ⟨p, hp0, hpEq⟩ := (hbar (isLine_vert 0)).2.subset (show (⟨v, hvS⟩ : S) ∈ _ from hv0)
    obtain ⟨q, hq1, hqEq⟩ := (hbar (isLine_vert 1)).2.subset (show (⟨v, hvS⟩ : S) ∈ _ from hv1)
    rw [← e.injective (hpEq.trans hqEq.symm)] at hq1
    exact absurd (hp0.symm.trans hq1) (by decide)
  have hv_all : ∀ x : ℕ, v ∈ bar (vertLine x) := by
    intro x
    by_cases hx0 : x = 0
    · exact hx0 ▸ hv0
    · obtain ⟨w, hw0, hwx⟩ := hPC.2.1.inter_nonempty_of_subset_plane hPlaneY
        (hbar (isLine_vert 0)).1 (hbar (isLine_vert x)).1 (Set.subset_univ _) (Set.subset_univ _)
      have hwnotS : w ∉ S := fun hwS => by
        obtain ⟨p, hp0, hpEq⟩ := (hbar (isLine_vert 0)).2.subset (show (⟨w, hwS⟩ : S) ∈ _ from hw0)
        obtain ⟨q, hqx, hqEq⟩ := (hbar (isLine_vert x)).2.subset (show (⟨w, hwS⟩ : S) ∈ _ from hwx)
        rw [← e.injective (hpEq.trans hqEq.symm)] at hqx
        exact hx0 (hqx.symm.trans hp0)
      have hwv : w = v := hbar_sub (isLine_vert 0) ⟨hw0, hwnotS⟩ ⟨hv0, hvnotS⟩
      exact hwv ▸ hwx
  have hhv : h ≠ v := by
    rintro rfl
    have h00_in : (e (0, 0)).1 ∈ bar (horizLine 0) :=
      subset_flatHull _ ⟨e (0, 0), ⟨(0, 0), rfl, rfl⟩, rfl⟩
    have h00_in' : (e (0, 0)).1 ∈ bar (vertLine 0) :=
      subset_flatHull _ ⟨e (0, 0), ⟨(0, 0), rfl, rfl⟩, rfl⟩
    have hne : (e (0, 0)).1 ≠ h := fun hEq => hhnotS (hEq ▸ (e (0, 0)).2)
    have hEq : bar (horizLine 0) = bar (vertLine 0) :=
      (hbar (isLine_horiz 0)).1.eq_of_mem_two (hbar (isLine_vert 0)).1 h00_in hh0 h00_in' hv0 hne
    have h10 : (e (1, 0)).1 ∈ bar (vertLine 0) :=
      hEq ▸ subset_flatHull _ ⟨e (1, 0), ⟨(1, 0), rfl, rfl⟩, rfl⟩
    obtain ⟨p, hp0, hpEq⟩ := (hbar (isLine_vert 0)).2.subset (show e (1, 0) ∈ _ from h10)
    rw [e.injective hpEq] at hp0; exact absurd hp0 (by simp [vertLine])
  -- Pick `d ∈ line h v \ {h, v}`; since `H = Set.univ \ S` is flat, `d ∉ S`.
  obtain ⟨d, hdhv, hdh, hdv⟩ :=
    exists_third_ne_of_two_lt_mk (lt_of_lt_of_le (by norm_num) (hPC.1.1 _ ⟨h, v, hhv, rfl⟩)) h v
  have hdnotS : d ∉ S :=
    (hHflat h ⟨Set.mem_univ h, hhnotS⟩ v ⟨Set.mem_univ v, hvnotS⟩ hdhv).2
  -- Helper: for any `p : ℕ × ℕ`, `e.symm '' (val ⁻¹' line (e p).1 d)` is some `graphLine n`.
  have hgraph : ∀ p : ℕ × ℕ, ∃ n : ℕ,
      e.symm '' ((Subtype.val : S → Y) ⁻¹' line (e p).1 d) = graphLine n := by
    intro p
    have hpd : (e p).1 ≠ d := fun hEq => hdnotS (hEq ▸ (e p).2)
    have hLS : IsLine ((Subtype.val : S → Y) ⁻¹' line (e p).1 d) :=
      isLine_preimage_of_isCompletion hPC.1 ⟨(e p).1, d, hpd, rfl⟩
        (fun hsub => (flatHull_eq_self hHflat ▸ hsub (pair_subset_line _ _ (Or.inl rfl))).2 (e p).2)
    have hLX : IsLine (e.symm '' ((Subtype.val : S → Y) ⁻¹' line (e p).1 d)) :=
      (e.symm.isLine_image_iff _).mpr hLS
    have hbar_eq : bar (e.symm '' ((Subtype.val : S → Y) ⁻¹' line (e p).1 d)) = line (e p).1 d := by
      have h1 : e '' (e.symm '' ((Subtype.val : S → Y) ⁻¹' line (e p).1 d)) =
          (Subtype.val : S → Y) ⁻¹' line (e p).1 d := by
        ext s; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, hEq⟩ => by rw [e.apply_symm_apply] at hEq; exact hEq ▸ ht,
          fun hs => ⟨e.symm s, ⟨s, hs, rfl⟩, e.apply_symm_apply s⟩⟩
      have h2 := hbar hLX
      obtain ⟨a, ha, b, hb, hab⟩ := hLS.exists_two_ne
      exact h2.1.eq_of_mem_two ⟨(e p).1, d, hpd, rfl⟩
        (subset_flatHull _ ⟨a, h1.symm.subset ha, rfl⟩)
        (subset_flatHull _ ⟨b, h1.symm.subset hb, rfl⟩)
        ha hb (fun h => hab (Subtype.ext h))
    rcases isLine_843_cases hLX with ⟨y, hEq⟩ | ⟨x, hEq⟩ | ⟨n, hEq⟩
    · exfalso
      rw [hEq] at hbar_eq
      have hd_in : d ∈ bar (horizLine y) := hbar_eq.symm.subset (pair_subset_line _ _ (Or.inr rfl))
      exact hdh (hbar_sub (isLine_horiz y) ⟨hd_in, hdnotS⟩ ⟨hh_all y, hhnotS⟩)
    · exfalso
      rw [hEq] at hbar_eq
      have hd_in : d ∈ bar (vertLine x) := hbar_eq.symm.subset (pair_subset_line _ _ (Or.inr rfl))
      exact hdv (hbar_sub (isLine_vert x) ⟨hd_in, hdnotS⟩ ⟨hv_all x, hvnotS⟩)
    · exact ⟨n, hEq⟩
  -- Pick `p := (0, 0)` giving `graphLine n`, and `q ∉ graphLine n` giving `graphLine m`.
  obtain ⟨n, hn⟩ := hgraph (0, 0)
  let q : ℕ × ℕ := (0, F843 n 0 + 1)
  have hqnot : q ∉ graphLine n := by change F843 n 0 ≠ F843 n 0 + 1; omega
  obtain ⟨m, hm⟩ := hgraph q
  have hq_in_m : q ∈ graphLine m := by
    rw [← hm]
    exact ⟨e q, pair_subset_line (e q).1 d (Or.inl rfl), e.symm_apply_apply q⟩
  have hnm : F843 n ≠ F843 m :=
    fun hEq => hqnot (by change F843 n q.1 = q.2; rw [hEq]; exact hq_in_m)
  obtain ⟨k, hk, _⟩ := F843_transversal hnm
  let z : ℕ × ℕ := (k, F843 n k)
  have hz_n : z ∈ graphLine n := rfl
  have hz_m : z ∈ graphLine m := hk.symm
  rw [← hn] at hz_n; rw [← hm] at hz_m
  obtain ⟨zn, hzn, hzn_eq⟩ := hz_n
  obtain ⟨zm, hzm, hzm_eq⟩ := hz_m
  have hzn_val : zn = e z := by rw [← hzn_eq, e.apply_symm_apply]
  have hzm_val : zm = e z := by rw [← hzm_eq, e.apply_symm_apply]
  rw [hzn_val] at hzn; rw [hzm_val] at hzm
  have hzd : (e z).1 ≠ d := fun hEq => hdnotS (hEq ▸ (e z).2)
  have hEq_lines : line (e (0, 0)).1 d = line (e q).1 d :=
    (line_eq_of_mem hzn (pair_subset_line _ _ (Or.inr rfl)) hzd).symm.trans
      (line_eq_of_mem hzm (pair_subset_line _ _ (Or.inr rfl)) hzd)
  have hq_in_n : q ∈ graphLine n := by
    rw [← hn]
    exact ⟨e q, hEq_lines.symm.subset (pair_subset_line (e q).1 d (Or.inl rfl)),
      e.symm_apply_apply q⟩
  exact hqnot hq_in_n

end Example8_4_3

end Liner
