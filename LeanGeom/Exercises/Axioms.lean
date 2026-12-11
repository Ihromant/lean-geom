import LeanGeom.Examples.Axioms
import Mathlib.Analysis.Real.Sqrt

/-!
# Standalone Exercises (Chapter 3)

Standalone and counterexample-based textbook exercises from Chapter 3 of *Liner Geometry*:
- `exists_affine_and_hyperbolic_not_bolyai` (Exercise 3.2.7 counterexample)
- `exists_zeroParallel_balanced3_not_balanced2` (Exercise 3.3.12)
- `exists_affine_not_isKRegular_three` (Exercise 3.6.9)
- `exists_proaffine_ranked_not_isKRegular_three` (Exercise 3.6.10)
-/

open Set Cardinal

namespace Liner

/-! ### Counterexample for Exercise 3.2.7 -/

/-- Counterexample motivating the 3-longness hypothesis in Exercise 3.2.7:
    `IsHyperaffine X → IsBolyai X` and `IsHyperbolic X → IsLobachevsky X` fail
    on the 3-element liner with 2-point lines. -/
theorem exists_affine_and_hyperbolic_not_bolyai :
    ∃ (Y : Type) (_ : Liner Y), IsAffine Y ∧ IsHyperbolic Y ∧ ¬ IsBolyai Y := by
  let : Liner (Fin 3) := trivial3Liner
  refine ⟨Fin 3, trivial3Liner, ?_, ?_, ?_⟩
  · intro o x y p ⟨hpxy, hpox⟩
    rcases hpxy with rfl | rfl
    · exact (hpox (Or.inr rfl)).elim
    · refine ⟨p, Or.inr rfl, fun v hvoy =>
        ⟨fun h => h ▸ line_self_inter_eq_empty hpox, fun hdisj => ?_⟩⟩
      rcases hvoy with rfl | rfl
      · exact (not_mem_of_inter_eq_empty hdisj (Or.inl rfl) (Or.inl rfl)).elim
      · rfl
  · rintro o x y p ⟨rfl | rfl, hpn⟩
    · exact (hpn (Or.inl (Or.inr rfl))).elim
    · exact (hpn (Or.inr (Or.inr rfl))).elim
  · intro hBolyai
    have hL : IsLine (line (0 : Fin 3) 1) := ⟨0, 1, by decide, rfl⟩
    have h2L : (2 : Fin 3) ∉ line (0 : Fin 3) 1 := by
      change ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1); decide
    have hPeq : flatHull (insert (2 : Fin 3) (line 0 1)) = Set.univ := by
      ext z; simp only [mem_univ, iff_true]
      match z with
      | 0 => exact subset_flatHull _ (Or.inr (Or.inl rfl))
      | 1 => exact subset_flatHull _ (Or.inr (Or.inr rfl))
      | 2 => exact subset_flatHull _ (Or.inl rfl)
    rcases hBolyai Set.univ (line 0 1) (hPeq ▸ isPlane_flatHull_insert hL h2L) hL (subset_univ _)
      2 ⟨mem_univ _, h2L⟩ with ⟨_, ⟨⟨a, b, hab, rfl⟩, _, hsub⟩⟩
    have h2 : ∀ z : Fin 3, ¬ (z = 0 ∨ z = 1) → z = 2 := by decide
    exact hab ((h2 a (hsub (Or.inl rfl)).2).trans (h2 b (hsub (Or.inr rfl)).2).symm)

/-! ### Exercise 3.2.10 (Beltrami–Klein model) -/

/-- The Euclidean liner structure on `ℝⁿ = Fin n → ℝ`. -/
@[instance_reducible]
def euclideanLiner (n : ℕ) : Liner (Fin n → ℝ) where
  L x y z := ∃ t : ℝ, ∀ i, y i = x i + t * (z i - x i)
  identity {x y} h := by
    rcases h with ⟨t, ht⟩
    funext i
    have hi := ht i
    linarith
  refl x y := ⟨⟨0, fun i => by ring⟩, ⟨1, fun i => by ring⟩⟩
  exchange {a b x y} hx hy hxy := by
    rcases hx with ⟨tx, htx⟩
    rcases hy with ⟨ty, hty⟩
    have hne : tx ≠ ty := by
      rintro rfl
      apply hxy; funext i; rw [htx i, hty i]
    have hsub : ty - tx ≠ 0 := sub_ne_zero.mpr hne.symm
    refine ⟨⟨-tx / (ty - tx), fun i => ?_⟩, ⟨(1 - tx) / (ty - tx), fun i => ?_⟩⟩
    · rw [htx i, hty i]; field_simp [hsub]; ring
    · rw [htx i, hty i]; field_simp [hsub]; ring

/-- The open unit ball `B = {x ∈ ℝⁿ | ∑ i, xᵢ² < 1}` (Beltrami–Klein model). -/
def beltramiKleinBall (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∑ i : Fin n, (x i) ^ 2 < 1}

private lemma sqNorm_line_expand {n : ℕ} (o v : Fin n → ℝ) (s : ℝ) :
    ∑ i : Fin n, (o i + s * (v i - o i)) ^ 2 =
      (∑ i : Fin n, (v i - o i) ^ 2) * s ^ 2 +
      (2 * ∑ i : Fin n, o i * (v i - o i)) * s +
      (∑ i : Fin n, (o i) ^ 2) := by
  have h : ∀ i : Fin n, (o i + s * (v i - o i)) ^ 2 =
      (v i - o i) ^ 2 * s ^ 2 + (2 * (o i * (v i - o i))) * s + (o i) ^ 2 := fun i => by ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

private lemma sqNorm_sub_pos {n : ℕ} {o v : Fin n → ℝ} (hne : o ≠ v) :
    0 < ∑ i : Fin n, (v i - o i) ^ 2 := by
  have hex : ∃ i : Fin n, v i ≠ o i := by
    by_contra h; push Not at h; exact hne (funext fun i => (h i).symm)
  rcases hex with ⟨i₀, hi₀⟩
  exact Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)⟩

private lemma quad_roots_of_lt_one {a b c : ℝ} (ha : 0 < a) (h0 : c < 1) (h1 : a + b + c < 1) :
    ∃ r₁ r₂ : ℝ, r₁ < 0 ∧ 1 < r₂ ∧
      a * r₁ ^ 2 + b * r₁ + c = 1 ∧ a * r₂ ^ 2 + b * r₂ + c = 1 ∧
      ∀ s : ℝ, a * s ^ 2 + b * s + c - 1 = a * (s - r₁) * (s - r₂) := by
  have hdisc : 0 < b ^ 2 - 4 * a * (c - 1) := by nlinarith
  set d := Real.sqrt (b ^ 2 - 4 * a * (c - 1))
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc
  have hd_sq : d ^ 2 = b ^ 2 - 4 * a * (c - 1) := Real.sq_sqrt hdisc.le
  set r₁ := (-b - d) / (2 * a)
  set r₂ := (-b + d) / (2 * a)
  have hfact : ∀ s : ℝ, a * s ^ 2 + b * s + c - 1 = a * (s - r₁) * (s - r₂) := fun s => by
    have h2a : (2 * a : ℝ) ≠ 0 := by linarith
    dsimp only [r₁, r₂]
    field_simp [h2a]
    nlinarith [hd_sq]
  have hr₁_eq : a * r₁ ^ 2 + b * r₁ + c = 1 := by
    have := hfact r₁; linarith
  have hr₂_eq : a * r₂ ^ 2 + b * r₂ + c = 1 := by
    have := hfact r₂; linarith
  have hr₁_lt : r₁ < 0 := by
    have h1' : a * (0 - r₁) * (0 - r₂) < 0 := by rw [← hfact 0]; linarith
    have hr₁₂ : r₁ < r₂ := by
      dsimp only [r₁, r₂]; exact div_lt_div_of_pos_right (by linarith) (by linarith)
    by_contra hge; push Not at hge
    have hpos : 0 ≤ a * (r₁ * r₂) := mul_nonneg ha.le (mul_nonneg hge (by linarith))
    linarith
  have hr₂_gt : 1 < r₂ := by
    have h1' : a * (1 - r₁) * (1 - r₂) < 0 := by rw [← hfact 1]; linarith
    nlinarith [mul_pos ha (show 0 < 1 - r₁ by linarith)]
  exact ⟨r₁, r₂, hr₁_lt, hr₂_gt, hr₁_eq, hr₂_eq, hfact⟩

private lemma sqNorm_convex_lt_one_of_le {n : ℕ} {x y : Fin n → ℝ}
    (hx : ∑ i : Fin n, (x i) ^ 2 ≤ 1) (hy : ∑ i : Fin n, (y i) ^ 2 < 1)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∑ i : Fin n, ((1 - c) * x i + c * y i) ^ 2 < 1 := by
  have hle : ∀ i : Fin n, ((1 - c) * x i + c * y i) ^ 2 ≤
      (1 - c) * (x i) ^ 2 + c * (y i) ^ 2 := fun i => by
    have h1 : (1 - c) * (x i) ^ 2 + c * (y i) ^ 2 - ((1 - c) * x i + c * y i) ^ 2 =
        c * (1 - c) * (x i - y i) ^ 2 := by ring
    have h2 : 0 ≤ c * (1 - c) * (x i - y i) ^ 2 :=
      mul_nonneg (mul_nonneg hc0.le (by linarith)) (sq_nonneg (x i - y i))
    linarith
  have h1 : (1 - c) * (∑ i : Fin n, (x i) ^ 2) ≤ (1 - c) * 1 :=
    mul_le_mul_of_nonneg_left hx (by linarith)
  have h2 : c * (∑ i : Fin n, (y i) ^ 2) < c * 1 :=
    mul_lt_mul_of_pos_left hy hc0
  calc ∑ i : Fin n, ((1 - c) * x i + c * y i) ^ 2
      ≤ ∑ i : Fin n, ((1 - c) * (x i) ^ 2 + c * (y i) ^ 2) := Finset.sum_le_sum fun i _ => hle i
    _ = (1 - c) * (∑ i : Fin n, (x i) ^ 2) + c * (∑ i : Fin n, (y i) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ < (1 - c) * 1 + c * 1 := by linarith
    _ = 1 := by ring

/-- Exercise 3.2.10: For every `n ≥ 2`, the Beltrami–Klein open unit ball
    `B = {x ∈ ℝⁿ | ∑ i, xᵢ² < 1}` is a hyperbolic subliner of `ℝⁿ`. -/
theorem isHyperbolic_beltramiKlein (n : ℕ) (_ : 2 ≤ n) :
    letI : Liner (Fin n → ℝ) := euclideanLiner n
    IsHyperbolic (beltramiKleinBall n) := by
  let : Liner (Fin n → ℝ) := euclideanLiner n
  intro o x y p ⟨hpxy, hp_not⟩
  have hpox : p ∉ line o x := fun h => hp_not (Or.inl h)
  have hpoy : p ∉ line o y := fun h => hp_not (Or.inr h)
  rcases hpxy with ⟨α, hα⟩
  have hα0 : α ≠ 0 := by
    rintro rfl
    apply hpox; exact ⟨1, fun i => by rw [hα i]; ring⟩
  have hα1 : α ≠ 1 := by
    rintro rfl
    apply hpoy; exact ⟨1, fun i => by rw [hα i]; ring⟩
  have hox : o.1 ≠ x.1 := by
    rintro h
    apply hpoy
    exact ⟨α, fun i => by rw [hα i, ← h]⟩
  have hoy : o.1 ≠ y.1 := by
    rintro h
    apply hpox
    exact ⟨1 - α, fun i => by rw [hα i, ← h]; ring⟩
  have hindep : ∀ c₁ c₂ : ℝ, (∀ i, c₁ * (x.1 i - o.1 i) + c₂ * (y.1 i - o.1 i) = 0) →
      c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hlin
    by_cases hc₂ : c₂ = 0
    · refine ⟨?_, hc₂⟩
      by_contra hc₁
      apply hox; funext i
      have hi := hlin i; rw [hc₂, zero_mul, add_zero] at hi
      have : x.1 i - o.1 i = 0 := (mul_eq_zero.mp hi).resolve_left hc₁
      linarith
    · exfalso
      apply hpox
      refine ⟨1 - α - α * c₁ / c₂, fun i => ?_⟩
      have hi := hlin i
      have hyi : y.1 i - o.1 i = -(c₁ / c₂) * (x.1 i - o.1 i) := by
        field_simp [hc₂]; linarith
      rw [hα i]
      have : x.1 i + α * (y.1 i - x.1 i) =
          o.1 i + (1 - α) * (x.1 i - o.1 i) + α * (y.1 i - o.1 i) := by ring
      rw [this, hyi]; ring
  let ay := ∑ i : Fin n, (y.1 i - o.1 i) ^ 2
  let by_ := 2 * ∑ i : Fin n, o.1 i * (y.1 i - o.1 i)
  let c0 := ∑ i : Fin n, (o.1 i) ^ 2
  have ho2 : c0 < 1 := o.2
  have hay : 0 < ay := sqNorm_sub_pos hoy
  have hy1 : ay + by_ + c0 < 1 := by
    have := sqNorm_line_expand o.1 y.1 1
    have hsum : (∑ i : Fin n, (o.1 i + 1 * (y.1 i - o.1 i)) ^ 2) = ∑ i : Fin n, (y.1 i) ^ 2 := by
      congr 1; funext i; ring
    rw [hsum] at this
    have hyB : ∑ i : Fin n, (y.1 i) ^ 2 < 1 := y.2
    linarith
  rcases quad_roots_of_lt_one hay ho2 hy1 with ⟨s₁, s₂, hs₁, hs₂, hs₁_eq, hs₂_eq, hs_fact⟩
  let ax := ∑ i : Fin n, (x.1 i - o.1 i) ^ 2
  let bx := 2 * ∑ i : Fin n, o.1 i * (x.1 i - o.1 i)
  have hax : 0 < ax := sqNorm_sub_pos hox
  have hx1 : ax + bx + c0 < 1 := by
    have := sqNorm_line_expand o.1 x.1 1
    have hsum : (∑ i : Fin n, (o.1 i + 1 * (x.1 i - o.1 i)) ^ 2) = ∑ i : Fin n, (x.1 i) ^ 2 := by
      congr 1; funext i; ring
    rw [hsum] at this
    have hxB : ∑ i : Fin n, (x.1 i) ^ 2 < 1 := x.2
    linarith
  rcases quad_roots_of_lt_one hax ho2 hx1 with ⟨t₁, t₂, ht₁, ht₂, _, _, ht_fact⟩
  let uPt (s : ℝ) : Fin n → ℝ := fun i => o.1 i + s * (y.1 i - o.1 i)
  have huPt_mem : ∀ s : ℝ, s₁ < s → s < s₂ → uPt s ∈ beltramiKleinBall n := fun s h1 h2 => by
    change ∑ i : Fin n, (o.1 i + s * (y.1 i - o.1 i)) ^ 2 < 1
    rw [sqNorm_line_expand]
    change ay * s ^ 2 + by_ * s + c0 < 1
    have hneg : ay * (s - s₁) * (s - s₂) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hay (by linarith)) (by linarith)
    linarith [hs_fact s]
  have huPt_inj : ∀ {a b : ℝ}, uPt a = uPt b → a = b := fun {a b} h => by
    have h0 := (hindep 0 (a - b) fun i => by
      have hi := congrFun h i; dsimp only [uPt] at hi; linarith).2
    linarith
  have hdisj_of : ∀ (s : ℝ) (hsB : uPt s ∈ beltramiKleinBall n),
      (s = α ∨ (s ≠ α ∧ (s * (1 - α) / (s - α) ≤ t₁ ∨ t₂ ≤ s * (1 - α) / (s - α)))) →
      line (⟨uPt s, hsB⟩ : beltramiKleinBall n) p ∩ line o x = ∅ := by
    intro s hsB hcond
    ext q
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨lam, hlam⟩, ⟨t, ht⟩⟩
    have hlin := hindep (lam * (1 - α) - t) ((1 - lam) * s + lam * α) fun i => by
      have h1 := hlam i; have h2 := ht i; have h3 := hα i
      dsimp only [uPt] at h1
      rw [h2, h3] at h1
      have h4 : (lam * (1 - α) - t) * (x.1 i - o.1 i) +
          ((1 - lam) * s + lam * α) * (y.1 i - o.1 i) =
          (o.1 i + s * (y.1 i - o.1 i) +
            lam * (x.1 i + α * (y.1 i - x.1 i) - (o.1 i + s * (y.1 i - o.1 i)))) -
          (o.1 i + t * (x.1 i - o.1 i)) := by ring
      linarith
    rcases hcond with rfl | ⟨hsα, htout⟩
    · have : s = 0 := by linarith [hlin.2]
      exact hα0 this
    · have hteq : t = s * (1 - α) / (s - α) := by
        have hsα' : s - α ≠ 0 := sub_ne_zero.mpr hsα
        have ht_lam : t = lam * (1 - α) := by linarith [hlin.1]
        have hlam_eq : lam * (s - α) = s := by linarith [hlin.2]
        have hmul : t * (s - α) = s * (1 - α) := by
          calc t * (s - α) = (lam * (1 - α)) * (s - α) := by rw [ht_lam]
            _ = (lam * (s - α)) * (1 - α) := by ring
            _ = s * (1 - α) := by rw [hlam_eq]
        exact (eq_div_iff hsα').mpr hmul
      have hqB : ∑ i : Fin n, (o.1 i + t * (x.1 i - o.1 i)) ^ 2 < 1 := by
        simp_rw [← ht]; exact q.2
      rw [sqNorm_line_expand] at hqB
      change ax * t ^ 2 + bx * t + c0 < 1 at hqB
      have hnonneg : 0 ≤ ax * (t - t₁) * (t - t₂) := by
        rcases htout with hle | hge
        · rw [← hteq] at hle
          exact mul_nonneg_of_nonpos_of_nonpos
            (mul_nonpos_of_nonneg_of_nonpos hax.le (by linarith)) (by linarith)
        · rw [← hteq] at hge
          exact mul_nonneg (mul_nonneg hax.le (by linarith)) (by linarith)
      linarith [ht_fact t]
  have finish : ∀ a b : ℝ, a ≠ b → s₁ < a → a < s₂ → s₁ < b → b < s₂ →
      (a = α ∨ (a ≠ α ∧ (a * (1 - α) / (a - α) ≤ t₁ ∨ t₂ ≤ a * (1 - α) / (a - α)))) →
      (b = α ∨ (b ≠ α ∧ (b * (1 - α) / (b - α) ≤ t₁ ∨ t₂ ≤ b * (1 - α) / (b - α)))) →
      ∃ u ∈ line o y, ∃ v ∈ line o y, u ≠ v ∧
        line u p ∩ line o x = ∅ ∧ line v p ∩ line o x = ∅ :=
    fun a b hab ha1 ha2 hb1 hb2 hca hcb =>
      ⟨⟨uPt a, huPt_mem a ha1 ha2⟩, ⟨a, fun _ => rfl⟩,
       ⟨uPt b, huPt_mem b hb1 hb2⟩, ⟨b, fun _ => rfl⟩,
       fun h => hab (huPt_inj (congrArg Subtype.val h)),
       hdisj_of a _ hca, hdisj_of b _ hcb⟩
  have hconvex : ∀ s : ℝ, ∑ i : Fin n, (uPt s i) ^ 2 = 1 → s / (s - α) < 0 →
      0 < ax * (s * (1 - α) / (s - α) - t₁) * (s * (1 - α) / (s - α) - t₂) := by
    intro s hs1 hlam_neg
    set lam := s / (s - α)
    set t := s * (1 - α) / (s - α)
    have hq_gt1 : 1 < ∑ i : Fin n, (o.1 i + t * (x.1 i - o.1 i)) ^ 2 := by
      by_contra hq_le; push Not at hq_le
      set c := -lam / (1 - lam)
      have hc0 : 0 < c := div_pos (by linarith) (by linarith)
      have hc1 : c ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hcomb : ∀ i : Fin n, uPt s i =
          (1 - c) * (o.1 i + t * (x.1 i - o.1 i)) + c * p.1 i := fun i => by
        rw [hα i]; dsimp only [uPt, c, lam, t]
        have h1 : s - α ≠ 0 := by
          intro h0; dsimp only [lam] at hlam_neg; rw [h0, div_zero] at hlam_neg
          exact lt_irrefl 0 hlam_neg
        have h2 : 1 - s / (s - α) ≠ 0 := by linarith
        field_simp [h1, h2, hα0]; ring
      have hlt1 := sqNorm_convex_lt_one_of_le hq_le p.2 hc0 hc1
      simp_rw [← hcomb] at hlt1
      linarith
    rw [sqNorm_line_expand] at hq_gt1
    change 1 < ax * t ^ 2 + bx * t + c0 at hq_gt1
    linarith [ht_fact t]
  by_cases hα_ge : s₂ ≤ α
  · set s0 := t₂ * α / (α - 1 + t₂)
    have hden : 0 < α - 1 + t₂ := by linarith
    have hs0_gt1 : 1 < s0 := (one_lt_div hden).mpr (by nlinarith)
    have hs0_lt : s0 < s₂ := by
      rw [div_lt_iff₀ hden]
      rcases eq_or_lt_of_le hα_ge with rfl | hlt
      · nlinarith
      · have hlam_neg : s₂ / (s₂ - α) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
        have ht_pos : 0 < s₂ * (1 - α) / (s₂ - α) :=
          div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
        have hpos :=
          hconvex s₂ (by dsimp only [uPt]; rw [sqNorm_line_expand]; exact hs₂_eq) hlam_neg
        have hcv : t₂ < s₂ * (1 - α) / (s₂ - α) := by
          by_contra hle; push Not at hle
          have hneg : ax * (s₂ * (1 - α) / (s₂ - α) - t₁) * (s₂ * (1 - α) / (s₂ - α) - t₂) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_pos hax (by linarith)).le (by linarith)
          linarith
        rw [lt_div_iff_of_neg (by linarith : s₂ - α < 0)] at hcv
        nlinarith
    set a := (s0 + s₂) / 2 with ha
    set b := (a + s₂) / 2 with hb
    have hgood : ∀ s : ℝ, s0 < s → s < s₂ →
        s ≠ α ∧ (s * (1 - α) / (s - α) ≤ t₁ ∨ t₂ ≤ s * (1 - α) / (s - α)) := fun s h1 h2 => by
      refine ⟨by linarith, Or.inr ?_⟩
      rw [le_div_iff_of_neg (by linarith : s - α < 0)]
      have : t₂ * α < s * (α - 1 + t₂) := (div_lt_iff₀ hden).mp h1
      nlinarith
    exact finish a b (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr (hgood a (by linarith) (by linarith)))
      (Or.inr (hgood b (by linarith) (by linarith)))
  · push Not at hα_ge
    by_cases hα_le : α ≤ s₁
    · set s0 := -t₁ * α / (1 - α - t₁)
      have hden : 0 < 1 - α - t₁ := by linarith
      have hs0_lt0 : s0 < 0 := div_neg_of_neg_of_pos (by nlinarith) hden
      have hs0_gt : s₁ < s0 := by
        rw [lt_div_iff₀ hden]
        rcases eq_or_lt_of_le hα_le with rfl | hlt
        · nlinarith
        · have hlam_neg : s₁ / (s₁ - α) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
          have ht_neg : s₁ * (1 - α) / (s₁ - α) < 0 :=
            div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)
          have hpos :=
            hconvex s₁ (by dsimp only [uPt]; rw [sqNorm_line_expand]; exact hs₁_eq) hlam_neg
          have hcv : s₁ * (1 - α) / (s₁ - α) < t₁ := by
            by_contra hge; push Not at hge
            have hneg : ax * (s₁ * (1 - α) / (s₁ - α) - t₁) *
                (s₁ * (1 - α) / (s₁ - α) - t₂) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hax.le (by linarith)) (by linarith)
            linarith
          rw [div_lt_iff₀ (by linarith : 0 < s₁ - α)] at hcv
          nlinarith
      set a := (s₁ + s0) / 2 with ha
      set b := (s₁ + a) / 2 with hb
      have hgood : ∀ s : ℝ, s₁ < s → s < s0 →
          s ≠ α ∧ (s * (1 - α) / (s - α) ≤ t₁ ∨ t₂ ≤ s * (1 - α) / (s - α)) := fun s h1 h2 => by
        refine ⟨by linarith, Or.inl ?_⟩
        rw [div_le_iff₀ (by linarith : 0 < s - α)]
        have : s * (1 - α - t₁) < -t₁ * α := (lt_div_iff₀ hden).mp h2
        nlinarith
      exact finish a b (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (Or.inr (hgood a (by linarith) (by linarith)))
        (Or.inr (hgood b (by linarith) (by linarith)))
    · push Not at hα_le
      by_cases hα_gt1 : 1 < α
      · set s0 := t₂ * α / (α - 1 + t₂)
        have hden : 0 < α - 1 + t₂ := by linarith only [hα_gt1, ht₂]
        have hs0_gt1 : 1 < s0 := (one_lt_div hden).mpr (by nlinarith only [hα_gt1, ht₂])
        have hs0_lt : s0 < α := (div_lt_iff₀ hden).mpr (by nlinarith only [hα_gt1])
        set b := (s0 + α) / 2 with hb
        refine finish α b (by linarith only [hs0_lt, hb]) hα_le hα_ge
          (by linarith only [hs₁, hs0_gt1, hs0_lt, hb])
          (by linarith only [hα_ge, hs0_lt, hb]) (Or.inl rfl)
          (Or.inr ⟨by linarith only [hs0_lt, hb], Or.inr ?_⟩)
        rw [le_div_iff_of_neg (by linarith only [hs0_lt, hb] : b - α < 0)]
        have h1 : t₂ * α < b * (α - 1 + t₂) :=
          (div_lt_iff₀ hden).mp (by linarith only [hs0_lt, hb])
        linarith only [h1]
      · by_cases hα_pos : 0 < α
        · set s0 := -t₁ * α / (1 - α - t₁)
          have hden : 0 < 1 - α - t₁ := by linarith only [hα_gt1, ht₁]
          have hs0_pos : 0 < s0 := div_pos (by nlinarith only [ht₁, hα_pos]) hden
          have hα_lt1 : α < 1 := lt_of_le_of_ne (le_of_not_gt hα_gt1) hα1
          have hs0_lt : s0 < α :=
            (div_lt_iff₀ hden).mpr (by nlinarith only [hα_pos, hα_lt1])
          set b := (s0 + α) / 2 with hb
          refine finish α b (by linarith only [hs0_lt, hb]) hα_le hα_ge
            (by linarith only [hs₁, hs0_pos, hs0_lt, hb])
            (by linarith only [hα_ge, hs0_lt, hb]) (Or.inl rfl)
            (Or.inr ⟨by linarith only [hs0_lt, hb], Or.inl ?_⟩)
          rw [div_le_iff_of_neg (by linarith only [hs0_lt, hb] : b - α < 0)]
          have h1 : -t₁ * α < b * (1 - α - t₁) :=
            (div_lt_iff₀ hden).mp (by linarith only [hs0_lt, hb])
          linarith only [h1]
        · have hα_neg : α < 0 := lt_of_le_of_ne (le_of_not_gt hα_pos) hα0
          set s0 := -t₁ * α / (1 - α - t₁)
          have hden : 0 < 1 - α - t₁ := by linarith only [hα_neg, ht₁]
          have hs0_neg : s0 < 0 := div_neg_of_neg_of_pos (by nlinarith only [ht₁, hα_neg]) hden
          have hs0_gt : α < s0 := (lt_div_iff₀ hden).mpr (by nlinarith only [hα_neg])
          set b := (α + s0) / 2 with hb
          refine finish α b (by linarith only [hs0_gt, hb]) hα_le hα_ge
            (by linarith only [hα_le, hs0_gt, hb])
            (by linarith only [hs₂, hs0_neg, hs0_gt, hb]) (Or.inl rfl)
            (Or.inr ⟨by linarith only [hs0_gt, hb], Or.inl ?_⟩)
          rw [div_le_iff₀ (by linarith only [hs0_gt, hb] : 0 < b - α)]
          have h1 : b * (1 - α - t₁) < -t₁ * α :=
            (lt_div_iff₀ hden).mp (by linarith only [hs0_gt, hb])
          linarith only [h1]

/-! ### Exercise 3.2.11 -/

private abbrev ex3211P (x y z : Fin 5) : Prop :=
  (x ≤ 2 ∧ y ≤ 2 ∧ z ≤ 2) ∨ (2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z)

@[instance_reducible]
private def ex3211Liner : Liner (Fin 5) :=
  ofStrictCollinear ex3211P
    (fun h => by
      rcases h with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
      · exact ⟨Or.inl ⟨hx, hz, hy⟩, Or.inl ⟨hy, hx, hz⟩⟩
      · exact ⟨Or.inr ⟨hx, hz, hy⟩, Or.inr ⟨hy, hx, hz⟩⟩)
    (fun {a b _ _} hab _ h1 h2 => by
      rcases h1 with ⟨ha1, hx1, hb1⟩ | ⟨ha1, hx1, hb1⟩ <;>
        rcases h2 with ⟨ha2, hy2, hb2⟩ | ⟨ha2, hy2, hb2⟩
      · exact ⟨Or.inl ⟨hx1, ha1, hy2⟩, Or.inl ⟨hx1, hb1, hy2⟩⟩
      · exact (hab ((le_antisymm ha1 ha2).trans (le_antisymm hb1 hb2).symm)).elim
      · exact (hab ((le_antisymm ha2 ha1).trans (le_antisymm hb2 hb1).symm)).elim
      · exact ⟨Or.inr ⟨hx1, ha1, hy2⟩, Or.inr ⟨hx1, hb1, hy2⟩⟩)

/-- Exercise 3.2.11: There exists a proaffine liner which is neither projective nor affine. -/
theorem exists_proaffine_not_projective_not_affine :
    ∃ (Y : Type) (_ : Liner Y), IsProaffine Y ∧ ¬ IsProjective Y ∧ ¬ IsAffine Y := by
  let : Liner (Fin 5) := ex3211Liner
  refine ⟨Fin 5, ex3211Liner, ?_, ?_, ?_⟩
  · apply isProaffine_of_mk_line_le_three
    rintro _ ⟨a, b, _, rfl⟩
    have hex : ∀ a b : Fin 5, ∃ c : Fin 5,
        ∀ z : Fin 5, ex3211Liner.L a z b → z = a ∨ z = b ∨ z = c := by
      unfold ex3211Liner ofStrictCollinear; dsimp only; decide
    rcases hex a b with ⟨c, hc⟩
    exact (Cardinal.mk_le_mk_of_subset fun z hz => hc z hz).trans (mk_triple_le_three a b c)
  · intro hProj
    rcases hProj 0 3 2 4
      (Or.inr (Or.inr ⟨by decide, Or.inr ⟨by decide, by decide, by decide⟩⟩))
      1 ⟨Or.inr (Or.inr ⟨by decide, Or.inl ⟨by decide, by decide, by decide⟩⟩), by decide⟩ with
      ⟨w, hw1, hw2⟩
    have hno : ∀ w : Fin 5, ¬ (ex3211Liner.L 1 w 4 ∧ ex3211Liner.L 0 w 3) := by
      unfold ex3211Liner ofStrictCollinear; dsimp only; decide
    exact hno w ⟨hw1, hw2⟩
  · intro hAff
    rcases isKBalanced_two_of_isAffine hAff with ⟨μ, h2⟩
    have h01 : #(line (0 : Fin 5) 1) = μ := h2.mk_line_pair (by decide)
    have h03 : #(line (0 : Fin 5) 3) = μ := h2.mk_line_pair (by decide)
    have heq01 : line (0 : Fin 5) 1 = ({0, 1, 2} : Set (Fin 5)) := by
      ext w; change ex3211Liner.L 0 w 1 ↔ _
      unfold ex3211Liner ofStrictCollinear ex3211P
      simp only [mem_insert_iff, mem_singleton_iff]; revert w; decide
    have heq03 : line (0 : Fin 5) 3 = ({0, 3} : Set (Fin 5)) := by
      ext w; change ex3211Liner.L 0 w 3 ↔ _
      unfold ex3211Liner ofStrictCollinear ex3211P
      simp only [mem_insert_iff, mem_singleton_iff]; revert w; decide
    rw [heq01, mk_triple_eq_three (by decide) (by decide) (by decide)] at h01
    rw [heq03, mk_pair_eq_two (by decide)] at h03
    exact (by exact_mod_cast (by decide : (3 : ℕ) ≠ 2) : (3 : Cardinal) ≠ 2) (h01.trans h03.symm)

/-! ### Exercise 3.3.12 -/

/-- Exercise 3.3.12: A `0`-parallel liner which is `3`-balanced but not `2`-balanced. -/
theorem exists_zeroParallel_balanced3_not_balanced2 :
    ∃ (Y : Type) (_ : Liner Y), IsKParallel Y 0 ∧ IsKBalanced Y 3 ∧ ¬ IsKBalanced Y 2 := by
  let : Liner (Fin 4) := nearPencil4Liner
  refine ⟨Fin 4, nearPencil4Liner, ?_, ?_, ?_⟩
  · rw [isKParallel_zero_iff_isProjective]
    intro o x y p hpxy v ⟨hvoy, hvp⟩
    change nearPencil4Liner.L x p y at hpxy
    change nearPencil4Liner.L o v y at hvoy
    suffices ∃ q : Fin 4, nearPencil4Liner.L v q p ∧ nearPencil4Liner.L o q x from this
    unfold nearPencil4Liner ofStrictCollinear at hpxy hvoy ⊢; dsimp only at hpxy hvoy ⊢
    revert o x y p v hpxy hvoy hvp; decide
  · refine ⟨4, fun P hP hrank => ?_⟩
    have hPuniv : P = Set.univ := by
      ext z; simp only [mem_univ, iff_true]
      by_contra hz
      by_cases hz3 : z = 3
      · subst hz3
        have hsub : P ⊆ line (0 : Fin 4) 1 := by
          intro w hw
          have hw3 : w ≠ 3 := fun h => hz (h ▸ hw)
          exact Or.inr (Or.inr ⟨by decide, by decide, hw3, by decide⟩)
        have hrank_le : rank P ≤ 2 := by
          calc rank P ≤ rank (line (0 : Fin 4) 1) := rank_mono hsub
            _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨0, 1, by decide, rfl⟩).2
        rw [hrank] at hrank_le
        exact not_lt_of_ge hrank_le (by norm_num)
      · have hsub_ss : (P \ {3}).Subsingleton := by
          intro a ⟨haP, ha3⟩ b ⟨hbP, hb3⟩
          by_contra hab
          exact hz (hP a haP b hbP (Or.inr (Or.inr ⟨hab, ha3, hz3, hb3⟩)))
        have hle2 : #P ≤ 2 := by
          have hunion : P ⊆ (P \ {3}) ∪ {3} := subset_sdiff_union P {3}
          calc #P ≤ #((P \ {3}) ∪ ({3} : Set (Fin 4)) : Set (Fin 4)) :=
                Cardinal.mk_le_mk_of_subset hunion
            _ ≤ #(P \ {3} : Set (Fin 4)) + #({3} : Set (Fin 4)) := Cardinal.mk_union_le _ _
            _ ≤ 1 + 1 := add_le_add (Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub_ss) (by simp)
            _ = 2 := one_add_one_eq_two
        have hrank_le : rank P ≤ 2 := le_trans (rank_le_mk P) hle2
        rw [hrank] at hrank_le
        exact not_lt_of_ge hrank_le (by norm_num)
    rw [hPuniv, Cardinal.mk_univ]
    simp
  · rintro ⟨μ, h2⟩
    have h01 : #(line (0 : Fin 4) 1) = μ := h2.mk_line_pair (by decide)
    have h03 : #(line (0 : Fin 4) 3) = μ := h2.mk_line_pair (by decide)
    have heq01 : line (0 : Fin 4) 1 = ({0, 1, 2} : Set (Fin 4)) := by
      ext w; change nearPencil4Liner.L 0 w 1 ↔ _
      unfold nearPencil4Liner ofStrictCollinear
      simp only [mem_insert_iff, mem_singleton_iff]; revert w; decide
    have heq03 : line (0 : Fin 4) 3 = ({0, 3} : Set (Fin 4)) := by
      ext w; change nearPencil4Liner.L 0 w 3 ↔ _
      unfold nearPencil4Liner ofStrictCollinear
      simp only [mem_insert_iff, mem_singleton_iff]; revert w; decide
    rw [heq01, mk_triple_eq_three (by decide) (by decide) (by decide)] at h01
    rw [heq03, mk_pair_eq_two (by decide)] at h03
    exact (by exact_mod_cast (by decide : (3 : ℕ) ≠ 2) : (3 : Cardinal) ≠ 2) (h01.trans h03.symm)

/-! ### Exercise 3.6.9 -/

/-- Exercise 3.6.9: There exists an affine liner which is not 3-regular. -/
theorem exists_affine_not_isKRegular_three :
    ∃ (Y : Type) (_ : Liner Y), IsAffine Y ∧ ¬ IsKRegular Y 3 := by
  let : Liner TaoPt := taoLiner
  refine ⟨TaoPt, taoLiner, ?_, ?_⟩
  · intro o x y p ⟨hpxy, hpox⟩
    by_cases hpoy : p ∈ line o y
    · refine ⟨p, hpoy, fun v hvoy => ?_⟩
      constructor
      · rintro rfl; exact line_self_inter_eq_empty hpox
      · intro hdisj
        by_contra hpv
        have hline : line v p = line o y := line_eq_of_mem hvoy hpoy (Ne.symm hpv)
        exact not_mem_of_inter_eq_empty hdisj (hline ▸ refl_left o y) (refl_left o x)
    · have hyox : y ∉ line o x := fun hyox => hpox (isFlat_line o x x (refl_right o x) y hyox hpxy)
      have hxy : x ≠ y := fun h => hyox (h ▸ refl_right o x)
      have hoy : o ≠ y := fun h => hyox (h ▸ refl_left o x)
      have hp_eq : p = taoThird x y := by
        rcases hpxy with rfl | rfl | ⟨_, rfl⟩
        · exact (hpox (refl_right o p)).elim
        · exact (hpoy (refl_right o p)).elim
        · rfl
      refine ⟨taoThird o y, Or.inr (Or.inr ⟨hoy, rfl⟩), fun v hvoy => ?_⟩
      constructor
      · rintro rfl
        rw [hp_eq]
        exact taoLiner_parallel_disjoint hyox
      · intro hdisj
        rcases hvoy with rfl | rfl | ⟨_, rfl⟩
        · exact (not_mem_of_inter_eq_empty hdisj (refl_left v p) (refl_left v x)).elim
        · have hvp : v ≠ p := fun h => hpoy (h ▸ refl_right o v)
          have hline : line v p = line x v := line_eq_of_mem (refl_right x v) hpxy hvp
          exact (not_mem_of_inter_eq_empty hdisj (hline ▸ refl_left x v) (refl_right o x)).elim
        · rfl
  · intro h3Reg
    exact taoLiner_not_hasKExchange_three
      (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_of_isKRegular h3Reg)).2

/-! ### Exercise 3.6.10 -/

/-- Exercise 3.6.10: There exists a proaffine ranked liner which is not 3-regular. -/
theorem exists_proaffine_ranked_not_isKRegular_three :
    ∃ (Y : Type) (_ : Liner Y), IsProaffine Y ∧ IsRanked Y ∧ ¬ IsKRegular Y 3 := by
  let : Liner (Fin 13) := z13Liner
  rcases z13Liner_props with ⟨hProaff, hRk, hPlaneUniv⟩
  refine ⟨Fin 13, z13Liner, hProaff, hRk, fun h3Reg => ?_⟩
  have hcard : #({(0 : Fin 13), 3} : Set (Fin 13)) < 3 :=
    lt_of_le_of_lt (mk_pair_le_two 0 3) (by norm_num)
  have h1not : (1 : Fin 13) ∉ flatHull ({(0 : Fin 13), 3} : Set (Fin 13)) := by
    rw [flatHull_pair]; change ¬ z13L 0 1 3; decide
  have hP_univ :
      flatHull (insert (1 : Fin 13) ({(0 : Fin 13), 3} : Set (Fin 13))) = Set.univ := by
    rw [← flatHull_insert_flatHull, flatHull_pair]
    exact hPlaneUniv _ ⟨0, 3, by decide, rfl⟩ 1 (by rwa [← flatHull_pair])
  have hEq := h3Reg ({(0 : Fin 13), 3} : Set (Fin 13)) hcard 0
    (subset_flatHull _ (Or.inl rfl)) 1 h1not
  rw [hP_univ, flatHull_pair] at hEq
  have h6 : (6 : Fin 13) ∈ lineUnion (line (0 : Fin 13) 3) (line (0 : Fin 13) 1) :=
    hEq ▸ mem_univ (6 : Fin 13)
  rcases mem_lineUnion.mp h6 with ⟨s, hs, t, ht, h6st⟩
  have hno : ∀ s t : Fin 13, z13L 0 s 3 → z13L 0 t 1 → ¬ z13L s 6 t := by decide
  exact hno s t hs ht h6st

/-- Exercise 3.2.12: There exists a proaffine liner which is not 3-regular. -/
theorem exists_proaffine_not_isKRegular_three :
    ∃ (Y : Type) (_ : Liner Y), IsProaffine Y ∧ ¬ IsKRegular Y 3 :=
  let ⟨Y, inst, hProaff, _, hnot3⟩ := exists_proaffine_ranked_not_isKRegular_three
  ⟨Y, inst, hProaff, hnot3⟩

end Liner
