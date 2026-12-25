import LeanGeom.Liner.LineAffinities

/-!
# Affine Equivalence and Desarguesian Triples (§16.1–16.2)

Formalization of Chapter 16, §16.1–16.2 of *Liner Geometry*:
* §16.1: Line triples, affine equivalence `AffEquiv` (Def 16.1.1), basic properties
  (Prop 16.1.2), and chain characterization (Thm 16.1.4, Claim 16.1.5).
* §16.2: Desarguesian line triples (Prop 16.2.1, Thm 16.2.2, Def 16.2.3, Ex 16.2.4,
  Thm 16.2.5, Prop 16.2.6, Prop 16.2.7) and line quadruples (Lem 16.2.8).
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-! ## §16.1. Affine equivalence of line triples in affine spaces -/

/-- A line triple `a b c` in a liner `X`: `a ≠ c` and `b ∈ line a c`. -/
def IsLineTriple (a b c : X) : Prop :=
  a ≠ c ∧ b ∈ line a c

lemma IsLineTriple.ne {a b c : X} (h : IsLineTriple a b c) : a ≠ c := h.1

lemma IsLineTriple.mem {a b c : X} (h : IsLineTriple a b c) : b ∈ line a c := h.2

lemma IsLineTriple.isLine {a b c : X} (h : IsLineTriple a b c) : IsLine (line a c) :=
  ⟨a, c, h.1, rfl⟩

lemma IsLineTriple.reverse {a b c : X} (h : IsLineTriple a b c) : IsLineTriple c b a :=
  ⟨h.1.symm, line_comm a c ▸ h.2⟩

lemma IsLineTriple.left_self {a c : X} (hac : a ≠ c) : IsLineTriple a a c :=
  ⟨hac, refl_left a c⟩

lemma IsLineTriple.right_self {a c : X} (hac : a ≠ c) : IsLineTriple a c c :=
  ⟨hac, refl_right a c⟩

lemma IsLineTriple.swap_right {a b c : X} (h : IsLineTriple a b c) (hab : a ≠ b) :
    IsLineTriple a c b :=
  ⟨hab, mem_line_right_of_mem h.2 hab⟩

/-- **Definition 16.1.1.** Two line triples `a b c` and `x y z` are affinely equivalent if there
exists a line affinity `A` mapping `(a, b, c)` to `(x, y, z)`. -/
def AffEquiv (a b c x y z : X) : Prop :=
  ∃ A : Set (X × X), IsLineAffinity A ∧ (a, x) ∈ A ∧ (b, y) ∈ A ∧ (c, z) ∈ A

lemma IsLineAffinity.dom_eq_line {A : Set (X × X)} (hA : IsLineAffinity A)
    {a c x z : X} (hac : a ≠ c) (hax : (a, x) ∈ A) (hcz : (c, z) ∈ A) :
    Prod.fst '' A = line a c :=
  (hA.2.1.line_eq ⟨(a, x), hax, rfl⟩ ⟨(c, z), hcz, rfl⟩ hac).symm

lemma IsLineAffinity.rng_eq_line {A : Set (X × X)} (hA : IsLineAffinity A)
    {a c x z : X} (hac : a ≠ c) (hax : (a, x) ∈ A) (hcz : (c, z) ∈ A) :
    Prod.snd '' A = line x z := by
  have hxz : x ≠ z := fun h => hac (hA.1.2 a c x hax (h ▸ hcz))
  exact (hA.2.2.1.line_eq ⟨(a, x), hax, rfl⟩ ⟨(c, z), hcz, rfl⟩ hxz).symm

lemma IsLineAffinity.relInv (hAffSp : IsAffineSpace X) {A : Set (X × X)} (hA : IsLineAffinity A) :
    IsLineAffinity (relInv A) := by
  refine ⟨⟨fun x y₁ y₂ h₁ h₂ => hA.1.2 y₁ y₂ x h₁ h₂,
    fun x₁ x₂ y h₁ h₂ => hA.1.1 y x₁ x₂ h₁ h₂⟩, ?_, ?_, hA.2.2.2.relInv hAffSp⟩
  · rw [relInv_fst_image]; exact hA.2.2.1
  · rw [relInv_snd_image]; exact hA.2.1

lemma IsLineAffinity.comp {A B : Set (X × X)} (hA : IsLineAffinity A) (hB : IsLineAffinity B)
    (hmid : Prod.snd '' A = Prod.fst '' B) : IsLineAffinity (relComp B A) := by
  have ⟨hdom, hrng⟩ := relComp_dom_rng_of_eq hmid
  exact ⟨isPartialInj_relComp hB.1 hA.1, hdom ▸ hA.2.1, hrng ▸ hB.2.2.1,
    InLineAffMonoid.comp hB.2.2.2 hA.2.2.2⟩

lemma idRel_isLineAffinity (hAffSp : IsAffineSpace X) {L : Set X} (hL : IsLine L) :
    IsLineAffinity (idRel L) :=
  let hT := idRel_isLineTranslation hAffSp hL
  ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.inLineAffMonoid⟩

lemma AffEquiv.isLineTriple_right {a b c x y z : X} (habc : IsLineTriple a b c)
    (h : AffEquiv a b c x y z) : IsLineTriple x y z := by
  rcases h with ⟨A, hA, hax, hby, hcz⟩
  have hxz : x ≠ z := fun heq => habc.1 (hA.1.2 a c x hax (heq ▸ hcz))
  refine ⟨hxz, ?_⟩
  rw [← hA.rng_eq_line habc.1 hax hcz]
  exact ⟨(b, y), hby, rfl⟩

/-- **Proposition 16.1.2 (1).** Reflexivity of affine equivalence. -/
theorem AffEquiv.refl (hAffSp : IsAffineSpace X) {a b c : X} (h : IsLineTriple a b c) :
    AffEquiv a b c a b c :=
  ⟨idRel (line a c), idRel_isLineAffinity hAffSp h.isLine,
    ⟨refl_left a c, rfl⟩, ⟨h.2, rfl⟩, ⟨refl_right a c, rfl⟩⟩

/-- **Proposition 16.1.2 (2).** Symmetry of affine equivalence. -/
theorem AffEquiv.symm (hAffSp : IsAffineSpace X) {a b c u v w : X}
    (h : AffEquiv a b c u v w) : AffEquiv u v w a b c := by
  rcases h with ⟨A, hA, hau, hbv, hcw⟩
  exact ⟨relInv A, hA.relInv hAffSp, hau, hbv, hcw⟩

/-- **Proposition 16.1.2 (3).** Transitivity of affine equivalence. -/
theorem AffEquiv.trans {a b c u v w x y z : X} (huw : u ≠ w)
    (h₁ : AffEquiv a b c u v w) (h₂ : AffEquiv u v w x y z) : AffEquiv a b c x y z := by
  rcases h₁ with ⟨A₁, hA₁, hau, hbv, hcw⟩
  rcases h₂ with ⟨A₂, hA₂, hux, hvy, hwz⟩
  have hmid : Prod.snd '' A₁ = Prod.fst '' A₂ := by
    have h₁rng : Prod.snd '' A₁ = line u w :=
      (hA₁.2.2.1.line_eq ⟨(a, u), hau, rfl⟩ ⟨(c, w), hcw, rfl⟩ huw).symm
    have h₂dom : Prod.fst '' A₂ = line u w := hA₂.dom_eq_line huw hux hwz
    rw [h₁rng, h₂dom]
  exact ⟨relComp A₂ A₁, hA₁.comp hA₂ hmid, ⟨u, hau, hux⟩, ⟨v, hbv, hvy⟩, ⟨w, hcw, hwz⟩⟩

/-- **Proposition 16.1.2 (4).** Reversing both triples preserves affine equivalence. -/
theorem AffEquiv.reverse {a b c u v w : X} (h : AffEquiv a b c u v w) :
    AffEquiv c b a w v u := by
  rcases h with ⟨A, hA, hau, hbv, hcw⟩
  exact ⟨A, hA, hcw, hbv, hau⟩

/-- **Proposition 16.1.2 (5a).** All left-degenerate line triples are affinely equivalent. -/
theorem AffEquiv.left_eq (hAffSp : IsAffineSpace X) {a c u w : X}
    (hac : a ≠ c) (huw : u ≠ w) : AffEquiv a a c u u w := by
  obtain ⟨P₁, P₂, _, hAff, _, _, hau, hcw⟩ := exists_lineAffinity_two_points hAffSp hac huw
  exact ⟨relComp P₂ P₁, hAff, hau, hau, hcw⟩

/-- **Proposition 16.1.2 (5b).** All right-degenerate line triples are affinely equivalent. -/
theorem AffEquiv.right_eq (hAffSp : IsAffineSpace X) {a c u w : X}
    (hac : a ≠ c) (huw : u ≠ w) : AffEquiv a c c u w w := by
  obtain ⟨P₁, P₂, _, hAff, _, _, hau, hcw⟩ := exists_lineAffinity_two_points hAffSp hac huw
  exact ⟨relComp P₂ P₁, hAff, hau, hcw, hcw⟩

/-- **Proposition 16.1.2 (6).** Affine equivalence preserves endpoint coincidences. -/
theorem AffEquiv.eq_iff {a b c u v w : X} (h : AffEquiv a b c u v w) :
    (a = b ↔ u = v) ∧ (b = c ↔ v = w) := by
  rcases h with ⟨A, hA, hau, hbv, hcw⟩
  exact ⟨⟨fun hab => hA.1.1 a u v hau (hab ▸ hbv), fun huv => hA.1.2 a b u hau (huv ▸ hbv)⟩,
    ⟨fun hbc => hA.1.1 b v w hbv (hbc ▸ hcw), fun hvw => hA.1.2 b c v hbv (hvw ▸ hcw)⟩⟩

/-- Chain of `n` parallel projections between line triples, as in Theorem 16.1.4. -/
def AffChain (n : ℕ) (a b c u v w : X) : Prop :=
  ∃ (x y z : ℕ → X) (Λ : ℕ → Set X),
    x 0 = a ∧ y 0 = b ∧ z 0 = c ∧ x n = u ∧ y n = v ∧ z n = w ∧
    (∀ i ≤ n, IsLineTriple (x i) (y i) (z i)) ∧
    ∀ i : ℕ, 0 < i → i ≤ n →
      IsLine (Λ i) ∧
      IsSubparallel (line (x (i - 1)) (x i)) (Λ i) ∧
      IsSubparallel (line (y (i - 1)) (y i)) (Λ i) ∧
      IsSubparallel (line (z (i - 1)) (z i)) (Λ i) ∧
      line (x (i - 1)) (z (i - 1)) ≠ line (x i) (z i)

private lemma affChain_zero {a b c : X} (h : IsLineTriple a b c) : AffChain 0 a b c a b c :=
  ⟨fun _ => a, fun _ => b, fun _ => c, fun _ => line a c, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ _ => h, fun _ hi h0 => absurd hi (by omega)⟩

private lemma affChain_append {n₁ n₂ : ℕ} {a b c p q r u v w : X}
    (h₁ : AffChain n₁ a b c p q r) (h₂ : AffChain n₂ p q r u v w) :
    AffChain (n₁ + n₂) a b c u v w := by
  rcases h₁ with ⟨x₁, y₁, z₁, Λ₁, hx0, hy0, hz0, hxn, hyn, hzn, ht₁, hs₁⟩
  rcases h₂ with ⟨x₂, y₂, z₂, Λ₂, hx0', hy0', hz0', hxn', hyn', hzn', ht₂, hs₂⟩
  refine ⟨fun i => if i ≤ n₁ then x₁ i else x₂ (i - n₁),
    fun i => if i ≤ n₁ then y₁ i else y₂ (i - n₁),
    fun i => if i ≤ n₁ then z₁ i else z₂ (i - n₁),
    fun i => if i ≤ n₁ then Λ₁ i else Λ₂ (i - n₁),
    by simp [hx0], by simp [hy0], by simp [hz0],
    ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h0 : n₂ = 0
    · subst h0; simp [hxn, ← hx0', hxn']
    · have : ¬ n₁ + n₂ ≤ n₁ := by omega
      simp [this, hxn']
  · by_cases h0 : n₂ = 0
    · subst h0; simp [hyn, ← hy0', hyn']
    · have : ¬ n₁ + n₂ ≤ n₁ := by omega
      simp [this, hyn']
  · by_cases h0 : n₂ = 0
    · subst h0; simp [hzn, ← hz0', hzn']
    · have : ¬ n₁ + n₂ ≤ n₁ := by omega
      simp [this, hzn']
  · intro i hi
    by_cases hle : i ≤ n₁
    · simp only [hle, ↓reduceIte]; exact ht₁ i hle
    · simp only [hle, ↓reduceIte]; exact ht₂ (i - n₁) (by omega)
  · intro i hi0 hile
    by_cases hle : i ≤ n₁
    · have hle' : i - 1 ≤ n₁ := by omega
      simp only [hle, hle', ↓reduceIte]
      exact hs₁ i hi0 hle
    · have hgt : n₁ < i := by omega
      by_cases heq : i - 1 = n₁
      · have hle' : i - 1 ≤ n₁ := by omega
        have hi1 : i - n₁ = 1 := by omega
        have hspec := hs₂ 1 (by omega) (by omega)
        simp only [hle, le_rfl, ↓reduceIte, heq, hi1, hxn, hyn, hzn, ← hx0', ← hy0', ← hz0']
        exact hspec
      · have hnot' : ¬ i - 1 ≤ n₁ := by omega
        have hsub : i - 1 - n₁ = (i - n₁) - 1 := by omega
        simp only [hle, hnot', ↓reduceIte, hsub]
        exact hs₂ (i - n₁) (by omega) (by omega)

/-- **Claim 16.1.5.** For each step of an `AffChain`, the projection direction `Λ` is not parallel
to either of the two lines. -/
lemma claim_16_1_5 (hAffSp : IsAffineSpace X) {x₀ z₀ x₁ z₁ : X} {Λ : Set X}
    (hx₀z₀ : x₀ ≠ z₀) (hx₁z₁ : x₁ ≠ z₁) (hΛ : IsLine Λ)
    (hx : IsSubparallel (line x₀ x₁) Λ) (hz : IsSubparallel (line z₀ z₁) Λ)
    (hne : line x₀ z₀ ≠ line x₁ z₁) :
    ¬ IsParallel (line x₀ z₀) Λ ∧ ¬ IsParallel (line x₁ z₁) Λ := by
  have aux : ∀ {a c a' c' : X}, a ≠ c → a' ≠ c' →
      IsSubparallel (line a a') Λ → IsSubparallel (line c c') Λ →
      line a c ≠ line a' c' → ¬ IsParallel (line a' c') Λ := by
    intro a c a' c' hac ha'c' ha hc hne' hpar
    have hL' : IsLine (line a' c') := ⟨a', c', ha'c', rfl⟩
    have ha_mem : a ∈ line a' c' := by
      have hsub : IsSubparallel (line a a') (line a' c') :=
        isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          (isFlat_line a a') (isFlat_of_isLine hΛ) (isFlat_of_isLine hL') ha hpar.2
      exact (isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine hL')
        ⟨a', refl_right a a', refl_left a' c'⟩).mp hsub (refl_left a a')
    have hc_mem : c ∈ line a' c' := by
      have hsub : IsSubparallel (line c c') (line a' c') :=
        isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          (isFlat_line c c') (isFlat_of_isLine hΛ) (isFlat_of_isLine hL') hc hpar.2
      exact (isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine hL')
        ⟨c', refl_right c c', refl_right a' c'⟩).mp hsub (refl_left c c')
    exact hne' (hL'.line_eq ha_mem hc_mem hac)
  refine ⟨?_, aux hx₀z₀ hx₁z₁ hx hz hne⟩
  rw [line_comm x₀ x₁] at hx
  rw [line_comm z₀ z₁] at hz
  exact aux hx₁z₁ hx₀z₀ hx hz hne.symm

private lemma affChain_of_isLineProj' (hAffSp : IsAffineSpace X) {P : Set (X × X)}
    (hP : IsLineProj P) {a b c u v w : X} (habc : IsLineTriple a b c) (huvw : IsLineTriple u v w)
    (hau : (a, u) ∈ P) (hbv : (b, v) ∈ P) (hcw : (c, w) ∈ P) :
    ∃ n ≤ 1, AffChain n a b c u v w := by
  rcases hP.1 with ⟨d, hd⟩
  by_cases heq : Prod.fst '' P = Prod.snd '' P
  · have hid := hd.eq_idRel_of_dom_eq_rng heq
    rw [hid] at hau hbv hcw
    have hua : u = a := hau.2
    have hvb : v = b := hbv.2
    have hwc : w = c := hcw.2
    subst hua hvb hwc
    exact ⟨0, Nat.zero_le 1, affChain_zero habc⟩
  · obtain ⟨L, hLd, hPeq⟩ := (isParallelProjIn_iff_exists_line hAffSp hd.isPartialFun d).mp hd
    have hdom : Prod.fst '' P = line a c :=
      (hP.2.1.line_eq ⟨(a, u), hau, rfl⟩ ⟨(c, w), hcw, rfl⟩ habc.1).symm
    have hrng : Prod.snd '' P = line u w :=
      (hP.2.2.line_eq ⟨(a, u), hau, rfl⟩ ⟨(c, w), hcw, rfl⟩ huvw.1).symm
    rw [hPeq] at hau hbv hcw
    refine ⟨1, le_rfl, fun i => if i = 0 then a else u, fun i => if i = 0 then b else v,
      fun i => if i = 0 then c else w, fun _ => L, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro i hi
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · exact habc
      · exact huvw
    · intro i hi0 hi1
      have hi : i = 1 := by omega
      subst hi
      exact ⟨boundary_isLine_of_mem hLd, hau.2.2, hbv.2.2, hcw.2.2, hdom ▸ hrng ▸ heq⟩

private lemma affChain_of_inLineAffMonoid (hAffSp : IsAffineSpace X) {F : Set (X × X)}
    (hF : InLineAffMonoid F) :
    ∀ {a b c u v w : X}, IsLineTriple a b c → IsLineTriple u v w →
      (a, u) ∈ F → (b, v) ∈ F → (c, w) ∈ F → ∃ n : ℕ, AffChain n a b c u v w := by
  induction hF with
  | id =>
    intro a b c u v w habc _ hau hbv hcw
    have hua : u = a := hau.2
    have hvb : v = b := hbv.2
    have hwc : w = c := hcw.2
    subst hua hvb hwc
    exact ⟨0, affChain_zero habc⟩
  | of_lineProj hP =>
    intro a b c u v w habc huvw hau hbv hcw
    obtain ⟨n, _, hc⟩ := affChain_of_isLineProj' hAffSp hP habc huvw hau hbv hcw
    exact ⟨n, hc⟩
  | @comp F G hF hG ihF ihG =>
    intro a b c u v w habc huvw hau hbv hcw
    rcases hau with ⟨x', hax', hx'u⟩
    rcases hbv with ⟨y', hby', hy'v⟩
    rcases hcw with ⟨z', hcz', hz'w⟩
    have ⟨hGinj, hGflat, _⟩ := inLineAffMonoid_props hAffSp hG
    have hx'z' : x' ≠ z' := fun h => habc.1 (hGinj.2 a c x' hax' (h ▸ hcz'))
    have hy'mem : y' ∈ line x' z' := by
      have hpre : IsFlat {x : X | ∃ y ∈ line x' z', (x, y) ∈ G} :=
        hGflat.2 (line x' z') (isFlat_line x' z')
      have hb_mem : b ∈ {x : X | ∃ y ∈ line x' z', (x, y) ∈ G} :=
        hpre a ⟨x', refl_left x' z', hax'⟩ c ⟨z', refl_right x' z', hcz'⟩ habc.2
      rcases hb_mem with ⟨y'', hy'', hby''⟩
      rwa [hGinj.1 b y' y'' hby' hby'']
    have hxyz : IsLineTriple x' y' z' := ⟨hx'z', hy'mem⟩
    obtain ⟨n₁, hc₁⟩ := ihG habc hxyz hax' hby' hcz'
    obtain ⟨n₂, hc₂⟩ := ihF hxyz huvw hx'u hy'v hz'w
    exact ⟨n₁ + n₂, affChain_append hc₁ hc₂⟩

private lemma affEquiv_of_step (hAffSp : IsAffineSpace X) {a b c u v w : X} {Λ : Set X}
    (habc : IsLineTriple a b c) (huvw : IsLineTriple u v w) (hΛ : IsLine Λ)
    (hau : IsSubparallel (line a u) Λ) (hbv : IsSubparallel (line b v) Λ)
    (hcw : IsSubparallel (line c w) Λ) (hne : line a c ≠ line u w) :
    AffEquiv a b c u v w := by
  have ⟨hnpar1, hnpar2⟩ := claim_16_1_5 hAffSp habc.1 huvw.1 hΛ hau hcw hne
  have hL1 : IsLine (line a c) := habc.isLine
  have hL2 : IsLine (line u w) := huvw.isLine
  have hnot_mem_iff : ∀ {p q : X}, p ∈ line a c → q ∈ line u w →
      IsSubparallel (line p q) Λ → (p ≠ q → p ∉ line u w ∧ q ∉ line a c) := by
    intro p q hp hq hpq hpq_ne
    have hpar_pq : IsParallel (line p q) Λ :=
      ⟨hpq, (isSubparallel_comm_of_rank_eq hAffSp.isKRanked_three (by norm_num)
        (isFlat_line p q) (isFlat_of_isLine hΛ)
        (by rw [(isLine_iff_isFlat_and_rank_eq_two _).mp ⟨p, q, hpq_ne, rfl⟩ |>.2,
          (isLine_iff_isFlat_and_rank_eq_two _).mp hΛ |>.2])
        (by rw [(isLine_iff_isFlat_and_rank_eq_two _).mp hΛ |>.2]; norm_num)).mp hpq⟩
    constructor
    · intro hp2
      exact hnpar2 (by rwa [hL2.line_eq hp2 hq hpq_ne] at hpar_pq)
    · intro hq1
      exact hnpar1 (by rwa [hL1.line_eq hp hq1 hpq_ne] at hpar_pq)
  have hpara : Concurrent (line a c) (line u w) ∨ IsParallel (line a c) (line u w) := by
    by_cases hinter : (line a c ∩ line u w).Nonempty
    · exact Or.inl (Concurrent.of_inter_nonempty_ne hL1 hL2 hne hinter)
    · right
      rw [Set.not_nonempty_iff_eq_empty] at hinter
      rw [isParallel_lines_iff hAffSp.isKRanked_three hL1 hL2]
      refine ⟨?_, Or.inr hinter⟩
      have hau_ne : a ≠ u := fun h =>
        not_mem_of_inter_eq_empty hinter (refl_left a c) (h ▸ refl_left u w)
      have hcw_ne : c ≠ w := fun h =>
        not_mem_of_inter_eq_empty hinter (refl_right a c) (h ▸ refl_right u w)
      have hpar_au : IsParallel (line a u) Λ :=
        ⟨hau, (isSubparallel_comm_of_rank_eq hAffSp.isKRanked_three (by norm_num)
          (isFlat_line a u) (isFlat_of_isLine hΛ)
          (by rw [(isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, u, hau_ne, rfl⟩ |>.2,
            (isLine_iff_isFlat_and_rank_eq_two _).mp hΛ |>.2])
          (by rw [(isLine_iff_isFlat_and_rank_eq_two _).mp hΛ |>.2]; norm_num)).mp hau⟩
      have hpar_cw : IsParallel (line c w) Λ :=
        ⟨hcw, (isSubparallel_comm_of_rank_eq hAffSp.isKRanked_three (by norm_num)
          (isFlat_line c w) (isFlat_of_isLine hΛ)
          (by rw [(isLine_iff_isFlat_and_rank_eq_two _).mp ⟨c, w, hcw_ne, rfl⟩ |>.2,
            (isLine_iff_isFlat_and_rank_eq_two _).mp hΛ |>.2])
          (by rw [(isLine_iff_isFlat_and_rank_eq_two _).mp hΛ |>.2]; norm_num)).mp hcw⟩
      have hpar_ac_uw : IsParallel (line a u) (line c w) :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          ⟨a, u, hau_ne, rfl⟩ hΛ ⟨c, w, hcw_ne, rfl⟩ hpar_au (isParallel_symm hpar_cw)
      have hrk : rank (line a u ∪ line c w) ≤ 3 :=
        ((isParallel_lines_iff hAffSp.isKRanked_three ⟨a, u, hau_ne, rfl⟩
          ⟨c, w, hcw_ne, rfl⟩).mp hpar_ac_uw).1
      have hsub : line a c ∪ line u w ⊆ flatHull (line a u ∪ line c w) := by
        intro x hx
        rcases hx with hx | hx
        · exact isFlat_flatHull _ a (subset_flatHull _ (Or.inl (refl_left a u)))
            c (subset_flatHull _ (Or.inr (refl_left c w))) hx
        · exact isFlat_flatHull _ u (subset_flatHull _ (Or.inl (refl_right a u)))
            w (subset_flatHull _ (Or.inr (refl_right c w))) hx
      exact (rank_mono hsub).trans (by rwa [rank_flatHull])
  have hbuild : ∀ {p q : X}, p ∈ line a c → q ∈ line u w → p ≠ q →
      IsSubparallel (line p q) Λ → AffEquiv a b c u v w := by
    intro p q hp hq hpq_ne hpq
    have ⟨hp2, hq1⟩ := hnot_mem_iff hp hq hpq hpq_ne
    obtain ⟨P, ⟨hP, hPdom, hPrng, hpqP⟩, _⟩ :=
      existsUnique_lineProj_of_paraconcurrent hAffSp hL1 hL2 hpara hp hp2 hq hq1
    rcases hP.1 with ⟨d, hd⟩
    obtain ⟨L₀, hL₀d, hPeq⟩ := (isParallelProjIn_iff_exists_line hAffSp hd.isPartialFun d).mp hd
    have hL₀ : IsLine L₀ := boundary_isLine_of_mem hL₀d
    have hpq_L₀ : IsSubparallel (line p q) L₀ := by
      rw [hPeq] at hpqP; exact hpqP.2.2
    have hpar_pq_L₀ : IsParallel (line p q) L₀ :=
      ⟨hpq_L₀, (isSubparallel_comm_of_rank_eq hAffSp.isKRanked_three (by norm_num)
        (isFlat_line p q) (isFlat_of_isLine hL₀)
        (by rw [(isLine_iff_isFlat_and_rank_eq_two _).mp ⟨p, q, hpq_ne, rfl⟩ |>.2,
          (isLine_iff_isFlat_and_rank_eq_two _).mp hL₀ |>.2])
        (by rw [(isLine_iff_isFlat_and_rank_eq_two _).mp hL₀ |>.2]; norm_num)).mp hpq_L₀⟩
    have hpar_pq_Λ : IsParallel (line p q) Λ :=
      ⟨hpq, (isSubparallel_comm_of_rank_eq hAffSp.isKRanked_three (by norm_num)
        (isFlat_line p q) (isFlat_of_isLine hΛ)
        (by rw [(isLine_iff_isFlat_and_rank_eq_two _).mp ⟨p, q, hpq_ne, rfl⟩ |>.2,
          (isLine_iff_isFlat_and_rank_eq_two _).mp hΛ |>.2])
        (by rw [(isLine_iff_isFlat_and_rank_eq_two _).mp hΛ |>.2]; norm_num)).mp hpq⟩
    have hpar_Λ_L₀ : IsParallel Λ L₀ :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        hΛ ⟨p, q, hpq_ne, rfl⟩ hL₀ (isParallel_symm hpar_pq_Λ) hpar_pq_L₀
    have hmemP : ∀ {r s : X}, r ∈ line a c → s ∈ line u w → IsSubparallel (line r s) Λ →
        (r, s) ∈ P := by
      intro r s hr hs hrs
      rw [hPeq, hPdom, hPrng]
      exact ⟨hr, hs, isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine
        hAffSp.isRegular (isFlat_line r s) (isFlat_of_isLine hΛ) (isFlat_of_isLine hL₀)
        hrs hpar_Λ_L₀.1⟩
    exact ⟨P, ⟨hP.isPartialInj hAffSp, hP.2.1, hP.2.2, InLineAffMonoid.of_lineProj hP⟩,
      hmemP (refl_left a c) (refl_left u w) hau,
      hmemP habc.2 huvw.2 hbv,
      hmemP (refl_right a c) (refl_right u w) hcw⟩
  by_cases hau_ne : a ≠ u
  · exact hbuild (refl_left a c) (refl_left u w) hau_ne hau
  · push Not at hau_ne
    have hcw_ne : c ≠ w := fun h => hne (by rw [hau_ne, h])
    exact hbuild (refl_right a c) (refl_right u w) hcw_ne hcw

/-- **Theorem 16.1.4 (general affine space).** Two line triples are affinely equivalent iff they
are connected by a finite chain of parallel projections. -/
theorem affEquiv_iff_affChain (hAffSp : IsAffineSpace X) {a b c u v w : X}
    (habc : IsLineTriple a b c) (huvw : IsLineTriple u v w) :
    AffEquiv a b c u v w ↔ ∃ n : ℕ, AffChain n a b c u v w := by
  constructor
  · rintro ⟨A, hA, hau, hbv, hcw⟩
    exact affChain_of_inLineAffMonoid hAffSp hA.2.2.2 habc huvw hau hbv hcw
  · rintro ⟨n, hc⟩
    induction n generalizing u v w with
    | zero =>
      rcases hc with ⟨x, y, z, _, hx0, hy0, hz0, hxn, hyn, hzn, _, _⟩
      rw [← hxn, hx0, ← hyn, hy0, ← hzn, hz0]
      exact AffEquiv.refl hAffSp habc
    | succ n ih =>
      rcases hc with ⟨x, y, z, Λ, hx0, hy0, hz0, hxn, hyn, hzn, ht, hs⟩
      have hprev : AffChain n a b c (x n) (y n) (z n) :=
        ⟨x, y, z, Λ, hx0, hy0, hz0, rfl, rfl, rfl, fun i hi => ht i (Nat.le_succ_of_le hi),
          fun i hi0 hile => hs i hi0 (Nat.le_succ_of_le hile)⟩
      have h1 : AffEquiv a b c (x n) (y n) (z n) := ih (ht n (Nat.le_succ n)) hprev
      have hstep_spec := hs (n + 1) (Nat.succ_pos n) le_rfl
      simp only [Nat.add_sub_cancel] at hstep_spec
      rcases hstep_spec with ⟨hΛ, hxu, hyv, hzw, hne⟩
      have h2 : AffEquiv (x n) (y n) (z n) u v w := by
        rw [← hxn, ← hyn, ← hzn]
        exact affEquiv_of_step hAffSp (ht n (Nat.le_succ n)) (ht (n + 1) le_rfl) hΛ
          hxu hyv hzw hne
      exact h1.trans (ht n (Nat.le_succ n)).1 h2

/-- **Theorem 16.1.4 (Desarguesian affine space).** In a Desarguesian affine space, two line
triples are affinely equivalent iff they are connected by a chain of length `≤ 2`. -/
theorem affEquiv_iff_affChain_le_two (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {a b c u v w : X} (habc : IsLineTriple a b c) (huvw : IsLineTriple u v w) :
    AffEquiv a b c u v w ↔ ∃ n ≤ 2, AffChain n a b c u v w := by
  constructor
  · rintro ⟨A, hA, hau, hbv, hcw⟩
    obtain ⟨P₁, P₂, hP, hAeq⟩ := hA.eq_comp_two_shears_or_shifts hAffSp hDes
    have hP₁ : IsLineProj P₁ := hP.elim (fun h => h.1.1) (fun h => h.1.1)
    have hP₂ : IsLineProj P₂ := hP.elim (fun h => h.2.1) (fun h => h.2.1)
    rw [hAeq] at hau hbv hcw
    rcases hau with ⟨x', hax', hx'u⟩
    rcases hbv with ⟨y', hby', hy'v⟩
    rcases hcw with ⟨z', hcz', hz'w⟩
    have hP₁inj := hP₁.isPartialInj hAffSp
    have hx'z' : x' ≠ z' := fun h => habc.1 (hP₁inj.2 a c x' hax' (h ▸ hcz'))
    have hy'mem : y' ∈ line x' z' := by
      have hrng : Prod.snd '' P₁ = line x' z' :=
        (hP₁.2.2.line_eq ⟨(a, x'), hax', rfl⟩ ⟨(c, z'), hcz', rfl⟩ hx'z').symm
      rw [← hrng]; exact ⟨(b, y'), hby', rfl⟩
    have hxyz : IsLineTriple x' y' z' := ⟨hx'z', hy'mem⟩
    obtain ⟨n₁, hn₁, hc₁⟩ := affChain_of_isLineProj' hAffSp hP₁ habc hxyz hax' hby' hcz'
    obtain ⟨n₂, hn₂, hc₂⟩ := affChain_of_isLineProj' hAffSp hP₂ hxyz huvw hx'u hy'v hz'w
    exact ⟨n₁ + n₂, by omega, affChain_append hc₁ hc₂⟩
  · rintro ⟨n, _, hc⟩
    exact (affEquiv_iff_affChain hAffSp habc huvw).mpr ⟨n, hc⟩

/-! ## §16.2. Desarguesian triples in affine spaces -/

/-- **Proposition 16.2.1.** For every line triple `a b c` and distinct points `x, z`, there exists
`y ∈ line x z` such that `AffEquiv a b c x y z`. -/
theorem exists_affEquiv (hAffSp : IsAffineSpace X) {a b c x z : X}
    (habc : IsLineTriple a b c) (hxz : x ≠ z) :
    ∃ y ∈ line x z, AffEquiv a b c x y z := by
  obtain ⟨P₁, P₂, _, hAff, hdom, hrng, hax, hcz⟩ :=
    exists_lineAffinity_two_points hAffSp habc.1 hxz
  have hb_dom : b ∈ Prod.fst '' relComp P₂ P₁ := hdom ▸ habc.2
  rcases hb_dom with ⟨⟨b', y⟩, hby, rfl⟩
  have hy : y ∈ line x z := hrng ▸ ⟨(b', y), hby, rfl⟩
  exact ⟨y, hy, relComp P₂ P₁, hAff, hax, hby, hcz⟩

/-- **Theorem 16.2.2.** An affine space `X` is Desarguesian iff for every line triple `a b c` and
distinct points `x, z`, there exists a unique `y ∈ line x z` with `AffEquiv x y z a b c`. -/
theorem isDesarguesian_iff_existsUnique_affEquiv (hAffSp : IsAffineSpace X) :
    IsDesarguesian X ↔
      ∀ a b c x z : X, IsLineTriple a b c → x ≠ z →
        ∃! y : X, y ∈ line x z ∧ AffEquiv x y z a b c := by
  constructor
  · intro hDes a b c x z habc hxz
    obtain ⟨y, hy, heq⟩ := exists_affEquiv hAffSp habc hxz
    refine ⟨y, ⟨hy, heq.symm hAffSp⟩, ?_⟩
    rintro y' ⟨hy', heq'⟩
    have htran : AffEquiv x y z x y' z :=
      (heq.symm hAffSp).trans habc.1 (heq'.symm hAffSp)
    rcases htran with ⟨A, hA, hxx, hyy', hzz⟩
    have hdom : Prod.fst '' A = line x z := hA.dom_eq_line hxz hxx hzz
    have hrng : Prod.snd '' A = line x z := hA.rng_eq_line hxz hxx hzz
    have hid : IsLineAffinity (idRel (line x z)) := idRel_isLineAffinity hAffSp ⟨x, z, hxz, rfl⟩
    have hAeq : A = idRel (line x z) :=
      (lineAffinity_eq_iff hAffSp hDes hA hid).mpr
        ⟨by rw [hdom]; ext p; simp [idRel], by rw [hrng]; ext p; simp [idRel],
          x, z, x, z, hxz, hxx, hzz, ⟨refl_left x z, rfl⟩, ⟨refl_right x z, rfl⟩⟩
    rw [hAeq] at hyy'
    exact hyy'.2
  · intro h
    rw [isDesarguesian_iff_existsUnique_lineAffinity hAffSp]
    intro a c x z hac hxz
    obtain ⟨P₁, P₂, _, hAff, hdom, hrng, hax, hcz⟩ :=
      exists_lineAffinity_two_points hAffSp hac hxz
    refine ⟨relComp P₂ P₁, ⟨hAff, hdom, hrng, hax, hcz⟩, ?_⟩
    rintro A ⟨hA, hAdom, hArng, hAax, hAcz⟩
    ext ⟨b, y⟩
    constructor
    · intro hby
      have hb : b ∈ line a c := hAdom ▸ ⟨(b, y), hby, rfl⟩
      have hy : y ∈ line x z := hArng ▸ ⟨(b, y), hby, rfl⟩
      have hb' : b ∈ Prod.fst '' relComp P₂ P₁ := hdom ▸ hb
      rcases hb' with ⟨⟨b₀, y'⟩, hby', rfl⟩
      have hy' : y' ∈ line x z := hrng ▸ ⟨(b₀, y'), hby', rfl⟩
      have habc : IsLineTriple a b₀ c := ⟨hac, hb⟩
      have hy_eq : y = y' := by
        obtain ⟨y₀, _, huniq⟩ := h a b₀ c x z habc hxz
        have h1 : y = y₀ := huniq y ⟨hy, (AffEquiv.symm hAffSp ⟨A, hA, hAax, hby, hAcz⟩)⟩
        have h2 : y' = y₀ :=
          huniq y' ⟨hy', (AffEquiv.symm hAffSp ⟨relComp P₂ P₁, hAff, hax, hby', hcz⟩)⟩
        exact h1.trans h2.symm
      exact hy_eq ▸ hby'
    · intro hby
      have hb : b ∈ line a c := hdom ▸ ⟨(b, y), hby, rfl⟩
      have hy : y ∈ line x z := hrng ▸ ⟨(b, y), hby, rfl⟩
      have hb' : b ∈ Prod.fst '' A := hAdom ▸ hb
      rcases hb' with ⟨⟨b₀, y'⟩, hby', rfl⟩
      have hy' : y' ∈ line x z := hArng ▸ ⟨(b₀, y'), hby', rfl⟩
      have habc : IsLineTriple a b₀ c := ⟨hac, hb⟩
      have hy_eq : y = y' := by
        obtain ⟨y₀, _, huniq⟩ := h a b₀ c x z habc hxz
        have h1 : y = y₀ :=
          huniq y ⟨hy, (AffEquiv.symm hAffSp ⟨relComp P₂ P₁, hAff, hax, hby, hcz⟩)⟩
        have h2 : y' = y₀ := huniq y' ⟨hy', (AffEquiv.symm hAffSp ⟨A, hA, hAax, hby', hAcz⟩)⟩
        exact h1.trans h2.symm
      exact hy_eq ▸ hby'

/-- **Definition 16.2.3.** A line triple `a b c` is Desarguesian if for every distinct `x, z`,
there is a unique `y ∈ line x z` with `AffEquiv x y z a b c`. -/
def IsDesarguesianTriple (a b c : X) : Prop :=
  IsLineTriple a b c ∧ ∀ x z : X, x ≠ z → ∃! y : X, y ∈ line x z ∧ AffEquiv x y z a b c

/-- **Example 16.2.4 (left).** Every triple `a a c` (`a ≠ c`) is Desarguesian. -/
theorem isDesarguesianTriple_left (hAffSp : IsAffineSpace X) {a c : X} (hac : a ≠ c) :
    IsDesarguesianTriple a a c := by
  refine ⟨IsLineTriple.left_self hac, fun x z hxz => ⟨x, ⟨refl_left x z,
    AffEquiv.left_eq hAffSp hxz hac⟩, ?_⟩⟩
  rintro y ⟨_, heq⟩
  exact ((heq.eq_iff).1.mpr rfl).symm

/-- **Example 16.2.4 (right).** Every triple `a c c` (`a ≠ c`) is Desarguesian. -/
theorem isDesarguesianTriple_right (hAffSp : IsAffineSpace X) {a c : X} (hac : a ≠ c) :
    IsDesarguesianTriple a c c := by
  refine ⟨IsLineTriple.right_self hac, fun x z hxz => ⟨z, ⟨refl_right x z,
    AffEquiv.right_eq hAffSp hxz hac⟩, ?_⟩⟩
  rintro y ⟨_, heq⟩
  exact (heq.eq_iff).2.mpr rfl

/-- **Theorem 16.2.5.** An affine space `X` is Desarguesian iff every line triple is
Desarguesian. -/
theorem isDesarguesian_iff_forall_isDesarguesianTriple (hAffSp : IsAffineSpace X) :
    IsDesarguesian X ↔ ∀ a b c : X, IsLineTriple a b c → IsDesarguesianTriple a b c := by
  rw [isDesarguesian_iff_existsUnique_affEquiv hAffSp]
  exact ⟨fun h a b c habc => ⟨habc, fun x z hxz => h a b c x z habc hxz⟩,
    fun h a b c x z habc hxz => (h a b c habc).2 x z hxz⟩

/-- **Proposition 16.2.6.** A line triple `a b c` is Desarguesian iff every line affinity fixing
`a` and `c` also fixes `b`. -/
theorem isDesarguesianTriple_iff_fix (hAffSp : IsAffineSpace X) {a b c : X}
    (habc : IsLineTriple a b c) :
    IsDesarguesianTriple a b c ↔
      ∀ A : Set (X × X), IsLineAffinity A → (a, a) ∈ A → (c, c) ∈ A → (b, b) ∈ A := by
  constructor
  · intro hDes A hA haa hcc
    have hb_dom : b ∈ Prod.fst '' A := (hA.dom_eq_line habc.1 haa hcc) ▸ habc.2
    rcases hb_dom with ⟨⟨b₀, b'⟩, hbb', rfl⟩
    have hb'_mem : b' ∈ line a c := (hA.rng_eq_line habc.1 haa hcc) ▸ ⟨(b₀, b'), hbb', rfl⟩
    obtain ⟨y₀, _, huniq⟩ := hDes.2 a c habc.1
    have h1 : b' = y₀ :=
      huniq b' ⟨hb'_mem, AffEquiv.symm hAffSp ⟨A, hA, haa, hbb', hcc⟩⟩
    have h2 : b₀ = y₀ := huniq b₀ ⟨habc.2, AffEquiv.refl hAffSp habc⟩
    exact (h1.trans h2.symm) ▸ hbb'
  · intro hfix
    refine ⟨habc, fun x z hxz => ?_⟩
    obtain ⟨y, hy, heq⟩ := exists_affEquiv hAffSp habc hxz
    refine ⟨y, ⟨hy, heq.symm hAffSp⟩, ?_⟩
    rintro y' ⟨hy', heq'⟩
    rcases heq with ⟨F, hF, hax, hby, hcz⟩
    rcases heq' with ⟨F', hF', hxa, hy'b, hzc⟩
    have hmid : Prod.snd '' F = Prod.fst '' F' := by
      rw [hF.rng_eq_line habc.1 hax hcz, hF'.dom_eq_line hxz hxa hzc]
    have hA : IsLineAffinity (relComp F' F) := hF.comp hF' hmid
    have hbb : (b, b) ∈ relComp F' F := hfix (relComp F' F) hA ⟨x, hax, hxa⟩ ⟨z, hcz, hzc⟩
    rcases hbb with ⟨y'', hby'', hy''b⟩
    have hy_eq : y'' = y := hF.1.1 b y'' y hby'' hby
    exact hF'.1.2 y' y b hy'b (hy_eq ▸ hy''b)

lemma IsDesarguesianTriple.of_affEquiv (hAffSp : IsAffineSpace X) {a b c x y z : X}
    (hDes : IsDesarguesianTriple a b c) (heq : AffEquiv a b c x y z) :
    IsDesarguesianTriple x y z := by
  have hxyz : IsLineTriple x y z := heq.isLineTriple_right hDes.1
  refine ⟨hxyz, fun u w huw => ?_⟩
  obtain ⟨v, ⟨hv, hvu⟩, huniq⟩ := hDes.2 u w huw
  refine ⟨v, ⟨hv, hvu.trans hDes.1.1 heq⟩, ?_⟩
  rintro v' ⟨hv', hv'u⟩
  exact huniq v' ⟨hv', hv'u.trans hxyz.1 (heq.symm hAffSp)⟩

/-- **Proposition 16.2.7 (1).** Reversing a Desarguesian triple yields a Desarguesian triple. -/
theorem IsDesarguesianTriple.reverse (hAffSp : IsAffineSpace X) {a b c : X}
    (h : IsDesarguesianTriple a b c) : IsDesarguesianTriple c b a := by
  rw [isDesarguesianTriple_iff_fix hAffSp h.1.reverse]
  intro A hA hcc haa
  exact (isDesarguesianTriple_iff_fix hAffSp h.1).mp h A hA haa hcc

/-- **Proposition 16.2.7 (2).** Swapping the second and third points of a Desarguesian triple
(when `a ≠ b`) yields a Desarguesian triple. -/
theorem IsDesarguesianTriple.swap_right (hAffSp : IsAffineSpace X) {a b c : X}
    (h : IsDesarguesianTriple a b c) (hab : a ≠ b) : IsDesarguesianTriple a c b := by
  have hacb : IsLineTriple a c b := h.1.swap_right hab
  rw [isDesarguesianTriple_iff_fix hAffSp hacb]
  intro A hA haa hbb
  have hline_eq : line a c = line a b := line_eq_of_mem (refl_left a c) h.1.2 hab |>.symm
  have hc_dom : c ∈ Prod.fst '' A := (hA.dom_eq_line hab haa hbb) ▸ (hline_eq ▸ refl_right a c)
  rcases hc_dom with ⟨⟨c₀, c'⟩, hcc', rfl⟩
  have hc'_mem : c' ∈ line a c₀ := hline_eq ▸ ((hA.rng_eq_line hab haa hbb) ▸ ⟨(c₀, c'), hcc', rfl⟩)
  have hc'_ne_a : c' ≠ a := fun heq => h.1.1.symm (hA.1.2 c₀ a a (heq ▸ hcc') haa)
  -- Choose x ∉ line a c₀
  obtain ⟨L, hL, _, x₀, _, hx₀⟩ :=
    exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hAffSp.three_le_rank
  have ⟨x, hx⟩ : ∃ x : X, x ∉ line a c₀ := by
    by_cases hsub : line a c₀ = L
    · exact ⟨x₀, hsub ▸ hx₀⟩
    · obtain ⟨y, hyL, hy⟩ := hL.exists_mem_not_mem_of_ne h.1.isLine (Ne.symm hsub)
      exact ⟨y, hy⟩
  have hxa : x ≠ a := fun heq => hx (heq ▸ refl_left a c₀)
  have hconc : Concurrent (line a c₀) (line a x) :=
    Concurrent.of_inter_nonempty_ne h.1.isLine ⟨a, x, hxa.symm, rfl⟩
      (fun heq => hx (heq ▸ refl_right a x)) ⟨a, refl_left a c₀, refl_left a x⟩
  have hc'_not : c' ∉ line a x := fun hm =>
    hx (line_eq_of_mem (refl_left a c₀) hc'_mem hc'_ne_a.symm ▸
      line_eq_of_mem (refl_left a x) hm hc'_ne_a.symm ▸ refl_right a x)
  have hc₀_not : c₀ ∉ line a x := fun hm =>
    hx (line_eq_of_mem (refl_left a x) hm h.1.1 ▸ refl_right a x)
  obtain ⟨P, ⟨hP, hPdom, hPrng, haP, hc'xP⟩, _⟩ :=
    existsUnique_lineShear_of_concurrent hAffSp hconc ⟨refl_left a c₀, refl_left a x⟩
      hc'_mem hc'_not (refl_right a x) hx
  obtain ⟨R, ⟨hR, hRdom, hRrng, haR, hxcR⟩, _⟩ :=
    existsUnique_lineShear_of_concurrent hAffSp hconc.symm ⟨refl_left a x, refl_left a c₀⟩
      (refl_right a x) hx (refl_right a c₀) hc₀_not
  have hPA : IsLineAffinity (relComp P A) :=
    hA.comp ⟨hP.1.isPartialInj hAffSp, hP.1.2.1, hP.1.2.2, InLineAffMonoid.of_lineProj hP.1⟩
      (by rw [hA.rng_eq_line hab haa hbb, ← hline_eq, hPdom])
  have hRPA : IsLineAffinity (relComp R (relComp P A)) :=
    hPA.comp ⟨hR.1.isPartialInj hAffSp, hR.1.2.1, hR.1.2.2, InLineAffMonoid.of_lineProj hR.1⟩
      (by rw [(relComp_dom_rng_of_eq (by rw [hA.rng_eq_line hab haa hbb, ← hline_eq, hPdom])).2,
        hPrng, hRdom])
  have hRPA_b : (b, b) ∈ relComp R (relComp P A) :=
    (isDesarguesianTriple_iff_fix hAffSp h.1).mp h _ hRPA
      ⟨a, ⟨a, haa, haP⟩, haR⟩ ⟨x, ⟨c', hcc', hc'xP⟩, hxcR⟩
  rcases hRPA_b with ⟨b', ⟨b₁, hbb₁, hb₁b'⟩, hb'b⟩
  have hb₁_eq : b₁ = b := hA.1.1 b b₁ b hbb₁ hbb
  subst hb₁_eq
  -- Now (b, b') ∈ P and (b', b) ∈ R, so line c' x ∥ line b b' ∥ line c₀ x
  have hb'_ne : b₁ ≠ b' := by
    intro heq
    have hb_inter : b₁ ∈ line a c₀ ∩ line a x :=
      ⟨h.1.2, heq ▸ hPrng ▸ ⟨(b₁, b'), hb₁b', rfl⟩⟩
    exact hab (hconc.2.2.unique hb_inter ⟨refl_left a c₀, refl_left a x⟩).symm
  rcases hP.1.1 with ⟨dP, hdP⟩
  rcases hR.1.1 with ⟨dR, hdR⟩
  have hdP_eq : dirLine c' dP = line c' x := by
    have h1 := (hdP.2 ▸ hc'xP).2.2
    have hc'x : c' ≠ x := fun heq => hx (heq ▸ hc'_mem)
    exact (dirLine_isLine c' dP).line_eq (mem_dirLine c' dP) (h1 ▸ mem_dirLine x dP) hc'x |>.symm
  have hdP_bb' : dirLine b₁ dP = line b₁ b' := by
    have h1 := (hdP.2 ▸ hb₁b').2.2
    exact (dirLine_isLine b₁ dP).line_eq (mem_dirLine b₁ dP) (h1 ▸ mem_dirLine b' dP) hb'_ne |>.symm
  have hdR_eq : dirLine x dR = line x c₀ := by
    have h1 := (hdR.2 ▸ hxcR).2.2
    have hxc₀ : x ≠ c₀ := fun heq => hx (heq ▸ refl_right a c₀)
    exact (dirLine_isLine x dR).line_eq (mem_dirLine x dR) (h1 ▸ mem_dirLine c₀ dR) hxc₀ |>.symm
  have hdR_b'b : dirLine b' dR = line b' b₁ := by
    have h1 := (hdR.2 ▸ hb'b).2.2
    exact (dirLine_isLine b' dR).line_eq (mem_dirLine b' dR) (h1 ▸ mem_dirLine b₁ dR) hb'_ne.symm
      |>.symm
  have hpar1 : IsParallel (line c' x) (line b₁ b') :=
    hdP_eq ▸ hdP_bb' ▸ dirLine_isParallel c' b₁ dP
  have hpar2 : IsParallel (line b₁ b') (line x c₀) := by
    rw [line_comm b₁ b']
    exact hdR_b'b ▸ hdR_eq ▸ dirLine_isParallel b' x dR
  have hpar3 : IsParallel (line c' x) (line x c₀) :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
      ⟨c', x, fun heq => hx (heq ▸ hc'_mem), rfl⟩ ⟨b₁, b', hb'_ne, rfl⟩
      ⟨x, c₀, fun heq => hx (heq ▸ refl_right a c₀), rfl⟩ hpar1 hpar2
  have hline_cx : line c' x = line x c₀ :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line c' x) (isFlat_line x c₀)
      ⟨x, refl_right c' x, refl_left x c₀⟩).mp hpar3
  have hc'_eq : c' = c₀ := by
    have hconc2 : Concurrent (line a c₀) (line x c₀) :=
      Concurrent.of_inter_nonempty_ne h.1.isLine ⟨x, c₀, fun heq => hx (heq ▸ refl_right a c₀), rfl⟩
        (fun heq => hx (heq ▸ refl_left x c₀)) ⟨c₀, refl_right a c₀, refl_right x c₀⟩
    exact hconc2.2.2.unique ⟨hc'_mem, hline_cx ▸ refl_left c' x⟩
      ⟨refl_right a c₀, refl_right x c₀⟩
  exact hc'_eq ▸ hcc'

/-- **Proposition 16.2.7 (3).** Transitivity of Desarguesian triples sharing the first point. -/
theorem IsDesarguesianTriple.trans (hAffSp : IsAffineSpace X) {a b c d : X}
    (h₁ : IsDesarguesianTriple a b c) (h₂ : IsDesarguesianTriple a c d) :
    IsDesarguesianTriple a b d := by
  have hline_eq : line a c = line a d := line_eq_of_mem (refl_left a d) h₂.1.2 h₁.1.1
  have habd : IsLineTriple a b d := ⟨h₂.1.1, hline_eq ▸ h₁.1.2⟩
  rw [isDesarguesianTriple_iff_fix hAffSp habd]
  intro A hA haa hdd
  have hcc : (c, c) ∈ A := (isDesarguesianTriple_iff_fix hAffSp h₂.1).mp h₂ A hA haa hdd
  exact (isDesarguesianTriple_iff_fix hAffSp h₁.1).mp h₁ A hA haa hcc

/-- A line quadruple `a b c d`: collinear points with `a, c, d` pairwise distinct. -/
def IsLineQuadruple (a b c d : X) : Prop :=
  a ≠ c ∧ a ≠ d ∧ c ≠ d ∧ b ∈ line a c ∧ c ∈ line a d

/-- **Lemma 16.2.8.** Well-definedness lemma for multiplication of portions and scalars. -/
theorem affEquiv_of_lineQuadruple (hAffSp : IsAffineSpace X) {a b c d x y z w : X}
    (hq₁ : IsLineQuadruple a b c d) (hq₂ : IsLineQuadruple x y z w)
    (h₁ : AffEquiv a b c x y z) (h₂ : AffEquiv a c d x z w)
    (hDes : IsDesarguesianTriple a b c ∨ IsDesarguesianTriple a c d) :
    AffEquiv a b d x y w := by
  rcases h₁ with ⟨A, hA, hax, hby, hcz⟩
  rcases h₂ with ⟨A', hA', hax', hcz', hdw'⟩
  have hline_ac : line a c = line a d := line_eq_of_mem (refl_left a d) hq₁.2.2.2.2 hq₁.1
  have hline_xz : line x z = line x w := line_eq_of_mem (refl_left x w) hq₂.2.2.2.2 hq₂.1
  have hdomA : Prod.fst '' A = line a c := hA.dom_eq_line hq₁.1 hax hcz
  have hrngA : Prod.snd '' A = line x z := hA.rng_eq_line hq₁.1 hax hcz
  have hdomA' : Prod.fst '' A' = line a d := hA'.dom_eq_line hq₁.2.1 hax' hdw'
  have hrngA' : Prod.snd '' A' = line x w := hA'.rng_eq_line hq₁.2.1 hax' hdw'
  rcases hDes with hDes₁ | hDes₂
  · have hb_dom : b ∈ Prod.fst '' A' := hdomA' ▸ hline_ac ▸ hq₁.2.2.2.1
    rcases hb_dom with ⟨⟨b₀, y'⟩, hby', rfl⟩
    have hy'_mem : y' ∈ line x z := hline_xz ▸ hrngA' ▸ ⟨(b₀, y'), hby', rfl⟩
    obtain ⟨y₀, _, huniq⟩ := hDes₁.2 x z hq₂.1
    have hy_eq : y' = y :=
      (huniq y' ⟨hy'_mem, AffEquiv.symm hAffSp ⟨A', hA', hax', hby', hcz'⟩⟩).trans
        (huniq y ⟨hq₂.2.2.2.1, AffEquiv.symm hAffSp ⟨A, hA, hax, hby, hcz⟩⟩).symm
    exact ⟨A', hA', hax', hy_eq ▸ hby', hdw'⟩
  · have hDes₂' : IsDesarguesianTriple a d c := hDes₂.swap_right hAffSp hq₁.1
    have hd_dom : d ∈ Prod.fst '' A := hdomA ▸ hline_ac ▸ refl_right a d
    rcases hd_dom with ⟨⟨d₀, w'⟩, hdw, rfl⟩
    have hw'_mem : w' ∈ line x z := hrngA ▸ ⟨(d₀, w'), hdw, rfl⟩
    obtain ⟨w₀, _, huniq⟩ := hDes₂'.2 x z hq₂.1
    have hw_eq : w' = w :=
      (huniq w' ⟨hw'_mem, AffEquiv.symm hAffSp ⟨A, hA, hax, hdw, hcz⟩⟩).trans
        (huniq w ⟨hline_xz ▸ refl_right x w,
          AffEquiv.symm hAffSp ⟨A', hA', hax', hdw', hcz'⟩⟩).symm
    exact ⟨A, hA, hax, hby, hw_eq ▸ hdw⟩

end Liner
