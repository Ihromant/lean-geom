import LeanGeom.Liner.Axioms.Helpers

/-!
# Regularity Axioms (§3.1)

Strongly regular, regular, proregular, and weakly regular liners (`IsStronglyRegular`, `IsRegular`,
`IsProregular`, `IsWeaklyRegular`), their `κ`-quantified variants (`IsKRegular`, `IsKProregular`),
the first-order axioms `(AR)` (`AxiomOfRegularity`) and 3-proregularity (`Axiom3Proregular`),
and isomorphism invariance (`regularity_invariance`).
-/

open Set Cardinal

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-! ## 3.1. Regularity Axioms -/

/-- Definition 3.1.1 (1): A liner `X` is strongly regular if for every nonempty flat `A`
    and `b ∉ A`, `flatHull (insert b A) = lineUnion A {b}`. -/
def IsStronglyRegular (X : Type u) [Liner X] : Prop :=
  ∀ A : Set X, IsFlat A → A.Nonempty → ∀ b ∉ A,
    flatHull (insert b A) = lineUnion A {b}

/-- Definition 3.1.1 (2): A liner `X` is regular if for every flat `A`, `a ∈ A`, and `b ∉ A`,
    `flatHull (insert b A) = lineUnion A (line a b)`. -/
def IsRegular (X : Type u) [Liner X] : Prop :=
  ∀ A : Set X, IsFlat A → ∀ a ∈ A, ∀ b ∉ A,
    flatHull (insert b A) = lineUnion A (line a b)

/-- Definition 3.1.1 (3): A liner `X` is proregular if for every flat `A`, `a ∈ A`, and `b ∉ A`
    with `line a b ≠ {a, b}`, `flatHull (insert b A) = lineUnion A (line a b)`. -/
def IsProregular (X : Type u) [Liner X] : Prop :=
  ∀ A : Set X, IsFlat A → ∀ a ∈ A, ∀ b ∉ A, line a b ≠ {a, b} →
    flatHull (insert b A) = lineUnion A (line a b)

/-- Definition 3.1.1 (4): A liner `X` is weakly regular if for every flat `A`, `a ∈ A`,
    and `b ∉ A`, `flatHull (insert b A) = ⋃ x ∈ A, flatHull {a, b, x}`. -/
def IsWeaklyRegular (X : Type u) [Liner X] : Prop :=
  ∀ A : Set X, IsFlat A → ∀ a ∈ A, ∀ b ∉ A,
    flatHull (insert b A) = ⋃ x ∈ A, flatHull ({a, b, x} : Set X)

/-- Proposition 3.1.2 (1): Every strongly regular liner is regular. -/
theorem isRegular_of_isStronglyRegular (h : IsStronglyRegular X) : IsRegular X := by
  intro A hA a ha b hb
  apply Subset.antisymm
  · rw [h A hA ⟨a, ha⟩ b hb]
    intro z hz
    simp only [lineUnion, mem_iUnion, mem_singleton_iff] at hz ⊢
    rcases hz with ⟨x, hx, y, rfl, hzx⟩
    exact ⟨x, hx, y, refl_right a y, hzx⟩
  · exact lineUnion_line_subset_flatHull_insert ha

/-- Proposition 3.1.2 (2): Every regular liner is proregular and weakly regular. -/
theorem isProregular_and_isWeaklyRegular_of_isRegular (h : IsRegular X) :
    IsProregular X ∧ IsWeaklyRegular X := by
  refine ⟨fun A hA a ha b hb _ => h A hA a ha b hb, fun A hA a ha b hb => ?_⟩
  apply Subset.antisymm
  · rw [h A hA a ha b hb]
    intro z hz
    simp only [lineUnion, mem_iUnion] at hz ⊢
    rcases hz with ⟨x, hx, y, hy, hzx⟩
    refine ⟨x, hx, ?_⟩
    have ha' : a ∈ flatHull ({a, b, x} : Set X) := subset_flatHull _ (Or.inl rfl)
    have hb' : b ∈ flatHull ({a, b, x} : Set X) := subset_flatHull _ (Or.inr (Or.inl rfl))
    have hx' : x ∈ flatHull ({a, b, x} : Set X) := subset_flatHull _ (Or.inr (Or.inr rfl))
    have hy' : y ∈ flatHull ({a, b, x} : Set X) := isFlat_flatHull _ a ha' b hb' hy
    exact isFlat_flatHull _ x hx' y hy' hzx
  · intro z hz
    simp only [mem_iUnion] at hz
    rcases hz with ⟨x, hx, hzx⟩
    refine flatHull_mono ?_ hzx
    intro w hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inr ha
    · exact Or.inl rfl
    · exact Or.inr hx

/-- Definition 3.1.3 (1): A liner `X` is `κ`-regular. -/
def IsKRegular (X : Type u) [Liner X] (κ : Cardinal.{u}) : Prop :=
  ∀ A : Set X, #A < κ → ∀ o ∈ flatHull A, ∀ p ∉ flatHull A,
    flatHull (insert p A) = lineUnion (flatHull A) (line o p)

/-- Definition 3.1.3 (2): A liner `X` is `κ`-proregular. -/
def IsKProregular (X : Type u) [Liner X] (κ : Cardinal.{u}) : Prop :=
  ∀ A : Set X, #A < κ → ∀ o ∈ flatHull A, ∀ p ∉ flatHull A, line o p ≠ {o, p} →
    flatHull (insert p A) = lineUnion (flatHull A) (line o p)

lemma isKRegular_mono {κ₁ κ₂ : Cardinal.{u}} (h : κ₁ ≤ κ₂) (hX : IsKRegular X κ₂) :
    IsKRegular X κ₁ :=
  fun A hA => hX A (lt_of_lt_of_le hA h)

lemma isKProregular_of_isKRegular {κ : Cardinal.{u}} (hX : IsKRegular X κ) :
    IsKProregular X κ :=
  fun A hA o ho p hp _ => hX A hA o ho p hp

/-- Observation after Definition 3.1.3: `X` is regular iff it is `κ`-regular for every `κ`. -/
theorem isRegular_iff_forall_isKRegular :
    IsRegular X ↔ ∀ κ : Cardinal.{u}, IsKRegular X κ := by
  constructor
  · intro hReg κ A _ o ho p hp
    rw [← flatHull_insert_flatHull]
    exact hReg (flatHull A) (isFlat_flatHull A) o ho p hp
  · intro hK A hA a ha b hb
    have h := hK (Order.succ #A) A (Order.lt_succ #A) a
      (subset_flatHull A ha) b (by rwa [flatHull_eq_self hA])
    rwa [flatHull_eq_self hA] at h

/-- Observation after Definition 3.1.3: `X` is proregular iff it is `κ`-proregular
    for every `κ`. -/
theorem isProregular_iff_forall_isKProregular :
    IsProregular X ↔ ∀ κ : Cardinal.{u}, IsKProregular X κ := by
  constructor
  · intro hPro κ A _ o ho p hp hne
    rw [← flatHull_insert_flatHull]
    exact hPro (flatHull A) (isFlat_flatHull A) o ho p hp hne
  · intro hK A hA a ha b hb hne
    have h := hK (Order.succ #A) A (Order.lt_succ #A) a
      (subset_flatHull A ha) b (by rwa [flatHull_eq_self hA]) hne
    rwa [flatHull_eq_self hA] at h

/-- Exercise 3.1.4: A 3-long liner is `κ`-regular iff it is `κ`-proregular. -/
theorem isKRegular_iff_isKProregular_of_isLong_three (h3 : IsLong X 3) (κ : Cardinal.{u}) :
    IsKRegular X κ ↔ IsKProregular X κ := by
  refine ⟨isKProregular_of_isKRegular, fun hPro A hA o ho p hp => ?_⟩
  apply hPro A hA o ho p hp
  intro heq
  have hop : o ≠ p := fun h => hp (h ▸ ho)
  have hcard : 3 ≤ #(line o p) := h3 (line o p) ⟨o, p, hop, rfl⟩
  rw [heq] at hcard
  exact not_lt_of_ge (le_trans hcard (mk_pair_le_two o p)) (by norm_num)

/-- Exercise 3.1.5: Every liner is 2-regular. -/
theorem isKRegular_two : IsKRegular X 2 := by
  intro A hA o ho p hp
  have hss : A.Subsingleton :=
    Cardinal.mk_le_one_iff_set_subsingleton.mp <| by
      simpa only [Nat.cast_one] using
        cardinal_le_nat_of_lt_succ (k := 1) (by norm_num; exact hA)
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [flatHull_empty] at ho; exact ho.elim
  have hAsing : A = {a} := Set.ext fun x => ⟨fun hx => hss hx ha, fun hx => hx ▸ ha⟩
  subst hAsing
  rw [flatHull_singleton] at ho hp ⊢
  obtain rfl : o = a := ho
  rw [flatHull_pair, line_comm]
  ext z
  simp only [lineUnion, mem_iUnion, mem_singleton_iff]
  exact ⟨fun hz => ⟨o, rfl, z, hz, refl_right o z⟩,
    fun ⟨_, rfl, y, hy, hzy⟩ => isFlat_line o p o (refl_left o p) y hy hzy⟩

/-- Proposition 3.1.6: Every `κ`-proregular liner is `κ`-ranked and has the
    `κ`-Exchange Property. -/
theorem isKRanked_and_hasKExchange_of_isKProregular {κ : Cardinal.{u}}
    (hX : IsKProregular X κ) : IsKRanked X κ ∧ HasKExchange X κ := by
  have hEx : HasKExchange X κ := by
    intro A hA x y hy hyA
    by_cases hall : ∀ o ∈ flatHull A, line o x = {o, x}
    · have hflat : IsFlat (insert x (flatHull A)) :=
        isFlat_insert_of_line_eq_pair (isFlat_flatHull A) hall
      have hsub : flatHull (insert x A) ⊆ insert x (flatHull A) := by
        rw [← flatHull_insert_flatHull]
        exact flatHull_minimal hflat Subset.rfl
      rcases hsub hy with rfl | hy'
      · exact subset_flatHull _ (Or.inl rfl)
      · exact (hyA hy').elim
    · push Not at hall
      rcases hall with ⟨o, ho, hne⟩
      have hxA : x ∉ flatHull A := by
        intro hxA
        apply hyA
        have hsub : insert x A ⊆ flatHull A := by
          intro u hu; rcases hu with rfl | hu
          · exact hxA
          · exact subset_flatHull A hu
        exact flatHull_minimal (isFlat_flatHull A) hsub hy
      have heq := hX A hA o ho x hxA hne
      rw [heq] at hy
      simp only [lineUnion, mem_iUnion] at hy
      rcases hy with ⟨α, hα, β, hβ, hyαβ⟩
      have hβA : β ∉ flatHull A := by
        intro hβA
        exact hyA (isFlat_flatHull A α hα β hβA hyαβ)
      have hαy : α ≠ y := fun h => hyA (h ▸ hα)
      have hβline : β ∈ line α y := mem_line_right_of_mem hyαβ hαy
      have hoβ : o ≠ β := fun h => hβA (h ▸ ho)
      have hxline : x ∈ line o β := mem_line_right_of_mem hβ hoβ
      have ho' : o ∈ flatHull (insert y A) :=
        flatHull_mono (subset_insert y A) ho
      have hα' : α ∈ flatHull (insert y A) :=
        flatHull_mono (subset_insert y A) hα
      have hy' : y ∈ flatHull (insert y A) :=
        subset_flatHull _ (Or.inl rfl)
      have hβ' : β ∈ flatHull (insert y A) :=
        isFlat_flatHull _ α hα' y hy' hβline
      exact isFlat_flatHull _ o ho' β hβ' hxline
  exact ⟨(isKRanked_iff_hasKExchange κ).mpr hEx, hEx⟩

/-- Corollary 3.1.8: Every proregular liner is ranked and has the Exchange Property. -/
theorem isRanked_and_hasExchange_of_isProregular (hX : IsProregular X) :
    IsRanked X ∧ HasExchange X := by
  have hEx : HasExchange X := by
    rw [hasExchange_iff_forall_nat_kExchange]
    intro n
    exact (isKRanked_and_hasKExchange_of_isKProregular
      (isProregular_iff_forall_isKProregular.mp hX n)).2
  exact ⟨isRanked_iff_hasExchange.mpr hEx, hEx⟩

/-- Proposition 3.1.9: A weakly regular liner has the Exchange Property iff
    it has the 3-Exchange Property. -/
theorem hasExchange_iff_hasKExchange_three_of_isWeaklyRegular (hW : IsWeaklyRegular X) :
    HasExchange X ↔ HasKExchange X 3 := by
  refine ⟨fun h => hasKExchange_of_hasExchange h 3, fun h3 A hA x hx y hy hyA => ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · rw [insert_empty_eq, flatHull_singleton, mem_singleton_iff] at hy
    subst hy
    exact subset_flatHull _ (Or.inl rfl)
  · by_cases hyox : y ∈ line o x
    · have hoy : o ≠ y := fun h => hyA (h ▸ ho)
      have hxline : x ∈ line o y := mem_line_right_of_mem hyox hoy
      exact isFlat_flatHull _ o (subset_flatHull _ (Or.inr ho))
        y (subset_flatHull _ (Or.inl rfl)) hxline
    · rw [hW A hA o ho x hx] at hy
      simp only [mem_iUnion] at hy
      rcases hy with ⟨a, ha, hyaox⟩
      have hcard : #({o, a} : Set X) < 3 := lt_of_le_of_lt (mk_pair_le_two o a) (by norm_num)
      have hyin : y ∈ flatHull (insert x ({o, a} : Set X)) := by
        have hperm : ({o, x, a} : Set X) = insert x ({o, a} : Set X) := by
          ext u; simp only [mem_insert_iff, mem_singleton_iff]; tauto
        rwa [hperm] at hyaox
      have hyno : y ∉ flatHull ({o, a} : Set X) := by
        intro hmem
        rw [flatHull_pair] at hmem
        exact hyA (hA o ho a ha hmem)
      have hx' := h3 ({o, a} : Set X) hcard x y hyin hyno
      refine flatHull_mono ?_ hx'
      intro u hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ho
      · exact Or.inr ha

/-- Proposition 3.1.10: A liner `X` is regular iff it is weakly regular and 3-regular. -/
theorem isRegular_iff_isWeaklyRegular_and_isKRegular_three :
    IsRegular X ↔ IsWeaklyRegular X ∧ IsKRegular X 3 := by
  constructor
  · intro h
    exact ⟨(isProregular_and_isWeaklyRegular_of_isRegular h).2,
      isRegular_iff_forall_isKRegular.mp h 3⟩
  · rintro ⟨hW, h3⟩ A hA o ho b hb
    apply Subset.antisymm
    · rw [hW A hA o ho b hb]
      intro x hx
      simp only [mem_iUnion] at hx
      rcases hx with ⟨a, ha, hx⟩
      have hcard : #({o, a} : Set X) < 3 := lt_of_le_of_lt (mk_pair_le_two o a) (by norm_num)
      have hperm : ({o, b, a} : Set X) = insert b ({o, a} : Set X) := by
        ext u; simp only [mem_insert_iff, mem_singleton_iff]; tauto
      rw [hperm] at hx
      have hbno : b ∉ flatHull ({o, a} : Set X) := by
        intro hmem
        rw [flatHull_pair] at hmem
        exact hb (hA o ho a ha hmem)
      have heq := h3 ({o, a} : Set X) hcard o (subset_flatHull _ (Or.inl rfl)) b hbno
      rw [heq] at hx
      simp only [lineUnion, mem_iUnion] at hx ⊢
      rcases hx with ⟨z, hz, y, hy, hxzy⟩
      rw [flatHull_pair] at hz
      exact ⟨z, hA o ho a ha hz, y, hy, hxzy⟩
    · exact lineUnion_line_subset_flatHull_insert ho

/-- The first-order Axiom of Regularity (AR) from Theorem 3.1.11. -/
def AxiomOfRegularity (X : Type u) [Liner X] : Prop :=
  ∀ o a b u v x y z : X,
    L o v u → L a x v → L b y u → L x z y →
    ∃ s t c w : X, L a s o ∧ L b t o ∧ L s c t ∧ L o w u ∧ L c z w

/-- Theorem 3.1.11: `X` is regular ↔ `X` is 4-regular ↔ `X` satisfies `(AR)`. -/
theorem isRegular_iff_isKRegular_four_and_AR :
    (IsRegular X ↔ IsKRegular X 4) ∧ (IsKRegular X 4 ↔ AxiomOfRegularity X) := by
  have h1 : IsRegular X → IsKRegular X 4 :=
    fun h => isRegular_iff_forall_isKRegular.mp h 4
  have h2 : IsKRegular X 4 → AxiomOfRegularity X := by
    intro h4 o a b u v x y z hovu haxv hbyu hxzy
    have h3 : IsKRegular X 3 := isKRegular_mono (by norm_num) h4
    set A : Set X := flatHull ({a, o, b} : Set X)
    have hA_eq : A = lineUnion (line o a) (line o b) := by
      apply Subset.antisymm
      · by_cases hboa : b ∈ line o a
        · have hsub : ({a, o, b} : Set X) ⊆ line o a := by
            intro q hq
            rcases hq with rfl | rfl | rfl
            · exact refl_right o q
            · exact refl_left q a
            · exact hboa
          have hAsub : A ⊆ line o a := flatHull_minimal (isFlat_line o a) hsub
          intro q hq
          simp only [lineUnion, mem_iUnion]
          exact ⟨q, hAsub hq, o, refl_left o b, refl_left q o⟩
        · have hcard : #({o, a} : Set X) < 3 := lt_of_le_of_lt (mk_pair_le_two o a) (by norm_num)
          have hperm : ({a, o, b} : Set X) = insert b ({o, a} : Set X) := by
            ext q; simp only [mem_insert_iff, mem_singleton_iff]; tauto
          change flatHull ({a, o, b} : Set X) ⊆ _
          rw [hperm, h3 ({o, a} : Set X) hcard o (subset_flatHull _ (Or.inl rfl)) b
            (by rwa [flatHull_pair]), flatHull_pair]
      · intro q hq
        simp only [lineUnion, mem_iUnion] at hq
        rcases hq with ⟨s, hs, t, ht, hqst⟩
        have hoA : o ∈ A := subset_flatHull _ (Or.inr (Or.inl rfl))
        have haA : a ∈ A := subset_flatHull _ (Or.inl rfl)
        have hbA : b ∈ A := subset_flatHull _ (Or.inr (Or.inr rfl))
        exact isFlat_flatHull _ s (isFlat_flatHull _ o hoA a haA hs)
          t (isFlat_flatHull _ o hoA b hbA ht) hqst
    have hz_in : z ∈ flatHull (insert u A) := by
      have ho' : o ∈ flatHull (insert u A) :=
        subset_flatHull _ (Or.inr (subset_flatHull _ (Or.inr (Or.inl rfl))))
      have ha' : a ∈ flatHull (insert u A) :=
        subset_flatHull _ (Or.inr (subset_flatHull _ (Or.inl rfl)))
      have hb' : b ∈ flatHull (insert u A) :=
        subset_flatHull _ (Or.inr (subset_flatHull _ (Or.inr (Or.inr rfl))))
      have hu' : u ∈ flatHull (insert u A) := subset_flatHull _ (Or.inl rfl)
      have hv' : v ∈ flatHull (insert u A) := isFlat_flatHull _ o ho' u hu' hovu
      have hx' : x ∈ flatHull (insert u A) := isFlat_flatHull _ a ha' v hv' haxv
      have hy' : y ∈ flatHull (insert u A) := isFlat_flatHull _ b hb' u hu' hbyu
      exact isFlat_flatHull _ x hx' y hy' hxzy
    by_cases huA : u ∈ A
    · have hzA : z ∈ A := by
        have hsub : insert u A ⊆ A := insert_subset huA Subset.rfl
        exact flatHull_minimal (isFlat_flatHull _) hsub hz_in
      rw [hA_eq] at hzA
      simp only [lineUnion, mem_iUnion] at hzA
      rcases hzA with ⟨s, hs, t, ht, hzst⟩
      exact ⟨s, t, z, u, (symm_iff o s a).mp hs, (symm_iff o t b).mp ht,
        hzst, refl_right o u, refl_left z u⟩
    · have hcard : #({a, o, b} : Set X) < 4 :=
        lt_of_le_of_lt (mk_triple_le_three a o b) (by norm_num)
      rw [flatHull_insert_flatHull] at hz_in
      rw [h4 ({a, o, b} : Set X) hcard o (subset_flatHull _ (Or.inr (Or.inl rfl))) u huA] at hz_in
      simp only [lineUnion, mem_iUnion] at hz_in
      rcases hz_in with ⟨c, hcA, w, hw, hzcw⟩
      change c ∈ A at hcA
      rw [hA_eq] at hcA
      simp only [lineUnion, mem_iUnion] at hcA
      rcases hcA with ⟨s, hs, t, ht, hcst⟩
      exact ⟨s, t, c, w, (symm_iff o s a).mp hs, (symm_iff o t b).mp ht, hcst, hw, hzcw⟩
  have h3 : AxiomOfRegularity X → IsRegular X := by
    intro hAR A hA o ho p hp
    apply Subset.antisymm
    · have hflat : IsFlat (lineUnion A (line o p)) := by
        intro x hx y hy z hz
        simp only [lineUnion, mem_iUnion, exists_prop] at hx hy ⊢
        rcases hx with ⟨a, ha, v, hv, haxv⟩
        rcases hy with ⟨b, hb, u, hu, hbyu⟩
        have hstep : ∀ {a' b' u' v' x' y' : X}, a' ∈ A → b' ∈ A → u' ∈ line o p →
            v' ∈ line o u' → L a' x' v' → L b' y' u' → L x' z y' →
            ∃ c ∈ A, ∃ w ∈ line o p, z ∈ line c w := by
          intro a' b' u' v' x' y' ha' hb' hu' hovu haxv' hbyu' hxzy'
          rcases hAR o a' b' u' v' x' y' z hovu haxv' hbyu' hxzy' with
            ⟨s, t, c, w, haso, hbto, hsct, howu, hczw⟩
          have hw : w ∈ line o p := isFlat_line o p o (refl_left o p) u' hu' howu
          exact ⟨c, hA s (hA a' ha' o ho haso) t (hA b' hb' o ho hbto) hsct, w, hw, hczw⟩
        by_cases huo : o = u
        · by_cases hvo : o = v
          · subst huo; subst hvo
            exact hstep ha hb hu (refl_left o o) haxv hbyu hz
          · have hline : line o v = line o p := line_eq_of_mem (refl_left o p) hv hvo
            exact hstep hb ha hv (hline.symm ▸ hu) hbyu haxv ((symm_iff x z y).mp hz)
        · have hline : line o u = line o p := line_eq_of_mem (refl_left o p) hu huo
          exact hstep ha hb hu (hline.symm ▸ hv) haxv hbyu hz
      refine flatHull_minimal hflat ?_
      intro q hq
      simp only [lineUnion, mem_iUnion, exists_prop]
      rcases hq with rfl | hq
      · exact ⟨o, ho, q, refl_right o q, refl_right o q⟩
      · exact ⟨q, hq, o, refl_left o p, refl_left q o⟩
    · exact lineUnion_line_subset_flatHull_insert ho
  exact ⟨⟨h1, fun h => h3 (h2 h)⟩, ⟨h2, fun h => h1 (h3 h)⟩⟩

/-- Corollary 3.1.12: `X` is regular iff `X` is `‖X‖`-regular. -/
theorem isRegular_iff_isKRegular_rank_univ :
    IsRegular X ↔ IsKRegular X (rank (Set.univ : Set X)) := by
  refine ⟨fun h => isRegular_iff_forall_isKRegular.mp h _, fun hX => ?_⟩
  by_cases h4 : (4 : Cardinal.{u}) ≤ rank (Set.univ : Set X)
  · exact isRegular_iff_isKRegular_four_and_AR.1.mpr (isKRegular_mono h4 hX)
  · push Not at h4
    have hRk : IsKRanked X (rank (Set.univ : Set X)) :=
      (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_of_isKRegular hX)).1
    have h4fin : rank (Set.univ : Set X) < ℵ₀ :=
      lt_trans h4 (Cardinal.lt_aleph0.mpr ⟨4, rfl⟩)
    intro A hA o ho b hb
    have hrankA_le : rank A ≤ rank (Set.univ : Set X) := rank_mono (subset_univ A)
    have hfinA : rank A < ℵ₀ := lt_of_le_of_lt hrankA_le h4fin
    have hrankA_lt : rank A < rank (Set.univ : Set X) := by
      refine lt_of_le_of_ne hrankA_le fun heq => ?_
      have hAuniv : A = Set.univ :=
        hRk A Set.univ hA isFlat_univ (subset_univ A) heq hfinA hrankA_le
      exact hb (hAuniv ▸ mem_univ b)
    rcases exists_set_mk_eq_rank A with ⟨B, hAB, hBmk⟩
    have hflatB : flatHull B = A := by
      have hrankB : rank (flatHull B) = rank A := by
        apply le_antisymm
        · rw [rank_flatHull]; exact hBmk ▸ rank_le_mk B
        · exact rank_mono hAB
      exact (hRk A (flatHull B) hA (isFlat_flatHull B) hAB hrankB.symm hfinA hrankA_le).symm
    have heq := hX B (hBmk.symm ▸ hrankA_lt) o (hflatB.symm ▸ ho) b (hflatB.symm ▸ hb)
    rwa [← flatHull_insert_flatHull, hflatB] at heq

/-- Exercise 3.1.13: `X` is regular iff for any three lines `A, B, C` with a common point,
    `lineUnion (lineUnion A B) C` is flat. -/
theorem isRegular_iff_lineUnion_three_lines_isFlat :
    IsRegular X ↔
      ∀ A B C : Set X, IsLine A → IsLine B → IsLine C →
        (A ∩ B ∩ C).Nonempty → IsFlat (lineUnion (lineUnion A B) C) := by
  constructor
  · intro hReg
    have hstep : ∀ {S B : Set X} {o : X}, IsFlat S → IsLine B → o ∈ S → o ∈ B →
        IsFlat (lineUnion S B) := by
      intro S B o hS hB hoS hoB
      by_cases hBS : B ⊆ S
      · have heq : lineUnion S B = S := Subset.antisymm
          (fun z hz => let ⟨a, ha, b, hb, hzab⟩ := mem_lineUnion.mp hz; hS a ha b (hBS hb) hzab)
          (fun z hz => mem_lineUnion.mpr ⟨z, hz, o, hoB, refl_left z o⟩)
        rw [heq]; exact hS
      · rw [not_subset] at hBS
        rcases hBS with ⟨b, hbB, hbS⟩
        rw [← hB.line_eq hoB hbB (fun h => hbS (h ▸ hoS)), ← hReg S hS o hoS b hbS]
        exact isFlat_flatHull _
    intro A B C hA hB hC ⟨o, ⟨hoA, hoB⟩, hoC⟩
    have hAB := hstep (isFlat_of_isLine hA) hB hoA hoB
    exact hstep hAB hC (mem_lineUnion.mpr ⟨o, hoA, o, hoB, refl_left o o⟩) hoC
  · intro hFlat
    rw [isRegular_iff_isKRegular_four_and_AR.1, isRegular_iff_isKRegular_four_and_AR.2]
    intro o a b u v x y z hovu haxv hbyu hxzy
    by_cases hou : o = u
    · rw [← hou] at hovu hbyu
      have hvo : v = o := (identity hovu).symm
      rw [hvo] at haxv
      exact ⟨x, y, z, o, haxv, hbyu, hxzy, refl_left o u, refl_left z o⟩
    · have hLU_self : ∀ {L : Set X}, IsFlat L → lineUnion L L = L := fun hL =>
        Subset.antisymm
          (fun w hw => let ⟨p, hp, q, hq, hwpq⟩ := mem_lineUnion.mp hw; hL p hp q hq hwpq)
          (fun w hw => mem_lineUnion.mpr ⟨w, hw, w, hw, refl_left w w⟩)
      have hLU_sing_l : ∀ {L : Set X}, IsFlat L → o ∈ L →
          lineUnion (line o o) L = L := fun hL hoL =>
        Subset.antisymm
          (fun w hw => by
            rcases mem_lineUnion.mp hw with ⟨p, hp, q, hq, hwpq⟩
            rw [line_self, mem_singleton_iff] at hp
            exact hL _ (hp.symm ▸ hoL) q hq hwpq)
          (fun w hw => mem_lineUnion.mpr ⟨o, refl_left o o, w, hw, refl_right o w⟩)
      have hLU_sing_r : ∀ {L : Set X}, IsFlat L → o ∈ L →
          lineUnion L (line o o) = L := fun hL hoL =>
        Subset.antisymm
          (fun w hw => by
            rcases mem_lineUnion.mp hw with ⟨p, hp, q, hq, hwpq⟩
            rw [line_self, mem_singleton_iff] at hq
            exact hL p hp _ (hq.symm ▸ hoL) hwpq)
          (fun w hw => mem_lineUnion.mpr ⟨w, hw, o, refl_left o o, refl_left w o⟩)
      have hS_flat : IsFlat (lineUnion (lineUnion (line o a) (line o b)) (line o u)) := by
        have hLu : IsLine (line o u) := ⟨o, u, hou, rfl⟩
        have ho_u : o ∈ line o u := refl_left o u
        by_cases hoa : o = a <;> by_cases hob : o = b
        · subst hoa; subst hob
          rw [hLU_self (by rw [line_self]; exact isFlat_singleton o),
            hLU_sing_l (isFlat_of_isLine hLu) ho_u]
          exact isFlat_of_isLine hLu
        · subst hoa
          have hLb : IsLine (line o b) := ⟨o, b, hob, rfl⟩
          have ho_b : o ∈ line o b := refl_left o b
          rw [hLU_sing_l (isFlat_of_isLine hLb) ho_b, ← hLU_self (isFlat_of_isLine hLb)]
          exact hFlat _ _ _ hLb hLb hLu ⟨o, ⟨ho_b, ho_b⟩, ho_u⟩
        · subst hob
          have hLa : IsLine (line o a) := ⟨o, a, hoa, rfl⟩
          have ho_a : o ∈ line o a := refl_left o a
          rw [hLU_sing_r (isFlat_of_isLine hLa) ho_a, ← hLU_self (isFlat_of_isLine hLa)]
          exact hFlat _ _ _ hLa hLa hLu ⟨o, ⟨ho_a, ho_a⟩, ho_u⟩
        · exact hFlat _ _ _ ⟨o, a, hoa, rfl⟩ ⟨o, b, hob, rfl⟩ hLu
            ⟨o, ⟨refl_left o a, refl_left o b⟩, ho_u⟩
      have hxS : x ∈ lineUnion (lineUnion (line o a) (line o b)) (line o u) :=
        mem_lineUnion.mpr ⟨a, mem_lineUnion.mpr ⟨a, refl_right o a,
          o, refl_left o b, refl_left a o⟩, v, hovu, haxv⟩
      have hyS : y ∈ lineUnion (lineUnion (line o a) (line o b)) (line o u) :=
        mem_lineUnion.mpr ⟨b, mem_lineUnion.mpr ⟨o, refl_left o a,
          b, refl_right o b, refl_right o b⟩,
          u, refl_right o u, hbyu⟩
      rcases mem_lineUnion.mp (hS_flat x hxS y hyS hxzy) with ⟨c, hc, w, hw, hzcw⟩
      rcases mem_lineUnion.mp hc with ⟨s, hs, t, ht, hcst⟩
      exact ⟨s, t, c, w, (symm_iff o s a).mp hs, (symm_iff o t b).mp ht, hcst, hw, hzcw⟩

/-- The first-order Axiom of 3-Proregularity from Proposition 3.1.14. -/
def Axiom3Proregular (X : Type u) [Liner X] : Prop :=
  ∀ o a b u v x y z p : X,
    L o v u → L a x u → L b y v → L o b a → L x z y → L o p u → o ≠ p → p ≠ u →
    ∃ s w : X, L o s a ∧ L o w u ∧ L s z w

/-- Proposition 3.1.14: A liner `X` is 3-proregular iff it satisfies `Axiom3Proregular`. -/
theorem isKProregular_three_iff_axiom3Proregular :
    IsKProregular X 3 ↔ Axiom3Proregular X := by
  classical
  constructor
  · intro h3Pro o a b u v x y z p hovu haxu hbyv hoba hxzy hopu hop hpu
    have hflat_oa : IsFlat (line o a) := isFlat_line o a
    by_cases hu : u ∈ line o a
    · exact ⟨z, o,
        hflat_oa _ (hflat_oa a (refl_right o a) u hu haxu) _
          (hflat_oa b hoba v (hflat_oa o (refl_left o a) u hu hovu) hbyv) hxzy,
        refl_left o u, refl_left z o⟩
    · have hcard : #({o, a} : Set X) < 3 := lt_of_le_of_lt (mk_pair_le_two o a) (by norm_num)
      have hne : line o u ≠ {o, u} := fun heq => by
        have hp : p ∈ line o u := hopu
        rw [heq] at hp
        exact hp.elim (fun h => hop h.symm) hpu
      have hEq := h3Pro ({o, a} : Set X) hcard o (subset_flatHull _ (Or.inl rfl)) u
        (by rwa [flatHull_pair]) hne
      have ho' : o ∈ flatHull (insert u ({o, a} : Set X)) :=
        subset_flatHull _ (Or.inr (Or.inl rfl))
      have ha' : a ∈ flatHull (insert u ({o, a} : Set X)) :=
        subset_flatHull _ (Or.inr (Or.inr rfl))
      have hu' : u ∈ flatHull (insert u ({o, a} : Set X)) := subset_flatHull _ (Or.inl rfl)
      have hz_hull : z ∈ flatHull (insert u ({o, a} : Set X)) :=
        isFlat_flatHull _ x (isFlat_flatHull _ a ha' u hu' haxu)
          y (isFlat_flatHull _ b (isFlat_flatHull _ o ho' a ha' hoba)
            v (isFlat_flatHull _ o ho' u hu' hovu) hbyv) hxzy
      rw [hEq, flatHull_pair] at hz_hull
      rcases mem_lineUnion.mp hz_hull with ⟨s, hs, w, hw, hzsw⟩
      exact ⟨s, w, hs, hw, hzsw⟩
  · intro hAx A hA o ho q hq hne
    by_cases hA2 : #A < 2
    · exact isKRegular_two A hA2 o ho q hq
    · push Not at hA2
      rcases exists_pair_eq_of_two_le_mk_lt_three hA2 hA with ⟨a₁, a₂, ha₁₂, rfl⟩
      have ha_ex : ∃ a ∈ flatHull ({a₁, a₂} : Set X), a ≠ o :=
        if h1 : a₁ = o then ⟨a₂, subset_flatHull _ (Or.inr rfl), fun h => ha₁₂ (h1.trans h.symm)⟩
        else ⟨a₁, subset_flatHull _ (Or.inl rfl), h1⟩
      rcases ha_ex with ⟨a, haF, hao⟩
      have hF_eq : flatHull ({a₁, a₂} : Set X) = line o a := by
        rw [flatHull_pair] at ho haF ⊢; exact (line_eq_of_mem ho haF hao.symm).symm
      have hflat_oa : IsFlat (line o a) := isFlat_line o a
      have hflat_oq : IsFlat (line o q) := isFlat_line o q
      have hΛ_flat : IsFlat (lineUnion (line o a) (line o q)) := by
        intro x hx y hy z hz
        rcases mem_lineUnion.mp hx with ⟨a', ha', u', hu', haxu⟩
        rcases mem_lineUnion.mp hy with ⟨b', hb', v', hv', hbyv⟩
        have hthird : ∀ {w : X}, line o w = line o q → ∃ p ∈ line o w, p ≠ o ∧ p ≠ w := by
          intro w hw
          rcases exists_third_point_of_line_ne_pair hne with ⟨p₀, hp₀, hp₀o, hp₀q⟩
          by_cases hwq : w = q
          · exact ⟨p₀, hw.symm ▸ hp₀, hp₀o, hwq ▸ hp₀q⟩
          · exact ⟨q, hw.symm ▸ refl_right o q, fun h => hq (h.symm ▸ ho), Ne.symm hwq⟩
        have hstep : ∀ {a₁' b₁' u₁' v₁' x₁ y₁ : X},
            a₁' ∈ line o a → b₁' ∈ line o a → u₁' ∈ line o q → v₁' ∈ line o q →
            L a₁' x₁ u₁' → L b₁' y₁ v₁' → L x₁ z y₁ → u₁' ≠ o →
            z ∈ lineUnion (line o a) (line o q) := by
          intro a₁' b₁' u₁' v₁' x₁ y₁ ha₁' hb₁' hu₁' hv₁' hax₁ hby₁ hxz₁ hu₁o
          have hou₁ : line o u₁' = line o q := line_eq_of_mem (refl_left o q) hu₁' hu₁o.symm
          rcases hthird hou₁ with ⟨p, hopu, hpo, hpu⟩
          by_cases ha₁o : a₁' = o
          · subst a₁'
            by_cases hb₁o : b₁' = o
            · subst b₁'
              exact mem_lineUnion.mpr ⟨o, refl_left o a, z,
                hflat_oq _ (hou₁ ▸ (hax₁ : x₁ ∈ line o u₁')) _
                  (hflat_oq o (refl_left o q) v₁' hv₁' hby₁) hxz₁, refl_right o z⟩
            · by_cases hv₁o : v₁' = o
              · subst v₁'
                exact mem_lineUnion.mpr ⟨y₁, hflat_oa b₁' hb₁' o (refl_left o a) hby₁,
                  x₁, hou₁ ▸ (hax₁ : x₁ ∈ line o u₁'), (symm_iff x₁ z y₁).mp hxz₁⟩
              · have hov₁ : line o v₁' = line o q :=
                  line_eq_of_mem (refl_left o q) hv₁' (Ne.symm hv₁o)
                rcases hthird hov₁ with ⟨p', hop'v, hp'o, hp'v⟩
                rcases hAx o b₁' o v₁' u₁' y₁ x₁ z p' (hov₁.symm ▸ hu₁' : u₁' ∈ line o v₁')
                  hby₁ hax₁ (refl_left o b₁') ((symm_iff x₁ z y₁).mp hxz₁)
                  hop'v hp'o.symm hp'v with ⟨s, w, hsb, hwo, hszw⟩
                exact mem_lineUnion.mpr ⟨s, hflat_oa o (refl_left o a) b₁' hb₁' hsb,
                  w, hov₁ ▸ (hwo : w ∈ line o v₁'), hszw⟩
          · have hoa₁ : line o a₁' = line o a :=
              line_eq_of_mem (refl_left o a) ha₁' (Ne.symm ha₁o)
            rcases hAx o a₁' b₁' u₁' v₁' x₁ y₁ z p (hou₁.symm ▸ hv₁' : v₁' ∈ line o u₁')
              hax₁ hby₁ (hoa₁.symm ▸ hb₁' : b₁' ∈ line o a₁')
              hxz₁ hopu hpo.symm hpu with ⟨s, w, hsa, hwo, hszw⟩
            exact mem_lineUnion.mpr ⟨s, hoa₁ ▸ (hsa : s ∈ line o a₁'),
              w, hou₁ ▸ (hwo : w ∈ line o u₁'), hszw⟩
        by_cases hu'o : u' = o
        · by_cases hv'o : v' = o
          · subst u'; subst v'
            exact mem_lineUnion.mpr ⟨z, hflat_oa _ (hflat_oa a' ha' o (refl_left o a) haxu) _
              (hflat_oa b' hb' o (refl_left o a) hbyv) hz, o, refl_left o q, refl_left z o⟩
          · exact hstep hb' ha' hv' hu' hbyv haxu ((symm_iff x z y).mp hz) hv'o
        · exact hstep ha' hb' hu' hv' haxu hbyv hz hu'o
      apply Subset.antisymm
      · rw [← flatHull_insert_flatHull, hF_eq]
        refine flatHull_minimal hΛ_flat fun z hz => ?_
        rcases hz with rfl | hzF
        · exact mem_lineUnion.mpr ⟨o, refl_left o a, z, refl_right o z, refl_right o z⟩
        · exact mem_lineUnion.mpr ⟨z, hzF, o, refl_left o q, refl_left z o⟩
      · rw [← flatHull_insert_flatHull ({a₁, a₂} : Set X) q]
        exact lineUnion_line_subset_flatHull_insert ho

/-- Exercise 3.1.15: Characterization of weak regularity. -/
theorem isWeaklyRegular_iff :
    IsWeaklyRegular X ↔
      ∀ o x y z : X, ∀ p ∈ flatHull ({o, x, z} : Set X), ∀ q ∈ flatHull ({o, y, z} : Set X),
        ∀ r ∈ line p q, ∃ s ∈ flatHull ({x, o, y} : Set X),
          r ∈ flatHull ({o, s, z} : Set X) := by
  have hswap : ∀ u v w : X, ({u, v, w} : Set X) = {u, w, v} :=
    fun u v w => congrArg (insert u) (Set.pair_comm v w)
  constructor
  · intro hW o x y z p hp q hq r hr
    set A : Set X := flatHull ({x, o, y} : Set X)
    have hoA : o ∈ A := subset_flatHull _ (Or.inr (Or.inl rfl))
    have hxA : x ∈ A := subset_flatHull _ (Or.inl rfl)
    have hyA : y ∈ A := subset_flatHull _ (Or.inr (Or.inr rfl))
    by_cases hzA : z ∈ A
    · have hpA : p ∈ A := flatHull_minimal (isFlat_flatHull _)
        (insert_subset hoA (insert_subset hxA (singleton_subset_iff.mpr hzA))) hp
      have hqA : q ∈ A := flatHull_minimal (isFlat_flatHull _)
        (insert_subset hoA (insert_subset hyA (singleton_subset_iff.mpr hzA))) hq
      exact ⟨r, isFlat_flatHull _ p hpA q hqA hr, subset_flatHull _ (Or.inr (Or.inl rfl))⟩
    · have hp' : p ∈ flatHull (insert z A) := flatHull_mono
        (insert_subset (Or.inr hoA)
          (insert_subset (Or.inr hxA) (singleton_subset_iff.mpr (Or.inl rfl)))) hp
      have hq' : q ∈ flatHull (insert z A) := flatHull_mono
        (insert_subset (Or.inr hoA)
          (insert_subset (Or.inr hyA) (singleton_subset_iff.mpr (Or.inl rfl)))) hq
      have hr' : r ∈ flatHull (insert z A) := isFlat_flatHull _ p hp' q hq' hr
      rw [hW A (isFlat_flatHull _) o hoA z hzA] at hr'
      rcases mem_iUnion₂.mp hr' with ⟨s, hs, hrs⟩
      exact ⟨s, hs, hswap o z s ▸ hrs⟩
  · intro h A hA a ha b hb
    apply Subset.antisymm
    · refine flatHull_minimal (fun p hp q hq r hr => ?_) fun u hu => ?_
      · rcases mem_iUnion₂.mp hp with ⟨x, hx, hpx⟩
        rcases mem_iUnion₂.mp hq with ⟨y, hy, hqy⟩
        rcases h a x y b p (hswap a b x ▸ hpx) q (hswap a b y ▸ hqy) r hr with ⟨s, hs, hrs⟩
        have hsA : s ∈ A := flatHull_minimal hA
          (insert_subset hx (insert_subset ha (singleton_subset_iff.mpr hy))) hs
        exact mem_iUnion₂.mpr ⟨s, hsA, hswap a s b ▸ hrs⟩
      · rcases hu with rfl | hu
        · exact mem_iUnion₂.mpr ⟨a, ha, subset_flatHull _ (Or.inr (Or.inl rfl))⟩
        · exact mem_iUnion₂.mpr ⟨u, hu, subset_flatHull _ (Or.inr (Or.inr rfl))⟩
    · intro z hz
      rcases mem_iUnion₂.mp hz with ⟨x, hx, hzx⟩
      exact flatHull_mono
        (insert_subset (Or.inr ha)
          (insert_subset (Or.inl rfl) (singleton_subset_iff.mpr (Or.inr hx)))) hzx

section Invariance31

variable {Y : Type u} [Liner Y]

/-- Exercise 3.1.16: Regularity properties are preserved by liner isomorphisms. -/
theorem regularity_invariance (e : LinerEquiv X Y) (κ : Cardinal.{u}) :
    (IsRegular X ↔ IsRegular Y) ∧
    (IsStronglyRegular X ↔ IsStronglyRegular Y) ∧
    (IsWeaklyRegular X ↔ IsWeaklyRegular Y) ∧
    (IsProregular X ↔ IsProregular Y) ∧
    (IsKRegular X κ ↔ IsKRegular Y κ) ∧
    (IsKProregular X κ ↔ IsKProregular Y κ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsRegular; simp_rw [e.forall_set, e.forall_pt]
    simp only [e.isFlat_image_iff, e.injective.mem_set_image, ← Set.image_insert_eq (f := e),
      ← image_flatHull e, ← e.image_line, ← e.image_lineUnion,
      (Set.image_injective.mpr e.injective).eq_iff]
  · unfold IsStronglyRegular; simp_rw [e.forall_set, e.forall_pt]
    simp only [e.isFlat_image_iff, Set.image_nonempty, e.injective.mem_set_image,
      ← Set.image_singleton (f := e), ← Set.image_insert_eq (f := e), ← image_flatHull e,
      ← e.image_lineUnion, (Set.image_injective.mpr e.injective).eq_iff]
  · unfold IsWeaklyRegular; simp_rw [e.forall_set, e.forall_pt]
    simp only [e.isFlat_image_iff, e.injective.mem_set_image, Set.biUnion_image,
      ← Set.image_singleton (f := e), ← Set.image_insert_eq (f := e), ← image_flatHull e,
      ← Set.image_iUnion (f := e), (Set.image_injective.mpr e.injective).eq_iff]
  · unfold IsProregular; simp_rw [e.forall_set, e.forall_pt]
    simp only [e.isFlat_image_iff, e.injective.mem_set_image, ne_eq,
      ← Set.image_singleton (f := e), ← Set.image_insert_eq (f := e), ← image_flatHull e,
      ← e.image_line, ← e.image_lineUnion, (Set.image_injective.mpr e.injective).eq_iff]
  · unfold IsKRegular; simp_rw [e.forall_set, e.forall_pt]
    simp only [Cardinal.mk_image_eq (f := e) e.injective, ← Set.image_insert_eq (f := e),
      ← image_flatHull e, e.injective.mem_set_image, ← e.image_line, ← e.image_lineUnion,
      (Set.image_injective.mpr e.injective).eq_iff]
  · unfold IsKProregular; simp_rw [e.forall_set, e.forall_pt]
    simp only [Cardinal.mk_image_eq (f := e) e.injective, ne_eq,
      ← Set.image_singleton (f := e), ← Set.image_insert_eq (f := e), ← image_flatHull e,
      e.injective.mem_set_image, ← e.image_line, ← e.image_lineUnion,
      (Set.image_injective.mpr e.injective).eq_iff]

end Invariance31

end Liner
