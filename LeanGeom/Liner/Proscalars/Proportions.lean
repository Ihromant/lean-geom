import LeanGeom.Liner.Proscalars.ProjEquiv
import LeanGeom.Liner.Playfair

/-!
# Proportions, Proscalars, Inversion, and 01-Involution (Chapter 24, §24.3–§24.4)

Formalizes proportions, proscalars, the distinguished proscalars `0, 1, ∞`,
Steiner projective spaces, inversion, and the `01`-involution
(Definitions 24.3.1, 24.3.3, 24.4.2; Corollary 24.3.2, 24.4.3; Example 24.3.4;
Propositions 24.3.5, 24.4.1, 24.4.5; Exercise 24.4.4).
-/

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-! ### §24.3. Proportions and proscalars in projective spaces -/

/-- Helper: every projective space contains a collinear triple. -/
lemma IsProjectiveSpace.exists_collinearTriple (hPS : IsProjectiveSpace X) :
    ∃ z u i : X, IsCollinearTriple z u i := by
  obtain ⟨Λ, hΛ, _, _, _, _⟩ :=
    exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hPS.three_le_rank
  obtain ⟨z, _, u, _, hzu⟩ := hΛ.exists_two_ne
  obtain ⟨i, hi, hiz, hiu⟩ := hPS.isLong_three.exists_third_point hzu
  exact ⟨z, u, i, isCollinearTriple_iff_mem_line.mpr ⟨hzu, hiz.symm, hiu.symm, hi⟩⟩

/-- Definition 24.3.1: The proportion of a line quadruple `z v u i`. -/
def proportion (z v u i : X) : Set (X × X × X × X) :=
  {q | IsProjQuad q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ ProjEquiv q.1 q.2.1 q.2.2.1 q.2.2.2 z v u i}

def IsProportion (p : Set (X × X × X × X)) : Prop :=
  ∃ z v u i : X, IsProjQuad z v u i ∧ p = proportion z v u i

def proportionSet (X : Type u) [Liner X] : Set (Set (X × X × X × X)) :=
  {p | IsProportion p}

/-- Definition 24.3.3: A proportion is a proscalar if it is represented by a
Pappian line quadruple. -/
def IsProscalar (p : Set (X × X × X × X)) : Prop :=
  ∃ z v u i : X, IsPappianQuad z v u i ∧ p = proportion z v u i

def proscalarSet (X : Type u) [Liner X] : Set (Set (X × X × X × X)) :=
  {p | IsProscalar p}

/-- Example 24.3.4: The distinguished proscalars `0`, `1`, `∞`. -/
def zeroProscalar (X : Type u) [Liner X] : Set (X × X × X × X) :=
  {q | IsProjQuad q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ q.2.1 = q.1}

def oneProscalar (X : Type u) [Liner X] : Set (X × X × X × X) :=
  {q | IsProjQuad q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ q.2.1 = q.2.2.1}

def inftyProscalar (X : Type u) [Liner X] : Set (X × X × X × X) :=
  {q | IsProjQuad q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ q.2.1 = q.2.2.2}

def finiteProscalarSet (X : Type u) [Liner X] : Set (Set (X × X × X × X)) :=
  proscalarSet X \ {inftyProscalar X}

def nonzeroFiniteProscalarSet (X : Type u) [Liner X] : Set (Set (X × X × X × X)) :=
  finiteProscalarSet X \ {zeroProscalar X}

def nonzeroFiniteProportionSet (X : Type u) [Liner X] : Set (Set (X × X × X × X)) :=
  proportionSet X \ {zeroProscalar X, inftyProscalar X}

lemma mem_proportion_self (hPS : IsProjectiveSpace X) {z v u i : X}
    (hq : IsProjQuad z v u i) : (z, v, u, i) ∈ proportion z v u i :=
  ⟨hq, ProjEquiv.refl hPS hq⟩

lemma proportion_eq_proportion_iff (hPS : IsProjectiveSpace X) {a b c d z v u i : X}
    (hq1 : IsProjQuad a b c d) (hq2 : IsProjQuad z v u i) :
    proportion a b c d = proportion z v u i ↔ ProjEquiv a b c d z v u i := by
  constructor
  · intro hEq
    have hmem : (a, b, c, d) ∈ proportion z v u i := hEq ▸ mem_proportion_self hPS hq1
    exact hmem.2
  · intro heq
    ext ⟨o, x, e, j⟩
    exact ⟨fun ⟨hq, h⟩ => ⟨hq, h.trans hq1.ne_zu heq⟩,
      fun ⟨hq, h⟩ => ⟨hq, h.trans hq2.ne_zu heq.symm⟩⟩

lemma IsProscalar.isProportion {p : Set (X × X × X × X)} (hp : IsProscalar p) :
    IsProportion p := by
  rcases hp with ⟨z, v, u, i, hPap, rfl⟩
  exact ⟨z, v, u, i, hPap.1, rfl⟩

lemma IsProportion.isProjQuad_of_mem {p : Set (X × X × X × X)} (hp : IsProportion p)
    {a b c d : X} (hmem : (a, b, c, d) ∈ p) : IsProjQuad a b c d := by
  rcases hp with ⟨z, v, u, i, _, rfl⟩
  exact hmem.1

lemma IsProportion.proportion_eq_of_mem (hPS : IsProjectiveSpace X) {p : Set (X × X × X × X)}
    (hp : IsProportion p) {a b c d : X} (hmem : (a, b, c, d) ∈ p) :
    proportion a b c d = p := by
  rcases hp with ⟨z, v, u, i, hq, rfl⟩
  exact (proportion_eq_proportion_iff hPS hmem.1 hq).mpr hmem.2

lemma IsProscalar.isPappianQuad_of_mem (hPS : IsProjectiveSpace X) {p : Set (X × X × X × X)}
    (hp : IsProscalar p) {a b c d : X} (hmem : (a, b, c, d) ∈ p) :
    IsPappianQuad a b c d := by
  rcases hp with ⟨z, v, u, i, hPap, rfl⟩
  exact hPap.of_projEquiv hPS hmem.2.symm hmem.1

/-- Corollary 24.3.2 (existence): For every collinear triple `z u i` and every
proportion `α`, there exists `v ∈ line z u` with `(z, v, u, i) ∈ α`. -/
theorem exists_mem_proportion (hPS : IsProjectiveSpace X) {z u i : X}
    (ht : IsCollinearTriple z u i) {α : Set (X × X × X × X)} (hα : IsProportion α) :
    ∃ v ∈ line z u, (z, v, u, i) ∈ α := by
  rcases hα with ⟨a, b, c, d, hq, rfl⟩
  obtain ⟨v, hv, heq⟩ := exists_projEquiv hPS hq ht
  exact ⟨v, hv, ⟨⟨ht, hv⟩, heq⟩⟩

/-- Corollary 24.3.2 (uniqueness in Pappian projective spaces). -/
theorem existsUnique_mem_proportion_of_isPappian (hPS : IsProjectiveSpace X)
    (hPap : IsPappian X) {z u i : X} (ht : IsCollinearTriple z u i)
    {α : Set (X × X × X × X)} (hα : IsProportion α) :
    ∃! v : X, v ∈ line z u ∧ (z, v, u, i) ∈ α := by
  rcases hα with ⟨a, b, c, d, hq, rfl⟩
  obtain ⟨v, ⟨hv, heq⟩, huniq⟩ := existsUnique_projEquiv_of_isPappian hPS hPap hq ht
  exact ⟨v, ⟨hv, ⟨⟨ht, hv⟩, heq⟩⟩, fun w ⟨hw, hmem⟩ => huniq w ⟨hw, hmem.2⟩⟩

lemma isPappian_iff_proscalarSet_eq_proportionSet (hPS : IsProjectiveSpace X) :
    IsPappian X ↔ proscalarSet X = proportionSet X := by
  rw [isPappian_iff_forall_isPappianQuad hPS]
  constructor
  · intro hall
    ext p
    exact ⟨fun hp => hp.isProportion, fun ⟨z, v, u, i, hq, hEq⟩ =>
      ⟨z, v, u, i, hall z v u i hq, hEq⟩⟩
  · intro hEq z v u i hq
    have hmem : proportion z v u i ∈ proscalarSet X := hEq ▸ ⟨z, v, u, i, hq, rfl⟩
    exact hmem.isPappianQuad_of_mem hPS (mem_proportion_self hPS hq)

lemma zeroProscalar_eq_proportion (hPS : IsProjectiveSpace X) {z u i : X}
    (ht : IsCollinearTriple z u i) : zeroProscalar X = proportion z z u i := by
  ext ⟨a, b, c, d⟩
  constructor
  · rintro ⟨hq, hba⟩
    change b = a at hba; subst hba
    refine ⟨hq, ?_⟩
    obtain ⟨P, hP, _, _, h1, h2, h3, _⟩ :=
      exists_lineProjectivity_collinearTriple hPS hq.1 ht
    exact ⟨P, hP, h1, h1, h2, h3⟩
  · rintro ⟨hq, ⟨P, hP, h1, h2, _, _⟩⟩
    exact ⟨hq, hP.1.2 b a z h2 h1⟩

lemma oneProscalar_eq_proportion (hPS : IsProjectiveSpace X) {z u i : X}
    (ht : IsCollinearTriple z u i) : oneProscalar X = proportion z u u i := by
  ext ⟨a, b, c, d⟩
  constructor
  · rintro ⟨hq, hbc⟩
    change b = c at hbc; subst hbc
    refine ⟨hq, ?_⟩
    obtain ⟨P, hP, _, _, h1, h2, h3, _⟩ :=
      exists_lineProjectivity_collinearTriple hPS hq.1 ht
    exact ⟨P, hP, h1, h2, h2, h3⟩
  · rintro ⟨hq, ⟨P, hP, _, h2, h3, _⟩⟩
    exact ⟨hq, hP.1.2 b c u h2 h3⟩

lemma inftyProscalar_eq_proportion (hPS : IsProjectiveSpace X) {z u i : X}
    (ht : IsCollinearTriple z u i) : inftyProscalar X = proportion z i u i := by
  ext ⟨a, b, c, d⟩
  constructor
  · rintro ⟨hq, hbd⟩
    change b = d at hbd; subst hbd
    refine ⟨hq, ?_⟩
    obtain ⟨P, hP, _, _, h1, h2, h3, _⟩ :=
      exists_lineProjectivity_collinearTriple hPS hq.1 ht
    exact ⟨P, hP, h1, h3, h2, h3⟩
  · rintro ⟨hq, ⟨P, hP, _, h2, _, h4⟩⟩
    exact ⟨hq, hP.1.2 b d i h2 h4⟩

/-- Example 24.3.4: `0`, `1`, `∞` are proscalars. -/
lemma zeroProscalar_isProscalar (hPS : IsProjectiveSpace X) :
    IsProscalar (zeroProscalar X) := by
  obtain ⟨z, u, i, ht⟩ := hPS.exists_collinearTriple
  exact ⟨z, z, u, i, isPappianQuad_of_mem_triple hPS ht (Or.inl rfl),
    zeroProscalar_eq_proportion hPS ht⟩

lemma oneProscalar_isProscalar (hPS : IsProjectiveSpace X) :
    IsProscalar (oneProscalar X) := by
  obtain ⟨z, u, i, ht⟩ := hPS.exists_collinearTriple
  exact ⟨z, u, u, i, isPappianQuad_of_mem_triple hPS ht (Or.inr (Or.inl rfl)),
    oneProscalar_eq_proportion hPS ht⟩

lemma inftyProscalar_isProscalar (hPS : IsProjectiveSpace X) :
    IsProscalar (inftyProscalar X) := by
  obtain ⟨z, u, i, ht⟩ := hPS.exists_collinearTriple
  exact ⟨z, i, u, i, isPappianQuad_of_mem_triple hPS ht (Or.inr (Or.inr rfl)),
    inftyProscalar_eq_proportion hPS ht⟩

lemma proportion_eq_zeroProscalar_iff (hPS : IsProjectiveSpace X) {z v u i : X}
    (hq : IsProjQuad z v u i) : proportion z v u i = zeroProscalar X ↔ v = z := by
  constructor
  · intro hEq
    have hmem : (z, v, u, i) ∈ zeroProscalar X := hEq ▸ mem_proportion_self hPS hq
    exact hmem.2
  · rintro rfl
    exact (zeroProscalar_eq_proportion hPS hq.1).symm

lemma proportion_eq_oneProscalar_iff (hPS : IsProjectiveSpace X) {z v u i : X}
    (hq : IsProjQuad z v u i) : proportion z v u i = oneProscalar X ↔ v = u := by
  constructor
  · intro hEq
    have hmem : (z, v, u, i) ∈ oneProscalar X := hEq ▸ mem_proportion_self hPS hq
    exact hmem.2
  · rintro rfl
    exact (oneProscalar_eq_proportion hPS hq.1).symm

lemma proportion_eq_inftyProscalar_iff (hPS : IsProjectiveSpace X) {z v u i : X}
    (hq : IsProjQuad z v u i) : proportion z v u i = inftyProscalar X ↔ v = i := by
  constructor
  · intro hEq
    have hmem : (z, v, u, i) ∈ inftyProscalar X := hEq ▸ mem_proportion_self hPS hq
    exact hmem.2
  · rintro rfl
    exact (inftyProscalar_eq_proportion hPS hq.1).symm

lemma zeroProscalar_ne_oneProscalar (hPS : IsProjectiveSpace X) :
    zeroProscalar X ≠ oneProscalar X := by
  obtain ⟨z, u, i, ht⟩ := hPS.exists_collinearTriple
  intro hEq
  have hmem : (z, z, u, i) ∈ oneProscalar X := hEq ▸ ⟨⟨ht, refl_left z u⟩, rfl⟩
  exact ht.1 hmem.2

lemma zeroProscalar_ne_inftyProscalar (hPS : IsProjectiveSpace X) :
    zeroProscalar X ≠ inftyProscalar X := by
  obtain ⟨z, u, i, ht⟩ := hPS.exists_collinearTriple
  intro hEq
  have hmem : (z, z, u, i) ∈ inftyProscalar X := hEq ▸ ⟨⟨ht, refl_left z u⟩, rfl⟩
  exact ht.2.1 hmem.2

lemma oneProscalar_ne_inftyProscalar (hPS : IsProjectiveSpace X) :
    oneProscalar X ≠ inftyProscalar X := by
  obtain ⟨z, u, i, ht⟩ := hPS.exists_collinearTriple
  intro hEq
  have hmem : (z, u, u, i) ∈ inftyProscalar X := hEq ▸ ⟨⟨ht, refl_right z u⟩, rfl⟩
  exact ht.2.2.1 hmem.2

/-- Proposition 24.3.5: In every Steiner projective space,
`proscalarSet X = proportionSet X = {0, 1, ∞}`. -/
theorem steiner_proscalarSet_eq (hPS : IsProjectiveSpace X) (hS : IsSteiner X) :
    proscalarSet X = {zeroProscalar X, oneProscalar X, inftyProscalar X} ∧
    proportionSet X = {zeroProscalar X, oneProscalar X, inftyProscalar X} := by
  have hprop : proportionSet X = {zeroProscalar X, oneProscalar X, inftyProscalar X} := by
    ext α
    constructor
    · intro hα
      obtain ⟨z, u, i, ht⟩ := hPS.exists_collinearTriple
      obtain ⟨v, hv, hmem⟩ := exists_mem_proportion hPS ht hα
      have hline : line z u = {z, u, midpoint hS z u} := line_eq_triple_midpoint hS z u
      have hi_mem : i ∈ ({z, u, midpoint hS z u} : Set X) :=
        hline ▸ (isCollinearTriple_iff_mem_line.mp ht).2.2.2
      have hi_eq : i = midpoint hS z u := by
        rcases hi_mem with hiz | hiu | him
        · exact absurd hiz.symm ht.2.1
        · exact absurd hiu.symm ht.2.2.1
        · exact him
      have hv_mem : v ∈ ({z, u, i} : Set X) := hi_eq ▸ hline ▸ hv
      have hEq : proportion z v u i = α := hα.proportion_eq_of_mem hPS hmem
      rcases hv_mem with rfl | rfl | rfl
      · exact Or.inl (hEq.symm.trans (zeroProscalar_eq_proportion hPS ht).symm)
      · exact Or.inr (Or.inl (hEq.symm.trans (oneProscalar_eq_proportion hPS ht).symm))
      · exact Or.inr (Or.inr (hEq.symm.trans (inftyProscalar_eq_proportion hPS ht).symm))
    · rintro (rfl | rfl | rfl)
      · exact (zeroProscalar_isProscalar hPS).isProportion
      · exact (oneProscalar_isProscalar hPS).isProportion
      · exact (inftyProscalar_isProscalar hPS).isProportion
  refine ⟨?_, hprop⟩
  ext α
  constructor
  · intro hα
    exact hprop ▸ hα.isProportion
  · rintro (rfl | rfl | rfl)
    · exact zeroProscalar_isProscalar hPS
    · exact oneProscalar_isProscalar hPS
    · exact inftyProscalar_isProscalar hPS

/-! ### §24.4. The inversion and 01-involution of proportions -/

/-- Proposition 24.4.1 / Definition 24.4.2: Inversion of proportions. -/
noncomputable def proportionInv (p : Set (X × X × X × X)) : Set (X × X × X × X) :=
  by
    classical
    exact if p = zeroProscalar X then inftyProscalar X
      else if p = inftyProscalar X then zeroProscalar X
      else {q | (q.1, q.2.2.1, q.2.1, q.2.2.2) ∈ p}

lemma proportionInv_zero : proportionInv (zeroProscalar X) = inftyProscalar X := by
  simp [proportionInv]

lemma proportionInv_infty (hPS : IsProjectiveSpace X) :
    proportionInv (inftyProscalar X) = zeroProscalar X := by
  simp [proportionInv, (zeroProscalar_ne_inftyProscalar hPS).symm]

/-- Proposition 24.4.1: `(proportion z v u i)⁻¹ = proportion z u v i` for `v ∉ {z, i}`. -/
theorem proportionInv_proportion (hPS : IsProjectiveSpace X) {z v u i : X}
    (hq : IsProjQuad z v u i) (hvz : v ≠ z) (hvi : v ≠ i) :
    proportionInv (proportion z v u i) = proportion z u v i := by
  have hne0 : proportion z v u i ≠ zeroProscalar X :=
    mt (proportion_eq_zeroProscalar_iff hPS hq).mp hvz
  have hneInf : proportion z v u i ≠ inftyProscalar X :=
    mt (proportion_eq_inftyProscalar_iff hPS hq).mp hvi
  simp only [proportionInv, ite_eq_right hne0, ite_eq_right hneInf]
  ext ⟨a, b, c, d⟩
  constructor
  · rintro ⟨hq', ⟨P, hP, h1, h2, h3, h4⟩⟩
    have hca : c ≠ a := fun hEq => hvz (hP.1.1 c v z h2 (hEq ▸ h1))
    have hcd : c ≠ d := fun hEq => hvi (hP.1.1 c v i h2 (hEq ▸ h4))
    exact ⟨hq'.swap_vu hca hcd, ⟨P, hP, h1, h3, h2, h4⟩⟩
  · rintro ⟨hq', ⟨P, hP, h1, h2, h3, h4⟩⟩
    have hba : b ≠ a := fun hEq => hq.ne_zu.symm (hP.1.1 b u z h2 (hEq ▸ h1))
    have hbd : b ≠ d := fun hEq => hq.ne_ui (hP.1.1 b u i h2 (hEq ▸ h4))
    exact ⟨hq'.swap_vu hba hbd, ⟨P, hP, h1, h3, h2, h4⟩⟩

lemma IsProportion.inv (hPS : IsProjectiveSpace X) {p : Set (X × X × X × X)}
    (hp : IsProportion p) : IsProportion (proportionInv p) := by
  by_cases h0 : p = zeroProscalar X
  · rw [h0, proportionInv_zero]
    exact (inftyProscalar_isProscalar hPS).isProportion
  by_cases hInf : p = inftyProscalar X
  · rw [hInf, proportionInv_infty hPS]
    exact (zeroProscalar_isProscalar hPS).isProportion
  rcases hp with ⟨z, v, u, i, hq, rfl⟩
  have hvz : v ≠ z := mt (proportion_eq_zeroProscalar_iff hPS hq).mpr h0
  have hvi : v ≠ i := mt (proportion_eq_inftyProscalar_iff hPS hq).mpr hInf
  rw [proportionInv_proportion hPS hq hvz hvi]
  exact ⟨z, u, v, i, hq.swap_vu hvz hvi, rfl⟩

/-- Corollary 24.4.3(1): Inversion is an involution on proportions. -/
theorem proportionInv_inv (hPS : IsProjectiveSpace X) {p : Set (X × X × X × X)}
    (hp : IsProportion p) : proportionInv (proportionInv p) = p := by
  by_cases h0 : p = zeroProscalar X
  · rw [h0, proportionInv_zero, proportionInv_infty hPS]
  by_cases hInf : p = inftyProscalar X
  · rw [hInf, proportionInv_infty hPS, proportionInv_zero]
  rcases hp with ⟨z, v, u, i, hq, rfl⟩
  have hvz : v ≠ z := mt (proportion_eq_zeroProscalar_iff hPS hq).mpr h0
  have hvi : v ≠ i := mt (proportion_eq_inftyProscalar_iff hPS hq).mpr hInf
  rw [proportionInv_proportion hPS hq hvz hvi,
      proportionInv_proportion hPS (hq.swap_vu hvz hvi) hq.ne_zu.symm hq.ne_ui]

/-- Corollary 24.4.3(2): The inverse of a proscalar is a proscalar. -/
theorem IsProscalar.inv (hPS : IsProjectiveSpace X) {p : Set (X × X × X × X)}
    (hp : IsProscalar p) : IsProscalar (proportionInv p) := by
  by_cases h0 : p = zeroProscalar X
  · rw [h0, proportionInv_zero]
    exact inftyProscalar_isProscalar hPS
  by_cases hInf : p = inftyProscalar X
  · rw [hInf, proportionInv_infty hPS]
    exact zeroProscalar_isProscalar hPS
  rcases hp with ⟨z, v, u, i, hPap, rfl⟩
  have hvz : v ≠ z := mt (proportion_eq_zeroProscalar_iff hPS hPap.1).mpr h0
  have hvi : v ≠ i := mt (proportion_eq_inftyProscalar_iff hPS hPap.1).mpr hInf
  rw [proportionInv_proportion hPS hPap.1 hvz hvi]
  exact ⟨z, u, v, i, hPap.swap_vu hPS hvz hvi, rfl⟩

/-- Exercise 24.4.4: Inversion preserves `nonzeroFiniteProportionSet` and
`nonzeroFiniteProscalarSet`. -/
lemma proportionInv_mem_nonzeroFiniteProportionSet_iff (hPS : IsProjectiveSpace X)
    {p : Set (X × X × X × X)} (hp : IsProportion p) :
    proportionInv p ∈ nonzeroFiniteProportionSet X ↔ p ∈ nonzeroFiniteProportionSet X := by
  constructor
  · rintro ⟨_, hne⟩
    refine ⟨hp, ?_⟩
    rintro (rfl | rfl)
    · exact hne (Or.inr proportionInv_zero)
    · exact hne (Or.inl (proportionInv_infty hPS))
  · rintro ⟨_, hne⟩
    refine ⟨hp.inv hPS, ?_⟩
    rintro (h0 | hInf)
    · have := congrArg proportionInv h0
      rw [proportionInv_inv hPS hp, proportionInv_zero] at this
      exact hne (Or.inr this)
    · have := congrArg proportionInv hInf
      rw [proportionInv_inv hPS hp, proportionInv_infty hPS] at this
      exact hne (Or.inl this)

lemma proportionInv_mem_nonzeroFiniteProscalarSet_iff (hPS : IsProjectiveSpace X)
    {p : Set (X × X × X × X)} (hp : IsProscalar p) :
    proportionInv p ∈ nonzeroFiniteProscalarSet X ↔ p ∈ nonzeroFiniteProscalarSet X := by
  have hiff := proportionInv_mem_nonzeroFiniteProportionSet_iff hPS hp.isProportion
  simp only [nonzeroFiniteProscalarSet, finiteProscalarSet, nonzeroFiniteProportionSet,
    Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, proscalarSet, proportionSet,
    Set.mem_ofPred_eq] at hiff ⊢
  constructor
  · rintro ⟨⟨_, hInf⟩, h0⟩
    have ⟨_, hne⟩ := hiff.mp ⟨hp.isProportion.inv hPS, fun h => h.elim h0 hInf⟩
    exact ⟨⟨hp, fun h => hne (Or.inr h)⟩, fun h => hne (Or.inl h)⟩
  · rintro ⟨⟨_, hInf⟩, h0⟩
    have ⟨_, hne⟩ := hiff.mpr ⟨hp.isProportion, fun h => h.elim h0 hInf⟩
    exact ⟨⟨hp.inv hPS, fun h => hne (Or.inr h)⟩, fun h => hne (Or.inl h)⟩

/-- Proposition 24.4.5: The `01`-involution `p ↦ 1 - p` on proportions. -/
def proportionSubOne (p : Set (X × X × X × X)) : Set (X × X × X × X) :=
  {q | (q.2.2.1, q.2.1, q.1, q.2.2.2) ∈ p}

/-- Proposition 24.4.5(1): `1 - proportion z v u i = proportion u v z i`. -/
theorem proportionSubOne_proportion {z v u i : X} :
    proportionSubOne (proportion z v u i) = proportion u v z i := by
  ext ⟨a, b, c, d⟩
  constructor
  · rintro ⟨hq, ⟨P, hP, h1, h2, h3, h4⟩⟩
    exact ⟨hq.swap_zu, ⟨P, hP, h3, h2, h1, h4⟩⟩
  · rintro ⟨hq, ⟨P, hP, h1, h2, h3, h4⟩⟩
    exact ⟨hq.swap_zu, ⟨P, hP, h3, h2, h1, h4⟩⟩

lemma IsProportion.subOne {p : Set (X × X × X × X)} (hp : IsProportion p) :
    IsProportion (proportionSubOne p) := by
  rcases hp with ⟨z, v, u, i, hq, rfl⟩
  rw [proportionSubOne_proportion]
  exact ⟨u, v, z, i, hq.swap_zu, rfl⟩

omit [Liner X] in
/-- Proposition 24.4.5(2): `1 - (1 - p) = p`. -/
theorem proportionSubOne_subOne (p : Set (X × X × X × X)) :
    proportionSubOne (proportionSubOne p) = p := rfl

/-- Proposition 24.4.5(3): `1 - 0 = 1`, `1 - 1 = 0`, `1 - ∞ = ∞`. -/
theorem proportionSubOne_zero : proportionSubOne (zeroProscalar X) = oneProscalar X := by
  ext ⟨a, b, c, d⟩
  exact ⟨fun ⟨hq, h⟩ => ⟨hq.swap_zu, h⟩, fun ⟨hq, h⟩ => ⟨hq.swap_zu, h⟩⟩

theorem proportionSubOne_one : proportionSubOne (oneProscalar X) = zeroProscalar X := by
  ext ⟨a, b, c, d⟩
  exact ⟨fun ⟨hq, h⟩ => ⟨hq.swap_zu, h⟩, fun ⟨hq, h⟩ => ⟨hq.swap_zu, h⟩⟩

theorem proportionSubOne_infty : proportionSubOne (inftyProscalar X) = inftyProscalar X := by
  ext ⟨a, b, c, d⟩
  exact ⟨fun ⟨hq, h⟩ => ⟨hq.swap_zu, h⟩, fun ⟨hq, h⟩ => ⟨hq.swap_zu, h⟩⟩

/-- Proposition 24.4.5(4): `1 - p` is a proscalar whenever `p` is a proscalar. -/
theorem IsProscalar.subOne (hPS : IsProjectiveSpace X) {p : Set (X × X × X × X)}
    (hp : IsProscalar p) : IsProscalar (proportionSubOne p) := by
  rcases hp with ⟨z, v, u, i, hPap, rfl⟩
  rw [proportionSubOne_proportion]
  exact ⟨u, v, z, i, hPap.swap_zu hPS, rfl⟩

end Liner
