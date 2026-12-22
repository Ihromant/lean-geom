import LeanGeom.Liner.Automorphisms.Translations
import LeanGeom.Liner.Completion

/-!
# Central and Paracentral Automorphisms of Liners (Chapter 12, §12.4)

Formalizes §12.4:
- `IsCentre`, `IsCentral` (Def 12.4.1)
- `isCentre_one` (Ex 12.4.2)
- `IsCentral.eq_one_of_two_centres`, `IsCentral.centre_unique` (Prop 12.4.3, Claims 12.4.4–12.4.5)
- `IsHomothety.isCentral`, `IsCentral.isDilation`, `IsCentral.isHomothety` (Thm 12.4.6)
- `movedLines`, `IsConcurrentFamily`, `IsParallelFamily`, `IsParaconcurrentFamily`
- `isCentral_iff_isConcurrentFamily_movedLines` (Prop 12.4.7, Claim 12.4.8)
- `IsParacentral` (Def 12.4.9)
- `isTranslation_iff_isParacentral_and_fixSet` (Thm 12.4.10)
- `LinerEquiv.restrictSubliner`, `isCentral_iff_restrict_isCentral_or_isParacentral` (Prop 12.4.11)
-/

universe u

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-! ### Central automorphisms (Def 12.4.1 – Thm 12.4.6) -/

/-- Definition 12.4.1 (1): A point `c : X` is a centre of an automorphism `A` if
`A '' line x c = line x c` for every `x : X`. -/
def IsCentre (A : LinerEquiv X X) (c : X) : Prop :=
  ∀ x : X, A '' line x c = line x c

/-- Definition 12.4.1 (2): An automorphism `A` is central if it has a centre. -/
def IsCentral (A : LinerEquiv X X) : Prop :=
  ∃ c : X, IsCentre A c

/-- Example 12.4.2: Every point is a centre of the identity automorphism. -/
theorem isCentre_one (c : X) : IsCentre (1 : LinerEquiv X X) c := fun x =>
  LinerEquiv.one_image (line x c)

theorem IsCentre.apply_self {A : LinerEquiv X X} {c : X} (hc : IsCentre A c) : A c = c := by
  have h := hc c
  rw [line_self, Set.image_singleton] at h
  exact Set.singleton_eq_singleton_iff.mp h

theorem IsCentre.inv {A : LinerEquiv X X} {c : X} (hc : IsCentre A c) : IsCentre A⁻¹ c := by
  intro x
  have h := congrArg (fun S => A.symm '' S) (hc x)
  rw [← Set.image_comp] at h
  have hid : (⇑A.symm ∘ ⇑A) '' line x c = line x c := by
    have hcomp : (⇑A.symm ∘ ⇑A) = id := funext A.symm_apply_apply
    rw [hcomp, Set.image_id]
  rw [hid] at h
  exact h.symm

/-- Claim 12.4.4: If `a, b` are distinct centres of `A`, then `A x = x` for all
`x ∉ line a b`. -/
theorem IsCentre.apply_eq_self_of_not_mem_line {A : LinerEquiv X X} {a b x : X}
    (hab : a ≠ b) (ha : IsCentre A a) (hb : IsCentre A b) (hx : x ∉ line a b) : A x = x := by
  have hxa : A x ∈ line x a := ha x ▸ ⟨x, pair_subset_line x a (Or.inl rfl), rfl⟩
  have hxb : A x ∈ line x b := hb x ▸ ⟨x, pair_subset_line x b (Or.inl rfl), rfl⟩
  by_contra hne
  have hline : line x a = line x b := by
    rw [← line_eq_of_mem (pair_subset_line x a (Or.inl rfl)) hxa (Ne.symm hne),
      line_eq_of_mem (pair_subset_line x b (Or.inl rfl)) hxb (Ne.symm hne)]
  have ha_xb : a ∈ line x b := hline ▸ pair_subset_line x a (Or.inr rfl)
  exact hx (line_comm b a ▸ mem_line_left_of_mem (line_comm x b ▸ ha_xb) hab.symm)

/-- Claim 12.4.5: In a 3-long liner, if `a, b` are distinct centres of `A`, then every
`c ∉ line a b` is also a centre of `A`. -/
theorem IsCentre.of_not_mem_line (h3 : IsLong X 3) {A : LinerEquiv X X} {a b c : X}
    (hab : a ≠ b) (ha : IsCentre A a) (hb : IsCentre A b) (hc : c ∉ line a b) : IsCentre A c := by
  intro x
  by_cases hxc : x = c
  · subst hxc
    rw [line_self, Set.image_singleton, ha.apply_eq_self_of_not_mem_line hab hb hc]
  · obtain ⟨y, hy_xc, hyx, hyc⟩ := h3.exists_third_point hxc
    have hy_not : y ∉ line a b ∨ x ∉ line a b := by
      by_contra h
      push Not at h
      have hline : line x c = line a b := by
        rw [← line_eq_of_mem (pair_subset_line x c (Or.inl rfl)) hy_xc hyx.symm]
        exact line_eq_of_mem h.2 h.1 hyx.symm
      exact hc (hline ▸ pair_subset_line x c (Or.inr rfl))
    have hc_fix : A c = c := ha.apply_eq_self_of_not_mem_line hab hb hc
    rcases hy_not with hy | hx
    · have hy_fix : A y = y := ha.apply_eq_self_of_not_mem_line hab hb hy
      rw [← line_eq_of_mem hy_xc (pair_subset_line x c (Or.inr rfl)) hyc,
        A.image_line y c, hy_fix, hc_fix]
    · have hx_fix : A x = x := ha.apply_eq_self_of_not_mem_line hab hb hx
      rw [A.image_line x c, hx_fix, hc_fix]

/-- Proposition 12.4.3 (contrapositive): In a 3-long liner of rank `≥ 3`, an automorphism
with two distinct centres is the identity. -/
theorem IsCentre.eq_one_of_two_centres (h3 : IsLong X 3)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A : LinerEquiv X X} {a b : X} (hab : a ≠ b) (ha : IsCentre A a) (hb : IsCentre A b) :
    A = 1 := by
  have hne_univ : line a b ≠ Set.univ := by
    intro h
    have h2 : rank (line a b) = 2 :=
      ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, b, hab, rfl⟩).2
    rw [h] at h2; rw [h2] at hrk; exact absurd hrk (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c : X, c ∉ line a b := by
    by_contra h; push Not at h; exact hne_univ (Set.eq_univ_iff_forall.mpr h)
  have hc_cen : IsCentre A c := ha.of_not_mem_line h3 hab hb hc
  have hca : c ≠ a := fun h => hc (h ▸ pair_subset_line a b (Or.inl rfl))
  ext x
  by_cases hx : x ∈ line a b
  · by_cases hxa : x = a
    · subst hxa; exact ha.apply_self
    · have hxca : x ∉ line c a := by
        intro hmem
        have hline : line c a = line a b := by
          rw [← line_eq_of_mem hmem (pair_subset_line c a (Or.inr rfl)) hxa]
          exact line_eq_of_mem hx (pair_subset_line a b (Or.inl rfl)) hxa
        exact hc (hline ▸ pair_subset_line c a (Or.inl rfl))
      exact hc_cen.apply_eq_self_of_not_mem_line hca ha hxca
  · exact ha.apply_eq_self_of_not_mem_line hab hb hx

/-- Proposition 12.4.3: In a 3-long liner of rank `≥ 3`, a non-identity automorphism has
at most one centre. -/
theorem IsCentral.centre_unique (h3 : IsLong X 3)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A : LinerEquiv X X} (hne : A ≠ 1) {a b : X} (ha : IsCentre A a) (hb : IsCentre A b) :
    a = b := by
  by_contra hab
  exact hne (ha.eq_one_of_two_centres h3 hrk hab hb)

/-- Theorem 12.4.6 ("if" part): Every homothety of a nonempty liner is central. -/
theorem IsHomothety.isCentral [Nonempty X] {A : LinerEquiv X X} (hA : IsHomothety A) :
    IsCentral A := by
  rcases hA.2 with rfl | ⟨c, hc, _⟩
  · exact ⟨Classical.arbitrary X, isCentre_one _⟩
  · refine ⟨c, fun x => ?_⟩
    by_cases hxc : x = c
    · subst hxc; rw [line_self, Set.image_singleton, hc]
    · have hL : IsLine (line x c) := ⟨x, c, hxc, rfl⟩
      refine (isParallel_iff_eq_of_inter_nonempty
        ((A.isFlat_image_iff _).mpr (isFlat_line x c)) (isFlat_line x c) ?_).mp (hA.1 _ hL)
      exact ⟨c, ⟨c, pair_subset_line x c (Or.inr rfl), hc⟩, pair_subset_line x c (Or.inr rfl)⟩

/-- Theorem 12.4.6 ("only if" part, dilation): Every central automorphism of a 3-ranked
hyperaffine liner is a dilation. -/
theorem IsCentral.isDilation (h3rk : IsKRanked X 3) (hHyp : IsHyperaffine X)
    {A : LinerEquiv X X} (hA : IsCentral A) : IsDilation A := by
  obtain ⟨c, hc⟩ := hA
  have hAc : A c = c := hc.apply_self
  intro L hL
  by_cases hAL : A '' L = L
  · rw [hAL]; exact isParallel_refl L
  · have hcL : c ∉ L := by
      intro hc_mem
      obtain ⟨x, hxL, hxc⟩ := hL.exists_ne c
      rw [← hL.line_eq hxL hc_mem hxc] at hAL
      exact hAL (hc x)
    have hdisj : A '' L ∩ L = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hyAL hyL
      have hy_fix : A y = y := by
        obtain ⟨y', hy'L, hy'eq⟩ := hyAL
        have hy'_yc : y' ∈ line y c := by
          have := hc.inv y
          rw [← this]
          exact ⟨y, pair_subset_line y c (Or.inl rfl), by
            change A.symm y = y'; rw [← hy'eq]; exact A.symm_apply_apply y'⟩
        by_contra hne
        have hy'y : y' ≠ y := fun h => hne (h ▸ hy'eq)
        have hL_eq : L = line y c := by
          rw [← hL.line_eq hy'L hyL hy'y]
          exact line_eq_of_mem hy'_yc (pair_subset_line y c (Or.inl rfl)) hy'y
        exact hcL (hL_eq ▸ pair_subset_line y c (Or.inr rfl))
      obtain ⟨x, hxL, hxy⟩ := hL.exists_ne y
      have hL_eq : L = line y x := (hL.line_eq hyL hxL hxy.symm).symm
      have hAx_notL : A x ∉ L := by
        intro hmem
        have hAxy : A x ≠ y := fun h => hxy (A.injective (h.trans hy_fix.symm))
        have hAL_eq : A '' L = L := by
          rw [hL_eq, A.image_line y x, hy_fix]
          exact (hL.line_eq hyL hmem hAxy.symm).trans hL_eq
        exact hAL hAL_eq
      have hAx_xc : A x ∈ line x c := hc x ▸ ⟨x, pair_subset_line x c (Or.inl rfl), rfl⟩
      have hAxx : A x ≠ x := fun h => hAx_notL (h.symm ▸ hxL)
      have hc_xAx : c ∈ line x (A x) := mem_line_right_of_mem hAx_xc hAxx.symm
      obtain ⟨z, hz_yAx, hz_disj⟩ := hHyp y x (A x) c ⟨hc_xAx, hL_eq ▸ hcL⟩
      have hz_AL : z ∈ A '' L := by
        rw [hL_eq, A.image_line y x, hy_fix]; exact hz_yAx
      have hz_zc : z ∈ A '' line z c := (hc z).symm ▸ pair_subset_line z c (Or.inl rfl)
      obtain ⟨u, huL, huz⟩ := hz_AL
      obtain ⟨v, hvzc, hvz⟩ := hz_zc
      have huv : u = v := A.injective (huz.trans hvz.symm)
      subst huv
      exact not_mem_of_inter_eq_empty hz_disj hvzc (hL_eq ▸ huL)
    obtain ⟨x, hxL, u, huL, hxu⟩ := hL.exists_two_ne
    have hL_eq : L = line x u := (hL.line_eq hxL huL hxu).symm
    have hsub : A '' L ∪ L ⊆ flatHull ({x, c, u} : Set X) := by
      have hx_fl : x ∈ flatHull ({x, c, u} : Set X) := subset_flatHull _ (by simp)
      have hc_fl : c ∈ flatHull ({x, c, u} : Set X) := subset_flatHull _ (by simp)
      have hu_fl : u ∈ flatHull ({x, c, u} : Set X) := subset_flatHull _ (by simp)
      have hAx_fl : A x ∈ flatHull ({x, c, u} : Set X) :=
        isFlat_flatHull _ x hx_fl c hc_fl (hc x ▸ ⟨x, pair_subset_line x c (Or.inl rfl), rfl⟩)
      have hAu_fl : A u ∈ flatHull ({x, c, u} : Set X) :=
        isFlat_flatHull _ u hu_fl c hc_fl (hc u ▸ ⟨u, pair_subset_line u c (Or.inl rfl), rfl⟩)
      refine Set.union_subset ?_ ?_
      · rw [hL_eq, A.image_line x u]
        exact isFlat_flatHull _ (A x) hAx_fl (A u) hAu_fl
      · rw [hL_eq]
        exact isFlat_flatHull _ x hx_fl u hu_fl
    have hrk : rank (A '' L ∪ L) ≤ 3 :=
      (rank_le_mk_of_subset_flatHull hsub).trans (mk_triple_le_three x c u)
    exact (isParallel_lines_iff h3rk ((A.isLine_image_iff L).mpr hL) hL).mpr ⟨hrk, Or.inr hdisj⟩

/-- Theorem 12.4.6 ("only if" part, homothety): Every central automorphism of a 3-ranked
hyperaffine liner of rank `≥ 3` is a homothety. -/
theorem IsCentral.isHomothety (h3rk : IsKRanked X 3) (hHyp : IsHyperaffine X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A : LinerEquiv X X} (hA : IsCentral A) : IsHomothety A := by
  have hDil : IsDilation A := hA.isDilation h3rk hHyp
  refine ⟨hDil, ?_⟩
  by_cases h1 : A = 1
  · exact Or.inl h1
  · obtain ⟨c, hc⟩ := hA
    exact Or.inr ⟨c, hc.apply_self, fun y hy =>
      hDil.fixSet_subsingleton_of_ne_one hrk h1 hy hc.apply_self⟩

/-! ### Concurrent, parallel, and paracentral automorphisms (Prop 12.4.7 – Thm 12.4.10) -/

/-- The family of lines `line x (A x)` for all non-fixed points `x` of `A`. -/
def movedLines (A : LinerEquiv X X) : Set (Set X) :=
  {L : Set X | ∃ x : X, A x ≠ x ∧ L = line x (A x)}

/-- A family of lines is concurrent if all its lines pass through a common point. -/
def IsConcurrentFamily (ℱ : Set (Set X)) : Prop :=
  ∃ c : X, ∀ L ∈ ℱ, c ∈ L

/-- A family of lines is parallel if any two of its lines are parallel. -/
def IsParallelFamily (ℱ : Set (Set X)) : Prop :=
  ∀ L ∈ ℱ, ∀ Λ ∈ ℱ, IsParallel L Λ

/-- A family of lines is paraconcurrent if it is parallel or concurrent. -/
def IsParaconcurrentFamily (ℱ : Set (Set X)) : Prop :=
  IsParallelFamily ℱ ∨ IsConcurrentFamily ℱ

/-- Claim 12.4.8: In a 3-long liner of rank `≥ 3`, if `c` lies on every line in
`movedLines A`, then `A c = c`. -/
theorem apply_eq_self_of_mem_movedLines (h3 : IsLong X 3)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A : LinerEquiv X X} {c : X} (hc : ∀ L ∈ movedLines A, c ∈ L) : A c = c := by
  by_contra hne
  have hne_univ : line c (A c) ≠ Set.univ := by
    intro h
    have h2 : rank (line c (A c)) = 2 :=
      ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨c, A c, Ne.symm hne, rfl⟩).2
    rw [h] at h2; rw [h2] at hrk; exact absurd hrk (by norm_num)
  obtain ⟨a, ha⟩ : ∃ a : X, a ∉ line c (A c) := by
    by_contra h; push Not at h; exact hne_univ (Set.eq_univ_iff_forall.mpr h)
  have hex_b : ∃ b : X, b ∉ line c (A c) ∧ A b ≠ b := by
    by_cases hAa : A a = a
    · have hac : a ≠ c := fun h => ha (h ▸ pair_subset_line c (A c) (Or.inl rfl))
      obtain ⟨b, hb_ac, hba, hbc⟩ := h3.exists_third_point hac
      refine ⟨b, ?_, ?_⟩
      · intro hb_cc'
        have hline : line a c = line c (A c) := by
          rw [← line_eq_of_mem hb_ac (pair_subset_line a c (Or.inr rfl)) hbc]
          exact line_eq_of_mem hb_cc' (pair_subset_line c (A c) (Or.inl rfl)) hbc
        exact ha (hline ▸ pair_subset_line a c (Or.inl rfl))
      · intro hAb
        have hAb_mem : b ∈ line a (A c) := by
          rw [← hAb, ← hAa, ← A.image_line a c]
          exact ⟨b, hb_ac, rfl⟩
        have hline : line a c = line a (A c) := by
          rw [← line_eq_of_mem (pair_subset_line a c (Or.inl rfl)) hb_ac hba.symm]
          exact line_eq_of_mem (pair_subset_line a (A c) (Or.inl rfl)) hAb_mem hba.symm
        have hAc_ac : A c ∈ line a c := hline ▸ pair_subset_line a (A c) (Or.inr rfl)
        exact ha (line_eq_of_mem (pair_subset_line a c (Or.inr rfl)) hAc_ac (Ne.symm hne) ▸
          pair_subset_line a c (Or.inl rfl))
    · exact ⟨a, ha, hAa⟩
  obtain ⟨b, hb_not, hAb⟩ := hex_b
  have hAAc : A (A c) ≠ A c := fun h => hne (A.injective h)
  have hAAb : A (A b) ≠ A b := fun h => hAb (A.injective h)
  have hc_c'c'' : c ∈ line (A c) (A (A c)) := hc _ ⟨A c, hAAc, rfl⟩
  have hc_b'b'' : c ∈ line (A b) (A (A b)) := hc _ ⟨A b, hAAb, rfl⟩
  have hc_bb' : c ∈ line b (A b) := hc _ ⟨b, hAb, rfl⟩
  rw [← A.image_line c (A c)] at hc_c'c''
  rw [← A.image_line b (A b)] at hc_b'b''
  obtain ⟨u, hu_cc', hu_eq⟩ := hc_c'c''
  obtain ⟨v, hv_bb', hv_eq⟩ := hc_b'b''
  have huv : u = v := A.injective (hu_eq.trans hv_eq.symm)
  subst huv
  have hu_c : u = c := by
    by_contra huc
    have hline : line c (A c) = line b (A b) := by
      rw [← line_eq_of_mem hu_cc' (pair_subset_line c (A c) (Or.inl rfl)) huc]
      exact line_eq_of_mem hv_bb' hc_bb' huc
    exact hb_not (hline ▸ pair_subset_line b (A b) (Or.inl rfl))
  exact hne (hu_c ▸ hu_eq)

/-- Proposition 12.4.7: In a 3-long liner of rank `≥ 3`, an automorphism `A` is central
if and only if `movedLines A` is concurrent. -/
theorem isCentral_iff_isConcurrentFamily_movedLines (h3 : IsLong X 3)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) (A : LinerEquiv X X) :
    IsCentral A ↔ IsConcurrentFamily (movedLines A) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro L ⟨x, hAx, rfl⟩
    have hAx_xc : A x ∈ line x c := hc x ▸ ⟨x, pair_subset_line x c (Or.inl rfl), rfl⟩
    exact mem_line_right_of_mem hAx_xc hAx.symm
  · rintro ⟨c, hc⟩
    have hAc : A c = c := apply_eq_self_of_mem_movedLines h3 hrk hc
    refine ⟨c, fun x => ?_⟩
    by_cases hAx : A x = x
    · rw [A.image_line x c, hAx, hAc]
    · have hc_xAx : c ∈ line x (A x) := hc _ ⟨x, hAx, rfl⟩
      have hxc : x ≠ c := fun h => hAx (h ▸ hAc)
      have hAxc : A x ≠ c := fun h => hxc (A.injective (h.trans hAc.symm))
      rw [A.image_line x c, hAc,
        line_eq_of_mem (pair_subset_line x (A x) (Or.inr rfl)) hc_xAx hAxc,
        line_eq_of_mem (pair_subset_line x (A x) (Or.inl rfl)) hc_xAx hxc]

/-- Definition 12.4.9: An automorphism `A` is paracentral if `movedLines A` is a parallel
family. -/
def IsParacentral (A : LinerEquiv X X) : Prop :=
  IsParallelFamily (movedLines A)

/-- Theorem 12.4.10: An automorphism `A` of a 3-ranked liner `X` is a translation if and
only if `A` is paracentral and `fixSet A = ∅ ∨ fixSet A = Set.univ`. -/
theorem isTranslation_iff_isParacentral_and_fixSet (h3rk : IsKRanked X 3) (A : LinerEquiv X X) :
    IsTranslation A ↔ IsParacentral A ∧ (fixSet A = ∅ ∨ fixSet A = Set.univ) := by
  constructor
  · intro hT
    refine ⟨?_, ?_⟩
    · intro L hL Λ hΛ
      obtain ⟨x, hx, rfl⟩ := hL
      obtain ⟨y, _, rfl⟩ := hΛ
      have hAne : A ≠ 1 := fun h => hx (by rw [h]; rfl)
      exact hT.orbitLines_isParallel h3rk hAne (line_mem_orbitLines A x) (line_mem_orbitLines A y)
    · rcases hT.2 with rfl | hfix
      · right; ext x; exact ⟨fun _ => trivial, fun _ => rfl⟩
      · left; exact hfix
  · rintro ⟨hPara, hfix | huniv⟩
    · refine ⟨fun L hL => ?_, Or.inr hfix⟩
      have hne_all : ∀ x : X, A x ≠ x := fun x hx => by
        have : x ∈ (∅ : Set X) := hfix ▸ hx; exact this
      by_cases hAL : A '' L = L
      · rw [hAL]; exact isParallel_refl L
      · obtain ⟨x, hxL, y, hyL, hxy⟩ := hL.exists_two_ne
        have hL_eq : L = line x y := (hL.line_eq hxL hyL hxy).symm
        have hpar_xy : IsParallel (line x (A x)) (line y (A y)) :=
          hPara _ ⟨x, hne_all x, rfl⟩ _ ⟨y, hne_all y, rfl⟩
        have hLx : IsLine (line x (A x)) := ⟨x, A x, (hne_all x).symm, rfl⟩
        have hLy : IsLine (line y (A y)) := ⟨y, A y, (hne_all y).symm, rfl⟩
        have hcop : rank (line x (A x) ∪ line y (A y)) ≤ 3 :=
          ((isParallel_lines_iff h3rk hLx hLy).mp hpar_xy).1
        have hsub : A '' L ∪ L ⊆ flatHull (line x (A x) ∪ line y (A y)) := by
          have hx_fl : x ∈ flatHull (line x (A x) ∪ line y (A y)) :=
            subset_flatHull _ (Or.inl (pair_subset_line _ _ (Or.inl rfl)))
          have hAx_fl : A x ∈ flatHull (line x (A x) ∪ line y (A y)) :=
            subset_flatHull _ (Or.inl (pair_subset_line _ _ (Or.inr rfl)))
          have hy_fl : y ∈ flatHull (line x (A x) ∪ line y (A y)) :=
            subset_flatHull _ (Or.inr (pair_subset_line _ _ (Or.inl rfl)))
          have hAy_fl : A y ∈ flatHull (line x (A x) ∪ line y (A y)) :=
            subset_flatHull _ (Or.inr (pair_subset_line _ _ (Or.inr rfl)))
          refine Set.union_subset ?_ ?_
          · rw [hL_eq, A.image_line x y]; exact isFlat_flatHull _ _ hAx_fl _ hAy_fl
          · rw [hL_eq]; exact isFlat_flatHull _ _ hx_fl _ hy_fl
        have hrk_le : rank (A '' L ∪ L) ≤ 3 :=
          (rank_mono hsub).trans (by rw [rank_flatHull]; exact hcop)
        have hdisj : A '' L ∩ L = ∅ := by
          ext z'
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hz'AL hz'L
          obtain ⟨z, hzL, rfl⟩ := hz'AL
          have hL_zz' : L = line z (A z) := (hL.line_eq hzL hz'L (hne_all z).symm).symm
          have hpar_Lx : IsParallel L (line x (A x)) :=
            hL_zz' ▸ hPara _ ⟨z, hne_all z, rfl⟩ _ ⟨x, hne_all x, rfl⟩
          have hL_eq_x : L = line x (A x) :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL) (isFlat_line _ _)
              ⟨x, hxL, pair_subset_line _ _ (Or.inl rfl)⟩).mp hpar_Lx
          have hpar_Ly : IsParallel L (line y (A y)) :=
            hL_zz' ▸ hPara _ ⟨z, hne_all z, rfl⟩ _ ⟨y, hne_all y, rfl⟩
          have hL_eq_y : L = line y (A y) :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL) (isFlat_line _ _)
              ⟨y, hyL, pair_subset_line _ _ (Or.inl rfl)⟩).mp hpar_Ly
          have hAx_L : A x ∈ L := hL_eq_x ▸ pair_subset_line _ _ (Or.inr rfl)
          have hAy_L : A y ∈ L := hL_eq_y ▸ pair_subset_line _ _ (Or.inr rfl)
          exact hAL (by
            rw [hL_eq, A.image_line x y]
            exact (hL.line_eq hAx_L hAy_L (fun h => hxy (A.injective h))).trans hL_eq)
        exact (isParallel_lines_iff h3rk ((A.isLine_image_iff L).mpr hL) hL).mpr
          ⟨hrk_le, Or.inr hdisj⟩
    · have h1 : A = 1 := LinerEquiv.ext fun x => by
        have hx : x ∈ fixSet A := huniv ▸ Set.mem_univ x
        exact hx
      rw [h1]; exact isTranslation_one

/-! ### Restriction to a projective completion (Prop 12.4.11) -/

/-- Restrict an automorphism `A` of `Y` preserving a subset `S ⊆ Y` to an automorphism of
the subliner `S`. -/
def LinerEquiv.restrictSubliner {Y : Type u} [Liner Y] (A : LinerEquiv Y Y)
    (S : Set Y) (hAS : A '' S = S) : LinerEquiv S S where
  toEquiv :=
    { toFun := fun x => ⟨A x.1, by
        have h : A x.1 ∈ A '' S := ⟨x.1, x.2, rfl⟩
        rwa [hAS] at h⟩
      invFun := fun x => ⟨A.symm x.1, by
        have hx : x.1 ∈ A '' S := hAS.symm ▸ x.2
        obtain ⟨y, hyS, hy⟩ := hx
        rw [← hy]
        have h : A.symm.toFun (A.toFun y) = y := A.symm_apply_apply y
        rwa [h]⟩
      left_inv := fun x => Subtype.ext (A.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (A.apply_symm_apply x.1) }
  map_L_iff := A.map_L_iff

/-- Shared helper for Prop 12.4.11: if `Y` is a projective completion of `S`, `A` preserves
`S`, `A c = c`, and `A '' line x c = line x c` for all `x ∈ S`, then `c` is a centre of `A`. -/
private theorem isCentre_of_forall_mem_subliner {Y : Type u} [Liner Y] {S : Set Y}
    (hPC : IsProjectiveCompletion S) {A : LinerEquiv Y Y}
    {c : Y} (hAc : A c = c) (hS : ∀ x ∈ S, A '' line x c = line x c) : IsCentre A c := by
  have hProj : IsProjective Y := hPC.2.1
  have hSR : IsStronglyRegular Y := isStronglyRegular_of_isProjective hProj
  have hRk : IsRanked Y := (isRanked_and_hasExchange_of_isProjective hProj).1
  have h3Y : IsLong Y 3 := hPC.1.1
  intro y
  by_cases hyc : y = c
  · subst hyc; rw [line_self, Set.image_singleton, hAc]
  by_cases hyS : y ∈ S
  · exact hS y hyS
  · obtain ⟨o, ho_not, hoc_not⟩ :=
      exists_not_mem_two_proper_flats h3Y (isFlat_flatHull _) (isFlat_singleton c)
        hPC.1.2 (fun h => hyc (Set.mem_singleton_iff.mp (h ▸ Set.mem_univ y)))
    have hoc : o ≠ c := fun h => hoc_not h
    have hoS : o ∈ S := by
      by_contra h
      exact ho_not (subset_flatHull _ ⟨Set.mem_univ o, h⟩)
    by_cases ho_yc : o ∈ line y c
    · have hline : line y c = line o c :=
        (line_eq_of_mem ho_yc (pair_subset_line y c (Or.inr rfl)) hoc).symm
      rw [hline]; exact hS o hoS
    · have hoy : o ≠ y := fun h => ho_yc (h ▸ pair_subset_line y c (Or.inl rfl))
      have hoy_sub : ∀ x ∈ line o y, x ≠ y → x ∈ S := by
        intro x hx hxy
        by_contra hxS
        have hy_h : y ∈ flatHull (Set.univ \ S) := subset_flatHull _ ⟨Set.mem_univ y, hyS⟩
        have hx_h : x ∈ flatHull (Set.univ \ S) := subset_flatHull _ ⟨Set.mem_univ x, hxS⟩
        have ho_xy : o ∈ line x y := mem_line_left_of_mem' hx hxy
        exact ho_not (isFlat_flatHull _ x hx_h y hy_h ho_xy)
      obtain ⟨z, hz_oy, hzo, hzy⟩ := h3Y.exists_third_point hoy
      have hzS : z ∈ S := hoy_sub z hz_oy hzy
      have hL_yc : IsLine (line y c) := ⟨y, c, hyc, rfl⟩
      let P : Set Y := flatHull (insert o (line y c))
      have hP : IsPlane P := isPlane_flatHull_insert hL_yc ho_yc
      have hP_eq : P = flatHull (insert c (line o y)) := by
        have hc_not_oy : c ∉ line o y := fun hmem => ho_yc (mem_line_left_of_mem hmem hyc)
        have hP2 : IsPlane (flatHull (insert c (line o y))) :=
          isPlane_flatHull_insert ⟨o, y, hoy, rfl⟩ hc_not_oy
        refine hRk P (flatHull (insert c (line o y))) hP.1 hP2.1 ?_ (hP.2.trans hP2.2.symm)
          (by rw [hP.2]; exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 3))
        refine flatHull_minimal hP2.1 (Set.insert_subset
          (subset_flatHull _ (Or.inr (pair_subset_line o y (Or.inl rfl)))) ?_)
        exact isFlat_flatHull _ y (subset_flatHull _ (Or.inr (pair_subset_line o y (Or.inr rfl))))
          c (subset_flatHull _ (Or.inl rfl))
      have hP_union : P = ⋃ x ∈ line o y, line x c := by
        rw [hP_eq, hSR (line o y) (isFlat_line o y) ⟨o, pair_subset_line o y (Or.inl rfl)⟩ c
          (fun hmem => ho_yc (mem_line_left_of_mem hmem hyc))]
        ext p; simp only [mem_lineUnion, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨x, hx, _, rfl, hp⟩; exact ⟨x, hx, hp⟩
        · rintro ⟨x, hx, hp⟩; exact ⟨x, hx, c, rfl, hp⟩
      have hP_ozc : P = flatHull ({o, z, c} : Set Y) := by
        have h3rkY : IsKRanked Y 3 := hRk.isKRanked 3
        have hc_not_oz : c ∉ line o z := by
          rw [line_eq_of_mem (pair_subset_line o y (Or.inl rfl)) hz_oy hzo.symm]
          exact fun hmem => ho_yc (mem_line_left_of_mem hmem hyc)
        exact plane_eq_flatHull_triple h3rkY hP (subset_flatHull _ (Or.inl rfl))
          (hP_eq ▸ subset_flatHull _ (Or.inr hz_oy)) hzo.symm
          (subset_flatHull _ (Or.inr (pair_subset_line y c (Or.inr rfl)))) hc_not_oz
      have hAP : A '' P = P := by
        have hAP_plane : IsPlane (A '' P) := (A.isPlane_image_iff P).mpr hP
        refine hRk (A '' P) P hAP_plane.1 hP.1 ?_ (hAP_plane.2.trans hP.2.symm)
          (by rw [hAP_plane.2]; exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 3))
        conv_lhs => rw [hP_ozc, image_flatHull]
        refine flatHull_minimal hP.1 ?_
        rintro _ ⟨p, hp, rfl⟩
        have hAo : A o ∈ line o c := hS o hoS ▸ ⟨o, pair_subset_line o c (Or.inl rfl), rfl⟩
        have hAz : A z ∈ line z c := hS z hzS ▸ ⟨z, pair_subset_line z c (Or.inl rfl), rfl⟩
        rcases hp with rfl | rfl | rfl
        · exact hP_union ▸ Set.mem_biUnion (pair_subset_line p y (Or.inl rfl)) hAo
        · exact hP_union ▸ Set.mem_biUnion hz_oy hAz
        · rw [hAc]; exact subset_flatHull _ (Or.inr (pair_subset_line y p (Or.inr rfl)))
      have hlines_disj : ∀ x ∈ line o y, x ≠ y → line x c ∩ line y c = {c} := by
        intro x hx hxy
        ext p; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hp1, hp2⟩ => ?_, fun h => by
          rw [h]
          exact ⟨pair_subset_line x c (Or.inr rfl), pair_subset_line y c (Or.inr rfl)⟩⟩
        by_contra hpc
        have hline : line x c = line y c := by
          rw [← line_eq_of_mem hp1 (pair_subset_line x c (Or.inr rfl)) hpc]
          exact line_eq_of_mem hp2 (pair_subset_line y c (Or.inr rfl)) hpc
        have hx_yc : x ∈ line y c := hline ▸ pair_subset_line x c (Or.inl rfl)
        have hline2 : line o y = line y c := by
          rw [← line_eq_of_mem hx (pair_subset_line o y (Or.inr rfl)) hxy]
          exact line_eq_of_mem hx_yc (pair_subset_line y c (Or.inl rfl)) hxy
        exact ho_yc (hline2 ▸ pair_subset_line o y (Or.inl rfl))
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        have hqP : q ∈ P := subset_flatHull _ (Or.inr hq)
        have hAqP : A q ∈ P := hAP ▸ ⟨q, hqP, rfl⟩
        rw [hP_union] at hAqP
        obtain ⟨x, hx_oy, hAq_xc⟩ := Set.mem_iUnion₂.mp hAqP
        by_cases hxy : x = y
        · exact hxy ▸ hAq_xc
        · have hxS : x ∈ S := hoy_sub x hx_oy hxy
          have hq_xc : q ∈ line x c := by
            have := hS x hxS
            rw [← this] at hAq_xc
            obtain ⟨r, hr, hreq⟩ := hAq_xc
            exact A.injective hreq ▸ hr
          have hqc : q = c := Set.mem_singleton_iff.mp (hlines_disj x hx_oy hxy ▸ ⟨hq_xc, hq⟩)
          rw [hqc, hAc]; exact pair_subset_line y c (Or.inr rfl)
      · intro hp
        have hpP : p ∈ P := subset_flatHull _ (Or.inr hp)
        have hAinv_p : A.symm p ∈ P := by
          have : p ∈ A '' P := hAP.symm ▸ hpP
          obtain ⟨q, hqP, rfl⟩ := this
          have h : A.symm.toFun (A.toFun q) = q := A.symm_apply_apply q
          rwa [h]
        rw [hP_union] at hAinv_p
        obtain ⟨x, hx_oy, hq_xc⟩ := Set.mem_iUnion₂.mp hAinv_p
        by_cases hxy : x = y
        · exact ⟨A.symm p, hxy ▸ hq_xc, A.apply_symm_apply p⟩
        · have hxS : x ∈ S := hoy_sub x hx_oy hxy
          have hp_xc : p ∈ line x c := hS x hxS ▸ ⟨A.symm p, hq_xc, A.apply_symm_apply p⟩
          have hpc : p = c := Set.mem_singleton_iff.mp (hlines_disj x hx_oy hxy ▸ ⟨hp_xc, hp⟩)
          exact ⟨c, pair_subset_line y c (Or.inr rfl), hAc.trans hpc.symm⟩

/-- Proposition 12.4.11: Let `Y` be a projective completion of a 3-long 3-ranked liner `S`
of rank `≥ 3`, and let `A` be an automorphism of `Y` with `A '' S = S`. Then `A` is central
if and only if `A.restrictSubliner S hAS` is central or paracentral. -/
theorem isCentral_iff_restrict_isCentral_or_isParacentral {Y : Type u} [Liner Y] {S : Set Y}
    (hPC : IsProjectiveCompletion S) (hFlat : IsFlat (Set.univ \ S))
    (h3S : IsLong S 3) (h3rkS : IsKRanked S 3)
    (hrkS : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set S))
    {A : LinerEquiv Y Y} (hAS : A '' S = S) :
    IsCentral A ↔
      IsCentral (A.restrictSubliner S hAS) ∨ IsParacentral (A.restrictSubliner S hAS) := by
  let R : LinerEquiv S S := A.restrictSubliner S hAS
  have hProj : IsProjective Y := hPC.2.1
  have hNorm : IsNormalCompletion S := isNormalCompletion_of_isLong_three hPC h3S
  constructor
  · rintro ⟨c, hc⟩
    by_cases hcS : c ∈ S
    · left
      refine ⟨⟨c, hcS⟩, fun x => ?_⟩
      ext z
      simp only [Set.mem_image, line_subliner_eq_preimage, Set.mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hc x.1 ▸ ⟨w.1, hw, rfl⟩
      · intro hz
        have hz' : z.1 ∈ A '' line x.1 c := (hc x.1).symm ▸ hz
        obtain ⟨w, hw, hweq⟩ := hz'
        have hwS : w ∈ S := by
          have : A w ∈ A '' S := hAS.symm ▸ (hweq.symm ▸ z.2)
          obtain ⟨u, huS, hu⟩ := this
          exact A.injective hu ▸ huS
        exact ⟨⟨w, hwS⟩, hw, Subtype.ext hweq⟩
    · right
      intro L₁ hL₁ L₂ hL₂
      obtain ⟨x, hx, rfl⟩ := hL₁
      obtain ⟨y, hy, rfl⟩ := hL₂
      have hAx_ne : A x.1 ≠ x.1 := fun h => hx (Subtype.ext h)
      have hAy_ne : A y.1 ≠ y.1 := fun h => hy (Subtype.ext h)
      have hAx_xc : A x.1 ∈ line x.1 c := hc x.1 ▸ ⟨x.1, pair_subset_line _ _ (Or.inl rfl), rfl⟩
      have hAy_yc : A y.1 ∈ line y.1 c := hc y.1 ▸ ⟨y.1, pair_subset_line _ _ (Or.inl rfl), rfl⟩
      have hline_x : line x.1 (A x.1) = line x.1 c :=
        line_eq_of_mem (pair_subset_line _ _ (Or.inl rfl)) hAx_xc hAx_ne.symm
      have hline_y : line y.1 (A y.1) = line y.1 c :=
        line_eq_of_mem (pair_subset_line _ _ (Or.inl rfl)) hAy_yc hAy_ne.symm
      by_cases hxy : line x.1 c = line y.1 c
      · have heq : line x (R x) = line y (R y) := by
          rw [line_subliner_eq_preimage, line_subliner_eq_preimage]
          change Subtype.val ⁻¹' line x.1 (A x.1) = Subtype.val ⁻¹' line y.1 (A y.1)
          rw [hline_x, hline_y, hxy]
        rw [heq]; exact isParallel_refl _
      · have hdisj : line x (R x) ∩ line y (R y) = ∅ := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and,
            line_subliner_eq_preimage, Set.mem_preimage]
          intro hz1 hz2
          change z.1 ∈ line x.1 (A x.1) at hz1
          change z.1 ∈ line y.1 (A y.1) at hz2
          rw [hline_x] at hz1; rw [hline_y] at hz2
          have hzc : z.1 ≠ c := fun h => hcS (h ▸ z.2)
          have : line x.1 c = line y.1 c := by
            rw [← line_eq_of_mem hz1 (pair_subset_line x.1 c (Or.inr rfl)) hzc]
            exact line_eq_of_mem hz2 (pair_subset_line y.1 c (Or.inr rfl)) hzc
          exact hxy this
        have hLx : IsLine (line x (R x)) := ⟨x, R x, hx.symm, rfl⟩
        have hLy : IsLine (line y (R y)) := ⟨y, R y, hy.symm, rfl⟩
        have hP_Y : IsPlane (flatHull (insert y.1 (line x.1 c))) := by
          have hy_not : y.1 ∉ line x.1 c := fun hmem =>
            hxy (line_eq_of_mem hmem (pair_subset_line x.1 c (Or.inr rfl))
              (fun h => hcS (h ▸ y.2))).symm
          exact isPlane_flatHull_insert ⟨x.1, c, fun h => hcS (h ▸ x.2), rfl⟩ hy_not
        have hP_not : ¬ flatHull (insert y.1 (line x.1 c)) ⊆ flatHull (Set.univ \ S) := by
          intro hsub
          rw [flatHull_eq_self hFlat] at hsub
          exact (hsub (subset_flatHull _ (Or.inr (pair_subset_line x.1 c (Or.inl rfl))))).2 x.2
        have hP_S : IsPlane ((Subtype.val : S → Y) ⁻¹' flatHull (insert y.1 (line x.1 c))) :=
          hNorm.2 _ hP_Y hP_not
        have hsub_P : line x (R x) ∪ line y (R y) ⊆
            (Subtype.val : S → Y) ⁻¹' flatHull (insert y.1 (line x.1 c)) := by
          refine Set.union_subset ?_ ?_
          · intro z hz
            rw [line_subliner_eq_preimage] at hz
            change z.1 ∈ line x.1 (A x.1) at hz
            rw [hline_x] at hz
            exact subset_flatHull _ (Or.inr hz)
          · intro z hz
            rw [line_subliner_eq_preimage] at hz
            change z.1 ∈ line y.1 (A y.1) at hz
            rw [hline_y] at hz
            exact isFlat_flatHull _ y.1 (subset_flatHull _ (Or.inl rfl))
              c (subset_flatHull _ (Or.inr (pair_subset_line x.1 c (Or.inr rfl)))) hz
        have hrk_le : rank (line x (R x) ∪ line y (R y)) ≤ 3 :=
          (rank_mono hsub_P).trans hP_S.2.le
        exact (isParallel_lines_iff h3rkS hLx hLy).mpr ⟨hrk_le, Or.inr hdisj⟩
  · rintro (⟨c, hc⟩ | hPara)
    · refine ⟨c.1, isCentre_of_forall_mem_subliner hPC ?_ ?_⟩
      · exact congrArg Subtype.val hc.apply_self
      · intro x hxS
        have hRx := hc ⟨x, hxS⟩
        by_cases hxc : x = c.1
        · subst hxc
          rw [line_self, Set.image_singleton]
          exact congrArg (fun p : Y => ({p} : Set Y)) (congrArg Subtype.val hc.apply_self)
        · have hL_S : IsLine (line (⟨x, hxS⟩ : S) c) :=
            ⟨⟨x, hxS⟩, c, fun h => hxc (congrArg Subtype.val h), rfl⟩
          have hAx_S : A x ∈ line x c.1 := by
            have : R ⟨x, hxS⟩ ∈ line (⟨x, hxS⟩ : S) c :=
              hRx ▸ ⟨⟨x, hxS⟩, pair_subset_line _ _ (Or.inl rfl), rfl⟩
            exact this
          have hAc : A c.1 = c.1 := congrArg Subtype.val hc.apply_self
          have hAxc : A x ≠ c.1 := fun h => hxc (A.injective (h.trans hAc.symm))
          rw [A.image_line x c.1, hAc]
          exact line_eq_of_mem hAx_S (pair_subset_line x c.1 (Or.inr rfl)) hAxc
    · by_cases hCen : IsCentral R
      · obtain ⟨c, hc⟩ := hCen
        refine ⟨c.1, isCentre_of_forall_mem_subliner hPC
          (congrArg Subtype.val hc.apply_self) ?_⟩
        intro x hxS
        have hRx := hc ⟨x, hxS⟩
        by_cases hxc : x = c.1
        · subst hxc
          rw [line_self, Set.image_singleton]
          exact congrArg (fun p : Y => ({p} : Set Y)) (congrArg Subtype.val hc.apply_self)
        · have hAx_S : A x ∈ line x c.1 := by
            have : R ⟨x, hxS⟩ ∈ line (⟨x, hxS⟩ : S) c :=
              hRx ▸ ⟨⟨x, hxS⟩, pair_subset_line _ _ (Or.inl rfl), rfl⟩
            exact this
          have hAc : A c.1 = c.1 := congrArg Subtype.val hc.apply_self
          have hAxc : A x ≠ c.1 := fun h => hxc (A.injective (h.trans hAc.symm))
          rw [A.image_line x c.1, hAc]
          exact line_eq_of_mem hAx_S (pair_subset_line x c.1 (Or.inr rfl)) hAxc
      · have hRne1 : R ≠ 1 := fun h => hCen ⟨by
          have hne : Nonempty S := by
            by_contra he; rw [not_nonempty_iff] at he
            rw [Set.eq_empty_of_isEmpty (Set.univ : Set S), rank_empty] at hrkS
            exact absurd hrkS (by norm_num)
          exact Classical.arbitrary S, h ▸ isCentre_one _⟩
        obtain ⟨a, ha_ne⟩ : ∃ a : S, R a ≠ a := by
          by_contra hall; push Not at hall
          exact hRne1 (LinerEquiv.ext hall)
        obtain ⟨b, hb_not, hb_ne⟩ : ∃ b : S, b ∉ line a (R a) ∧ R b ≠ b := by
          by_contra hall; push Not at hall
          apply hCen
          rw [isCentral_iff_isConcurrentFamily_movedLines h3S hrkS R]
          refine ⟨a, ?_⟩
          rintro L ⟨x, hx_ne, rfl⟩
          have hx_mem : x ∈ line a (R a) := by
            by_contra hx_not; exact hx_ne (hall x hx_not)
          have hpar : IsParallel (line x (R x)) (line a (R a)) :=
            hPara _ ⟨x, hx_ne, rfl⟩ _ ⟨a, ha_ne, rfl⟩
          have heq : line x (R x) = line a (R a) :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
              ⟨x, pair_subset_line _ _ (Or.inl rfl), hx_mem⟩).mp hpar
          exact heq ▸ pair_subset_line a (R a) (Or.inl rfl)
        have hLa : IsLine (line a (R a)) := ⟨a, R a, ha_ne.symm, rfl⟩
        have hLb : IsLine (line b (R b)) := ⟨b, R b, hb_ne.symm, rfl⟩
        have hpar_ab : IsParallel (line a (R a)) (line b (R b)) :=
          hPara _ ⟨a, ha_ne, rfl⟩ _ ⟨b, hb_ne, rfl⟩
        have hdisj_ab : line a (R a) ∩ line b (R b) = ∅ :=
          ((isParallel_lines_iff h3rkS hLa hLb).mp hpar_ab).2.resolve_left
            (fun heq => hb_not (heq ▸ pair_subset_line b (R b) (Or.inl rfl)))
        have hcop_ab : rank (line a (R a) ∪ line b (R b)) ≤ 3 :=
          ((isParallel_lines_iff h3rkS hLa hLb).mp hpar_ab).1
        have hLa_Y : IsLine (line a.1 (A a.1)) :=
          ⟨a.1, A a.1, fun h => ha_ne (Subtype.ext h.symm), rfl⟩
        have hLb_Y : IsLine (line b.1 (A b.1)) :=
          ⟨b.1, A b.1, fun h => hb_ne (Subtype.ext h.symm), rfl⟩
        have hb_not_Y : b.1 ∉ line a.1 (A a.1) := hb_not
        have hP_Y : IsPlane (flatHull (insert b.1 (line a.1 (A a.1)))) :=
          isPlane_flatHull_insert hLa_Y hb_not_Y
        have hLb_sub_P : line b.1 (A b.1) ⊆ flatHull (insert b.1 (line a.1 (A a.1))) := by
          have hAb_S : R b ∈ flatHull (insert b (line a (R a))) :=
            hpar_ab.2 b (pair_subset_line b (R b) (Or.inl rfl))
              (pair_subset_line b (R b) (Or.inr rfl))
          have hAb_Y : A b.1 ∈ flatHull (insert b.1 (line a.1 (A a.1))) := by
            have h1 := image_flatHull_subset_flatHull_image (insert b (line a (R a)))
              ⟨R b, hAb_S, rfl⟩
            refine flatHull_mono ?_ h1
            rintro _ ⟨z, rfl | hz, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr hz
          exact isFlat_flatHull _ b.1 (subset_flatHull _ (Or.inl rfl)) (A b.1) hAb_Y
        obtain ⟨c, hc_a, hc_b⟩ := hProj.inter_nonempty_of_subset_plane hP_Y hLa_Y hLb_Y
          (fun z hz => subset_flatHull _ (Or.inr hz)) hLb_sub_P
        have hc_notS : c ∉ S := fun hcS =>
          not_mem_of_inter_eq_empty hdisj_ab (x := ⟨c, hcS⟩) hc_a hc_b
        have hfix_line : ∀ x : S, R x ≠ x → A '' line x.1 (A x.1) = line x.1 (A x.1) := by
          intro x hx_ne
          have hAx_ne : R (R x) ≠ R x := fun h => hx_ne (R.injective h)
          have hpar := hPara _ ⟨x, hx_ne, rfl⟩ _ ⟨R x, hAx_ne, rfl⟩
          have heq : line x (R x) = line (R x) (R (R x)) :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
              ⟨R x, pair_subset_line _ _ (Or.inr rfl), pair_subset_line _ _ (Or.inl rfl)⟩).mp hpar
          have hAAx_mem : A (A x.1) ∈ line x.1 (A x.1) := by
            have : R (R x) ∈ line x (R x) := heq ▸ pair_subset_line _ _ (Or.inr rfl)
            exact this
          rw [A.image_line x.1 (A x.1)]
          exact line_eq_of_mem (pair_subset_line _ _ (Or.inr rfl)) hAAx_mem
            (fun h => hAx_ne (Subtype.ext h.symm))
        have hAc : A c = c := by
          have h1 : A c ∈ line a.1 (A a.1) := hfix_line a ha_ne ▸ ⟨c, hc_a, rfl⟩
          have h2 : A c ∈ line b.1 (A b.1) := hfix_line b hb_ne ▸ ⟨c, hc_b, rfl⟩
          by_contra hne
          have hline : line a.1 (A a.1) = line b.1 (A b.1) := by
            rw [← line_eq_of_mem h1 hc_a hne, line_eq_of_mem h2 hc_b hne]
          exact hb_not_Y (hline ▸ pair_subset_line b.1 (A b.1) (Or.inl rfl))
        refine ⟨c, isCentre_of_forall_mem_subliner hPC hAc ?_⟩
        intro x hxS
        by_cases hx_fix : R ⟨x, hxS⟩ = ⟨x, hxS⟩
        · have hAx : A x = x := congrArg Subtype.val hx_fix
          rw [A.image_line x c, hAx, hAc]
        · have hc_x : c ∈ line x (A x) := by
            by_cases hx_a : (⟨x, hxS⟩ : S) ∈ line a (R a)
            · have hpar := hPara _ ⟨⟨x, hxS⟩, hx_fix, rfl⟩ _ ⟨a, ha_ne, rfl⟩
              have heq : line (⟨x, hxS⟩ : S) (R ⟨x, hxS⟩) = line a (R a) :=
                (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
                  ⟨(⟨x, hxS⟩ : S), pair_subset_line _ _ (Or.inl rfl), hx_a⟩).mp hpar
              have hAx_a : A x ∈ line a.1 (A a.1) := by
                have : R ⟨x, hxS⟩ ∈ line a (R a) := heq ▸ pair_subset_line _ _ (Or.inr rfl)
                exact this
              have hx_a_Y : x ∈ line a.1 (A a.1) := hx_a
              rw [line_eq_of_mem hx_a_Y hAx_a (fun h => hx_fix (Subtype.ext h.symm))]
              exact hc_a
            · have hLx : IsLine (line (⟨x, hxS⟩ : S) (R ⟨x, hxS⟩)) :=
                ⟨⟨x, hxS⟩, R ⟨x, hxS⟩, Ne.symm hx_fix, rfl⟩
              have hpar := hPara _ ⟨⟨x, hxS⟩, hx_fix, rfl⟩ _ ⟨a, ha_ne, rfl⟩
              have hdisj : line (⟨x, hxS⟩ : S) (R ⟨x, hxS⟩) ∩ line a (R a) = ∅ :=
                ((isParallel_lines_iff h3rkS hLx hLa).mp hpar).2.resolve_left
                  (fun heq => hx_a (heq ▸ pair_subset_line _ _ (Or.inl rfl)))
              have hLx_Y : IsLine (line x (A x)) :=
                ⟨x, A x, fun h => hx_fix (Subtype.ext h.symm), rfl⟩
              have hP_x : IsPlane (flatHull (insert x (line a.1 (A a.1)))) :=
                isPlane_flatHull_insert hLa_Y hx_a
              have hLx_sub : line x (A x) ⊆ flatHull (insert x (line a.1 (A a.1))) := by
                have hAx_S : R ⟨x, hxS⟩ ∈ flatHull (insert ⟨x, hxS⟩ (line a (R a))) :=
                  hpar.1 ⟨x, hxS⟩ (pair_subset_line _ _ (Or.inl rfl))
                    (pair_subset_line _ _ (Or.inr rfl))
                have hAx_Y : A x ∈ flatHull (insert x (line a.1 (A a.1))) := by
                  have h1 := image_flatHull_subset_flatHull_image
                    (insert ⟨x, hxS⟩ (line a (R a))) ⟨R ⟨x, hxS⟩, hAx_S, rfl⟩
                  refine flatHull_mono ?_ h1
                  rintro _ ⟨z, rfl | hz, rfl⟩
                  · exact Or.inl rfl
                  · exact Or.inr hz
                exact isFlat_flatHull _ x (subset_flatHull _ (Or.inl rfl)) (A x) hAx_Y
              obtain ⟨c', hc'_x, hc'_a⟩ := hProj.inter_nonempty_of_subset_plane hP_x hLx_Y hLa_Y
                hLx_sub (fun z hz => subset_flatHull _ (Or.inr hz))
              have hc'_notS : c' ∉ S := fun hc'S =>
                not_mem_of_inter_eq_empty hdisj (x := ⟨c', hc'S⟩) hc'_x hc'_a
              have hc'_eq : c' = c :=
                inter_subsingleton_of_isProflat (isProflat_of_isFlat hFlat)
                  (fun h => h.2 a.2) (fun h => h.2 (R a).2)
                  ⟨hc'_a, Set.mem_univ c', hc'_notS⟩ ⟨hc_a, Set.mem_univ c, hc_notS⟩
              exact hc'_eq ▸ hc'_x
          have hxc : x ≠ c := fun h => hc_notS (h ▸ hxS)
          rw [line_eq_of_mem (pair_subset_line x (A x) (Or.inl rfl)) hc_x hxc]
          exact hfix_line ⟨x, hxS⟩ hx_fix

end Liner
