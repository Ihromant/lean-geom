import LeanGeom.Liner.CentralProjections.ProjectiveSpace
import LeanGeom.Liner.ParallelProjections

/-!
# Central Projections, Line Perspectivities, and Line Projectivities (§23.2)

Formalizes Section 23.2 of *Liner Geometry*:
- Definition 23.2.1 (`IsCentralProjWith`, `IsCentralProj`, `IsLinePerspectivity`,
  `IsLinePerspectivityWith`)
- Examples 23.2.2–23.2.3 (`centralProjRel_isCentralProjWith`,
  `centralProjRel_isLinePerspectivityWith`, `idRel_isCentralProjWith`, `idRel_isCentralProj`)
- Proposition 23.2.4 (`IsCentralProjWith.mem_union_iff_rng_eq_singleton`,
  `IsCentralProjWith.isPartialInj_and_relInv`, `IsCentralProjWith.isFlatRel`,
  `IsCentralProjWith.self_mem_of_mem_inter`, `IsCentralProjWith.center_unique`)
- Corollary 23.2.5 (`IsLinePerspectivityWith.props`, `IsLinePerspectivity.props`)
- Definition 23.2.6 (`InLineProjMonoid`, `IsLineProjectivity`, `InLineProjMonoid.relInv`)
-/

universe u

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-- Definition 23.2.1(1). A partial function `P` is a central projection with center `o` if
`P = {(x, y) ∈ dom[P] × rng[P] : y ∈ line o x}`. -/
def IsCentralProjWith (P : Set (X × X)) (o : X) : Prop :=
  IsPartialFun P ∧ P = centralProjRel (Prod.fst '' P) (Prod.snd '' P) o

/-- Definition 23.2.1(2). A central projection in `X`. -/
def IsCentralProj (P : Set (X × X)) : Prop :=
  ∃ o : X, IsCentralProjWith P o

/-- Definition 23.2.1(3a). A line perspectivity with center `o`. -/
def IsLinePerspectivityWith (P : Set (X × X)) (o : X) : Prop :=
  IsCentralProjWith P o ∧ IsLine (Prod.fst '' P) ∧ IsLine (Prod.snd '' P)

/-- Definition 23.2.1(3b). A line perspectivity in `X`. -/
def IsLinePerspectivity (P : Set (X × X)) : Prop :=
  IsCentralProj P ∧ IsLine (Prod.fst '' P) ∧ IsLine (Prod.snd '' P)

lemma IsLinePerspectivityWith.isLinePerspectivity {P : Set (X × X)} {o : X}
    (h : IsLinePerspectivityWith P o) : IsLinePerspectivity P :=
  ⟨⟨o, h.1⟩, h.2.1, h.2.2⟩

lemma isLinePerspectivity_iff_exists {P : Set (X × X)} :
    IsLinePerspectivity P ↔ ∃ o : X, IsLinePerspectivityWith P o := by
  constructor
  · rintro ⟨⟨o, hPo⟩, hdom, hrng⟩
    exact ⟨o, hPo, hdom, hrng⟩
  · rintro ⟨o, hPo, hdom, hrng⟩
    exact ⟨⟨o, hPo⟩, hdom, hrng⟩

/-- Example 23.2.2(1). For flats `A, B` and `o ∉ B`, `centralProjRel A B o` is a central
projection with center `o`. -/
theorem centralProjRel_isCentralProjWith {A B : Set X} (hB : IsFlat B)
    {o : X} (hoB : o ∉ B) :
    IsCentralProjWith (centralProjRel A B o) o := by
  refine ⟨centralProjRel_isPartialFun hB hoB, ?_⟩
  ext ⟨x, y⟩
  simp only [centralProjRel, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨⟨(x, y), h, rfl⟩, ⟨(x, y), h, rfl⟩, h.2.2⟩
  · rintro ⟨⟨⟨x', y'⟩, h1, hx'⟩, ⟨⟨x'', y''⟩, h2, hy''⟩, hline⟩
    dsimp only at hx' hy''
    subst hx' hy''
    exact ⟨h1.1, h2.2.1, hline⟩

/-- Example 23.2.2(2). In a projective liner, if `A, B` are coplanar lines and
`o ∈ flatHull (A ∪ B) \ (A ∪ B)`, then `centralProjRel A B o` is a line perspectivity with
domain `A`, range `B`, and center `o`. -/
theorem centralProjRel_isLinePerspectivityWith (hProj : IsProjective X)
    {A B : Set X} (hcop : Coplanar A B) {o : X}
    (hoAB : o ∈ flatHull (A ∪ B)) (hoA : o ∉ A) (hoB : o ∉ B) :
    IsLinePerspectivityWith (centralProjRel A B o) o ∧
      Prod.fst '' centralProjRel A B o = A ∧
      Prod.snd '' centralProjRel A B o = B := by
  obtain ⟨hdom, hrng⟩ := centralProjRel_dom_rng_of_coplanar hProj hcop hoAB hoA hoB
  refine ⟨⟨centralProjRel_isCentralProjWith (isFlat_of_isLine hcop.2.1) hoB, ?_, ?_⟩,
    hdom, hrng⟩
  · rw [hdom]; exact hcop.1
  · rw [hrng]; exact hcop.2.1

/-- Example 23.2.3. For every flat `A` and `o ∉ A`, `idRel A` is a central projection with
center `o`. -/
theorem idRel_isCentralProjWith {A : Set X} (hA : IsFlat A) {o : X} (hoA : o ∉ A) :
    IsCentralProjWith (idRel A) o := by
  have hfst : Prod.fst '' idRel A = A := by
    ext x
    simp only [Set.mem_image, idRel, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, _⟩, rfl⟩; exact ha
    · intro hx; exact ⟨x, x, ⟨hx, rfl⟩, rfl⟩
  have hsnd : Prod.snd '' idRel A = A := by
    ext y
    simp only [Set.mem_image, idRel, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, rfl⟩, rfl⟩; exact ha
    · intro hy; exact ⟨y, y, ⟨hy, rfl⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · intro x y₁ y₂ ⟨_, h1⟩ ⟨_, h2⟩
    exact h1.trans h2.symm
  · rw [hfst, hsnd]
    ext ⟨x, y⟩
    simp only [idRel, centralProjRel, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxA, rfl⟩
      exact ⟨hxA, hxA, refl_right o y⟩
    · rintro ⟨hxA, hyA, hy⟩
      refine ⟨hxA, ?_⟩
      by_contra hne
      have hline : line x y = line o x := line_eq_of_mem (refl_right o x) hy (Ne.symm hne)
      have ho_xy : o ∈ line x y := hline ▸ refl_left o x
      exact hoA (hA x hxA y hyA ho_xy)

/-- Example 23.2.3 (existential form). For every flat `A ≠ Set.univ`, `idRel A` is a central
projection. -/
theorem idRel_isCentralProj {A : Set X} (hA : IsFlat A) (hne : A ≠ Set.univ) :
    IsCentralProj (idRel A) := by
  have hex : ∃ o : X, o ∉ A := by
    by_contra hall
    push Not at hall
    exact hne (Set.eq_univ_of_forall hall)
  rcases hex with ⟨o, hoA⟩
  exact ⟨o, idRel_isCentralProjWith hA hoA⟩

/-- Proposition 23.2.4(1). `o ∈ dom[P] ∪ rng[P] ↔ rng[P] = {o}`. -/
theorem IsCentralProjWith.mem_union_iff_rng_eq_singleton {P : Set (X × X)} {o : X}
    (hP : IsCentralProjWith P o) :
    o ∈ Prod.fst '' P ∪ Prod.snd '' P ↔ Prod.snd '' P = {o} := by
  constructor
  · intro ho
    have ho_rng : o ∈ Prod.snd '' P := by
      rcases ho with ho_dom | ho_rng
      · rcases ho_dom with ⟨⟨x, y⟩, hxy, rfl⟩
        have hy : y ∈ line x x := by
          have hmem : (x, y) ∈ centralProjRel (Prod.fst '' P) (Prod.snd '' P) x :=
            hP.2 ▸ hxy
          exact hmem.2.2
        rw [line_self] at hy
        subst hy
        exact ⟨(y, y), hxy, rfl⟩
      · exact ho_rng
    ext y
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hy_rng
      by_contra hyo
      rcases hy_rng with ⟨⟨x, y'⟩, hxy, rfl⟩
      have hmem : (x, y') ∈ centralProjRel (Prod.fst '' P) (Prod.snd '' P) o :=
        hP.2 ▸ hxy
      have hxo : (x, o) ∈ P := by
        rw [hP.2]
        exact ⟨hmem.1, ho_rng, refl_left o x⟩
      exact hyo (hP.1 x y' o hxy hxo)
    · rintro rfl
      exact ho_rng
  · intro hrng
    right
    rw [hrng]
    exact Set.mem_singleton o

/-- Proposition 23.2.4(2). If `o ∉ dom[P] ∪ rng[P]` and `dom[P]` is flat, then `P` is injective
and `relInv P` is a central projection with center `o`. -/
theorem IsCentralProjWith.isPartialInj_and_relInv {P : Set (X × X)} {o : X}
    (hP : IsCentralProjWith P o) (hdom : IsFlat (Prod.fst '' P))
    (ho : o ∉ Prod.fst '' P ∪ Prod.snd '' P) :
    IsPartialInj P ∧ IsCentralProjWith (relInv P) o := by
  have ho_dom : o ∉ Prod.fst '' P := fun h => ho (Or.inl h)
  have ho_rng : o ∉ Prod.snd '' P := fun h => ho (Or.inr h)
  have hinv_eq : relInv P = centralProjRel (Prod.snd '' P) (Prod.fst '' P) o := by
    calc
      relInv P = relInv (centralProjRel (Prod.fst '' P) (Prod.snd '' P) o) := by
        rw [← hP.2]
      _ = centralProjRel (Prod.snd '' P) (Prod.fst '' P) o :=
        relInv_centralProjRel ho_dom ho_rng
  have hinv_fun : IsPartialFun (relInv P) := by
    rw [hinv_eq]
    exact centralProjRel_isPartialFun hdom ho_dom
  have hinj : IsPartialInj P := ⟨hP.1, fun x₁ x₂ y h₁ h₂ => hinv_fun y x₁ x₂ h₁ h₂⟩
  refine ⟨hinj, hinv_fun, ?_⟩
  rw [relInv_fst_image, relInv_snd_image]
  exact hinv_eq

/-- Proposition 23.2.4(3b). `P` fixes every point of `dom[P] ∩ rng[P]`. -/
lemma IsCentralProjWith.self_mem_of_mem_inter {P : Set (X × X)} {o : X}
    (hP : IsCentralProjWith P o) {x : X} (hx : x ∈ Prod.fst '' P ∩ Prod.snd '' P) :
    (x, x) ∈ P := by
  rw [hP.2]
  exact centralProjRel_self_of_mem_inter hx

/-- Proposition 23.2.4(3a). In a projective liner, a central projection with flat domain and
range is a flat relation. -/
theorem IsCentralProjWith.isFlatRel (hProj : IsProjective X) {P : Set (X × X)} {o : X}
    (hP : IsCentralProjWith P o) (hdom : IsFlat (Prod.fst '' P)) (hrng : IsFlat (Prod.snd '' P)) :
    IsFlatRel P := by
  by_cases ho : o ∈ Prod.fst '' P ∪ Prod.snd '' P
  · have hrng_eq : Prod.snd '' P = {o} := hP.mem_union_iff_rng_eq_singleton.mp ho
    constructor
    · intro C _
      by_cases hne : (C ∩ Prod.fst '' P).Nonempty
      · have hEq : {y : X | ∃ x ∈ C, (x, y) ∈ P} = {o} := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨x, _, hxy⟩
            have hy : y ∈ Prod.snd '' P := ⟨(x, y), hxy, rfl⟩
            rw [hrng_eq, Set.mem_singleton_iff] at hy
            exact hy
          · rintro rfl
            rcases hne with ⟨x, hxC, ⟨⟨x', y'⟩, hxy', rfl⟩⟩
            have hy' : y' ∈ Prod.snd '' P := ⟨(x', y'), hxy', rfl⟩
            rw [hrng_eq, Set.mem_singleton_iff] at hy'
            subst hy'
            exact ⟨x', hxC, hxy'⟩
        rw [hEq]
        exact isFlat_singleton o
      · have hEq : {y : X | ∃ x ∈ C, (x, y) ∈ P} = ∅ := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro x hxC hxy
          exact hne ⟨x, hxC, ⟨(x, y), hxy, rfl⟩⟩
        rw [hEq]
        exact isFlat_empty
    · intro C _
      by_cases hoC : o ∈ C
      · have hEq : {x : X | ∃ y ∈ C, (x, y) ∈ P} = Prod.fst '' P := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
          constructor
          · rintro ⟨y, _, hxy⟩
            exact ⟨x, y, hxy, rfl⟩
          · rintro ⟨x', y, hxy, rfl⟩
            have hy : y ∈ Prod.snd '' P := ⟨(x', y), hxy, rfl⟩
            rw [hrng_eq, Set.mem_singleton_iff] at hy
            subst hy
            exact ⟨y, hoC, hxy⟩
        rw [hEq]
        exact hdom
      · have hEq : {x : X | ∃ y ∈ C, (x, y) ∈ P} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro y hyC hxy
          have hy : y ∈ Prod.snd '' P := ⟨(x, y), hxy, rfl⟩
          rw [hrng_eq, Set.mem_singleton_iff] at hy
          exact hoC (hy ▸ hyC)
        rw [hEq]
        exact isFlat_empty
  · have ho_dom : o ∉ Prod.fst '' P := fun h => ho (Or.inl h)
    have ho_rng : o ∉ Prod.snd '' P := fun h => ho (Or.inr h)
    rw [hP.2]
    exact centralProjRel_isFlatRel hProj hdom hrng ho_dom ho_rng

/-- Proposition 23.2.4(4). In a 3-long liner, if `|dom[P]| ≥ 2` and `dom[P] ≠ rng[P]` are flats,
then the center `o` of `P` is uniquely determined. -/
theorem IsCentralProjWith.center_unique (h3long : IsLong X 3) {P : Set (X × X)} {o o' : X}
    (hP : IsCentralProjWith P o) (hP' : IsCentralProjWith P o')
    (hdom : IsFlat (Prod.fst '' P)) (hrng : IsFlat (Prod.snd '' P))
    (h2 : (2 : Cardinal.{u}) ≤ #(Prod.fst '' P)) (hne : Prod.fst '' P ≠ Prod.snd '' P) :
    o = o' := by
  by_contra hoo'
  have hex_diff : ∃ x ∈ Prod.fst '' P, x ∉ Prod.snd '' P := by
    by_contra hall
    push Not at hall
    apply hne
    apply Set.Subset.antisymm hall
    rintro y ⟨⟨x, y'⟩, hxy, rfl⟩
    have hx_dom : x ∈ Prod.fst '' P := ⟨(x, y'), hxy, rfl⟩
    have hxx : (x, x) ∈ P := hP.self_mem_of_mem_inter ⟨hx_dom, hall x hx_dom⟩
    have hyx : y' = x := hP.1 x y' x hxy hxx
    exact hyx ▸ hx_dom
  rcases hex_diff with ⟨x, hx_dom, hx_rng⟩
  obtain ⟨u, hu_dom, v, hv_dom, huv⟩ := exists_pair_ne_of_two_le_mk h2
  have hex_x'' : ∃ x'' ∈ Prod.fst '' P, x'' ≠ x := by
    by_cases hux : u = x
    · exact ⟨v, hv_dom, fun hvx => huv (hux.trans hvx.symm)⟩
    · exact ⟨u, hu_dom, hux⟩
  rcases hex_x'' with ⟨x'', hx''_dom, hx''x⟩
  have hex_x' : ∃ x' ∈ Prod.fst '' P, x' ≠ x ∧ x' ∉ Prod.snd '' P := by
    by_cases hx''_rng : x'' ∈ Prod.snd '' P
    · obtain ⟨z, hz_line, hzx, hzx''⟩ := IsLong.exists_third_point h3long hx''x.symm
      refine ⟨z, hdom x hx_dom x'' hx''_dom hz_line, hzx, fun hz_rng => ?_⟩
      have hline_eq : line x'' z = line x x'' :=
        line_eq_of_mem (refl_right x x'') hz_line hzx''.symm
      exact hx_rng (hrng x'' hx''_rng z hz_rng (hline_eq ▸ refl_left x x''))
    · exact ⟨x'', hx''_dom, hx''x, hx''_rng⟩
  rcases hex_x' with ⟨x', hx'_dom, hx'x, hx'_rng⟩
  obtain ⟨⟨a, y⟩, hxy, ha⟩ := hx_dom
  dsimp only at ha; rw [ha] at hxy
  obtain ⟨⟨a', y'⟩, hx'y', ha'⟩ := hx'_dom
  dsimp only at ha'; rw [ha'] at hx'y'
  have hy_rng : y ∈ Prod.snd '' P := ⟨(x, y), hxy, rfl⟩
  have hy'_rng : y' ∈ Prod.snd '' P := ⟨(x', y'), hx'y', rfl⟩
  have hxy_ne : x ≠ y := fun h => hx_rng (h ▸ hy_rng)
  have hx'y'_ne : x' ≠ y' := fun h => hx'_rng (h ▸ hy'_rng)
  have hy_ox : y ∈ line o x := (hP.2 ▸ hxy).2.2
  have hy_o'x : y ∈ line o' x := (hP'.2 ▸ hxy).2.2
  have hy'_ox' : y' ∈ line o x' := (hP.2 ▸ hx'y').2.2
  have hy'_o'x' : y' ∈ line o' x' := (hP'.2 ▸ hx'y').2.2
  have ho_xy : o ∈ line x y := mem_line_left_of_mem hy_ox hxy_ne
  have ho'_xy : o' ∈ line x y := mem_line_left_of_mem hy_o'x hxy_ne
  have ho_x'y' : o ∈ line x' y' := mem_line_left_of_mem hy'_ox' hx'y'_ne
  have ho'_x'y' : o' ∈ line x' y' := mem_line_left_of_mem hy'_o'x' hx'y'_ne
  have h_oo'_xy : line o o' = line x y := line_eq_of_mem ho_xy ho'_xy hoo'
  have h_oo'_x'y' : line o o' = line x' y' := line_eq_of_mem ho_x'y' ho'_x'y' hoo'
  have hx_oo' : x ∈ line o o' := h_oo'_xy ▸ refl_left x y
  have hx'_oo' : x' ∈ line o o' := h_oo'_x'y' ▸ refl_left x' y'
  have h_xx'_oo' : line x x' = line o o' := line_eq_of_mem hx_oo' hx'_oo' hx'x.symm
  have ho_dom : o ∈ Prod.fst '' P :=
    hdom x ⟨(x, y), hxy, rfl⟩ x' ⟨(x', y'), hx'y', rfl⟩ (h_xx'_oo' ▸ refl_left o o')
  have ho'_dom : o' ∈ Prod.fst '' P :=
    hdom x ⟨(x, y), hxy, rfl⟩ x' ⟨(x', y'), hx'y', rfl⟩ (h_xx'_oo' ▸ refl_right o o')
  have ho_rng : o ∈ Prod.snd '' P := by
    rcases ho_dom with ⟨⟨t, w⟩, how, rfl⟩
    have hw : w ∈ line t t := (hP.2 ▸ how).2.2
    rw [line_self] at hw
    subst hw
    exact ⟨(w, w), how, rfl⟩
  have ho'_rng : o' ∈ Prod.snd '' P := by
    rcases ho'_dom with ⟨⟨t, w⟩, ho'w, rfl⟩
    have hw : w ∈ line t t := (hP'.2 ▸ ho'w).2.2
    rw [line_self] at hw
    subst hw
    exact ⟨(w, w), ho'w, rfl⟩
  exact hx_rng (hrng o ho_rng o' ho'_rng hx_oo')

/-- Corollary 23.2.5 (with explicit center `o`). Every line perspectivity `P` with center `o`
is a line bijection between coplanar lines fixing `dom[P] ∩ rng[P]`, and if `dom[P] ≠ rng[P]`,
then `o ∈ flatHull (dom[P] ∪ rng[P]) \ (dom[P] ∪ rng[P])` and `relInv P` is a line perspectivity
with center `o`. -/
theorem IsLinePerspectivityWith.props {P : Set (X × X)} {o : X}
    (hP : IsLinePerspectivityWith P o) :
    IsPartialInj P ∧ Coplanar (Prod.fst '' P) (Prod.snd '' P) ∧
      (∀ x ∈ Prod.fst '' P ∩ Prod.snd '' P, (x, x) ∈ P) ∧
      o ∉ Prod.fst '' P ∪ Prod.snd '' P ∧
      IsLinePerspectivityWith (relInv P) o ∧
      (Prod.fst '' P ≠ Prod.snd '' P → o ∈ flatHull (Prod.fst '' P ∪ Prod.snd '' P)) := by
  have hdom : IsLine (Prod.fst '' P) := hP.2.1
  have hrng : IsLine (Prod.snd '' P) := hP.2.2
  have ho_not : o ∉ Prod.fst '' P ∪ Prod.snd '' P := by
    intro ho
    have hrng_eq : Prod.snd '' P = {o} := hP.1.mem_union_iff_rng_eq_singleton.mp ho
    obtain ⟨a, ha, b, hb, hab⟩ := hrng.exists_two_ne
    rw [hrng_eq, Set.mem_singleton_iff] at ha hb
    exact hab (ha.trans hb.symm)
  obtain ⟨hinj, hinv⟩ := hP.1.isPartialInj_and_relInv (isFlat_of_isLine hdom) ho_not
  have hcop : Coplanar (Prod.fst '' P) (Prod.snd '' P) := by
    refine ⟨hdom, hrng, ?_⟩
    have ho_dom : o ∉ Prod.fst '' P := fun h => ho_not (Or.inl h)
    have hplane : IsPlane (flatHull (insert o (Prod.fst '' P))) :=
      isPlane_flatHull_insert hdom ho_dom
    have hsub : Prod.fst '' P ∪ Prod.snd '' P ⊆ flatHull (insert o (Prod.fst '' P)) := by
      rintro z (hz_dom | hz_rng)
      · exact subset_flatHull _ (Set.mem_insert_of_mem o hz_dom)
      · rcases hz_rng with ⟨⟨x, y⟩, hxy, rfl⟩
        have hx_dom : x ∈ Prod.fst '' P := ⟨(x, y), hxy, rfl⟩
        have hy_ox : y ∈ line o x := (hP.1.2 ▸ hxy).2.2
        exact isFlat_flatHull _ o (subset_flatHull _ (Set.mem_insert o _))
          x (subset_flatHull _ (Set.mem_insert_of_mem o hx_dom)) hy_ox
    calc
      rank (Prod.fst '' P ∪ Prod.snd '' P) ≤ rank (flatHull (insert o (Prod.fst '' P))) :=
        rank_mono hsub
      _ = 3 := hplane.2
  have hinv_persp : IsLinePerspectivityWith (relInv P) o := by
    refine ⟨hinv, ?_, ?_⟩
    · rw [relInv_fst_image]; exact hrng
    · rw [relInv_snd_image]; exact hdom
  refine ⟨hinj, hcop, fun x hx => hP.1.self_mem_of_mem_inter hx, ho_not, hinv_persp, ?_⟩
  intro hne
  obtain ⟨x, hx_dom, hx_rng⟩ := hdom.exists_mem_not_mem_of_ne hrng hne
  rcases hx_dom with ⟨⟨t, y⟩, hxy, rfl⟩
  have hy_rng : y ∈ Prod.snd '' P := ⟨(t, y), hxy, rfl⟩
  have hxy_ne : t ≠ y := fun h => hx_rng (h ▸ hy_rng)
  have hy_ox : y ∈ line o t := (hP.1.2 ▸ hxy).2.2
  have ho_xy : o ∈ line t y := mem_line_left_of_mem hy_ox hxy_ne
  exact isFlat_flatHull _ t (subset_flatHull _ (Or.inl ⟨(t, y), hxy, rfl⟩))
    y (subset_flatHull _ (Or.inr hy_rng)) ho_xy

/-- Corollary 23.2.5 (center uniqueness for 3-long liners). -/
theorem IsLinePerspectivity.existsUnique_center (h3long : IsLong X 3) {P : Set (X × X)}
    (hP : IsLinePerspectivity P) (hne : Prod.fst '' P ≠ Prod.snd '' P) :
    ∃! o : X, IsCentralProjWith P o ∧
      o ∈ flatHull (Prod.fst '' P ∪ Prod.snd '' P) \ (Prod.fst '' P ∪ Prod.snd '' P) := by
  obtain ⟨o, hPo⟩ := isLinePerspectivity_iff_exists.mp hP
  have hprops := hPo.props
  refine ⟨o, ⟨hPo.1, hprops.2.2.2.2.2 hne, hprops.2.2.2.1⟩, ?_⟩
  rintro o' ⟨hPo', -⟩
  exact (hPo.1.center_unique h3long hPo' (isFlat_of_isLine hPo.2.1) (isFlat_of_isLine hPo.2.2)
    hPo.2.1.two_le_mk hne).symm

/-- Corollary 23.2.5 (identity case): if `dom[P] = rng[P]`, then a line perspectivity is the
identity relation on `dom[P]`. -/
lemma IsLinePerspectivity.eq_idRel_of_dom_eq_rng {P : Set (X × X)} (hP : IsLinePerspectivity P)
    (heq : Prod.fst '' P = Prod.snd '' P) :
    P = idRel (Prod.fst '' P) := by
  obtain ⟨o, hPo⟩ := isLinePerspectivity_iff_exists.mp hP
  ext ⟨x, y⟩
  simp only [idRel, Set.mem_ofPred_eq]
  constructor
  · intro hxy
    have hx_dom : x ∈ Prod.fst '' P := ⟨(x, y), hxy, rfl⟩
    have hx_rng : x ∈ Prod.snd '' P := heq ▸ hx_dom
    have hxx : (x, x) ∈ P := hPo.1.self_mem_of_mem_inter ⟨hx_dom, hx_rng⟩
    exact ⟨hx_dom, hPo.1.1 x y x hxy hxx⟩
  · rintro ⟨hx_dom, rfl⟩
    exact hPo.1.self_mem_of_mem_inter ⟨hx_dom, heq ▸ hx_dom⟩

/-- Definition 23.2.6(1). The smallest submonoid of partial relations containing all line
perspectivities. -/
inductive InLineProjMonoid : Set (X × X) → Prop
  | id : InLineProjMonoid (idRel Set.univ)
  | of_linePersp {P : Set (X × X)} (hP : IsLinePerspectivity P) : InLineProjMonoid P
  | comp {F G : Set (X × X)} (hF : InLineProjMonoid F) (hG : InLineProjMonoid G) :
      InLineProjMonoid (relComp F G)

/-- Definition 23.2.6(2). A line projectivity is a line bijection in `InLineProjMonoid`. -/
def IsLineProjectivity (F : Set (X × X)) : Prop :=
  IsPartialInj F ∧ IsLine (Prod.fst '' F) ∧ IsLine (Prod.snd '' F) ∧ InLineProjMonoid F

lemma IsLinePerspectivity.isLineProjectivity {P : Set (X × X)} (hP : IsLinePerspectivity P) :
    IsLineProjectivity P := by
  obtain ⟨o, hPo⟩ := isLinePerspectivity_iff_exists.mp hP
  exact ⟨hPo.props.1, hP.2.1, hP.2.2, InLineProjMonoid.of_linePersp hP⟩

lemma IsLinePerspectivity.relInv {P : Set (X × X)} (hP : IsLinePerspectivity P) :
    IsLinePerspectivity (relInv P) := by
  obtain ⟨o, hPo⟩ := isLinePerspectivity_iff_exists.mp hP
  exact hPo.props.2.2.2.2.1.isLinePerspectivity

lemma InLineProjMonoid.relInv {F : Set (X × X)} (hF : InLineProjMonoid F) :
    InLineProjMonoid (relInv F) := by
  induction hF with
  | id =>
    rw [relInv_idRel]
    exact InLineProjMonoid.id
  | of_linePersp hP =>
    exact InLineProjMonoid.of_linePersp hP.relInv
  | comp _ _ ihF ihG =>
    rw [relInv_relComp]
    exact InLineProjMonoid.comp ihG ihF

lemma IsLineProjectivity.relInv {F : Set (X × X)} (hF : IsLineProjectivity F) :
    IsLineProjectivity (relInv F) := by
  refine ⟨⟨fun y x₁ x₂ h₁ h₂ => hF.1.2 x₁ x₂ y h₁ h₂,
    fun y₁ y₂ x h₁ h₂ => hF.1.1 x y₁ y₂ h₁ h₂⟩, ?_, ?_, hF.2.2.2.relInv⟩
  · rw [relInv_fst_image]; exact hF.2.2.1
  · rw [relInv_snd_image]; exact hF.2.1

lemma IsLineProjectivity.comp {F G : Set (X × X)}
    (hF : IsLineProjectivity F) (hG : IsLineProjectivity G)
    (hmid : Prod.snd '' G = Prod.fst '' F) :
    IsLineProjectivity (relComp F G) := by
  obtain ⟨hdom, hrng⟩ := relComp_dom_rng_of_eq hmid
  refine ⟨isPartialInj_relComp hF.1 hG.1, ?_, ?_, InLineProjMonoid.comp hF.2.2.2 hG.2.2.2⟩
  · rw [hdom]; exact hG.2.1
  · rw [hrng]; exact hF.2.2.1

end Liner
