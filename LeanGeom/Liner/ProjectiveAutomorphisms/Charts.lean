import LeanGeom.Liner.ProjectiveAutomorphisms.Mobius
import LeanGeom.Liner.AffineAutomorphisms
import LeanGeom.Liner.Pappian

/-!
# Coordinate Charts on Lines in Pappian Projective Spaces (§25.3)

Formalization of Chapter 25, Section 25.3:
- `projCoordChart` (`φ_{zui} : L ≃ Proscalar X`)
- `projCoordChart_trans_same_infty` (Lem 25.3.1)
- `projCoordChart_trans_inv` (Lem 25.3.2)
- `isMobius_projCoordChart_trans` (Thm 25.3.3)
- `isLineProjectivity_iff_projCoordChart_eq_id` (Lem 25.3.4)
- `isMobius_projCoordChart_of_isLineProjectivity` (Lem 25.3.6)
- `isLineProjectivity_iff_projCoordChart_isMobius` (Thm 25.3.5)
-/

namespace Liner

open scoped Cardinal

section ProjCoordChart

variable {X : Type u} [Liner X]

/-- Coordinate chart `φ_{zui} : L ≃ Proscalar X` on a line `L` in a Pappian projective space `X`
with distinct reference points `z, u, i ∈ L` (§25.3). -/
noncomputable def projCoordChart (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    {L : Set X} (hL : IsLine L) {z u i : X}
    (hz : z ∈ L) (hu : u ∈ L) (hi : i ∈ L) (hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) :
    L ≃ Proscalar X :=
  have hLzu : line z u = L := hL.line_eq hz hu hzu
  have ht : IsCollinearTriple z u i :=
    isCollinearTriple_iff_mem_line.mpr ⟨hzu, hzi, hui, hLzu.symm ▸ hi⟩
  have huniq : ∀ p : Proscalar X, ∃! x : X, x ∈ L ∧ (z, x, u, i) ∈ p.1 := fun p => by
    simpa only [hLzu] using existsUnique_mem_proportion_of_isPappian hPS hPap ht p.2.isProportion
  { toFun := fun x =>
      have hq : IsProjQuad z x.1 u i := ⟨ht, hLzu.symm ▸ x.2⟩
      ⟨proportion z x.1 u i, ⟨z, x.1, u, i,
        (isPappian_iff_forall_isPappianQuad hPS).mp hPap z x.1 u i hq, rfl⟩⟩
    invFun := fun p => ⟨Classical.choose (huniq p), (Classical.choose_spec (huniq p)).1.1⟩
    left_inv := fun x => by
      apply Subtype.ext
      have hq : IsProjQuad z x.1 u i := ⟨ht, hLzu.symm ▸ x.2⟩
      have hspec := Classical.choose_spec (huniq ⟨proportion z x.1 u i, ⟨z, x.1, u, i,
        (isPappian_iff_forall_isPappianQuad hPS).mp hPap z x.1 u i hq, rfl⟩⟩)
      exact (hspec.2 x.1 ⟨x.2, mem_proportion_self hPS hq⟩).symm
    right_inv := fun p => by
      apply Subtype.ext
      have hspec := (Classical.choose_spec (huniq p)).1
      exact p.2.isProportion.proportion_eq_of_mem hPS hspec.2 }

lemma projCoordChart_val (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    {L : Set X} (hL : IsLine L) {z u i : X}
    (hz : z ∈ L) (hu : u ∈ L) (hi : i ∈ L) (hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) (x : L) :
    (projCoordChart hPS hPap hL hz hu hi hzu hzi hui x).1 = proportion z x.1 u i := rfl

lemma projCoordChart_symm_mem (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    {L : Set X} (hL : IsLine L) {z u i : X}
    (hz : z ∈ L) (hu : u ∈ L) (hi : i ∈ L) (hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i)
    (p : Proscalar X) :
    (z, ((projCoordChart hPS hPap hL hz hu hi hzu hzi hui).symm p).1, u, i) ∈ p.1 := by
  have hLzu : line z u = L := hL.line_eq hz hu hzu
  have ht : IsCollinearTriple z u i :=
    isCollinearTriple_iff_mem_line.mpr ⟨hzu, hzi, hui, hLzu.symm ▸ hi⟩
  have hq : IsProjQuad z ((projCoordChart hPS hPap hL hz hu hi hzu hzi hui).symm p).1 u i :=
    ⟨ht, hLzu.symm ▸ ((projCoordChart hPS hPap hL hz hu hi hzu hzi hui).symm p).2⟩
  have hmem := mem_proportion_self hPS hq
  have heq : proportion z ((projCoordChart hPS hPap hL hz hu hi hzu hzi hui).symm p).1 u i = p.1 :=
    congrArg Subtype.val ((projCoordChart hPS hPap hL hz hu hi hzu hzi hui).apply_symm_apply p)
  rwa [heq] at hmem

lemma projCoordChart_zero (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    {L : Set X} (hL : IsLine L) {z u i : X}
    (hz : z ∈ L) (hu : u ∈ L) (hi : i ∈ L) (hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) :
    letI := proscalarProfield hPS
    projCoordChart hPS hPap hL hz hu hi hzu hzi hui ⟨z, hz⟩ = 0 := by
  let := proscalarProfield hPS
  have hLzu : line z u = L := hL.line_eq hz hu hzu
  have ht : IsCollinearTriple z u i :=
    isCollinearTriple_iff_mem_line.mpr ⟨hzu, hzi, hui, hLzu.symm ▸ hi⟩
  apply Subtype.ext
  exact (zeroProscalar_eq_proportion hPS ht).symm

lemma projCoordChart_one (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    {L : Set X} (hL : IsLine L) {z u i : X}
    (hz : z ∈ L) (hu : u ∈ L) (hi : i ∈ L) (hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) :
    letI := proscalarProfield hPS
    projCoordChart hPS hPap hL hz hu hi hzu hzi hui ⟨u, hu⟩ = 1 := by
  let := proscalarProfield hPS
  have hLzu : line z u = L := hL.line_eq hz hu hzu
  have ht : IsCollinearTriple z u i :=
    isCollinearTriple_iff_mem_line.mpr ⟨hzu, hzi, hui, hLzu.symm ▸ hi⟩
  apply Subtype.ext
  exact (oneProscalar_eq_proportion hPS ht).symm

lemma projCoordChart_infty (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    {L : Set X} (hL : IsLine L) {z u i : X}
    (hz : z ∈ L) (hu : u ∈ L) (hi : i ∈ L) (hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) :
    letI := proscalarProfield hPS
    projCoordChart hPS hPap hL hz hu hi hzu hzi hui ⟨i, hi⟩ = Procorps.infty := by
  let := proscalarProfield hPS
  have hLzu : line z u = L := hL.line_eq hz hu hzu
  have ht : IsCollinearTriple z u i :=
    isCollinearTriple_iff_mem_line.mpr ⟨hzu, hzi, hui, hLzu.symm ▸ hi⟩
  apply Subtype.ext
  exact (inftyProscalar_eq_proportion hPS ht).symm

/-- Existence of a hyperplane `H` meeting a line `L` at a prescribed point `i ∈ L`. -/
private lemma exists_hyperplane_inter_line_eq_singleton (hPS : IsProjectiveSpace X)
    {L : Set X} (hL : IsLine L) {z i : X} (hz : z ∈ L) (hi : i ∈ L) (hzi : z ≠ i) :
    ∃ H : Set X, IsHyperplane H Set.univ ∧ L ∩ H = {i} := by
  have hind_zi : IsRelIndependent ∅ ({z, i} : Set X) := by
    intro a ha
    simp only [Set.empty_union]
    rcases ha with ha | ha
    · rw [ha]
      have hdiff : ({z, i} : Set X) \ {z} = {i} := by
        ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2, fun h => ⟨Or.inr h, h ▸ hzi.symm⟩⟩
      rw [hdiff, flatHull_singleton]; exact hzi
    · rw [Set.mem_singleton_iff.mp ha]
      have hdiff : ({z, i} : Set X) \ {i} = {z} := by
        ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun h => ⟨Or.inl h, h ▸ hzi⟩⟩
      rw [hdiff, flatHull_singleton]; exact hzi.symm
  obtain ⟨M, _, hM⟩ := exists_maximal_relIndependent ({z, i} : Set X) Set.univ
    (Set.empty_subset _) (fun _ h => h.elim)
  have hEx : HasExchange X := hPS.hasExchange
  have hind_all : IsRelIndependent ∅ (({z, i} : Set X) ∪ M) :=
    isRelIndependent_union hind_zi (by rw [Set.empty_union]; exact hM.2.1)
      (hasKExchange_of_hasExchange hEx _)
  have hspan : flatHull (({z, i} : Set X) ∪ M) = Set.univ :=
    Set.eq_univ_of_univ_subset (subset_flatHull_union_of_isMaximalRelIndependent
      (hasKExchange_of_hasExchange hEx _) hM)
  have hzM : z ∉ M := fun h => by
    have hdisj := disjoint_flatHull_of_isRelIndependent hM.2.1
    exact Set.disjoint_left.mp hdisj h (subset_flatHull _ (Set.mem_insert z {i}))
  set H := flatHull (insert i M)
  have hzH : z ∉ H := by
    have h1 := hind_all z (Or.inl (Set.mem_insert z {i}))
    have hdiff : (({z, i} : Set X) ∪ M) \ {z} = insert i M := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨(rfl | rfl) | hxM, hxz⟩
        · exact absurd rfl hxz
        · exact Or.inl rfl
        · exact Or.inr hxM
      · rintro (rfl | hxM)
        · exact ⟨Or.inl (Or.inr rfl), hzi.symm⟩
        · exact ⟨Or.inr hxM, fun h => hzM (h ▸ hxM)⟩
    rwa [Set.empty_union, hdiff] at h1
  have hH_union : flatHull (H ∪ {z}) = Set.univ := by
    rw [flatHull_union_flatHull_left]
    have heq : insert i M ∪ {z} = ({z, i} : Set X) ∪ M := by
      ext x; simp [or_assoc]
    rw [heq, hspan]
  have hrel_le : relRank H Set.univ ≤ 1 := by
    have h := relRank_le_mk_of_subset (B := H) (A := Set.univ) (C := {z})
      (by rw [hH_union])
    simpa only [Cardinal.mk_singleton] using h
  have hrel_ne0 : relRank H Set.univ ≠ 0 := by
    intro h0
    obtain ⟨C, hCsub, hCmk⟩ := exists_set_mk_eq_relRank H (Set.univ : Set X)
    rw [h0] at hCmk
    have hCe : C = ∅ := Set.isEmpty_coe_sort.mp (Cardinal.mk_eq_zero_iff.mp hCmk)
    rw [hCe, Set.union_empty, flatHull_eq_self (isFlat_flatHull _)] at hCsub
    exact hzH (hCsub (Set.mem_univ z))
  have hrel1 : relRank H Set.univ = 1 :=
    le_antisymm hrel_le (Cardinal.one_le_iff_ne_zero.mpr hrel_ne0)
  have hHhyp : IsHyperplane H Set.univ :=
    isHyperplane_of_relRank_eq_one isFlat_univ (isFlat_flatHull _) (Set.subset_univ H)
      (hPS.isRanked.isKRanked _) hrel1
  refine ⟨H, hHhyp, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxL, hxH⟩
    by_contra hxi
    have hLix : line i x = L := hL.line_eq hi hxL (Ne.symm hxi)
    have hsub : L ⊆ H := hLix ▸ isFlat_flatHull _ i (subset_flatHull _ (Set.mem_insert i M)) x hxH
    exact hzH (hsub hz)
  · rintro rfl
    exact ⟨hi, subset_flatHull _ (Set.mem_insert x M)⟩

/-- Helper: `Procorps.mulInv` in `proscalarProfield hPS` agrees with `proportionInv`. -/
lemma proscalarProfield_mulInv_val (hPS : IsProjectiveSpace X) (p : Proscalar X) :
    letI := proscalarProfield hPS
    (Procorps.mulInv p).1 = proportionInv p.1 := by
  let := proscalarProfield hPS
  have h0_val : ((0 : Proscalar X)).1 = zeroProscalar X := rfl
  have h1_val : ((1 : Proscalar X)).1 = oneProscalar X := rfl
  have hi_val : (Procorps.infty : Proscalar X).1 = inftyProscalar X := rfl
  by_cases hp0 : p = 0
  · subst hp0
    rw [Procorps.mulInv_zero, hi_val, h0_val, proportionInv_zero]
  · by_cases hpi : p = Procorps.infty
    · subst hpi
      rw [Procorps.mulInv_infty, h0_val, hi_val, proportionInv_infty hPS]
    · have hp0' : p.1 ≠ zeroProscalar X := fun h => hp0 (Subtype.ext h)
      have hpi' : p.1 ≠ inftyProscalar X := fun h => hpi (Subtype.ext h)
      have hinv_mem : proportionInv p.1 ∈ nonzeroFiniteProscalarSet X :=
        (proportionInv_mem_nonzeroFiniteProscalarSet_iff hPS p.2).mpr ⟨⟨p.2, hpi'⟩, hp0'⟩
      let q : Proscalar X := ⟨proportionInv p.1, hinv_mem.1.1⟩
      have hmul : p * q = 1 := by
        apply Subtype.ext
        have hpq : (p * q).1 = proscalarMul p.1 q.1 := by
          let := proscalarField hPS
          have hqi' : q.1 ≠ inftyProscalar X := hinv_mem.1.2
          change ((proscalarEquivProjExt hPS).symm
            (projExtMul (proscalarEquivProjExt hPS p) (proscalarEquivProjExt hPS q))).1 = _
          simp only [proscalarEquivProjExt, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
            hpi', hqi', ↓reduceDIte, projExtMul]
          rfl
        rw [hpq, proscalarMul_eq_proportionMul hp0' hpi' hinv_mem.2 hinv_mem.1.2]
        exact (proportionMul_inv_self hPS ⟨⟨p.2, hpi'⟩, hp0'⟩).1
      have hmul' : q * p = 1 := (Profield.mul_comm p q).symm.trans hmul
      have hq : q = Procorps.mulInv p := Procorps.mulInv_unique hmul hmul'
      exact congrArg Subtype.val hq.symm

/-- Lemma 25.3.1: Transition function between two coordinate charts on a line `L` sharing the
same point at infinity `i`. -/
theorem projCoordChart_trans_same_infty (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    {L : Set X} (hL : IsLine L) {z u o e i : X}
    (hz : z ∈ L) (hu : u ∈ L) (ho : o ∈ L) (he : e ∈ L) (hi : i ∈ L)
    (hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) (hoe : o ≠ e) (hoi : o ≠ i) (hei : e ≠ i) :
    letI := proscalarProfield hPS
    let φzui := projCoordChart hPS hPap hL hz hu hi hzu hzi hui
    let φoei := projCoordChart hPS hPap hL ho he hi hoe hoi hei
    (∀ p : Proscalar X,
      φzui (φoei.symm p) =
        p * (φzui ⟨e, he⟩ + Procorps.addInv (φzui ⟨o, ho⟩)) + φzui ⟨o, ho⟩) ∧
    IsMobius (fun p : Proscalar X => φzui (φoei.symm p)) := by
  let := proscalarProfield hPS
  let φzui := projCoordChart hPS hPap hL hz hu hi hzu hzi hui
  let φoei := projCoordChart hPS hPap hL ho he hi hoe hoi hei
  have hφo_ne : φzui ⟨o, ho⟩ ≠ Procorps.infty := by
    intro h
    have hi_eq := projCoordChart_infty hPS hPap hL hz hu hi hzu hzi hui
    exact hoi (congrArg Subtype.val (φzui.injective (h.trans hi_eq.symm)))
  have hφe_ne : φzui ⟨e, he⟩ ≠ Procorps.infty := by
    intro h
    have hi_eq := projCoordChart_infty hPS hPap hL hz hu hi hzu hzi hui
    exact hei (congrArg Subtype.val (φzui.injective (h.trans hi_eq.symm)))
  have ha_ne0 : φzui ⟨e, he⟩ + Procorps.addInv (φzui ⟨o, ho⟩) ≠ 0 := by
    intro h
    rw [Procorps.add_comm] at h
    have h1 := Procorps.addInv_unique h
    rw [Procorps.addInv_addInv] at h1
    exact hoe (congrArg Subtype.val (φzui.injective h1)).symm
  have ha_nei : φzui ⟨e, he⟩ + Procorps.addInv (φzui ⟨o, ho⟩) ≠ Procorps.infty :=
    Procorps.add_ne_infty hφe_ne (Procorps.addInv_ne_infty hφo_ne)
  suffices hform : ∀ p : Proscalar X,
      φzui (φoei.symm p) =
        p * (φzui ⟨e, he⟩ + Procorps.addInv (φzui ⟨o, ho⟩)) + φzui ⟨o, ho⟩ by
    refine ⟨hform, ?_⟩
    refine ⟨φzui ⟨e, he⟩ + Procorps.addInv (φzui ⟨o, ho⟩), 0, φzui ⟨o, ho⟩, false,
      ha_ne0, ha_nei, Procorps.zero_ne_infty, hφo_ne, fun p => ?_⟩
    change φzui (φoei.symm p) = _
    rw [hform p]
    simp only [mobiusFun, Bool.false_eq_true, ↓reduceIte, Procorps.add_zero]
    rw [Profield.mul_comm]
  by_cases hL3 : L = {z, u, i}
  · -- Case `|L| = 3`
    have ho_mem : o = z ∨ o = u := by
      have : o ∈ ({z, u, i} : Set X) := hL3 ▸ ho
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hoi
    have he_mem : e = z ∨ e = u := by
      have : e ∈ ({z, u, i} : Set X) := hL3 ▸ he
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hei
    intro p
    rcases ho_mem with rfl | rfl <;> rcases he_mem with rfl | rfl
    · exact absurd rfl hoe
    · -- `o = z, e = u`
      have hφ_eq : φoei = φzui := rfl
      rw [hφ_eq, φzui.apply_symm_apply,
        projCoordChart_one hPS hPap hL hz hu hi hzu hzi hui,
        projCoordChart_zero hPS hPap hL hz hu hi hzu hzi hui,
        Procorps.addInv_zero, Procorps.add_zero, Procorps.add_zero, Procorps.mul_one]
    · -- `o = u, e = z`
      set x := φoei.symm p
      have hx_eq : p = φoei x := (φoei.apply_symm_apply p).symm
      rw [projCoordChart_zero hPS hPap hL hz hu hi hzu hzi hui,
        projCoordChart_one hPS hPap hL hz hu hi hzu hzi hui, Procorps.zero_add]
      have hx_mem : x.1 ∈ ({e, o, i} : Set X) := hL3 ▸ x.2
      rcases hx_mem with hxe | hxo | hxi
      · have hx' : x = ⟨e, he⟩ := Subtype.ext hxe
        rw [hx_eq, hx', projCoordChart_one hPS hPap hL ho he hi hoe hoi hei,
          projCoordChart_zero hPS hPap hL hz hu hi hzu hzi hui,
          Procorps.one_mul, Procorps.addInv_add]
      · have hx' : x = ⟨o, ho⟩ := Subtype.ext hxo
        rw [hx_eq, hx', projCoordChart_zero hPS hPap hL ho he hi hoe hoi hei,
          projCoordChart_one hPS hPap hL hz hu hi hzu hzi hui,
          Procorps.zero_mul (Procorps.addInv_ne_infty Procorps.one_ne_infty), Procorps.zero_add]
      · have hx' : x = ⟨i, hi⟩ := Subtype.ext hxi
        rw [hx_eq, hx', projCoordChart_infty hPS hPap hL ho he hi hoe hoi hei,
          projCoordChart_infty hPS hPap hL hz hu hi hzu hzi hui,
          Procorps.infty_mul (Procorps.addInv_ne_zero Procorps.zero_ne_one.symm)
            (Procorps.addInv_ne_infty Procorps.one_ne_infty),
          Procorps.infty_add Procorps.one_ne_infty]
    · exact absurd rfl hoe
  · -- Case `|L| ≥ 4`
    have h4L : (4 : Cardinal.{u}) ≤ #L := by
      have hsub : ({z, u, i} : Set X) ⊂ L := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun h => hL3 h.symm⟩
        intro x hx; rcases hx with rfl | rfl | rfl <;> assumption
      obtain ⟨w, hwL, hwn⟩ := Set.exists_of_ssubset hsub
      have hwz : w ≠ z := by rintro rfl; exact hwn (Set.mem_insert w {u, i})
      have hwu : w ≠ u := by rintro rfl; exact hwn (Set.mem_insert_of_mem z (Set.mem_insert w {i}))
      have hwi : w ≠ i :=
        by rintro rfl; exact hwn (Set.mem_insert_of_mem z (Set.mem_insert_of_mem u rfl))
      have hquad : ({z, u, i, w} : Set X) ⊆ L := by
        intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
      calc (4 : Cardinal.{u}) = #({z, u, i, w} : Set X) :=
            (mk_quad_eq_four hzu hzi hwz.symm hui hwu.symm hwi.symm).symm
        _ ≤ #L := Cardinal.mk_le_mk_of_subset hquad
    obtain ⟨μ, h2bal⟩ := isKBalanced_two_of_isLong_three_and_isProjective
      hPS.isLong_three hPS.isProjective
    have h4 : IsLong X 4 := fun S hS => by
      rw [h2bal.mk_line hS, ← h2bal.mk_line hL]; exact h4L
    obtain ⟨H, hH, hLH⟩ := exists_hyperplane_inter_line_eq_singleton hPS hL hz hi hzi
    set A : Set X := Set.univ \ H
    obtain ⟨hPC, hAffSp⟩ := isProjectiveCompletion_and_isAffineSpace_sdiff_hyperplane hPS h4 hH
    have hPapA : IsPappian A := isPappian_sdiff_of_isProjective hPS.isProjective hPap hH.1
    have hDesA : IsDesarguesian A :=
      (isPappian_iff_isDesarguesian_and_scalar_comm hAffSp).mp hPapA |>.1
    have hThA : IsThalesian A := isThalesian_of_isDesarguesian_affineSpace hAffSp hDesA
    have hiA : i ∉ A := fun h => h.2 (hLH.symm ▸ Set.mem_singleton i |>.2)
    have hmemA : ∀ {x : X}, x ∈ L → x ≠ i → x ∈ A := fun {x} hxL hxi =>
      ⟨Set.mem_univ x, fun hxH => hxi (Set.mem_singleton_iff.mp (hLH ▸ ⟨hxL, hxH⟩))⟩
    set L_A : Set A := (Subtype.val : A → X) ⁻¹' L
    have hL_A : IsLine L_A :=
      isLine_preimage_of_isCompletion hPC.1 hL (fun hsub => (hmemA hz hzi).2 (by
        have hHflat : flatHull (Set.univ \ A) = H := by
          have : Set.univ \ A = H := by ext x; simp [A]
          rw [this, flatHull_eq_self hH.1]
        rw [← hHflat]; exact hsub hz))
    let zA : A := ⟨z, hmemA hz hzi⟩
    let uA : A := ⟨u, hmemA hu hui⟩
    let oA : A := ⟨o, hmemA ho hoi⟩
    let eA : A := ⟨e, hmemA he hei⟩
    have hzA : zA ∈ L_A := hz
    have huA : uA ∈ L_A := hu
    have hoA : oA ∈ L_A := ho
    have heA : eA ∈ L_A := he
    have hzuA : zA ≠ uA := fun h => hzu (congrArg Subtype.val h)
    have hoeA : oA ≠ eA := fun h => hoe (congrArg Subtype.val h)
    let := thalesianScalarDivisionRing hAffSp hThA
    let := proscalarField hPS
    let ψ := psiACenterRingEquiv hPC hAffSp hDesA
    let czu := coordChart hAffSp hDesA hL_A hzA huA hzuA
    let coe := coordChart hAffSp hDesA hL_A hoA heA hoeA
    intro p
    by_cases hpi : p = Procorps.infty
    · subst hpi
      have hi_oei := projCoordChart_infty hPS hPap hL ho he hi hoe hoi hei
      have hi_zui := projCoordChart_infty hPS hPap hL hz hu hi hzu hzi hui
      have hsym : φoei.symm Procorps.infty = ⟨i, hi⟩ := by
        rw [← hi_oei, φoei.symm_apply_apply]
      rw [hsym, hi_zui, Procorps.infty_mul ha_ne0 ha_nei, Procorps.infty_add hφo_ne]
    · have hpi' : p.1 ≠ inftyProscalar X := fun h => hpi (Subtype.ext h)
      let fp : FiniteProscalar X := ⟨p.1, ⟨p.2, hpi'⟩⟩
      let x := φoei.symm p
      have hxi : x.1 ≠ i := by
        intro h
        have hx_eq : x = ⟨i, hi⟩ := Subtype.ext h
        have := congrArg φoei hx_eq
        rw [φoei.apply_symm_apply, projCoordChart_infty hPS hPap hL ho he hi hoe hoi hei] at this
        exact hpi this
      let xA : A := ⟨x.1, hmemA x.2 hxi⟩
      have hxA : xA ∈ L_A := x.2
      have hpsi_oe : psiA hPC hAffSp fp = coe ⟨xA, hxA⟩ := by
        apply Subtype.ext
        rw [coordChart_val]
        exact psiA_eq_portion hPC hAffSp fp hiA
          (projCoordChart_symm_mem hPS hPap hL ho he hi hoe hoi hei p)
      have hφzui_ne : (φzui x).1 ≠ inftyProscalar X := by
        intro h
        have hx_i : φzui x = Procorps.infty := Subtype.ext h
        exact hxi (congrArg Subtype.val
          (φzui.injective (hx_i.trans
          (projCoordChart_infty hPS hPap hL hz hu hi hzu hzi hui).symm)))
      let fx : FiniteProscalar X := ⟨(φzui x).1, ⟨(φzui x).2, hφzui_ne⟩⟩
      let fo : FiniteProscalar X := ⟨(φzui ⟨o, ho⟩).1, ⟨(φzui ⟨o, ho⟩).2,
        fun h => hφo_ne (Subtype.ext h)⟩⟩
      let fe : FiniteProscalar X := ⟨(φzui ⟨e, he⟩).1, ⟨(φzui ⟨e, he⟩).2,
        fun h => hφe_ne (Subtype.ext h)⟩⟩
      have hpsi_zu_x : psiA hPC hAffSp fx = czu ⟨xA, hxA⟩ := by
        apply Subtype.ext
        rw [coordChart_val]
        have hLzu : line z u = L := hL.line_eq hz hu hzu
        have hq : IsProjQuad z x.1 u i :=
          ⟨isCollinearTriple_iff_mem_line.mpr ⟨hzu, hzi, hui, hLzu.symm ▸ hi⟩, hLzu.symm ▸ x.2⟩
        exact psiA_eq_portion hPC hAffSp fx hiA (mem_proportion_self hPS hq)
      have hpsi_zu_o : psiA hPC hAffSp fo = czu ⟨oA, hoA⟩ := by
        apply Subtype.ext
        rw [coordChart_val]
        have hLzu : line z u = L := hL.line_eq hz hu hzu
        have hq : IsProjQuad z o u i :=
          ⟨isCollinearTriple_iff_mem_line.mpr ⟨hzu, hzi, hui, hLzu.symm ▸ hi⟩, hLzu.symm ▸ ho⟩
        exact psiA_eq_portion hPC hAffSp fo hiA (mem_proportion_self hPS hq)
      have hpsi_zu_e : psiA hPC hAffSp fe = czu ⟨eA, heA⟩ := by
        apply Subtype.ext
        rw [coordChart_val]
        have hLzu : line z u = L := hL.line_eq hz hu hzu
        have hq : IsProjQuad z e u i :=
          ⟨isCollinearTriple_iff_mem_line.mpr ⟨hzu, hzi, hui, hLzu.symm ▸ hi⟩, hLzu.symm ▸ he⟩
        exact psiA_eq_portion hPC hAffSp fe hiA (mem_proportion_self hPS hq)
      have haff := coordChart_trans_affine hAffSp hDesA hL_A hzA huA hoA heA hzuA hoeA
        (psiA hPC hAffSp fp)
      have hcoe_symm : coe.symm (psiA hPC hAffSp fp) = ⟨xA, hxA⟩ := by
        rw [hpsi_oe, coe.symm_apply_apply]
      change czu (coe.symm (psiA hPC hAffSp fp)) =
        psiA hPC hAffSp fp * (czu ⟨eA, heA⟩ - czu ⟨oA, hoA⟩) + czu ⟨oA, hoA⟩ at haff
      rw [hcoe_symm, ← hpsi_zu_x, ← hpsi_zu_e, ← hpsi_zu_o] at haff
      have hring : ψ fx = ψ (fp * (fe - fo) + fo) := by
        apply Subtype.ext
        rw [map_add, map_mul, map_sub]
        exact haff
      have hfin_eq : fx = fp * (fe - fo) + fo := ψ.injective hring
      -- Translate `fx = fp * (fe - fo) + fo` in `FiniteProscalar X` back to `proscalarProfield hPS`
      have hadd_eq : ∀ (a b : FiniteProscalar X),
          ((⟨a.1, a.2.1⟩ : Proscalar X) + ⟨b.1, b.2.1⟩).1 = (a + b).1 := fun a b => by
        have ha : a.1 ≠ inftyProscalar X := a.2.2
        have hb : b.1 ≠ inftyProscalar X := b.2.2
        change ((proscalarEquivProjExt hPS).symm
          (projExtAdd (proscalarEquivProjExt hPS ⟨a.1, a.2.1⟩)
            (proscalarEquivProjExt hPS ⟨b.1, b.2.1⟩))).1 = _
        simp only [proscalarEquivProjExt, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
          ha, hb, ↓reduceDIte, projExtAdd]
      have hmul_eq : ∀ (a b : FiniteProscalar X),
          ((⟨a.1, a.2.1⟩ : Proscalar X) * ⟨b.1, b.2.1⟩).1 = (a * b).1 := fun a b => by
        have ha : a.1 ≠ inftyProscalar X := a.2.2
        have hb : b.1 ≠ inftyProscalar X := b.2.2
        change ((proscalarEquivProjExt hPS).symm
          (projExtMul (proscalarEquivProjExt hPS ⟨a.1, a.2.1⟩)
            (proscalarEquivProjExt hPS ⟨b.1, b.2.1⟩))).1 = _
        simp only [proscalarEquivProjExt, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
          ha, hb, ↓reduceDIte, projExtMul]
      have hneg_eq : ∀ (a : FiniteProscalar X),
          (Procorps.addInv (⟨a.1, a.2.1⟩ : Proscalar X)).1 = (-a).1 := fun a => by
        have hsum : (⟨a.1, a.2.1⟩ : Proscalar X) + ⟨(-a).1, (-a).2.1⟩ = 0 := by
          apply Subtype.ext
          rw [hadd_eq a (-a), add_neg_cancel]
          rfl
        exact congrArg Subtype.val (Procorps.addInv_unique hsum).symm
      apply Subtype.ext
      change fx.1 = _
      rw [hfin_eq, sub_eq_add_neg]
      have h1 : (φzui ⟨e, he⟩ + Procorps.addInv (φzui ⟨o, ho⟩)) =
          ⟨(fe + -fo).1, (fe + -fo).2.1⟩ := by
        apply Subtype.ext
        have hneg_fo : Procorps.addInv (φzui ⟨o, ho⟩) = ⟨(-fo).1, (-fo).2.1⟩ :=
          Subtype.ext (hneg_eq fo)
        rw [hneg_fo]
        exact hadd_eq fe (-fo)
      rw [h1]
      have h2 : p * (⟨(fe + -fo).1, (fe + -fo).2.1⟩ : Proscalar X) =
          ⟨(fp * (fe + -fo)).1, (fp * (fe + -fo)).2.1⟩ := by
        apply Subtype.ext
        exact hmul_eq fp (fe + -fo)
      rw [h2]
      exact (hadd_eq (fp * (fe + -fo)) fo).symm

/-- Lemma 25.3.2: `φ_{zui} ∘ φ_{iuz}⁻¹(p) = p⁻¹` for every proscalar `p`. -/
theorem projCoordChart_trans_inv (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    {L : Set X} (hL : IsLine L) {z u i : X}
    (hz : z ∈ L) (hu : u ∈ L) (hi : i ∈ L) (hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) :
    letI := proscalarProfield hPS
    let φzui := projCoordChart hPS hPap hL hz hu hi hzu hzi hui
    let φiuz := projCoordChart hPS hPap hL hi hu hz hui.symm hzi.symm hzu.symm
    (∀ p : Proscalar X, φzui (φiuz.symm p) = Procorps.mulInv p) ∧
    IsMobius (fun p : Proscalar X => φzui (φiuz.symm p)) := by
  let := proscalarProfield hPS
  let φzui := projCoordChart hPS hPap hL hz hu hi hzu hzi hui
  let φiuz := projCoordChart hPS hPap hL hi hu hz hui.symm hzi.symm hzu.symm
  suffices hform : ∀ p : Proscalar X, φzui (φiuz.symm p) = Procorps.mulInv p by
    refine ⟨hform, 1, 0, 0, true, Procorps.zero_ne_one.symm, Procorps.one_ne_infty,
      Procorps.zero_ne_infty, Procorps.zero_ne_infty, fun p => ?_⟩
    change φzui (φiuz.symm p) = _
    rw [hform p]
    simp [mobiusFun, Procorps.add_zero, Procorps.one_mul]
  have hLzu : line z u = L := hL.line_eq hz hu hzu
  have hLzi : line z i = L := hL.line_eq hz hi hzi
  have ht : IsCollinearTriple z u i :=
    isCollinearTriple_iff_mem_line.mpr ⟨hzu, hzi, hui, hLzu.symm ▸ hi⟩
  obtain ⟨P, hP, hPz, hPu, hPi, hPinv⟩ := exists_lineProjectivity_swap_zi_inv hPS ht
  have hPdom : Prod.fst '' P = L := (hP.dom_eq_line hzi hPz hPi).trans hLzi
  intro p
  set v := φiuz.symm p
  have hv_dom : v.1 ∈ Prod.fst '' P := hPdom.symm ▸ v.2
  obtain ⟨⟨v', w⟩, hvw, rfl⟩ := hv_dom
  have hq_z : IsProjQuad z v.1 u i := ⟨ht, hLzu.symm ▸ v.2⟩
  have hPap_z : IsPappianQuad z v.1 u i :=
    (isPappian_iff_forall_isPappianQuad hPS).mp hPap z v.1 u i hq_z
  have hinv_eq : proportion z w u i = proportionInv (proportion z v.1 u i) :=
    hPinv v.1 w (hLzi.symm ▸ v.2) hPap_z hvw
  have hq_i : IsProjQuad i v.1 u z :=
    ⟨isCollinearTriple_iff_mem_line.mpr ⟨hui.symm, hzi.symm, hzu.symm,
      (hL.line_eq hi hu hui.symm).symm ▸ hz⟩, (hL.line_eq hi hu hui.symm).symm ▸ v.2⟩
  have hq_w : IsProjQuad z w u i :=
    ⟨ht, hLzu.symm ▸ ((hP.rng_eq_line hzi.symm hPz hPi).trans (hL.line_eq hi hz hzi.symm) ▸
      ⟨(v.1, w), hvw, rfl⟩)⟩
  have hpeq : ProjEquiv i v.1 u z z w u i := ⟨P, hP, hPi, hvw, hPu, hPz⟩
  have hprop_eq : proportion i v.1 u z = proportion z w u i :=
    (proportion_eq_proportion_iff hPS hq_i hq_w).mpr hpeq
  have hp_val : p.1 = proportion i v.1 u z :=
    (congrArg Subtype.val (φiuz.apply_symm_apply p)).symm
  apply Subtype.ext
  rw [projCoordChart_val, proscalarProfield_mulInv_val hPS p, hp_val, hprop_eq, hinv_eq,
    proportionInv_inv hPS ⟨z, v.1, u, i, hq_z, rfl⟩]

/-- Theorem 25.3.3: Every transition function `φ_{oej} ∘ φ_{zui}⁻¹` between two coordinate charts
on a line `L` in a Pappian projective space is a Möbius transformation. -/
theorem isMobius_projCoordChart_trans (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    {L : Set X} (hL : IsLine L) {z u i o e j : X}
    (hz : z ∈ L) (hu : u ∈ L) (hi : i ∈ L) (ho : o ∈ L) (he : e ∈ L) (hj : j ∈ L)
    (hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) (hoe : o ≠ e) (hoj : o ≠ j) (hej : e ≠ j) :
    letI := proscalarProfield hPS
    let φzui := projCoordChart hPS hPap hL hz hu hi hzu hzi hui
    let φoej := projCoordChart hPS hPap hL ho he hj hoe hoj hej
    IsMobius (fun p : Proscalar X => φoej (φzui.symm p)) := by
  let := proscalarProfield hPS
  by_cases hij : i = j
  · subst hij
    exact (projCoordChart_trans_same_infty hPS hPap hL ho he hz hu hi hoe hoj hej hzu hzi hui).2
  · obtain ⟨w, hwL, hwi, hwj⟩ := hPS.isLong_three.exists_third_point hij
    have hwL' : w ∈ L := (hL.line_eq hi hj hij) ▸ hwL
    have h1 := (projCoordChart_trans_same_infty hPS hPap hL hj hwL' hz hu hi
      hwj.symm (Ne.symm hij) hwi hzu hzi hui).2
    have h2 := (projCoordChart_trans_inv hPS hPap hL hi hwL' hj hwi.symm hij hwj).2
    have h3 := (projCoordChart_trans_same_infty hPS hPap hL ho he hi hwL' hj
      hoe hoj hej hwi.symm hij hwj).2
    have hcomp := (h3.comp h2).comp h1
    convert hcomp using 1
    funext p
    simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- Lemma 25.3.4: A bijection `F : L ≃ Λ` between lines in a Pappian projective space is a line
projectivity iff `φ_{oej} ∘ F ∘ φ_{zui}⁻¹ = id`, where `(o, e, j) = F (z, u, i)`. -/
theorem isLineProjectivity_iff_projCoordChart_eq_id (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ) (F : L ≃ Λ)
    {z u i : X} (hz : z ∈ L) (hu : u ∈ L) (hi : i ∈ L)
    (hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) :
    let o := (F ⟨z, hz⟩).1
    let e := (F ⟨u, hu⟩).1
    let j := (F ⟨i, hi⟩).1
    have ho : o ∈ Λ := (F ⟨z, hz⟩).2
    have he : e ∈ Λ := (F ⟨u, hu⟩).2
    have hj : j ∈ Λ := (F ⟨i, hi⟩).2
    have hoe : o ≠ e := fun h => hzu (congrArg Subtype.val (F.injective (Subtype.ext h)))
    have hoj : o ≠ j := fun h => hzi (congrArg Subtype.val (F.injective (Subtype.ext h)))
    have hej : e ≠ j := fun h => hui (congrArg Subtype.val (F.injective (Subtype.ext h)))
    let φzui := projCoordChart hPS hPap hL hz hu hi hzu hzi hui
    let φoej := projCoordChart hPS hPap hΛ ho he hj hoe hoj hej
    IsLineProjectivity (equivGraph F) ↔ ∀ p : Proscalar X, φoej (F (φzui.symm p)) = p := by
  intro o e j ho he hj hoe hoj hej φzui φoej
  have hLzu : line z u = L := hL.line_eq hz hu hzu
  have hΛoe : line o e = Λ := hΛ.line_eq ho he hoe
  have ht_z : IsCollinearTriple z u i :=
    isCollinearTriple_iff_mem_line.mpr ⟨hzu, hzi, hui, hLzu.symm ▸ hi⟩
  have ht_o : IsCollinearTriple o e j :=
    isCollinearTriple_iff_mem_line.mpr ⟨hoe, hoj, hej, hΛoe.symm ▸ hj⟩
  constructor
  · intro hF p
    set x := φzui.symm p
    have hq_z : IsProjQuad z x.1 u i := ⟨ht_z, hLzu.symm ▸ x.2⟩
    have hq_o : IsProjQuad o (F x).1 e j := ⟨ht_o, hΛoe.symm ▸ (F x).2⟩
    have hpeq : ProjEquiv o (F x).1 e j z x.1 u i :=
      ⟨relInv (equivGraph F), hF.relInv,
        ⟨⟨z, hz⟩, rfl⟩, ⟨x, rfl⟩, ⟨⟨u, hu⟩, rfl⟩, ⟨⟨i, hi⟩, rfl⟩⟩
    apply Subtype.ext
    rw [projCoordChart_val]
    exact ((proportion_eq_proportion_iff hPS hq_o hq_z).mpr hpeq).trans
      (congrArg Subtype.val (φzui.apply_symm_apply p))
  · intro hid
    obtain ⟨P, hP, hPdom, hPrng, hPz, hPu, hPi, _⟩ :=
      exists_lineProjectivity_collinearTriple hPS ht_z ht_o
    have hPdom' : Prod.fst '' P = L := hPdom.trans hLzu
    have hPrng' : Prod.snd '' P = Λ := hPrng.trans hΛoe
    suffices heq : equivGraph F = P by rwa [heq]
    ext ⟨a, b⟩
    constructor
    · rintro ⟨x, hmem⟩
      injection hmem with h1 h2
      subst h1; subst h2
      have hx_dom : x.1 ∈ Prod.fst '' P := hPdom'.symm ▸ x.2
      obtain ⟨⟨x', y⟩, hxy, rfl⟩ := hx_dom
      have hyΛ : y ∈ Λ := hPrng' ▸ ⟨(x.1, y), hxy, rfl⟩
      have hq_z : IsProjQuad z x.1 u i := ⟨ht_z, hLzu.symm ▸ x.2⟩
      have hq_y : IsProjQuad o y e j := ⟨ht_o, hΛoe.symm ▸ hyΛ⟩
      have hq_Fx : IsProjQuad o (F x).1 e j := ⟨ht_o, hΛoe.symm ▸ (F x).2⟩
      have hpeq_y : ProjEquiv o y e j z x.1 u i :=
        ⟨relInv P, hP.relInv, hPz, hxy, hPu, hPi⟩
      have hprop_y : proportion o y e j = proportion z x.1 u i :=
        (proportion_eq_proportion_iff hPS hq_y hq_z).mpr hpeq_y
      have hprop_Fx : proportion o (F x).1 e j = proportion z x.1 u i := by
        have h1 := congrArg Subtype.val (hid (φzui x))
        rw [φzui.symm_apply_apply] at h1
        exact h1
      have hyeq : y = (F x).1 := by
        have h1 : φoej ⟨y, hyΛ⟩ = φoej (F x) := Subtype.ext (hprop_y.trans hprop_Fx.symm)
        exact congrArg Subtype.val (φoej.injective h1)
      rwa [← hyeq]
    · intro hab
      have haL : a ∈ L := hPdom' ▸ ⟨(a, b), hab, rfl⟩
      have hbΛ : b ∈ Λ := hPrng' ▸ ⟨(a, b), hab, rfl⟩
      have hq_z : IsProjQuad z a u i := ⟨ht_z, hLzu.symm ▸ haL⟩
      have hq_b : IsProjQuad o b e j := ⟨ht_o, hΛoe.symm ▸ hbΛ⟩
      have hpeq_b : ProjEquiv o b e j z a u i :=
        ⟨relInv P, hP.relInv, hPz, hab, hPu, hPi⟩
      have hprop_b : proportion o b e j = proportion z a u i :=
        (proportion_eq_proportion_iff hPS hq_b hq_z).mpr hpeq_b
      have hprop_Fa : proportion o (F ⟨a, haL⟩).1 e j = proportion z a u i := by
        have h1 := congrArg Subtype.val (hid (φzui ⟨a, haL⟩))
        rw [φzui.symm_apply_apply] at h1
        exact h1
      have hbeq : b = (F ⟨a, haL⟩).1 := by
        have h1 : φoej ⟨b, hbΛ⟩ = φoej (F ⟨a, haL⟩) := Subtype.ext (hprop_b.trans hprop_Fa.symm)
        exact congrArg Subtype.val (φoej.injective h1)
      exact ⟨⟨a, haL⟩, Prod.ext rfl hbeq⟩

/-- Lemma 25.3.6: For every line projectivity `F : L ≃ Λ` in a Pappian projective space,
`φ_{oej} ∘ F ∘ φ_{zui}⁻¹` is a Möbius transformation. -/
lemma isMobius_projCoordChart_of_isLineProjectivity (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ) (F : L ≃ Λ)
    (hF : IsLineProjectivity (equivGraph F))
    {z u i o e j : X} (hz : z ∈ L) (hu : u ∈ L) (hi : i ∈ L)
    (ho : o ∈ Λ) (he : e ∈ Λ) (hj : j ∈ Λ)
    (hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) (hoe : o ≠ e) (hoj : o ≠ j) (hej : e ≠ j) :
    letI := proscalarProfield hPS
    let φzui := projCoordChart hPS hPap hL hz hu hi hzu hzi hui
    let φoej := projCoordChart hPS hPap hΛ ho he hj hoe hoj hej
    IsMobius (fun p : Proscalar X => φoej (F (φzui.symm p))) := by
  let := proscalarProfield hPS
  let a := (F ⟨z, hz⟩).1
  let b := (F ⟨u, hu⟩).1
  let c := (F ⟨i, hi⟩).1
  have ha : a ∈ Λ := (F ⟨z, hz⟩).2
  have hb : b ∈ Λ := (F ⟨u, hu⟩).2
  have hc : c ∈ Λ := (F ⟨i, hi⟩).2
  have hab : a ≠ b := fun h => hzu (congrArg Subtype.val (F.injective (Subtype.ext h)))
  have hac : a ≠ c := fun h => hzi (congrArg Subtype.val (F.injective (Subtype.ext h)))
  have hbc : b ≠ c := fun h => hui (congrArg Subtype.val (F.injective (Subtype.ext h)))
  have hid := (isLineProjectivity_iff_projCoordChart_eq_id hPS hPap hL hΛ F
    hz hu hi hzu hzi hui).mp hF
  have htr := isMobius_projCoordChart_trans hPS hPap hΛ ha hb hc ho he hj hab hac hbc hoe hoj hej
  dsimp only at htr ⊢
  have heq : (fun p : Proscalar X =>
      projCoordChart hPS hPap hΛ ho he hj hoe hoj hej
        (F ((projCoordChart hPS hPap hL hz hu hi hzu hzi hui).symm p))) =
      (fun p : Proscalar X =>
      projCoordChart hPS hPap hΛ ho he hj hoe hoj hej
        ((projCoordChart hPS hPap hΛ ha hb hc hab hac hbc).symm p)) := by
    funext p
    congr 1
    exact ((Equiv.symm_apply_eq _).mpr (hid p).symm).symm
  rwa [heq]

/-- Theorem 25.3.5: A function `F : L → Λ` between lines in a Pappian projective space is a
line projectivity iff `φ_{oej} ∘ F ∘ φ_{zui}⁻¹` is a Möbius transformation. -/
theorem isLineProjectivity_iff_projCoordChart_isMobius (hPS : IsProjectiveSpace X)
    (hPap : IsPappian X) {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)
    {z u i o e j : X} (hz : z ∈ L) (hu : u ∈ L) (hi : i ∈ L)
    (ho : o ∈ Λ) (he : e ∈ Λ) (hj : j ∈ Λ)
    (hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) (hoe : o ≠ e) (hoj : o ≠ j) (hej : e ≠ j)
    (F : L → Λ) :
    letI := proscalarProfield hPS
    let φzui := projCoordChart hPS hPap hL hz hu hi hzu hzi hui
    let φoej := projCoordChart hPS hPap hΛ ho he hj hoe hoj hej
    (∃ eF : L ≃ Λ, (∀ x : L, eF x = F x) ∧ IsLineProjectivity (equivGraph eF)) ↔
      IsMobius (fun p : Proscalar X => φoej (F (φzui.symm p))) := by
  let := proscalarProfield hPS
  let φzui := projCoordChart hPS hPap hL hz hu hi hzu hzi hui
  let φoej := projCoordChart hPS hPap hΛ ho he hj hoe hoj hej
  constructor
  · rintro ⟨eF, heF, hProj⟩
    have hM := isMobius_projCoordChart_of_isLineProjectivity hPS hPap hL hΛ eF hProj
      hz hu hi ho he hj hzu hzi hui hoe hoj hej
    convert hM using 1
    funext p
    exact congrArg φoej (heF (φzui.symm p)).symm
  · intro hM
    let eF : L ≃ Λ := (φzui.trans hM.toPerm).trans φoej.symm
    have heF : ∀ x : L, eF x = F x := fun x => by
      change φoej.symm (φoej (F (φzui.symm (φzui x)))) = F x
      rw [φzui.symm_apply_apply, φoej.symm_apply_apply]
    refine ⟨eF, heF, ?_⟩
    let z' := (eF ⟨z, hz⟩).1
    let u' := (eF ⟨u, hu⟩).1
    let i' := (eF ⟨i, hi⟩).1
    have hz' : z' ∈ Λ := (eF ⟨z, hz⟩).2
    have hu' : u' ∈ Λ := (eF ⟨u, hu⟩).2
    have hi' : i' ∈ Λ := (eF ⟨i, hi⟩).2
    have hz'u' : z' ≠ u' := fun h => hzu (congrArg Subtype.val (eF.injective (Subtype.ext h)))
    have hz'i' : z' ≠ i' := fun h => hzi (congrArg Subtype.val (eF.injective (Subtype.ext h)))
    have hu'i' : u' ≠ i' := fun h => hui (congrArg Subtype.val (eF.injective (Subtype.ext h)))
    have hLzu : line z u = L := hL.line_eq hz hu hzu
    have hΛz'u' : line z' u' = Λ := hΛ.line_eq hz' hu' hz'u'
    have ht_z : IsCollinearTriple z u i :=
      isCollinearTriple_iff_mem_line.mpr ⟨hzu, hzi, hui, hLzu.symm ▸ hi⟩
    have ht_z' : IsCollinearTriple z' u' i' :=
      isCollinearTriple_iff_mem_line.mpr ⟨hz'u', hz'i', hu'i', hΛz'u'.symm ▸ hi'⟩
    obtain ⟨P, hP, hPdom, hPrng, hPz, hPu, hPi, _⟩ :=
      exists_lineProjectivity_collinearTriple hPS ht_z ht_z'
    have hPdom' : Prod.fst '' P = L := hPdom.trans hLzu
    have hPrng' : Prod.snd '' P = Λ := hPrng.trans hΛz'u'
    -- Package `P` as an `Equiv L Λ`
    have hex_P : ∀ x : L, ∃! y : Λ, (x.1, y.1) ∈ P := fun x => by
      have hx_dom : x.1 ∈ Prod.fst '' P := by rw [hPdom']; exact x.2
      obtain ⟨⟨a, b⟩, hab, ha⟩ := hx_dom
      dsimp only at ha
      subst ha
      have hbΛ : b ∈ Λ := by rw [← hPrng']; exact ⟨(x.1, b), hab, rfl⟩
      exact ⟨⟨b, hbΛ⟩, hab, fun y hy => Subtype.ext (hP.1.1 x.1 y.1 b hy hab)⟩
    have hex_Pinv : ∀ y : Λ, ∃! x : L, (x.1, y.1) ∈ P := fun y => by
      have hy_rng : y.1 ∈ Prod.snd '' P := by rw [hPrng']; exact y.2
      obtain ⟨⟨a, b⟩, hab, hb⟩ := hy_rng
      dsimp only at hb
      subst hb
      have haL : a ∈ L := by rw [← hPdom']; exact ⟨(a, y.1), hab, rfl⟩
      exact ⟨⟨a, haL⟩, hab, fun x hx => Subtype.ext (hP.1.2 x.1 a y.1 hx hab)⟩
    let eP : L ≃ Λ :=
      { toFun := fun x => Classical.choose (hex_P x)
        invFun := fun y => Classical.choose (hex_Pinv y)
        left_inv := fun x =>
          (Classical.choose_spec (hex_Pinv (Classical.choose (hex_P x)))).2 x
            (Classical.choose_spec (hex_P x)).1 |>.symm
        right_inv := fun y =>
          (Classical.choose_spec (hex_P (Classical.choose (hex_Pinv y)))).2 y
            (Classical.choose_spec (hex_Pinv y)).1 |>.symm }
    have heP_graph : equivGraph eP = P := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨x, hmem⟩
        injection hmem with h1 h2
        subst h1; subst h2
        exact (Classical.choose_spec (hex_P x)).1
      · intro hab
        have haL : a ∈ L := hPdom' ▸ ⟨(a, b), hab, rfl⟩
        have hbΛ : b ∈ Λ := hPrng' ▸ ⟨(a, b), hab, rfl⟩
        have h1 : eP ⟨a, haL⟩ = ⟨b, hbΛ⟩ :=
          ((Classical.choose_spec (hex_P ⟨a, haL⟩)).2 ⟨b, hbΛ⟩ hab).symm
        exact ⟨⟨a, haL⟩, Prod.ext rfl (congrArg Subtype.val h1).symm⟩
    have hP_proj : IsLineProjectivity (equivGraph eP) := heP_graph.symm ▸ hP
    have hMP := isMobius_projCoordChart_of_isLineProjectivity hPS hPap hL hΛ eP hP_proj
      hz hu hi ho he hj hzu hzi hui hoe hoj hej
    have heP_z : eP ⟨z, hz⟩ = eF ⟨z, hz⟩ :=
      ((Classical.choose_spec (hex_P ⟨z, hz⟩)).2 (eF ⟨z, hz⟩) hPz).symm
    have heP_u : eP ⟨u, hu⟩ = eF ⟨u, hu⟩ :=
      ((Classical.choose_spec (hex_P ⟨u, hu⟩)).2 (eF ⟨u, hu⟩) hPu).symm
    have heP_i : eP ⟨i, hi⟩ = eF ⟨i, hi⟩ :=
      ((Classical.choose_spec (hex_P ⟨i, hi⟩)).2 (eF ⟨i, hi⟩) hPi).symm
    have hmob_eq : (fun p : Proscalar X => φoej (eP (φzui.symm p))) =
        (fun p : Proscalar X => φoej (F (φzui.symm p))) := by
      apply isMobius_eq_of_eq_zero_one_infty hMP hM
      · have h0 := projCoordChart_zero hPS hPap hL hz hu hi hzu hzi hui
        rw [← h0, φzui.symm_apply_apply, heP_z, heF]
      · have h1 := projCoordChart_one hPS hPap hL hz hu hi hzu hzi hui
        rw [← h1, φzui.symm_apply_apply, heP_u, heF]
      · have hi_eq := projCoordChart_infty hPS hPap hL hz hu hi hzu hzi hui
        rw [← hi_eq, φzui.symm_apply_apply, heP_i, heF]
    have heF_eq_eP : eF = eP := by
      ext x
      have hx := congrFun hmob_eq (φzui x)
      rw [φzui.symm_apply_apply] at hx
      exact congrArg Subtype.val ((heF x).trans (φoej.injective hx).symm)
    rwa [heF_eq_eP]

end ProjCoordChart

end Liner
