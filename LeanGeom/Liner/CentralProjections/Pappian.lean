import LeanGeom.Liner.CentralProjections.Hessenberg
import LeanGeom.Liner.Pappian

/-!
# Line Projectivities in Pappian Projective Spaces (§23.5)

Formalizes Section 23.5 of *Liner Geometry*:
- Theorem 23.5.1 (`isLinePerspectivity_iff_fixes_inter_of_isPappian`, Pappus)
- Corollary 23.5.2 (`exists_comp_two_linePerspectivity_of_isPappian`, Pappus)
- Corollary 23.5.3 (`eq_idRel_iff_three_le_mk_fix_of_isPappian`)
- Theorem 23.5.4 (`isPappian_iff_existsUnique_lineProjectivity_collinearTriple`)
-/

universe u

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-- Helper: in a projective space, no plane has cardinality 10 (every finite projective plane
has cardinality `m * (m - 1) + 1 ≠ 10`). -/
private lemma mk_plane_ne_ten_of_isProjectiveSpace (hPS : IsProjectiveSpace X)
    {P : Set X} (hP : IsPlane P) : #P ≠ 10 := by
  intro h10
  have hFinP : P.Finite :=
    Cardinal.lt_aleph0_iff_set_finite.mp (by rw [h10]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨L, hL, hLP, q, hqP, hqL⟩ :=
    exists_line_and_point_not_mem_of_three_le_rank hP.1 (by rw [hP.2])
  have hFinL : L.Finite := hFinP.subset hLP
  set m := hFinL.toFinset.card
  -- Every line `M ⊆ P` has the same cardinality as `L` (via a central projection in `P`).
  have hline_mk : ∀ M : Set X, IsLine M → M ⊆ P → #M = #L := by
    intro M hM hMP
    by_cases hML : M = L
    · rw [hML]
    · have hex_o : ∃ o ∈ P, o ∉ M ∧ o ∉ L := by
        by_contra hall
        push Not at hall
        have hcov : P ⊆ ⋃ G ∈ ({M, L} : Finset (Set X)), G := by
          intro w hw
          simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop]
          by_cases hwM : w ∈ M
          · exact ⟨M, Or.inl rfl, hwM⟩
          · exact ⟨L, Or.inr rfl, hall w hw hwM⟩
        have hcard : (({M, L} : Finset (Set X)).card + 1 : ℕ) ≤ 3 := by
          have hle : ({M, L} : Finset (Set X)).card ≤ 2 := Finset.card_le_two
          omega
        have hLong : IsLong X ((({M, L} : Finset (Set X)).card + 1 : ℕ) : Cardinal.{u}) :=
          fun S hS => le_trans (by exact_mod_cast hcard) (hPS.isLong_three S hS)
        have hℱ : ∀ G ∈ ({M, L} : Finset (Set X)), IsFlat G := by
          intro G hG
          simp only [Finset.mem_insert, Finset.mem_singleton] at hG
          rcases hG with rfl | rfl
          · exact isFlat_of_isLine hM
          · exact isFlat_of_isLine hL
        obtain ⟨G, hGmem, hPG⟩ := exists_subset_of_subset_biUnion_flats hP.1
          (Finset.insert_nonempty _ _) hℱ hcov hLong
        simp only [Finset.mem_insert, Finset.mem_singleton] at hGmem
        have hrkG : rank G = 2 := by
          rcases hGmem with rfl | rfl
          · exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hM).2
          · exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
        have h32 : (3 : Cardinal.{u}) ≤ 2 := by
          calc
            (3 : Cardinal.{u}) = rank P := hP.2.symm
            _ ≤ rank G := rank_mono hPG
            _ = 2 := hrkG
        exact absurd h32 (by norm_num)
      rcases hex_o with ⟨o, hoP, hoM, hoL⟩
      have hML_eq : flatHull (M ∪ L) = P := by
        obtain ⟨x, hxM, hxL⟩ := hM.exists_mem_not_mem_of_ne hL hML
        have hPx : IsPlane (flatHull (insert x L)) := isPlane_flatHull_insert hL hxL
        have hsub1 : flatHull (insert x L) ⊆ flatHull (M ∪ L) := by
          apply flatHull_minimal (isFlat_flatHull _)
          intro z hz
          rcases hz with rfl | hzL
          · exact subset_flatHull _ (Or.inl hxM)
          · exact subset_flatHull _ (Or.inr hzL)
        have hsub2 : flatHull (M ∪ L) ⊆ P := flatHull_minimal hP.1 (Set.union_subset hMP hLP)
        have hrk : rank (flatHull (M ∪ L)) = 3 := by
          apply le_antisymm
          · calc
              rank (flatHull (M ∪ L)) ≤ rank P := rank_mono hsub2
              _ = 3 := hP.2
          · calc
              (3 : Cardinal.{u}) = rank (flatHull (insert x L)) := hPx.2.symm
              _ ≤ rank (flatHull (M ∪ L)) := rank_mono hsub1
        exact hPS.isRanked _ _ (isFlat_flatHull _) hP.1 hsub2 (hrk.trans hP.2.symm)
          (by rw [hrk]; exact Cardinal.natCast_lt_aleph0)
      have hcop : Coplanar M L := ⟨hM, hL, by rw [← rank_flatHull, hML_eq, hP.2]⟩
      obtain ⟨hF, hFdom, hFrng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective
        hcop (hML_eq.symm ▸ hoP) hoM hoL
      set F := centralProjRel M L o
      have hFinj : IsPartialInj F := hF.props.1
      have hdom_ex : ∀ x : M, ∃ y : X, (x.1, y) ∈ F := by
        intro x
        have hx : x.1 ∈ Prod.fst '' F := by rw [hFdom]; exact x.2
        rcases hx with ⟨⟨a, b⟩, hab, hax⟩
        dsimp only at hax; rw [hax] at hab; exact ⟨b, hab⟩
      have hrng_ex : ∀ y : L, ∃ x : X, (x, y.1) ∈ F := by
        intro y
        have hy : y.1 ∈ Prod.snd '' F := by rw [hFrng]; exact y.2
        rcases hy with ⟨⟨a, b⟩, hab, hby⟩
        dsimp only at hby; rw [hby] at hab; exact ⟨a, hab⟩
      exact Cardinal.mk_congr
        { toFun := fun x => ⟨Classical.choose (hdom_ex x), by
            rw [← hFrng]; exact ⟨(x.1, _), Classical.choose_spec (hdom_ex x), rfl⟩⟩
          invFun := fun y => ⟨Classical.choose (hrng_ex y), by
            rw [← hFdom]; exact ⟨(_, y.1), Classical.choose_spec (hrng_ex y), rfl⟩⟩
          left_inv := fun x => Subtype.ext (hFinj.2 _ _ _
            (Classical.choose_spec (hrng_ex _)) (Classical.choose_spec (hdom_ex x)))
          right_inv := fun y => Subtype.ext (hFinj.1 _ _ _
            (Classical.choose_spec (hdom_ex _)) (Classical.choose_spec (hrng_ex y))) }
  -- Partition `P \ {q}` by the lines `line q x` for `x ∈ L`.
  classical
  have hP_card : hFinP.toFinset.card = 10 := by
    have h1 : (hFinP.toFinset.card : Cardinal.{u}) = #P := by
      rw [← Cardinal.mk_coe_finset]
      exact Cardinal.mk_congr (Equiv.subtypeEquivRight fun _ => Set.Finite.mem_toFinset hFinP)
    rw [h10] at h1
    exact_mod_cast h1
  have hL_card : (m : Cardinal.{u}) = #L := by
    rw [← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr (Equiv.subtypeEquivRight fun _ => Set.Finite.mem_toFinset hFinL)
  have hpart : hFinP.toFinset.erase q =
      hFinL.toFinset.biUnion (fun x => (hFinP.toFinset.filter
      (fun z => z ∈ line q x)).erase q) := by
    ext z
    simp only [Finset.mem_erase, Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨hzq, hzP⟩
      obtain ⟨x, hxq, hxL⟩ := hPS.isProjective.inter_nonempty_of_subset_plane hP
        ⟨q, z, hzq.symm, rfl⟩ hL (hP.1 q hqP z hzP) hLP
      have hqx : q ≠ x := fun h => hqL (h ▸ hxL)
      have hz_qx : z ∈ line q x := mem_line_right_of_mem hxq hqx
      exact ⟨x, hxL, hzq, hzP, hz_qx⟩
    · rintro ⟨x, _, hzq, hzP, _⟩
      exact ⟨hzq, hzP⟩
  have hdisj : Set.PairwiseDisjoint (hFinL.toFinset : Set X)
      (fun x => (hFinP.toFinset.filter (fun z => z ∈ line q x)).erase q) := by
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro z hzx hzy
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_coe,
      Set.Finite.mem_toFinset] at hzx hzy hx hy
    have hEq : line q x = line q y := by
      have h1 : line q z = line q x := line_eq_of_mem (refl_left q x) hzx.2.2 hzx.1.symm
      have h2 : line q z = line q y := line_eq_of_mem (refl_left q y) hzy.2.2 hzy.1.symm
      exact h1.symm.trans h2
    have hqx : q ≠ x := fun h => hqL (h ▸ hx)
    have hEq2 : line x y = line q x := line_eq_of_mem (refl_right q x) (hEq ▸ refl_right q y) hxy
    exact hqL (isFlat_of_isLine hL x hx y hy (hEq2 ▸ refl_left q x))
  have hfiber : ∀ x ∈ hFinL.toFinset,
      ((hFinP.toFinset.filter (fun z => z ∈ line q x)).erase q).card = m - 1 := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    have hqx : q ≠ x := fun h => hqL (h ▸ hx)
    have hsub : line q x ⊆ P := hP.1 q hqP x (hLP hx)
    have hmk : #(line q x) = #L := hline_mk (line q x) ⟨q, x, hqx, rfl⟩ hsub
    have hflt_eq : (hFinP.toFinset.filter (fun z => z ∈ line q x) : Set X) = line q x := by
      ext z
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.Finite.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    have hflt_card : (hFinP.toFinset.filter (fun z => z ∈ line q x)).card = m := by
      have h1 : ((hFinP.toFinset.filter (fun z => z ∈ line q x)).card : Cardinal.{u}) = #L := by
        rw [← Cardinal.mk_coe_finset, ← hmk]
        exact Cardinal.mk_congr (Equiv.subtypeEquivRight fun z => by
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
          exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩)
      rw [← hL_card] at h1
      exact_mod_cast h1
    have hq_mem : q ∈ hFinP.toFinset.filter (fun z => z ∈ line q x) := by
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨hqP, refl_left q x⟩
    rw [Finset.card_erase_of_mem hq_mem, hflt_card]
  have hsum : 9 = m * (m - 1) := by
    have hq_in : q ∈ hFinP.toFinset := hFinP.mem_toFinset.mpr hqP
    have h1 : (hFinP.toFinset.erase q).card = 9 := by
      rw [Finset.card_erase_of_mem hq_in, hP_card]
    rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfiber,
      Finset.sum_const, smul_eq_mul] at h1
    exact h1.symm
  have hm_le : m ≤ 4 := by
    by_contra hgt
    push Not at hgt
    have : 5 * 4 ≤ m * (m - 1) := Nat.mul_le_mul hgt (by omega)
    omega
  interval_cases m <;> omega

/-- Helper: every Pappian projective space is Desarguesian. -/
private lemma isDesarguesian_of_isPappian_isProjectiveSpace (hPS : IsProjectiveSpace X)
    (hPap : IsPappian X) : IsDesarguesian X :=
  isDesarguesian_of_isPappian_isProaffine_isRegular hPap
    (isProaffine_of_isProjective hPS.isProjective)
    (isRegular_of_isStronglyRegular hPS.isStronglyRegular)
    (fun _ hP => mk_plane_ne_ten_of_isProjectiveSpace hPS hP)

/-- Theorem 23.5.1 (Pappus, ≈ 320 AD). A line projectivity `P` in a Pappian projective space is
a line perspectivity if and only if `dom[P] ∩ rng[P] ≠ ∅` and `P` fixes every point of
`dom[P] ∩ rng[P]`. -/
theorem isLinePerspectivity_iff_fixes_inter_of_isPappian (hPS : IsProjectiveSpace X)
    (hPap : IsPappian X) {P : Set (X × X)} (hP : IsLineProjectivity P) :
    IsLinePerspectivity P ↔
      (Prod.fst '' P ∩ Prod.snd '' P).Nonempty ∧
      ∀ x ∈ Prod.fst '' P ∩ Prod.snd '' P, (x, x) ∈ P := by
  constructor
  · intro hPersp
    obtain ⟨o, hPo⟩ := isLinePerspectivity_iff_exists.mp hPersp
    exact ⟨inter_nonempty_of_isLinePerspectivity hPS.isProjective hPersp, hPo.props.2.2.1⟩
  · rintro ⟨hinter, hfix⟩
    set L := Prod.fst '' P
    set L' := Prod.snd '' P
    have hL : IsLine L := hP.2.1
    have hL' : IsLine L' := hP.2.2.1
    by_cases hLL' : L = L'
    · have hPid : P = idRel L := by
        ext ⟨x, y⟩
        simp only [idRel, Set.mem_ofPred_eq]
        constructor
        · intro hxy
          have hxL : x ∈ L := ⟨(x, y), hxy, rfl⟩
          have hxx : (x, x) ∈ P := hfix x ⟨hxL, hLL' ▸ hxL⟩
          exact ⟨hxL, hP.1.1 x y x hxy hxx⟩
        · rintro ⟨hxL, rfl⟩
          exact hfix y ⟨hxL, hLL' ▸ hxL⟩
      have hne_univ : L ≠ Set.univ := by
        intro hEq
        have h32 : (3 : Cardinal.{u}) ≤ 2 := by
          calc
            (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := hPS.three_le_rank
            _ = rank L := by rw [hEq]
            _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
        exact absurd h32 (by norm_num)
      rw [hPid]
      have hfst : Prod.fst '' idRel L = L := by
        ext x; simp only [Set.mem_image, idRel, Set.mem_ofPred_eq, Prod.exists]
        exact ⟨fun ⟨_, _, ⟨hx, _⟩, h⟩ => h ▸ hx, fun hx => ⟨x, x, ⟨hx, rfl⟩, rfl⟩⟩
      have hsnd : Prod.snd '' idRel L = L := by
        ext y; simp only [Set.mem_image, idRel, Set.mem_ofPred_eq, Prod.exists]
        exact ⟨fun ⟨_, _, ⟨hx, h1⟩, h2⟩ => h2 ▸ h1 ▸ hx, fun hy => ⟨y, y, ⟨hy, rfl⟩, rfl⟩⟩
      exact ⟨idRel_isCentralProj (isFlat_of_isLine hL) hne_univ,
        hfst.symm ▸ hL, hsnd.symm ▸ hL⟩
    · have hDes : IsDesarguesian X := isDesarguesian_of_isPappian_isProjectiveSpace hPS hPap
      obtain ⟨R, R', hR, hR', hRdom, hRmid, hR'rng, hP_eq⟩ :=
        (hessenberg_lineProjectivity hPS hDes hP).2 hLL'
      set Λ := Prod.snd '' R
      have hΛ : IsLine Λ := hR.2.2
      by_cases hconc3 : (L ∩ Λ ∩ L').Nonempty
      · rw [hP_eq]
        exact (isDesarguesian_iff_comp_linePerspectivity hPS).mp hDes L Λ L' R R'
          hL hΛ hL' hconc3 hLL' hR hR' hRdom rfl hRmid.symm hR'rng
      · push Not at hconc3
        have hdisj : L ∩ Λ ∩ L' = ∅ := hconc3
        obtain ⟨o, hRo⟩ := isLinePerspectivity_iff_exists.mp hR
        obtain ⟨b', hR'b⟩ := isLinePerspectivity_iff_exists.mp hR'
        have hR_props := hRo.props
        have hR'_props := hR'b.props
        have hoL : o ∉ L := fun h => hR_props.2.2.2.1 (Or.inl (hRdom.symm ▸ h))
        have hoΛ : o ∉ Λ := fun h => hR_props.2.2.2.1 (Or.inr h)
        have hb'Λ : b' ∉ Λ := fun h => hR'_props.2.2.2.1 (Or.inl (hRmid ▸ h))
        have hb'L' : b' ∉ L' := fun h => hR'_props.2.2.2.1 (Or.inr (hR'rng.symm ▸ h))
        rcases hinter with ⟨c, hcL, hcL'⟩
        obtain ⟨a', ha'L, ha'Λ⟩ := inter_nonempty_of_isLinePerspectivity hPS.isProjective hR
        have ha'L' : a' ∈ L := by change a' ∈ Prod.fst '' P; rw [← hRdom]; exact ha'L
        obtain ⟨b, hbΛ, hbL'⟩ := inter_nonempty_of_isLinePerspectivity hPS.isProjective hR'
        have hbΛ' : b ∈ Λ := by rw [hRmid]; exact hbΛ
        have hbL'' : b ∈ L' := by change b ∈ Prod.snd '' P; rw [← hR'rng]; exact hbL'
        have hcΛ : c ∉ Λ := fun h => not_mem_of_inter_eq_empty hdisj ⟨hcL, h⟩ hcL'
        have ha'_notL' : a' ∉ L' := fun h => not_mem_of_inter_eq_empty hdisj ⟨ha'L', ha'Λ⟩ h
        have hb_notL : b ∉ L := fun h => not_mem_of_inter_eq_empty hdisj ⟨h, hbΛ'⟩ hbL''
        have hca' : c ≠ a' := fun h => hcΛ (h ▸ ha'Λ)
        have hcb : c ≠ b := fun h => hcΛ (h ▸ hbΛ')
        have ha'b : a' ≠ b := fun h => ha'_notL' (h ▸ hbL'')
        have hL_eq : L = line a' c := (hL.line_eq ha'L' hcL hca'.symm).symm
        have hL'_eq : L' = line b c := (hL'.line_eq hbL'' hcL' hcb.symm).symm
        have hΛ_eq : Λ = line a' b := (hΛ.line_eq ha'Λ hbΛ' ha'b).symm
        have hconcLL' : Concurrent L L' :=
          Concurrent.of_inter_nonempty_ne hL hL' hLL' ⟨c, hcL, hcL'⟩
        have hPlane : IsPlane (flatHull (L ∪ L')) := hconcLL'.isPlane_flatHull_union
        have hL_sub : L ⊆ flatHull (L ∪ L') := Set.subset_union_left.trans (subset_flatHull _)
        have hL'_sub : L' ⊆ flatHull (L ∪ L') := Set.subset_union_right.trans (subset_flatHull _)
        have hΛ_sub : Λ ⊆ flatHull (L ∪ L') :=
          hΛ_eq ▸ hPlane.1 a' (hL_sub ha'L') b (hL'_sub hbL'')
        have hLΛ_ne : L ≠ Λ := fun h => hcΛ (h ▸ hcL)
        have hΛL'_ne : Λ ≠ L' := fun h => hcΛ (h ▸ hcL')
        have hoP : o ∈ flatHull (L ∪ L') := by
          have ho1 : o ∈ flatHull (L ∪ Λ) := by
            have h := hR_props.2.2.2.2.2 (by rw [hRdom]; exact hLΛ_ne)
            rwa [hRdom] at h
          exact flatHull_minimal hPlane.1 (Set.union_subset hL_sub hΛ_sub) ho1
        have hb'P : b' ∈ flatHull (L ∪ L') := by
          have hb1 : b' ∈ flatHull (Λ ∪ L') := by
            have h := hR'_props.2.2.2.2.2 (by rw [← hRmid, hR'rng]; exact hΛL'_ne)
            rwa [← hRmid, hR'rng] at h
          exact flatHull_minimal hPlane.1 (Set.union_subset hΛ_sub hL'_sub) hb1
        -- Show `o ∈ line b' c` and `b' ∈ line o c`.
        have hcc : (c, c) ∈ relComp R' R := hP_eq ▸ hfix c ⟨hcL, hcL'⟩
        rcases hcc with ⟨lam, hclam, hlamc⟩
        have hlamΛ : lam ∈ Λ := ⟨(c, lam), hclam, rfl⟩
        have hlamc_ne : lam ≠ c := fun h => hcΛ (h ▸ hlamΛ)
        have hlam_oc : lam ∈ line o c := (hRo.1.2 ▸ hclam).2.2
        have hc_b'lam : c ∈ line b' lam := (hR'b.1.2 ▸ hlamc).2.2
        have hob'c : o ∈ line b' c := by
          have ho_clam : o ∈ line c lam := mem_line_left_of_mem hlam_oc hlamc_ne.symm
          have hEq : line b' c = line c lam :=
            line_eq_of_mem (line_comm lam c ▸ mem_line_left_of_mem hc_b'lam hlamc_ne)
              (refl_left c lam) (fun h => hb'L' (h ▸ hcL'))
          exact hEq.symm ▸ ho_clam
        have hb'_oc : b' ∈ line o c :=
          line_comm c o ▸ mem_line_left_of_mem hob'c (fun h => hoL (h ▸ hcL))
        -- Handle `o = b'` directly.
        by_cases hob' : o = b'
        · subst hob'
          have hcop : Coplanar L L' := ⟨hL, hL', by rw [← rank_flatHull, hPlane.2]⟩
          obtain ⟨hF, hFdom, hFrng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective
            hcop hoP hoL hb'L'
          set F := centralProjRel L L' o
          have hEq : P = F := by
            have hsub : P ⊆ F := by
              rintro ⟨x, z⟩ hxz
              rw [hP_eq] at hxz
              rcases hxz with ⟨y, hxy, hyz⟩
              have hxL : x ∈ L := by
                change x ∈ Prod.fst '' P; rw [← hRdom]; exact ⟨(x, y), hxy, rfl⟩
              have hzL' : z ∈ L' := by
                change z ∈ Prod.snd '' P; rw [← hR'rng]; exact ⟨(y, z), hyz, rfl⟩
              refine ⟨hxL, hzL', ?_⟩
              have hy_ox : y ∈ line o x := (hRo.1.2 ▸ hxy).2.2
              have hz_oy : z ∈ line o y := (hR'b.1.2 ▸ hyz).2.2
              have hoy : o ≠ y := fun h => hoΛ (h ▸ ⟨(x, y), hxy, rfl⟩)
              exact (line_eq_of_mem (refl_left o x) hy_ox hoy) ▸ hz_oy
            apply Set.Subset.antisymm hsub
            rintro ⟨x, z⟩ hxz
            obtain ⟨⟨x', z'⟩, hxz', hx'⟩ := show x ∈ Prod.fst '' P from hxz.1
            dsimp only at hx'; rw [hx'] at hxz'
            exact (hF.1.1 x z z' hxz (hsub hxz')).symm ▸ hxz'
          rw [hEq]
          exact hF.isLinePerspectivity
        · -- `o ≠ b'`. Intersect `line o b` and `line b' a'` in `flatHull (L ∪ L')`.
          have hob : o ≠ b := fun h => hoΛ (h ▸ hbΛ')
          have hb'a' : b' ≠ a' := fun h => hb'Λ (h ▸ ha'Λ)
          obtain ⟨c', hc'_ob, hc'_b'a'⟩ := hPS.isProjective.inter_nonempty_of_subset_plane hPlane
            ⟨o, b, hob, rfl⟩ ⟨b', a', hb'a', rfl⟩
            (hPlane.1 o hoP b (hL'_sub hbL'')) (hPlane.1 b' hb'P a' (hL_sub ha'L'))
          have hc'Λ : c' ∉ Λ := by
            intro hc'Λ
            have hc'b : c' = b := by
              by_contra hne
              have hEq : line b c' = Λ := hΛ.line_eq hbΛ' hc'Λ (Ne.symm hne)
              exact hoΛ (hEq ▸ mem_line_left_of_mem hc'_ob (Ne.symm hne))
            have hc'a' : c' = a' := by
              by_contra hne
              have hEq : line a' c' = Λ := hΛ.line_eq ha'Λ hc'Λ (Ne.symm hne)
              exact hb'Λ (hEq ▸ mem_line_left_of_mem hc'_b'a' (Ne.symm hne))
            exact ha'b (hc'a'.symm.trans hc'b)
          have hc'L : c' ∉ L := by
            intro hc'L
            have hc'a' : c' ≠ a' := fun h => hc'Λ (h ▸ ha'Λ)
            have hEq : line a' c' = L := hL.line_eq ha'L' hc'L hc'a'.symm
            have hb'L : b' ∈ L := hEq ▸ mem_line_left_of_mem hc'_b'a' hc'a'.symm
            exact hoL (isFlat_of_isLine hL b' hb'L c hcL hob'c)
          have hc'L' : c' ∉ L' := by
            intro hc'L'
            have hc'b : c' ≠ b := fun h => hc'Λ (h ▸ hbΛ')
            have hEq : line b c' = L' := hL'.line_eq hbL'' hc'L' hc'b.symm
            have hoL' : o ∈ L' := hEq ▸ mem_line_left_of_mem hc'_ob hc'b.symm
            exact hb'L' (isFlat_of_isLine hL' o hoL' c hcL' hb'_oc)
          have hc'P : c' ∈ flatHull (L ∪ L') := hPlane.1 o hoP b (hL'_sub hbL'') hc'_ob
          have hcop : Coplanar L L' := ⟨hL, hL', by rw [← rank_flatHull, hPlane.2]⟩
          obtain ⟨hP', hP'dom, hP'rng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective
            hcop hc'P hc'L hc'L'
          set P' := centralProjRel L L' c'
          have hP'_sub : P' ⊆ P := by
            rintro ⟨x, a⟩ hxa
            have hxL : x ∈ L := hxa.1
            have haL' : a ∈ L' := hxa.2.1
            have ha_c'x : a ∈ line c' x := hxa.2.2
            by_cases hxc : x = c
            · subst hxc
              have hac : a = x := hP'.1.1 x a x hxa ⟨hcL, hcL', refl_right c' x⟩
              exact hac ▸ hfix x ⟨hcL, hcL'⟩
            · by_cases hxa' : x = a'
              · subst hxa'
                have hx_R : (x, x) ∈ R := hR_props.2.2.1 x ⟨hRdom.symm ▸ hxL, ha'Λ⟩
                have hEq : line c' x = line b' x :=
                  line_eq_of_mem hc'_b'a' (refl_right b' x) (fun h => hc'Λ (h ▸ ha'Λ))
                have hxa_R' : (x, a) ∈ R' := by
                  rw [hR'b.1.2]; exact ⟨hRmid ▸ ha'Λ, hR'rng.symm ▸ haL', hEq ▸ ha_c'x⟩
                rw [hP_eq]; exact ⟨x, hx_R, hxa_R'⟩
              · by_cases hab : a = b
                · subst hab
                  have ha_R' : (a, a) ∈ R' := hR'_props.2.2.1 a ⟨hRmid ▸ hbΛ', hR'rng.symm ▸ haL'⟩
                  have hc'a : c' ≠ a := fun h => hc'Λ (h ▸ hbΛ')
                  have hEq : line c' a = line o a :=
                    line_eq_of_mem hc'_ob (refl_right o a) hc'a
                  have hx_oa : x ∈ line o a := hEq ▸ mem_line_right_of_mem ha_c'x hc'a
                  have hxa_R : (x, a) ∈ R := by
                    rw [hRo.1.2]
                    exact ⟨hRdom.symm ▸ hxL, hbΛ',
                      mem_line_right_of_mem hx_oa (fun h => hoL (h ▸ hxL))⟩
                  rw [hP_eq]; exact ⟨a, hxa_R, ha_R'⟩
                · -- General case: apply `hPap` to `L'` (`a, b, c`) and `line a' b'` (`a', b', c'`).
                  have hac : a ≠ c := by
                    intro h; subst h
                    exact hxc (hP'.props.1.2 x a a hxa ⟨hcL, hcL', refl_right c' a⟩)
                  have hc'b' : c' ≠ b' := by
                    intro h; subst h
                    have ho_ne : c' ≠ o := fun h' => hob' h'.symm
                    have hEq1 : line c' o = line o b :=
                      line_eq_of_mem hc'_ob (refl_left o b) ho_ne
                    have hEq2 : line c' o = line o c :=
                      line_eq_of_mem hb'_oc (refl_left o c) ho_ne
                    have hb_oc : b ∈ line o c := hEq2 ▸ (hEq1.symm ▸ refl_right o b)
                    have hEq3 : line b c = line o c :=
                      line_eq_of_mem hb_oc (refl_right o c) hcb.symm
                    exact hc'L' (hL'_eq ▸ (hEq3.symm ▸ hb'_oc))
                  set M := line a' b'
                  have hM : IsLine M := ⟨a', b', hb'a'.symm, rfl⟩
                  have hMP : M ⊆ flatHull (L ∪ L') :=
                    hPlane.1 a' (hL_sub ha'L') b' hb'P
                  have hL'M : L' ≠ M := fun h => ha'_notL' (h ▸ refl_left a' b')
                  have hconcM : Concurrent L' M :=
                    Concurrent.of_inter_nonempty_ne hL' hM hL'M
                      (hPS.isProjective.inter_nonempty_of_subset_plane hPlane hL' hM hL'_sub hMP)
                  have hb_notM : b ∉ M := by
                    intro hbM
                    have hEq : line a' b = M := hM.line_eq (refl_left a' b') hbM ha'b
                    exact hb'Λ (hΛ_eq ▸ (hEq ▸ refl_right a' b'))
                  have hc_notM : c ∉ M := by
                    intro hcM
                    have hEq : line a' c = M := hM.line_eq (refl_left a' b') hcM hca'.symm
                    have hb'L : b' ∈ L := hL_eq ▸ (hEq ▸ refl_right a' b')
                    exact hoL (isFlat_of_isLine hL b' hb'L c hcL hob'c)
                  have ha_notM : a ∉ M := by
                    intro haM
                    have hc'M : c' ∈ M := show c' ∈ line a' b' from line_comm b' a' ▸ hc'_b'a'
                    have hEq : line c' a = M := hM.line_eq hc'M haM (fun h => hc'L' (h ▸ haL'))
                    have hxM : x ∈ M :=
                      hEq ▸ mem_line_right_of_mem ha_c'x (fun h => hc'L' (h ▸ haL'))
                    exact hxa' (by
                      by_contra hne
                      have hEq2 : line a' x = M := hM.line_eq (refl_left a' b') hxM (Ne.symm hne)
                      have hEq3 : line a' x = L := hL.line_eq ha'L' hxL (Ne.symm hne)
                      exact hc_notM (hEq2.symm ▸ (hEq3 ▸ hcL)))
                  have hc'M : c' ∈ M := show c' ∈ line a' b' from line_comm b' a' ▸ hc'_b'a'
                  -- Find `y = (R')⁻¹(a) ∈ Λ`.
                  obtain ⟨⟨y, a0⟩, hya_R', ha0⟩ :=
                    show a ∈ Prod.snd '' R' by rw [hR'rng]; exact haL'
                  dsimp only at ha0; rw [ha0] at hya_R'
                  have hyΛ : y ∈ Λ := hRmid ▸ ⟨(y, a), hya_R', rfl⟩
                  have hy_ab' : y ∈ line a b' :=
                    line_comm b' a ▸ mem_line_right_of_mem (hR'b.1.2 ▸ hya_R').2.2
                      (fun h => hb'L' (h ▸ haL'))
                  have hy_a'b : y ∈ line a' b := hΛ_eq ▸ hyΛ
                  have hx_ac' : x ∈ line a c' :=
                    line_comm c' a ▸ mem_line_right_of_mem ha_c'x (fun h => hc'L' (h ▸ haL'))
                  have hx_a'c : x ∈ line a' c := hL_eq ▸ hxL
                  have ho_bc' : o ∈ line b c' :=
                    mem_line_left_of_mem hc'_ob (fun h => hc'L' (h ▸ hbL''))
                  have hPapT := hPap L' M hconcM a b c a' b' c'
                    ⟨haL', ha_notM⟩ ⟨hbL'', hb_notM⟩ ⟨hcL', hc_notM⟩ hab hac hcb.symm
                    ⟨refl_left a' b', ha'_notL'⟩ ⟨refl_right a' b', hb'L'⟩ ⟨hc'M, hc'L'⟩
                    hb'a'.symm (fun h => hc'Λ (h ▸ ha'Λ)) hc'b'.symm
                  set T := (line a b' ∩ line a' b) ∪ (line a c' ∩ line a' c) ∪
                    (line b c' ∩ line b' c)
                  have hyT : y ∈ T := Or.inl (Or.inl ⟨hy_ab', hy_a'b⟩)
                  have hxT : x ∈ T := Or.inl (Or.inr ⟨hx_ac', hx_a'c⟩)
                  have hoT : o ∈ T := Or.inr ⟨ho_bc', hob'c⟩
                  have hrk2 : rank T = 2 := by
                    rcases hPapT with h0 | h2
                    · exact absurd h0 (rank_ne_zero_of_nonempty ⟨o, hoT⟩)
                    · exact h2
                  have hLT : IsLine (flatHull T) := by
                    rw [isLine_iff_isFlat_and_rank_eq_two]
                    exact ⟨isFlat_flatHull T, by rw [rank_flatHull]; exact hrk2⟩
                  have hox : o ≠ x := fun h => hoL (h ▸ hxL)
                  have hy_ox : y ∈ line o x :=
                    (hLT.line_eq (subset_flatHull T hoT) (subset_flatHull T hxT) hox) ▸
                      subset_flatHull T hyT
                  have hxy_R : (x, y) ∈ R := by
                    rw [hRo.1.2]; exact ⟨hRdom.symm ▸ hxL, hyΛ, hy_ox⟩
                  rw [hP_eq]; exact ⟨y, hxy_R, hya_R'⟩
          have hEq : P = P' := by
            apply Set.Subset.antisymm _ hP'_sub
            rintro ⟨x, z⟩ hxz
            obtain ⟨⟨x', z'⟩, hxz', hx'⟩ :=
              show x ∈ Prod.fst '' P' by rw [hP'dom]; exact ⟨(x, z), hxz, rfl⟩
            dsimp only at hx'; rw [hx'] at hxz'
            exact (hP.1.1 x z z' hxz (hP'_sub hxz')).symm ▸ hxz'
          rw [hEq]
          exact hP'.isLinePerspectivity

/-- Corollary 23.5.2 (Pappus, ≈ 320 AD). Every line projectivity between distinct lines in a
Pappian projective space is the composition of two line perspectivities. -/
theorem exists_comp_two_linePerspectivity_of_isPappian (hPS : IsProjectiveSpace X)
    (hPap : IsPappian X) {P : Set (X × X)} (hP : IsLineProjectivity P)
    (hne : Prod.fst '' P ≠ Prod.snd '' P) :
    ∃ P₁ P₂ : Set (X × X), IsLinePerspectivity P₁ ∧ IsLinePerspectivity P₂ ∧
      Prod.fst '' P₁ = Prod.fst '' P ∧ Prod.snd '' P₁ = Prod.fst '' P₂ ∧
      Prod.snd '' P₂ = Prod.snd '' P ∧ P = relComp P₂ P₁ :=
  (hessenberg_lineProjectivity hPS
    (isDesarguesian_of_isPappian_isProjectiveSpace hPS hPap) hP).2 hne

/-- Corollary 23.5.3. A line projectivity `P` in a Pappian projective space is the identity on
`dom[P]` if and only if `P` has at least three fixed points. -/
theorem eq_idRel_iff_three_le_mk_fix_of_isPappian (hPS : IsProjectiveSpace X)
    (hPap : IsPappian X) {P : Set (X × X)} (hP : IsLineProjectivity P) :
    P = idRel (Prod.fst '' P) ↔ (3 : Cardinal.{u}) ≤ #{x : X | (x, x) ∈ P} := by
  constructor
  · intro hEq
    have hsub : Prod.fst '' P ⊆ {x : X | (x, x) ∈ P} := by
      intro x hx; rw [hEq]; exact ⟨hx, rfl⟩
    exact (hPS.isLong_three _ hP.2.1).trans (Cardinal.mk_le_mk_of_subset hsub)
  · intro h3
    have h2 : (2 : Cardinal.{u}) ≤ #{x : X | (x, x) ∈ P} :=
      (by norm_num : (2 : Cardinal.{u}) ≤ 3).trans h3
    obtain ⟨a, ha, b, hb, hab⟩ := exists_pair_ne_of_two_le_mk h2
    have hex_c : ∃ c : X, (c, c) ∈ P ∧ c ≠ a ∧ c ≠ b := by
      by_contra hall
      push Not at hall
      have hsub : {x : X | (x, x) ∈ P} ⊆ ({a, b} : Set X) := by
        intro x hx
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr (hall x hx hxa)
      have hle2 : #{x : X | (x, x) ∈ P} ≤ 2 :=
        (Cardinal.mk_le_mk_of_subset hsub).trans (mk_pair_le_two a b)
      exact absurd (h3.trans hle2) (by norm_num)
    rcases hex_c with ⟨c, hc, hca, hcb⟩
    set L := Prod.fst '' P
    have hL : IsLine L := hP.2.1
    have hL' : IsLine (Prod.snd '' P) := hP.2.2.1
    have haL : a ∈ L := ⟨(a, a), ha, rfl⟩
    have hbL : b ∈ L := ⟨(b, b), hb, rfl⟩
    have hcL : c ∈ L := ⟨(c, c), hc, rfl⟩
    have hdom_rng : L = Prod.snd '' P :=
      hL.eq_of_mem_two hL' haL hbL ⟨(a, a), ha, rfl⟩ ⟨(b, b), hb, rfl⟩ hab
    -- Pick a line `L'` with `L' ∩ L = {a}` and points `b', c' ∈ L' \ {a}`.
    have hex_p : ∃ p : X, p ∉ L := by
      by_contra hall
      push Not at hall
      have hEq : L = Set.univ := Set.eq_univ_of_forall hall
      have h32 : (3 : Cardinal.{u}) ≤ 2 := by
        calc
          (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := hPS.three_le_rank
          _ = rank L := by rw [hEq]
          _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
      exact absurd h32 (by norm_num)
    rcases hex_p with ⟨b', hb'L⟩
    have hb'a : b' ≠ a := fun h => hb'L (h ▸ haL)
    set L' := line a b'
    have hL'2 : IsLine L' := ⟨a, b', hb'a.symm, rfl⟩
    have hLL' : L ≠ L' := fun h => hb'L (h ▸ refl_right a b')
    obtain ⟨c', hc'L', hc'a, hc'b'⟩ := IsLong.exists_third_point hPS.isLong_three hb'a.symm
    have hconc : Concurrent L L' :=
      Concurrent.of_inter_nonempty_ne hL hL'2 hLL' ⟨a, haL, refl_left a b'⟩
    have hPlane : IsPlane (flatHull (L ∪ L')) := hconc.isPlane_flatHull_union
    have hbb' : b ≠ b' := fun h => hb'L (h ▸ hbL)
    have hcc' : c ≠ c' := by
      intro h; subst h
      exact hLL' (hL.eq_of_mem_two hL'2 haL hcL (refl_left a b') hc'L' hc'a.symm)
    obtain ⟨o, ho_bb', ho_cc'⟩ := hPS.isProjective.inter_nonempty_of_subset_plane hPlane
      ⟨b, b', hbb', rfl⟩ ⟨c, c', hcc', rfl⟩
      (hPlane.1 b (subset_flatHull _ (Or.inl hbL)) b' (subset_flatHull _
      (Or.inr (refl_right a b'))))
      (hPlane.1 c (subset_flatHull _ (Or.inl hcL)) c' (subset_flatHull _ (Or.inr hc'L')))
    have hoL : o ∉ L := by
      intro hoL
      by_cases hob : o = b
      · subst hob
        have hEq : line o c = L := hL.line_eq hbL hcL hcb.symm
        have hc'L : c' ∈ L := hEq ▸ (line_comm c o ▸ mem_line_right_of_mem ho_cc' hcb)
        exact hLL' (hL.eq_of_mem_two hL'2 haL hc'L (refl_left a b') hc'L' hc'a.symm)
      · have hEq : line b o = L := hL.line_eq hbL hoL (Ne.symm hob)
        exact hb'L (hEq ▸ mem_line_right_of_mem ho_bb' (Ne.symm hob))
    have hoL' : o ∉ L' := by
      intro hoL'
      by_cases hob' : o = b'
      · subst hob'
        have hEq : line o c' = L' := hL'2.line_eq (refl_right a o) hc'L' hc'b'.symm
        have hcL' : c ∈ L' := hEq ▸ (line_comm c' o ▸ mem_line_left_of_mem ho_cc' hc'b')
        exact hLL' (hL.eq_of_mem_two hL'2 haL hcL (refl_left a o) hcL' hca.symm)
      · have hEq : line b' o = L' := hL'2.line_eq (refl_right a b') hoL' (Ne.symm hob')
        have hbL' : b ∈ L' := hEq ▸ mem_line_left_of_mem ho_bb' (Ne.symm hob')
        exact hLL' (hL.eq_of_mem_two hL'2 haL hbL (refl_left a b') hbL' hab)
    have hcop : Coplanar L L' := ⟨hL, hL'2, by rw [← rank_flatHull, hPlane.2]⟩
    have hoP : o ∈ flatHull (L ∪ L') :=
      hPlane.1 b (subset_flatHull _ (Or.inl hbL)) b'
      (subset_flatHull _ (Or.inr (refl_right a b'))) ho_bb'
    obtain ⟨hR, hRdom, hRrng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective
      hcop hoP hoL hoL'
    set R := centralProjRel L L' o
    have hmid : Prod.snd '' P = Prod.fst '' R := hdom_rng.symm.trans hRdom.symm
    have hRP_proj : IsLineProjectivity (relComp R P) :=
      hR.isLinePerspectivity.isLineProjectivity.comp hP hmid
    obtain ⟨hRPdom, hRPrng⟩ := relComp_dom_rng_of_eq hmid
    have hRP_persp : IsLinePerspectivity (relComp R P) := by
      rw [isLinePerspectivity_iff_fixes_inter_of_isPappian hPS hPap hRP_proj]
      have ha_aa : (a, a) ∈ relComp R P := ⟨a, ha, ⟨haL, refl_left a b', refl_right o a⟩⟩
      refine ⟨⟨a, hRPdom.symm ▸ haL, hRPrng.symm ▸ (hRrng.symm ▸ refl_left a b')⟩, ?_⟩
      intro x ⟨hx1, hx2⟩
      have hxL : x ∈ L := by change x ∈ Prod.fst '' P; rw [← hRPdom]; exact hx1
      have hxL' : x ∈ L' := hRrng ▸ (hRPrng ▸ hx2)
      have hxa : x = a := by
        by_contra hne
        exact hLL' (hL.eq_of_mem_two hL'2 haL hxL (refl_left a b') hxL' (Ne.symm hne))
      exact hxa ▸ ha_aa
    obtain ⟨o', hRPo'⟩ := isLinePerspectivity_iff_exists.mp hRP_persp
    have hbb'_RP : (b, b') ∈ relComp R P :=
      ⟨b, hb, ⟨hbL, refl_right a b', line_comm b o ▸ mem_line_right_of_mem ho_bb'
      (fun h => hoL (h ▸ hbL))⟩⟩
    have hcc'_RP : (c, c') ∈ relComp R P :=
      ⟨c, hc, ⟨hcL, hc'L', line_comm c o ▸ mem_line_right_of_mem ho_cc' (fun h => hoL (h ▸ hcL))⟩⟩
    have ho'_bb' : o' ∈ line b b' := mem_line_left_of_mem (hRPo'.1.2 ▸ hbb'_RP).2.2 hbb'
    have ho'_cc' : o' ∈ line c c' := mem_line_left_of_mem (hRPo'.1.2 ▸ hcc'_RP).2.2 hcc'
    have hoo' : o' = o := by
      by_contra hne
      have hEq1 : line o' o = line b b' := line_eq_of_mem ho'_bb' ho_bb' hne
      have hEq2 : line o' o = line c c' := line_eq_of_mem ho'_cc' ho_cc' hne
      have hc_bb' : c ∈ line b b' := hEq1 ▸ (hEq2.symm ▸ refl_left c c')
      have hEq3 : line b c = L := hL.line_eq hbL hcL hcb.symm
      exact hb'L (hEq3 ▸ mem_line_right_of_mem hc_bb' hcb.symm)
    subst hoo'
    have hRP_eq_R : relComp R P = R := by
      rw [hRPo'.1.2, hRPdom, hRPrng, hRrng]
    have hP_eq : P = idRel L := by
      calc
        P = relComp (idRel L) P := (relComp_idRel_left (by rw [← hdom_rng])).symm
        _ = relComp (relComp (relInv R) R) P := by rw [relComp_relInv_self hR.props.1, hRdom]
        _ = relComp (relInv R) (relComp R P) := relComp_assoc (relInv R) R P
        _ = relComp (relInv R) R := by rw [hRP_eq_R]
        _ = idRel L := by rw [relComp_relInv_self hR.props.1, hRdom]
    exact hP_eq

/-- Theorem 23.5.4. A projective space `X` is Pappian if and only if for any collinear triples
`x₁ x₂ x₃` and `z₁ z₂ z₃` in `X`, there exists a unique line projectivity `P` mapping
`xᵢ ↦ zᵢ` for `i = 1, 2, 3`. -/
theorem isPappian_iff_existsUnique_lineProjectivity_collinearTriple (hPS : IsProjectiveSpace X) :
    IsPappian X ↔
      ∀ {x₁ x₂ x₃ z₁ z₂ z₃ : X},
        IsCollinearTriple x₁ x₂ x₃ → IsCollinearTriple z₁ z₂ z₃ →
        ∃! P : Set (X × X), IsLineProjectivity P ∧
          (x₁, z₁) ∈ P ∧ (x₂, z₂) ∈ P ∧ (x₃, z₃) ∈ P := by
  constructor
  · intro hPap x₁ x₂ x₃ z₁ z₂ z₃ hx hz
    obtain ⟨P, hP, hPdom, hPrng, hm1, hm2, hm3, _⟩ :=
      exists_lineProjectivity_collinearTriple hPS hx hz
    refine ⟨P, ⟨hP, hm1, hm2, hm3⟩, ?_⟩
    rintro Q ⟨hQ, hq1, hq2, hq3⟩
    have hx' := isCollinearTriple_iff_mem_line.mp hx
    have hz' := isCollinearTriple_iff_mem_line.mp hz
    have hQdom : Prod.fst '' Q = line x₁ x₂ :=
      hQ.2.1.eq_of_mem_two ⟨x₁, x₂, hx'.1, rfl⟩
        ⟨(x₁, z₁), hq1, rfl⟩ ⟨(x₂, z₂), hq2, rfl⟩ (refl_left x₁ x₂) (refl_right x₁ x₂) hx'.1
    have hQrng : Prod.snd '' Q = line z₁ z₂ :=
      hQ.2.2.1.eq_of_mem_two ⟨z₁, z₂, hz'.1, rfl⟩
        ⟨(x₁, z₁), hq1, rfl⟩ ⟨(x₂, z₂), hq2, rfl⟩ (refl_left z₁ z₂) (refl_right z₁ z₂) hz'.1
    have hmid : Prod.snd '' P = Prod.fst '' relInv Q :=
      hPrng.trans (hQrng.symm.trans (relInv_fst_image Q).symm)
    have hQP : IsLineProjectivity (relComp (relInv Q) P) := hQ.relInv.comp hP hmid
    obtain ⟨hQPdom, _⟩ := relComp_dom_rng_of_eq hmid
    have h3 : (3 : Cardinal.{u}) ≤ #{x : X | (x, x) ∈ relComp (relInv Q) P} := by
      have hsub : ({x₁, x₂, x₃} : Set X) ⊆ {x : X | (x, x) ∈ relComp (relInv Q) P} := by
        intro u hu
        rcases hu with rfl | rfl | rfl
        · exact ⟨z₁, hm1, hq1⟩
        · exact ⟨z₂, hm2, hq2⟩
        · exact ⟨z₃, hm3, hq3⟩
      exact (mk_triple_eq_three hx'.1 hx'.2.1 hx'.2.2.1) ▸ Cardinal.mk_le_mk_of_subset hsub
    have hid : relComp (relInv Q) P = idRel (Prod.fst '' P) := by
      have h := (eq_idRel_iff_three_le_mk_fix_of_isPappian hPS hPap hQP).mpr h3
      rwa [hQPdom] at h
    calc
      Q = relComp Q (idRel (Prod.fst '' P)) := by
        rw [relComp_idRel_right (by rw [hQdom, hPdom])]
      _ = relComp Q (relComp (relInv Q) P) := by rw [hid]
      _ = relComp (relComp Q (relInv Q)) P := (relComp_assoc Q (relInv Q) P).symm
      _ = relComp (idRel (Prod.snd '' Q)) P := by
        have hQinv : relComp Q (relInv Q) = idRel (Prod.snd '' Q) := by
          ext ⟨y₁, y₂⟩
          simp only [relComp, relInv, idRel, Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
          constructor
          · rintro ⟨x, h1, h2⟩
            exact ⟨⟨x, y₁, h1, rfl⟩, (hQ.1.1 x y₁ y₂ h1 h2).symm⟩
          · rintro ⟨⟨x, y, hxy, rfl⟩, rfl⟩
            exact ⟨x, hxy, hxy⟩
        rw [hQinv]
      _ = P := relComp_idRel_left (by rw [hPrng, hQrng])
  · intro huniq L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
    have hL : IsLine L := hconc.1
    have hL' : IsLine L' := hconc.2.1
    have hLL' : L ≠ L' := fun h => ha.2 (h ▸ ha.1)
    rcases hconc.2.2 with ⟨o', ⟨ho'L, ho'L'⟩, _⟩
    have hPlane : IsPlane (flatHull (L ∪ L')) := hconc.isPlane_flatHull_union
    have hL_sub : L ⊆ flatHull (L ∪ L') := Set.subset_union_left.trans (subset_flatHull _)
    have hL'_sub : L' ⊆ flatHull (L ∪ L') := Set.subset_union_right.trans (subset_flatHull _)
    have hbc' : b ≠ c' := fun h => hb.2 (h ▸ hc'.1)
    have hb'c : b' ≠ c := fun h => hc.2 (h ▸ hb'.1)
    have hac' : a ≠ c' := fun h => ha.2 (h ▸ hc'.1)
    have ha'c : a' ≠ c := fun h => hc.2 (h ▸ ha'.1)
    have hab' : a ≠ b' := fun h => ha.2 (h ▸ hb'.1)
    have ha'b : a' ≠ b := fun h => hb.2 (h ▸ ha'.1)
    obtain ⟨x, hx_bc', hx_b'c⟩ := hPS.isProjective.inter_nonempty_of_subset_plane hPlane
      ⟨b, c', hbc', rfl⟩ ⟨b', c, hb'c, rfl⟩
      (hPlane.1 b (hL_sub hb.1) c' (hL'_sub hc'.1)) (hPlane.1 b' (hL'_sub hb'.1) c (hL_sub hc.1))
    obtain ⟨y, hy_ac', hy_a'c⟩ := hPS.isProjective.inter_nonempty_of_subset_plane hPlane
      ⟨a, c', hac', rfl⟩ ⟨a', c, ha'c, rfl⟩
      (hPlane.1 a (hL_sub ha.1) c' (hL'_sub hc'.1)) (hPlane.1 a' (hL'_sub ha'.1) c (hL_sub hc.1))
    have hxL : x ∉ L := by
      intro hxL
      by_cases hxb : x = b
      · subst hxb
        have hEq : line x c = L := hL.line_eq hb.1 hc.1 hbc
        exact hb'.2 (hEq ▸ (line_comm c x ▸ mem_line_left_of_mem hx_b'c hbc.symm))
      · have hEq : line b x = L := hL.line_eq hb.1 hxL (Ne.symm hxb)
        exact hc'.2 (hEq ▸ mem_line_right_of_mem hx_bc' (Ne.symm hxb))
    have hxL' : x ∉ L' := by
      intro hxL'
      by_cases hxc' : x = c'
      · subst hxc'
        have hEq : line b' x = L' := hL'.line_eq hb'.1 hc'.1 hb'c'
        exact hc.2 (hEq ▸ mem_line_right_of_mem hx_b'c hb'c')
      · have hEq : line c' x = L' := hL'.line_eq hc'.1 hxL' (Ne.symm hxc')
        exact hb.2 (hEq ▸ mem_line_left_of_mem hx_bc' (Ne.symm hxc'))
    have hyL : y ∉ L := by
      intro hyL
      by_cases hya : y = a
      · subst hya
        have hEq : line y c = L := hL.line_eq ha.1 hc.1 hac
        exact ha'.2 (hEq ▸ (line_comm c y ▸ mem_line_left_of_mem hy_a'c hac.symm))
      · have hEq : line a y = L := hL.line_eq ha.1 hyL (Ne.symm hya)
        exact hc'.2 (hEq ▸ mem_line_right_of_mem hy_ac' (Ne.symm hya))
    have hyL' : y ∉ L' := by
      intro hyL'
      by_cases hyc' : y = c'
      · subst hyc'
        have hEq : line a' y = L' := hL'.line_eq ha'.1 hc'.1 ha'c'
        exact hc.2 (hEq ▸ mem_line_right_of_mem hy_a'c ha'c')
      · have hEq : line c' y = L' := hL'.line_eq hc'.1 hyL' (Ne.symm hyc')
        exact ha.2 (hEq ▸ mem_line_left_of_mem hy_ac' (Ne.symm hyc'))
    have hxy : x ≠ y := by
      intro h; subst h
      have hEq1 : line c' x = line b c' :=
        line_eq_of_mem (refl_right b c') hx_bc' (fun h => hxL' (h ▸ hc'.1))
      have hEq2 : line c' x = line a c' :=
        line_eq_of_mem (refl_right a c') hy_ac' (fun h => hxL' (h ▸ hc'.1))
      have ha_bc' : a ∈ line b c' := hEq1 ▸ (hEq2.symm ▸ refl_left a c')
      have hEq3 : line a b = L := hL.line_eq ha.1 hb.1 hab
      exact hc'.2 (hEq3 ▸ (line_comm b a ▸ mem_line_right_of_mem ha_bc' hab.symm))
    set Λ := line x y
    have hΛ : IsLine Λ := ⟨x, y, hxy, rfl⟩
    have hxP : x ∈ flatHull (L ∪ L') := hPlane.1 b (hL_sub hb.1) c' (hL'_sub hc'.1) hx_bc'
    have hyP : y ∈ flatHull (L ∪ L') := hPlane.1 a (hL_sub ha.1) c' (hL'_sub hc'.1) hy_ac'
    have hΛP : Λ ⊆ flatHull (L ∪ L') := hPlane.1 x hxP y hyP
    have hLΛ : L ≠ Λ := fun h => hxL (h ▸ refl_left x y)
    have hL'Λ : L' ≠ Λ := fun h => hxL' (h ▸ refl_left x y)
    obtain ⟨o, hoΛ, hoL⟩ := hPS.isProjective.inter_nonempty_of_subset_plane hPlane hΛ hL hΛP hL_sub
    have hb'_notΛ : b' ∉ Λ := by
      intro hb'Λ
      have hxb' : x ≠ b' := fun h => hxL' (h ▸ hb'.1)
      have hEq : line b' x = Λ := hΛ.line_eq hb'Λ (refl_left x y) hxb'.symm
      have hcΛ : c ∈ Λ := hEq ▸ mem_line_right_of_mem hx_b'c hxb'.symm
      have hEq2 : line c y = Λ := hΛ.line_eq hcΛ (refl_right x y) (fun h => hyL (h ▸ hc.1))
      have ha'Λ : a' ∈ Λ := hEq2 ▸ mem_line_left_of_mem hy_a'c (fun h => hyL (h ▸ hc.1))
      exact hL'Λ (hL'.eq_of_mem_two hΛ ha'.1 hb'.1 ha'Λ hb'Λ ha'b')
    have hc'_notΛ : c' ∉ Λ := by
      intro hc'Λ
      have hxc' : x ≠ c' := fun h => hxL' (h ▸ hc'.1)
      have hEq : line c' x = Λ := hΛ.line_eq hc'Λ (refl_left x y) hxc'.symm
      have hbΛ : b ∈ Λ := hEq ▸ mem_line_left_of_mem hx_bc' hxc'.symm
      have hEq2 : line c' y = Λ := hΛ.line_eq hc'Λ (refl_right x y) (fun h => hyL' (h ▸ hc'.1))
      have haΛ : a ∈ Λ := hEq2 ▸ mem_line_left_of_mem hy_ac' (fun h => hyL' (h ▸ hc'.1))
      exact hLΛ (hL.eq_of_mem_two hΛ ha.1 hb.1 haΛ hbΛ hab)
    have hb_notΛ : b ∉ Λ := by
      intro hbΛ
      have hxb : x ≠ b := fun h => hxL (h ▸ hb.1)
      have hEq : line b x = Λ := hΛ.line_eq hbΛ (refl_left x y) hxb.symm
      exact hc'_notΛ (hEq ▸ mem_line_right_of_mem hx_bc' hxb.symm)
    have hc_notΛ : c ∉ Λ := by
      intro hcΛ
      have hxc : x ≠ c := fun h => hxL (h ▸ hc.1)
      have hEq : line c x = Λ := hΛ.line_eq hcΛ (refl_left x y) hxc.symm
      exact hb'_notΛ (hEq ▸ mem_line_left_of_mem hx_b'c hxc.symm)
    have hob : o ≠ b := fun h => hb_notΛ (h ▸ hoΛ)
    have hoc : o ≠ c := fun h => hc_notΛ (h ▸ hoΛ)
    have ho'b' : o' ≠ b' := fun h => hb'.2 (h ▸ ho'L)
    have ho'c' : o' ≠ c' := fun h => hc'.2 (h ▸ ho'L)
    have hcop_LΛ : Coplanar L Λ := ⟨hL, hΛ, by
      calc
        rank (L ∪ Λ) ≤ rank (flatHull (L ∪ L')) := rank_mono (Set.union_subset hL_sub hΛP)
        _ = 3 := hPlane.2⟩
    have hcop_ΛL' : Coplanar Λ L' := ⟨hΛ, hL', by
      calc
        rank (Λ ∪ L') ≤ rank (flatHull (L ∪ L')) := rank_mono (Set.union_subset hΛP hL'_sub)
        _ = 3 := hPlane.2⟩
    have hLΛ_eq : flatHull (L ∪ Λ) = flatHull (L ∪ L') := by
      have hconc1 : Concurrent L Λ := Concurrent.of_inter_nonempty_ne hL hΛ hLΛ ⟨o, hoL, hoΛ⟩
      have hP1 := hconc1.isPlane_flatHull_union
      exact hPS.isRanked _ _ hP1.1 hPlane.1 (flatHull_minimal hPlane.1
        (Set.union_subset hL_sub hΛP))
        (hP1.2.trans hPlane.2.symm) (by rw [hP1.2]; exact Cardinal.natCast_lt_aleph0)
    have hΛL'_eq : flatHull (Λ ∪ L') = flatHull (L ∪ L') := by
      obtain ⟨u, huΛ, huL'⟩ :=
        hPS.isProjective.inter_nonempty_of_subset_plane hPlane hΛ hL' hΛP hL'_sub
      have hconc2 : Concurrent Λ L' :=
        Concurrent.of_inter_nonempty_ne hΛ hL' hL'Λ.symm ⟨u, huΛ, huL'⟩
      have hP2 := hconc2.isPlane_flatHull_union
      exact hPS.isRanked _ _ hP2.1 hPlane.1 (flatHull_minimal hPlane.1
        (Set.union_subset hΛP hL'_sub))
        (hP2.2.trans hPlane.2.symm) (by rw [hP2.2]; exact Cardinal.natCast_lt_aleph0)
    obtain ⟨hPb', hPb'dom, hPb'rng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective
      hcop_LΛ (hLΛ_eq.symm ▸ hL'_sub hb'.1) hb'.2 hb'_notΛ
    obtain ⟨hPc', hPc'dom, hPc'rng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective
      hcop_LΛ (hLΛ_eq.symm ▸ hL'_sub hc'.1) hc'.2 hc'_notΛ
    obtain ⟨hPb, hPbdom, hPbrng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective
      hcop_ΛL' (hΛL'_eq.symm ▸ hL_sub hb.1) hb_notΛ hb.2
    obtain ⟨hPc, hPcdom, hPcrng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective
      hcop_ΛL' (hΛL'_eq.symm ▸ hL_sub hc.1) hc_notΛ hc.2
    set Pb' := centralProjRel L Λ b'
    set Pc' := centralProjRel L Λ c'
    set Pb := centralProjRel Λ L' b
    set Pc := centralProjRel Λ L' c
    have hF1 : IsLineProjectivity (relComp Pb Pb') :=
      hPb.isLinePerspectivity.isLineProjectivity.comp hPb'.isLinePerspectivity.isLineProjectivity
        (hPb'rng.trans hPbdom.symm)
    have hF2 : IsLineProjectivity (relComp Pc Pc') :=
      hPc.isLinePerspectivity.isLineProjectivity.comp hPc'.isLinePerspectivity.isLineProjectivity
        (hPc'rng.trans hPcdom.symm)
    obtain ⟨beta, hbetaΛ, hbeta_bb'⟩ := hPS.isProjective.inter_nonempty_of_subset_plane hPlane
      hΛ ⟨b, b', fun h => hb.2 (h ▸ hb'.1), rfl⟩ hΛP (hPlane.1 b (hL_sub hb.1) b' (hL'_sub hb'.1))
    obtain ⟨gamma, hgammaΛ, hgamma_cc'⟩ := hPS.isProjective.inter_nonempty_of_subset_plane hPlane
      hΛ ⟨c, c', fun h => hc.2 (h ▸ hc'.1), rfl⟩ hΛP (hPlane.1 c (hL_sub hc.1) c' (hL'_sub hc'.1))
    have h1_o : (o, o') ∈ relComp Pb Pb' :=
      ⟨o, ⟨hoL, hoΛ, refl_right b' o⟩, ⟨hoΛ, ho'L', (hL.line_eq hb.1 hoL hob.symm) ▸ ho'L⟩⟩
    have h1_b : (b, b') ∈ relComp Pb Pb' :=
      ⟨beta, ⟨hb.1, hbetaΛ, line_comm b b' ▸ hbeta_bb'⟩,
        ⟨hbetaΛ, hb'.1, mem_line_right_of_mem hbeta_bb' (fun h => hb_notΛ (h ▸ hbetaΛ))⟩⟩
    have h1_c : (c, c') ∈ relComp Pb Pb' :=
      ⟨x, ⟨hc.1, refl_left x y, hx_b'c⟩,
        ⟨refl_left x y, hc'.1,
          mem_line_right_of_mem hx_bc' (show b ≠ x from fun h => hxL (h ▸ hb.1))⟩⟩
    have h2_o : (o, o') ∈ relComp Pc Pc' :=
      ⟨o, ⟨hoL, hoΛ, refl_right c' o⟩, ⟨hoΛ, ho'L', (hL.line_eq hc.1 hoL hoc.symm) ▸ ho'L⟩⟩
    have h2_b : (b, b') ∈ relComp Pc Pc' :=
      ⟨x, ⟨hb.1, refl_left x y, line_comm b c' ▸ hx_bc'⟩,
        ⟨refl_left x y, hb'.1,
          mem_line_left_of_mem hx_b'c (show c ≠ x from fun h => hxL (h ▸ hc.1))⟩⟩
    have h2_c : (c, c') ∈ relComp Pc Pc' :=
      ⟨gamma, ⟨hc.1, hgammaΛ, line_comm c c' ▸ hgamma_cc'⟩,
        ⟨hgammaΛ, hc'.1, mem_line_right_of_mem hgamma_cc' (fun h => hc_notΛ (h ▸ hgammaΛ))⟩⟩
    have htrip1 : IsCollinearTriple o b c := isCollinearTriple_iff_mem_line.mpr
      ⟨hob, hoc, hbc, (hL.line_eq hoL hb.1 hob) ▸ hc.1⟩
    have htrip2 : IsCollinearTriple o' b' c' := isCollinearTriple_iff_mem_line.mpr
      ⟨ho'b', ho'c', hb'c', (hL'.line_eq ho'L' hb'.1 ho'b') ▸ hc'.1⟩
    obtain ⟨U, _, hUuniq⟩ := huniq htrip1 htrip2
    have hEq_comp : relComp Pb Pb' = relComp Pc Pc' :=
      (hUuniq _ ⟨hF1, h1_o, h1_b, h1_c⟩).trans (hUuniq _ ⟨hF2, h2_o, h2_b, h2_c⟩).symm
    -- Evaluate at `a`: `(a, a') ∈ relComp Pc Pc' = relComp Pb Pb'`.
    have haa'_2 : (a, a') ∈ relComp Pc Pc' :=
      ⟨y, ⟨ha.1, refl_right x y, line_comm a c' ▸ hy_ac'⟩,
        ⟨refl_right x y, ha'.1,
          mem_line_left_of_mem hy_a'c (show c ≠ y from fun h => hyL (h ▸ hc.1))⟩⟩
    have haa'_1 : (a, a') ∈ relComp Pb Pb' := hEq_comp ▸ haa'_2
    rcases haa'_1 with ⟨z, haz, hza'⟩
    have hzΛ : z ∈ Λ := haz.2.1
    have hz_ab' : z ∈ line a b' := line_comm b' a ▸ haz.2.2
    have hz_a'b : z ∈ line a' b := by
      have h1 : a' ∈ line b z := hza'.2.2
      have hba' : b ≠ a' := ha'b.symm
      exact line_comm b a' ▸ mem_line_right_of_mem h1 hba'
    -- Therefore `T ⊆ Λ` and `{x, y} ⊆ T`, so `rank T = 2`.
    set T := (line a b' ∩ line a' b) ∪ (line a c' ∩ line a' c) ∪ (line b c' ∩ line b' c)
    have hT_sub : T ⊆ Λ := by
      intro u hu
      rcases hu with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · have huz : u = z := by
          by_contra hne
          have hEq1 : line u z = line a b' := line_eq_of_mem h1 hz_ab' hne
          have hEq2 : line u z = line a' b := line_eq_of_mem h2 hz_a'b hne
          have ha_a'b : a ∈ line a' b := hEq2 ▸ (hEq1.symm ▸ refl_left a b')
          have hEq3 : line a b = L := hL.line_eq ha.1 hb.1 hab
          exact ha'.2 (hEq3 ▸ (line_comm b a ▸ mem_line_left_of_mem ha_a'b hab.symm))
        exact huz ▸ hzΛ
      · have huy : u = y := by
          by_contra hne
          have hEq1 : line u y = line a c' := line_eq_of_mem h1 hy_ac' hne
          have hEq2 : line u y = line a' c := line_eq_of_mem h2 hy_a'c hne
          have ha_a'c : a ∈ line a' c := hEq2 ▸ (hEq1.symm ▸ refl_left a c')
          have hEq3 : line a c = L := hL.line_eq ha.1 hc.1 hac
          exact ha'.2 (hEq3 ▸ (line_comm c a ▸ mem_line_left_of_mem ha_a'c hac.symm))
        exact huy ▸ refl_right x y
      · have hux : u = x := by
          by_contra hne
          have hEq1 : line u x = line b c' := line_eq_of_mem h1 hx_bc' hne
          have hEq2 : line u x = line b' c := line_eq_of_mem h2 hx_b'c hne
          have hb_b'c : b ∈ line b' c := hEq2 ▸ (hEq1.symm ▸ refl_left b c')
          have hEq3 : line b c = L := hL.line_eq hb.1 hc.1 hbc
          exact hb'.2 (hEq3 ▸ (line_comm c b ▸ mem_line_left_of_mem hb_b'c hbc.symm))
        exact hux ▸ refl_left x y
    have hΛ_sub : Λ ⊆ flatHull T :=
      isFlat_flatHull T x (subset_flatHull T (Or.inr ⟨hx_bc', hx_b'c⟩))
        y (subset_flatHull T (Or.inl (Or.inr ⟨hy_ac', hy_a'c⟩)))
    refine Or.inr (le_antisymm ?_ ?_)
    · calc
        rank T ≤ rank Λ := rank_mono hT_sub
        _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two Λ).mp hΛ).2
    · calc
        (2 : Cardinal.{u}) = rank Λ := ((isLine_iff_isFlat_and_rank_eq_two Λ).mp hΛ).2.symm
        _ ≤ rank (flatHull T) := rank_mono hΛ_sub
        _ = rank T := rank_flatHull T

end Liner
