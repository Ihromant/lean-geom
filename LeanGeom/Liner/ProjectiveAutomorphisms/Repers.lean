import LeanGeom.Liner.ProjectiveAutomorphisms.Projectivities
import LeanGeom.Liner.Isomorphisms

/-!
# Projective Repers and Frames in Pappian Projective Spaces (§25.5)

Formalization of Chapter 25, Section 25.5:
- `eq_one_iff_fix_reper_of_isProjectivity` (Lem 25.5.1)
- `linerEquiv_eq_iff_mapProscalarEquiv_and_eq_on_reper` (Cor 25.5.2)
- `existsUnique_linerEquiv_of_reper_equiv_pappian` (Thm 25.5.3)
- `existsUnique_projectivity_of_reper_equiv` (Cor 25.5.4)
- `eq_one_iff_fix_frame_of_isProjectivity` (Lem 25.5.5)
- `existsUnique_linerEquiv_of_frame_equiv_pappian` (Thm 25.5.6)
- `existsUnique_projectivity_of_frame_equiv` (Cor 25.5.7)
-/

namespace Liner

open scoped Cardinal

section Repers

variable {X : Type u} {Y : Type u} [Liner X] [Liner Y]

/-- Lemma 25.5.1: A projective automorphism of a Pappian projective space is the identity iff
it fixes every point of `r.dom ∪ r.rng` for a projective reper `r`. -/
theorem eq_one_iff_fix_reper_of_isProjectivity (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    (r : ProjectiveReper X) {A : LinerEquiv X X} (hA : IsProjectivity A) :
    A = 1 ↔ ∀ x ∈ r.dom ∪ r.rng, A x = x := by
  constructor
  · rintro rfl _ _; rfl
  · intro hfix
    set E : Set X := {x | A x = x}
    have hline_fix : ∀ p : r.dom, line r.origin p.1 ⊆ E := by
      intro p x hx
      by_cases hpo : p.1 = r.origin
      · rw [hpo, line_self] at hx
        rw [Set.mem_singleton_iff.mp hx]
        exact hfix r.origin (Or.inl r.horigin)
      · have hL : IsLine (line r.origin p.1) := ⟨r.origin, p.1, Ne.symm hpo, rfl⟩
        have hP : IsLineProjectivity (equivRestrict A (line r.origin p.1)) := hA _ hL
        have hfix_o : (r.origin, r.origin) ∈ equivRestrict A (line r.origin p.1) :=
          ⟨refl_left r.origin p.1, (hfix r.origin (Or.inl r.horigin)).symm⟩
        have hfix_p : (p.1, p.1) ∈ equivRestrict A (line r.origin p.1) :=
          ⟨refl_right r.origin p.1, (hfix p.1 (Or.inl p.2)).symm⟩
        have hrm := r.map_mem p hpo
        have hfix_rp : (r.toFun p, r.toFun p) ∈ equivRestrict A (line r.origin p.1) :=
          ⟨hrm.1, (hfix (r.toFun p) (Or.inr ⟨p, rfl⟩)).symm⟩
        have h3fix : (3 : Cardinal.{u}) ≤
            #{y : X | (y, y) ∈ equivRestrict A (line r.origin p.1)} := by
          have hsub : ({r.origin, p.1, r.toFun p} : Set X) ⊆
              {y : X | (y, y) ∈ equivRestrict A (line r.origin p.1)} := by
            intro y hy
            rcases hy with rfl | rfl | rfl
            · exact hfix_o
            · exact hfix_p
            · exact hfix_rp
          calc (3 : Cardinal.{u}) = #({r.origin, p.1, r.toFun p} : Set X) :=
                (mk_triple_eq_three (Ne.symm hpo) hrm.2.1.symm hrm.2.2.symm).symm
            _ ≤ #{y : X | (y, y) ∈ equivRestrict A (line r.origin p.1)} :=
                Cardinal.mk_le_mk_of_subset hsub
        have hid := (eq_idRel_iff_three_le_mk_fix_of_isPappian hPS hPap hP).mpr h3fix
        have hmem : (x, A x) ∈ equivRestrict A (line r.origin p.1) := ⟨hx, rfl⟩
        rw [hid] at hmem
        exact hmem.2
    -- Zorn's Lemma: find a maximal flat `M` with `r.origin ∈ M ⊆ E`
    set ℱ : Set (Set X) := {F | IsFlat F ∧ r.origin ∈ F ∧ F ⊆ E}
    have hchain : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c → ∃ ub ∈ ℱ, ∀ s ∈ c, s ⊆ ub := by
      intro c hc hch
      by_cases hce : c = ∅
      · refine ⟨{r.origin}, ⟨isFlat_singleton r.origin, Set.mem_singleton r.origin, ?_⟩, ?_⟩
        · intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hfix r.origin (Or.inl r.horigin)
        · intro s hs; rw [hce] at hs; exact hs.elim
      · obtain ⟨s₀, hs₀⟩ := Set.nonempty_iff_ne_empty.mpr hce
        refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
        · intro x hx y hy
          obtain ⟨s₁, hs₁, hxs₁⟩ := hx
          obtain ⟨s₂, hs₂, hys₂⟩ := hy
          rcases hch.total hs₁ hs₂ with h12 | h21
          · exact ((hc hs₂).1 x (h12 hxs₁) y hys₂).trans (Set.subset_sUnion_of_mem hs₂)
          · exact ((hc hs₁).1 x hxs₁ y (h21 hys₂)).trans (Set.subset_sUnion_of_mem hs₁)
        · exact ⟨s₀, hs₀, (hc hs₀).2.1⟩
        · intro x ⟨s, hs, hxs⟩; exact (hc hs).2.2 hxs
    obtain ⟨M, hM_mem, hM_max⟩ := zorn_subset ℱ hchain
    have hM_univ : M = Set.univ := by
      by_contra hne
      have hspan : flatHull r.dom = Set.univ :=
        Set.eq_univ_of_univ_subset (by
          have h := subset_flatHull_union_of_isMaximalRelIndependent
            (hasKExchange_of_hasExchange hPS.hasExchange _) r.hdom
          simpa only [Set.empty_union] using h)
      have hex_u : ∃ u ∈ r.dom, u ∉ M := by
        by_contra hall
        push Not at hall
        have hsub : Set.univ ⊆ M := hspan ▸ flatHull_minimal hM_mem.1 hall
        exact hne (Set.eq_univ_of_univ_subset hsub)
      obtain ⟨u, hu_dom, huM⟩ := hex_u
      have huo : u ≠ r.origin := fun h => huM (h ▸ hM_mem.2.1)
      let v := r.toFun ⟨u, hu_dom⟩
      have hvm := r.map_mem ⟨u, hu_dom⟩ huo
      have hvM : v ∉ M := fun hv => by
        have hline_sub : line r.origin v ⊆ M := hM_mem.1 r.origin hM_mem.2.1 v hv
        exact huM (hline_sub (mem_line_right_of_mem hvm.1 hvm.2.1.symm))
      have hsub_E : flatHull (insert u M) ⊆ E := by
        intro x hx
        by_cases hxL : x ∈ line r.origin u
        · exact hline_fix ⟨u, hu_dom⟩ hxL
        · have hx_u : x ∈ lineUnion M {u} := by
            rw [← hPS.isStronglyRegular M hM_mem.1 ⟨r.origin, hM_mem.2.1⟩ u huM]
            exact hx
          obtain ⟨a, haM, _, htu, hxa⟩ := mem_lineUnion.mp hx_u
          rw [Set.mem_singleton_iff.mp htu] at hxa
          have hv_fh : v ∈ flatHull (insert u M) :=
            isFlat_flatHull _ r.origin (subset_flatHull _ (Set.mem_insert_of_mem u hM_mem.2.1))
              u (subset_flatHull _ (Set.mem_insert u M)) hvm.1
          have hfh_eq : flatHull (insert u M) = flatHull (insert v M) :=
            flatHull_insert_eq_of_exchange hPS.hasExchange M u v hv_fh
              (by rwa [flatHull_eq_self hM_mem.1])
          have hx_v : x ∈ lineUnion M {v} := by
            rw [← hPS.isStronglyRegular M hM_mem.1 ⟨r.origin, hM_mem.2.1⟩ v hvM, ← hfh_eq]
            exact hx
          obtain ⟨b, hbM, _, htv, hxb⟩ := mem_lineUnion.mp hx_v
          rw [Set.mem_singleton_iff.mp htv] at hxb
          have hau : a ≠ u := fun h => huM (h ▸ haM)
          have hbv : b ≠ v := fun h => hvM (h ▸ hbM)
          have hinter : line u a ∩ line v b = {x} := by
            ext y
            simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨hy1, hy2⟩
              by_contra hyx
              have hL1 : line u a = line x y :=
                (line_eq_of_mem (line_comm a u ▸ hxa) hy1 (Ne.symm hyx)).symm
              have hL2 : line v b = line x y :=
                (line_eq_of_mem (line_comm b v ▸ hxb) hy2 (Ne.symm hyx)).symm
              have hv_in : v ∈ line u a := hL1.symm ▸ hL2 ▸ refl_left v b
              have hL3 : line u v = line u a :=
                line_eq_of_mem (refl_left u a) hv_in hvm.2.2.symm
              have hL4 : line r.origin u = line u v :=
                line_eq_of_mem (refl_right r.origin u) hvm.1 hvm.2.2.symm |>.symm
              exact hxL (hL4 ▸ hL3 ▸ line_comm a u ▸ hxa)
            · rintro rfl
              exact ⟨line_comm a u ▸ hxa, line_comm b v ▸ hxb⟩
          have hAx_mem : A x ∈ line u a ∩ line v b := by
            have h1 : A x ∈ line (A u) (A a) := A.mem_line_iff.mpr (line_comm a u ▸ hxa)
            have h2 : A x ∈ line (A v) (A b) := A.mem_line_iff.mpr (line_comm b v ▸ hxb)
            rw [hfix u (Or.inl hu_dom), hM_mem.2.2 haM] at h1
            rw [hfix v (Or.inr ⟨⟨u, hu_dom⟩, rfl⟩), hM_mem.2.2 hbM] at h2
            exact ⟨h1, h2⟩
          rw [hinter, Set.mem_singleton_iff] at hAx_mem
          exact hAx_mem
      have hM_sub : M ⊆ flatHull (insert u M) :=
        (Set.subset_insert u M).trans (subset_flatHull _)
      have hM_sup := hM_max ⟨isFlat_flatHull _, hM_sub hM_mem.2.1, hsub_E⟩ hM_sub
      exact huM (hM_sup (subset_flatHull _ (Set.mem_insert u M)))
    ext x
    exact hM_mem.2.2 (hM_univ ▸ Set.mem_univ x)

/-- Corollary 25.5.2: Two isomorphisms `A, B : X → Y` from a Pappian projective space `X` to a
projective space `Y` coincide iff they induce the same proscalar profield isomorphism and agree
on `r.dom ∪ r.rng` for a projective reper `r`. -/
theorem linerEquiv_eq_iff_mapProscalarEquiv_and_eq_on_reper
    (hPSX : IsProjectiveSpace X) (hPSY : IsProjectiveSpace Y) (hPap : IsPappian X)
    (r : ProjectiveReper X) (A B : LinerEquiv X Y) :
    A = B ↔
      A.mapProscalarEquiv hPSX hPSY = B.mapProscalarEquiv hPSX hPSY ∧
      ∀ x ∈ r.dom ∪ r.rng, A x = B x := by
  constructor
  · rintro rfl; exact ⟨rfl, fun _ _ => rfl⟩
  · rintro ⟨hpro, hfix⟩
    let C : LinerEquiv X X :=
      { toEquiv := A.toEquiv.trans B.symm.toEquiv
        map_L_iff := fun {x y z} => (B.symm.map_L_iff).trans A.map_L_iff }
    have hC_ker : C ∈ (proscalarAutHom hPSX).ker := by
      let := proscalarProfield hPSX
      rw [MonoidHom.mem_ker]
      apply ProcorpsEquiv.ext
      intro p
      apply Subtype.ext
      have hp : (A.mapProscalarEquiv hPSX hPSY p).1 = (B.mapProscalarEquiv hPSX hPSY p).1 :=
        congrArg Subtype.val (DFunLike.congr_fun hpro p)
      change quadConj C p.1 = p.1
      ext ⟨a, b, c, d⟩
      simp only [quadConj, Set.mem_ofPred_eq]
      have h1 : (A.symm (B a), A.symm (B b), A.symm (B c), A.symm (B d)) ∈ p.1 ↔
          (B a, B b, B c, B d) ∈ (A.mapProscalarEquiv hPSX hPSY p).1 := Iff.rfl
      rw [hp] at h1
      simp only [LinerEquiv.mapProscalarEquiv_apply, quadConj, Set.mem_ofPred_eq,
        LinerEquiv.symm_apply_apply] at h1
      exact h1
    have hC_scal : IsProscalarity C := by
      rw [proscalarAutHom_ker hPSX] at hC_ker
      exact hC_ker
    have hC_proj : IsProjectivity C :=
      ((isProjectivity_tfae_of_isPappian hPSX hPap C).out 3 1).mp hC_scal
    have hC_fix : ∀ x ∈ r.dom ∪ r.rng, C x = x := fun x hx => by
      change B.symm (A x) = x
      rw [hfix x hx, B.symm_apply_apply]
    have hC_one : C = 1 :=
      (eq_one_iff_fix_reper_of_isProjectivity hPSX hPap r hC_proj).mpr hC_fix
    ext x
    have hx : B.symm (A x) = x := congrArg (fun f : LinerEquiv X X => f x) hC_one
    have := congrArg B hx
    rwa [B.apply_symm_apply] at this

/-- Helper: Every Pappian projective space is Desarguesian (Hessenberg's Theorem 21.5.1). -/
private lemma isDesarguesian_of_isProjectiveSpace_isPappian (hPS : IsProjectiveSpace X)
    (hPap : IsPappian X) : IsDesarguesian X := by
  have hPA : IsProaffine X := isProaffine_of_isProjective hPS.isProjective
  have hReg : IsRegular X := isRegular_of_isStronglyRegular hPS.isStronglyRegular
  apply isDesarguesian_of_isPappian_isProaffine_isRegular hPap hPA hReg
  intro P hP hP10
  obtain ⟨μ, h2bal⟩ := isKBalanced_two_of_isLong_three_and_isProjective
    hPS.isLong_three hPS.isProjective
  have h3bal := isKBalancedWith_three_of_isKBalancedWith_two_and_isKParallel h2bal
    (isKParallel_zero_iff_isProjective.mpr hPS.isProjective)
  have hPeq : #P = 1 + (0 + μ) * cardSubOne μ := h3bal P hP.1 hP.2
  rw [zero_add, hP10] at hPeq
  have hμ_fin : μ < ℵ₀ := by
    by_contra hinf
    push Not at hinf
    have h1 : ℵ₀ ≤ (10 : Cardinal.{u}) := by
      rw [hPeq]
      calc ℵ₀ ≤ μ := hinf
        _ = μ * 1 := (mul_one μ).symm
        _ ≤ μ * cardSubOne μ := by
          gcongr
          exact one_le_cardSubOne (by
            obtain ⟨z, u, _, ht⟩ := hPS.exists_collinearTriple
            exact le_trans (by norm_num) (h2bal.mk_line_pair ht.1 ▸ hPS.isLong_three _
              ⟨z, u, ht.1, rfl⟩))
        _ ≤ 1 + μ * cardSubOne μ := le_add_left le_rfl
    exact not_lt.mpr h1 (Cardinal.natCast_lt_aleph0)
  obtain ⟨k, rfl⟩ := Cardinal.lt_aleph0.mp hμ_fin
  rw [cardSubOne_nat] at hPeq
  have hnat : (10 : ℕ) = 1 + k * (k - 1) := by exact_mod_cast hPeq
  have hk3 : 3 ≤ k := by
    obtain ⟨z, u, _, ht⟩ := hPS.exists_collinearTriple
    have h3 := h2bal.mk_line_pair ht.1 ▸ hPS.isLong_three _ ⟨z, u, ht.1, rfl⟩
    exact_mod_cast h3
  have hk4 : k ≤ 4 := by
    by_contra h
    push Not at h
    have : 1 + 5 * 4 ≤ 1 + k * (k - 1) := by
      have hk5 : 5 ≤ k := by omega
      have hk4' : 4 ≤ k - 1 := by omega
      exact Nat.add_le_add_left (Nat.mul_le_mul hk5 hk4') 1
    omega
  interval_cases k <;> omega

/-- Helper: In a Pappian projective space, every line has the same cardinality as `Proscalar X`. -/
private lemma mk_line_eq_mk_proscalar (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    {L : Set X} (hL : IsLine L) : #L = #(Proscalar X) := by
  obtain ⟨z, hz, u, hu, hzu⟩ := hL.exists_two_ne
  have hLzu : line z u = L := hL.line_eq hz hu hzu
  obtain ⟨i, hi, hiz, hiu⟩ := hPS.isLong_three.exists_third_point hzu
  exact Cardinal.mk_congr
    (projCoordChart hPS hPap hL hz hu (hLzu ▸ hi) hzu hiz.symm hiu.symm)

/-- Helper: Restrict a `ProcorpsEquiv` between proscalar profields to a `RingEquiv` between
finite proscalar fields. -/
private noncomputable def procorpsEquivToFiniteRingEquiv
    (hPSX : IsProjectiveSpace X) (hPSY : IsProjectiveSpace Y)
    (I : letI := proscalarProfield hPSX; letI := proscalarProfield hPSY;
      ProcorpsEquiv (Proscalar X) (Proscalar Y)) :
    letI := proscalarField hPSX
    letI := proscalarField hPSY
    FiniteProscalar X ≃+* FiniteProscalar Y :=
  letI := proscalarProfield hPSX
  letI := proscalarProfield hPSY
  letI := proscalarField hPSX
  letI := proscalarField hPSY
  have hfin_map : ∀ a : FiniteProscalar X, (I ⟨a.1, a.2.1⟩).1 ≠ inftyProscalar Y := fun a h => by
    have h1 : I ⟨a.1, a.2.1⟩ = Procorps.infty := Subtype.ext h
    have h2 : (⟨a.1, a.2.1⟩ : Proscalar X) = Procorps.infty :=
      I.injective (h1.trans I.map_infty.symm)
    exact a.2.2 (congrArg Subtype.val h2)
  have hfin_symm : ∀ b : FiniteProscalar Y, (I.symm ⟨b.1, b.2.1⟩).1 ≠ inftyProscalar X :=
    fun b h => by
      have h1 : I.symm ⟨b.1, b.2.1⟩ = Procorps.infty := Subtype.ext h
      have h2 : (⟨b.1, b.2.1⟩ : Proscalar Y) = Procorps.infty :=
        I.symm.injective (h1.trans I.symm.map_infty.symm)
      exact b.2.2 (congrArg Subtype.val h2)
  have haddX : ∀ a b : FiniteProscalar X,
      ((⟨a.1, a.2.1⟩ : Proscalar X) + ⟨b.1, b.2.1⟩).1 = (a + b).1 := fun a b => by
    have ha : a.1 ≠ inftyProscalar X := a.2.2
    have hb : b.1 ≠ inftyProscalar X := b.2.2
    change ((proscalarEquivProjExt hPSX).symm
      (projExtAdd (proscalarEquivProjExt hPSX ⟨a.1, a.2.1⟩)
        (proscalarEquivProjExt hPSX ⟨b.1, b.2.1⟩))).1 = _
    simp only [proscalarEquivProjExt, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      ha, hb, ↓reduceDIte, projExtAdd]
  have haddY : ∀ a b : FiniteProscalar Y,
      ((⟨a.1, a.2.1⟩ : Proscalar Y) + ⟨b.1, b.2.1⟩).1 = (a + b).1 := fun a b => by
    have ha : a.1 ≠ inftyProscalar Y := a.2.2
    have hb : b.1 ≠ inftyProscalar Y := b.2.2
    change ((proscalarEquivProjExt hPSY).symm
      (projExtAdd (proscalarEquivProjExt hPSY ⟨a.1, a.2.1⟩)
        (proscalarEquivProjExt hPSY ⟨b.1, b.2.1⟩))).1 = _
    simp only [proscalarEquivProjExt, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      ha, hb, ↓reduceDIte, projExtAdd]
  have hmulX : ∀ a b : FiniteProscalar X,
      ((⟨a.1, a.2.1⟩ : Proscalar X) * ⟨b.1, b.2.1⟩).1 = (a * b).1 := fun a b => by
    have ha : a.1 ≠ inftyProscalar X := a.2.2
    have hb : b.1 ≠ inftyProscalar X := b.2.2
    change ((proscalarEquivProjExt hPSX).symm
      (projExtMul (proscalarEquivProjExt hPSX ⟨a.1, a.2.1⟩)
        (proscalarEquivProjExt hPSX ⟨b.1, b.2.1⟩))).1 = _
    simp only [proscalarEquivProjExt, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      ha, hb, ↓reduceDIte, projExtMul]
  have hmulY : ∀ a b : FiniteProscalar Y,
      ((⟨a.1, a.2.1⟩ : Proscalar Y) * ⟨b.1, b.2.1⟩).1 = (a * b).1 := fun a b => by
    have ha : a.1 ≠ inftyProscalar Y := a.2.2
    have hb : b.1 ≠ inftyProscalar Y := b.2.2
    change ((proscalarEquivProjExt hPSY).symm
      (projExtMul (proscalarEquivProjExt hPSY ⟨a.1, a.2.1⟩)
        (proscalarEquivProjExt hPSY ⟨b.1, b.2.1⟩))).1 = _
    simp only [proscalarEquivProjExt, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      ha, hb, ↓reduceDIte, projExtMul]
  { toFun := fun a => ⟨(I ⟨a.1, a.2.1⟩).1, ⟨(I ⟨a.1, a.2.1⟩).2, hfin_map a⟩⟩
    invFun := fun b => ⟨(I.symm ⟨b.1, b.2.1⟩).1, ⟨(I.symm ⟨b.1, b.2.1⟩).2, hfin_symm b⟩⟩
    left_inv := fun a => Subtype.ext
      (congrArg (Subtype.val : Proscalar X → _) (I.toEquiv.symm_apply_apply ⟨a.1, a.2.1⟩))
    right_inv := fun b => Subtype.ext
      (congrArg (Subtype.val : Proscalar Y → _) (I.toEquiv.apply_symm_apply ⟨b.1, b.2.1⟩))
    map_mul' := fun a b => Subtype.ext (by
      change (I ⟨(a * b).1, (a * b).2.1⟩).1 = _
      have h1 : (⟨(a * b).1, (a * b).2.1⟩ : Proscalar X) =
          ⟨a.1, a.2.1⟩ * ⟨b.1, b.2.1⟩ := Subtype.ext (hmulX a b).symm
      rw [h1, I.map_mul]
      exact hmulY ⟨(I ⟨a.1, a.2.1⟩).1, ⟨(I ⟨a.1, a.2.1⟩).2, hfin_map a⟩⟩
        ⟨(I ⟨b.1, b.2.1⟩).1, ⟨(I ⟨b.1, b.2.1⟩).2, hfin_map b⟩⟩)
    map_add' := fun a b => Subtype.ext (by
      change (I ⟨(a + b).1, (a + b).2.1⟩).1 = _
      have h1 : (⟨(a + b).1, (a + b).2.1⟩ : Proscalar X) =
          ⟨a.1, a.2.1⟩ + ⟨b.1, b.2.1⟩ := Subtype.ext (haddX a b).symm
      rw [h1, I.map_add]
      exact haddY ⟨(I ⟨a.1, a.2.1⟩).1, ⟨(I ⟨a.1, a.2.1⟩).2, hfin_map a⟩⟩
        ⟨(I ⟨b.1, b.2.1⟩).1, ⟨(I ⟨b.1, b.2.1⟩).2, hfin_map b⟩⟩) }

/-- Theorem 25.5.3: Given projective repers `r, r'` in Pappian projective spaces `X, Y`,
a profield isomorphism `I : Proscalar X ≃ Proscalar Y`, and a reper bijection `ψ`, there exists
a unique isomorphism `Φ : LinerEquiv X Y` extending `ψ` with `Φ.mapProscalarEquiv = I`. -/
theorem existsUnique_linerEquiv_of_reper_equiv_pappian
    (hPSX : IsProjectiveSpace X) (hPSY : IsProjectiveSpace Y)
    (hPapX : IsPappian X) (hPapY : IsPappian Y)
    (r : ProjectiveReper X) (r' : ProjectiveReper Y)
    (I : letI := proscalarProfield hPSX; letI := proscalarProfield hPSY;
      ProcorpsEquiv (Proscalar X) (Proscalar Y))
    (ψ : (r.dom ∪ r.rng : Set X) ≃ (r'.dom ∪ r'.rng : Set Y))
    (hψ_dom : ∀ x : r.dom, (ψ ⟨x.1, Or.inl x.2⟩).1 ∈ r'.dom)
    (hψ_comm : ∀ x : r.dom,
      (ψ ⟨r.toFun x, Or.inr ⟨x, rfl⟩⟩).1 = r'.toFun ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩) :
    ∃! Φ : LinerEquiv X Y,
      (∀ x : (r.dom ∪ r.rng : Set X), Φ x.1 = (ψ x).1) ∧
      Φ.mapProscalarEquiv hPSX hPSY = I := by
  let := proscalarProfield hPSX
  let := proscalarProfield hPSY
  suffices hex : ∃ Φ : LinerEquiv X Y,
      (∀ x : (r.dom ∪ r.rng : Set X), Φ x.1 = (ψ x).1) ∧
      Φ.mapProscalarEquiv hPSX hPSY = I by
    obtain ⟨Φ, hΦ_ext, hΦ_pro⟩ := hex
    refine ⟨Φ, ⟨hΦ_ext, hΦ_pro⟩, fun Ψ ⟨hΨ_ext, hΨ_pro⟩ => ?_⟩
    exact (linerEquiv_eq_iff_mapProscalarEquiv_and_eq_on_reper hPSX hPSY hPapX r Ψ Φ).mpr
      ⟨hΨ_pro.trans hΦ_pro.symm, fun x hx => (hΨ_ext ⟨x, hx⟩).trans (hΦ_ext ⟨x, hx⟩).symm⟩
  have hmk_pro : #(Proscalar X) = #(Proscalar Y) := Cardinal.mk_congr I.toEquiv
  by_cases h4X : IsLong X 4
  · -- Case `|L| ≥ 4`
    have h4Y : IsLong Y 4 := fun L hL => by
      obtain ⟨z, u, _, ht⟩ := hPSX.exists_collinearTriple
      rw [mk_line_eq_mk_proscalar hPSY hPapY hL, ← hmk_pro,
        ← mk_line_eq_mk_proscalar hPSX hPapX ⟨z, u, ht.1, rfl⟩]
      exact h4X _ ⟨z, u, ht.1, rfl⟩
    have hDesX : IsDesarguesian X := isDesarguesian_of_isProjectiveSpace_isPappian hPSX hPapX
    have hDesY : IsDesarguesian Y := isDesarguesian_of_isProjectiveSpace_isPappian hPSY hPapY
    have hH : IsHyperplane (flatHull (r.rng \ r.dom)) Set.univ := by
      have h := (r.inv hPSX.isProjective).hyperplane_dom_sdiff_rng hPSX.isProjective
      rw [ProjectiveReper.inv_rng] at h
      exact h.1
    have hH' : IsHyperplane (flatHull (r'.rng \ r'.dom)) Set.univ := by
      have h := (r'.inv hPSY.isProjective).hyperplane_dom_sdiff_rng hPSY.isProjective
      rw [ProjectiveReper.inv_rng] at h
      exact h.1
    set A : Set X := Set.univ \ flatHull (r.rng \ r.dom)
    set B : Set Y := Set.univ \ flatHull (r'.rng \ r'.dom)
    obtain ⟨hPCA, hAffA⟩ := isProjectiveCompletion_and_isAffineSpace_sdiff_hyperplane hPSX h4X hH
    obtain ⟨hPCB, hAffB⟩ := isProjectiveCompletion_and_isAffineSpace_sdiff_hyperplane hPSY h4Y hH'
    have hPapA : IsPappian A := isPappian_sdiff_of_isProjective hPSX.isProjective hPapX hH.1
    have hPapB : IsPappian B := isPappian_sdiff_of_isProjective hPSY.isProjective hPapY hH'.1
    have hDesA : IsDesarguesian A :=
      (isPappian_iff_isDesarguesian_and_scalar_comm hAffA).mp hPapA |>.1
    have hDesB : IsDesarguesian B :=
      (isPappian_iff_isDesarguesian_and_scalar_comm hAffB).mp hPapB |>.1
    have hThA : IsThalesian A :=
      isThalesian_of_isDesarguesian_isProclus hDesA (isProclus_of_isPlayfair hAffA.isPlayfair)
    have hThB : IsThalesian B :=
      isThalesian_of_isDesarguesian_isProclus hDesB (isProclus_of_isPlayfair hAffB.isPlayfair)
    let := thalesianScalarDivisionRing hAffA hThA
    let := thalesianScalarDivisionRing hAffB hThB
    let := proscalarField hPSX
    let := proscalarField hPSY
    have hcommA : ∀ a b : Scalar A, a * b = b * a := fun a b =>
      Subtype.ext (((isPappian_iff_isDesarguesian_and_scalar_comm hAffA).mp
      hPapA).2 a.1 b.1 a.2 b.2)
    have hcommB : ∀ a b : Scalar B, a * b = b * a := fun a b =>
      Subtype.ext (((isPappian_iff_isDesarguesian_and_scalar_comm hAffB).mp
      hPapB).2 a.1 b.1 a.2 b.2)
    let cA : Subring.center (Scalar A) ≃+* Scalar A :=
      { toFun := Subtype.val
        invFun := fun s => ⟨s, Subring.mem_center_iff.mpr fun t => hcommA t s⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    let cB : Subring.center (Scalar B) ≃+* Scalar B :=
      { toFun := Subtype.val
        invFun := fun s => ⟨s, Subring.mem_center_iff.mpr fun t => hcommB t s⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    let ψA : FiniteProscalar X ≃+* Scalar A := (psiACenterRingEquiv hPCA hAffA hDesA).trans cA
    let ψB : FiniteProscalar Y ≃+* Scalar B := (psiACenterRingEquiv hPCB hAffB hDesB).trans cB
    let Ifin : FiniteProscalar X ≃+* FiniteProscalar Y := procorpsEquivToFiniteRingEquiv hPSX hPSY I
    let I_AB : Scalar A ≃+* Scalar B := (ψA.symm.trans Ifin).trans ψB
    obtain ⟨Φ, ⟨hΦ_ext, φ, hφ_val, hφ_sc⟩, _⟩ :=
      existsUnique_linerEquiv_of_reper_equiv_fourLong h4X hPSX.isProjective hDesX
        h4Y hPSY.isProjective hDesY r r' hAffA hAffB hThA hThB I_AB ψ hψ_dom hψ_comm
    refine ⟨Φ, hΦ_ext, ?_⟩
    apply ProcorpsEquiv.ext
    intro p
    by_cases hpi : p = Procorps.infty
    · subst hpi
      rw [(Φ.mapProscalarEquiv hPSX hPSY).map_infty, I.map_infty]
    · have hpi' : p.1 ≠ inftyProscalar X := fun h => hpi (Subtype.ext h)
      let fp : FiniteProscalar X := ⟨p.1, ⟨p.2, hpi'⟩⟩
      have hΦpi' : (Φ.mapProscalarEquiv hPSX hPSY p).1 ≠ inftyProscalar Y := fun h =>
        hpi ((Φ.mapProscalarEquiv hPSX hPSY).injective
          ((Subtype.ext h).trans (Φ.mapProscalarEquiv hPSX hPSY).map_infty.symm))
      let fΦp : FiniteProscalar Y :=
        ⟨(Φ.mapProscalarEquiv hPSX hPSY p).1, ⟨(Φ.mapProscalarEquiv hPSX hPSY p).2, hΦpi'⟩⟩
      suffices hf_eq : fΦp = Ifin fp by
        exact Subtype.ext (congrArg (Subtype.val : FiniteProscalar Y → _) hf_eq)
      apply psiA_injective hPCB hAffB
      obtain ⟨z, v, u, i, hiA, hmem⟩ := exists_affine_rep_of_finiteProscalar hPCA hAffA fp.2
      have hiB : Φ i ∉ B := fun hΦiB => by
        have this := (φ.symm ⟨Φ i, hΦiB⟩).2
        have h2 : Φ (φ.symm ⟨Φ i, hΦiB⟩).1 = Φ i := by
          rw [← hφ_val, φ.apply_symm_apply]
        rw [Φ.injective h2] at this
        exact hiA this
      have hmemB : ((φ z).1, (φ v).1, (φ u).1, Φ i) ∈ fΦp.1 := by
        rw [hφ_val z, hφ_val v, hφ_val u]
        change (Φ.symm (Φ z.1), Φ.symm (Φ v.1), Φ.symm (Φ u.1), Φ.symm (Φ i)) ∈ p.1
        simpa only [LinerEquiv.symm_apply_apply] using hmem
      have hL : (psiA hPCB hAffB fΦp).1 = portion (φ z) (φ v) (φ u) :=
        psiA_eq_portion hPCB hAffB fΦp hiB hmemB
      have hR1 : (psiA hPCA hAffA fp).1 = portion z v u :=
        psiA_eq_portion hPCA hAffA fp hiA hmem
      have hR2 : psiA hPCB hAffB (Ifin fp) = φ.mapScalarRingEquiv hAffA hAffB hThA
          (psiA hPCA hAffA fp) := by
        rw [hφ_sc]
        change ψB (Ifin fp) = ψB (Ifin (ψA.symm (ψA fp)))
        rw [ψA.symm_apply_apply]
      apply Subtype.ext
      rw [hL, hR2]
      change portion (φ z) (φ v) (φ u) = tripleConj φ (psiA hPCA hAffA fp).1
      rw [hR1, tripleConj_portion]
  · -- Case `¬ IsLong X 4` (Steiner projective spaces)
    obtain ⟨μ, h2balX⟩ := isKBalanced_two_of_isLong_three_and_isProjective
      hPSX.isLong_three hPSX.isProjective
    have hμ3 : μ = 3 := by
      have hlt4 : μ < 4 := by
        by_contra h4
        push Not at h4
        exact h4X (fun L hL => by rw [h2balX.mk_line hL]; exact h4)
      obtain ⟨z, u, _, ht⟩ := hPSX.exists_collinearTriple
      have h3le : (3 : Cardinal.{u}) ≤ μ :=
        h2balX.mk_line_pair ht.1 ▸ hPSX.isLong_three _ ⟨z, u, ht.1, rfl⟩
      exact cardinal_eq_nat_of_le_of_lt h3le hlt4
    have hSX : IsSteiner X := by rwa [hμ3] at h2balX
    have hSY : IsSteiner Y := fun L hL hrk => by
      have hL' : IsLine L := (isLine_iff_isFlat_and_rank_eq_two L).mpr ⟨hL, hrk⟩
      obtain ⟨z, u, _, ht⟩ := hPSX.exists_collinearTriple
      rw [mk_line_eq_mk_proscalar hPSY hPapY hL', ← hmk_pro,
        ← mk_line_eq_mk_proscalar hPSX hPapX ⟨z, u, ht.1, rfl⟩,
        h2balX.mk_line_pair ht.1, hμ3]
    obtain ⟨Φ, hΦ_ext, _⟩ := existsUnique_linerEquiv_of_reper_equiv_steiner
      hSX hPSX.isProjective hPSX.three_le_rank hSY hPSY.isProjective r r' ψ hψ_dom hψ_comm
    refine ⟨Φ, hΦ_ext, ?_⟩
    apply ProcorpsEquiv.ext
    intro p
    have hp_mem : p.1 ∈ ({zeroProscalar X, oneProscalar X, inftyProscalar X} :
        Set (Set (X × X × X × X))) :=
      (steiner_proscalarSet_eq hPSX hSX).1 ▸ p.2
    rcases hp_mem with h0 | h1 | hi
    · have hp0 : p = 0 := Subtype.ext h0
      rw [hp0, (Φ.mapProscalarEquiv hPSX hPSY).map_zero, I.map_zero]
    · have hp1 : p = 1 := Subtype.ext h1
      rw [hp1, (Φ.mapProscalarEquiv hPSX hPSY).map_one, I.map_one]
    · have hpi : p = Procorps.infty := Subtype.ext hi
      rw [hpi, (Φ.mapProscalarEquiv hPSX hPSY).map_infty, I.map_infty]

/-- Corollary 25.5.4: Every reper bijection `ψ` between projective repers `r, r'` in a Pappian
projective space `X` extends to a unique projective automorphism `Φ : LinerEquiv X X`. -/
theorem existsUnique_projectivity_of_reper_equiv (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    (r r' : ProjectiveReper X)
    (ψ : (r.dom ∪ r.rng : Set X) ≃ (r'.dom ∪ r'.rng : Set X))
    (hψ_dom : ∀ x : r.dom, (ψ ⟨x.1, Or.inl x.2⟩).1 ∈ r'.dom)
    (hψ_comm : ∀ x : r.dom,
      (ψ ⟨r.toFun x, Or.inr ⟨x, rfl⟩⟩).1 = r'.toFun ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩) :
    ∃! Φ : LinerEquiv X X,
      IsProjectivity Φ ∧ ∀ x : (r.dom ∪ r.rng : Set X), Φ x.1 = (ψ x).1 := by
  let := proscalarProfield hPS
  obtain ⟨Φ, ⟨hΦ_ext, hΦ_pro⟩, hΦ_uniq⟩ :=
    existsUnique_linerEquiv_of_reper_equiv_pappian hPS hPS hPap hPap r r'
      (ProcorpsEquiv.refl (Proscalar X)) ψ hψ_dom hψ_comm
  have hΦ_proj : IsProjectivity Φ := by
    have hker : Φ ∈ (proscalarAutHom hPS).ker := hΦ_pro
    rw [proscalarAutHom_ker hPS] at hker
    exact ((isProjectivity_tfae_of_isPappian hPS hPap Φ).out 3 1).mp hker
  refine ⟨Φ, ⟨hΦ_proj, hΦ_ext⟩, fun Ψ ⟨hΨ_proj, hΨ_ext⟩ => ?_⟩
  have hΨ_scal : IsProscalarity Ψ :=
    ((isProjectivity_tfae_of_isPappian hPS hPap Ψ).out 1 3).mp hΨ_proj
  have hΨ_ker : Ψ ∈ (proscalarAutHom hPS).ker := by
    rw [proscalarAutHom_ker hPS]; exact hΨ_scal
  exact hΦ_uniq Ψ ⟨hΨ_ext, hΨ_ker⟩

/-- Lemma 25.5.5: A projective automorphism of a finite-rank Pappian projective space is the
identity iff it fixes every point of a projective frame `M`. -/
theorem eq_one_iff_fix_frame_of_isProjectivity (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    {M : Set X} (hM : IsProjectiveFrame M) {A : LinerEquiv X X} (hA : IsProjectivity A) :
    A = 1 ↔ ∀ x ∈ M, A x = x := by
  constructor
  · rintro rfl _ _; rfl
  · intro hfix
    have h2M : (2 : Cardinal.{u}) ≤ #M := by
      rw [hM.2.1]
      calc (2 : Cardinal.{u}) ≤ 3 := by norm_num
        _ ≤ rank (Set.univ : Set X) := hPS.three_le_rank
        _ ≤ rank (Set.univ : Set X) + 1 := le_add_right le_rfl
    obtain ⟨o, ho, u, hu, hou⟩ := exists_pair_ne_of_two_le_mk h2M
    obtain ⟨r, hr_dom, hr_orig, hr_inter, _⟩ :=
      exists_reper_of_isProjectiveFrame hPS.isProjective hPS.three_le_rank hM ho hu hou
    apply (eq_one_iff_fix_reper_of_isProjectivity hPS hPap r hA).mpr
    intro x hx
    rcases hx with hx_dom | ⟨e, rfl⟩
    · exact hfix x ((hr_dom ▸ hx_dom).1)
    · by_cases heo : e.1 = o
      · have he_orig : e = ⟨r.origin, r.horigin⟩ := Subtype.ext (heo.trans hr_orig.symm)
        rw [he_orig, r.map_origin, hr_orig]
        exact hfix o ho
      · have hre := (hr_inter e heo).1
        have hAe_in : A (r.toFun e) ∈ line o e.1 ∩ flatHull (M \ {o, e.1}) := by
          have hmem : r.toFun e ∈ line o e.1 ∩ flatHull (M \ {o, e.1}) :=
            hre.symm ▸ Set.mem_singleton (r.toFun e)
          constructor
          · have h1 : A (r.toFun e) ∈ line (A o) (A e.1) := A.mem_line_iff.mpr hmem.1
            rwa [hfix o ho, hfix e.1 (hr_dom.subset e.2).1] at h1
          · have h2 : A (r.toFun e) ∈ A '' flatHull (M \ {o, e.1}) := ⟨r.toFun e, hmem.2, rfl⟩
            rw [image_flatHull A] at h2
            have himg : A '' (M \ {o, e.1}) = M \ {o, e.1} := by
              ext y
              simp only [Set.mem_image, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨z, hz, rfl⟩; rwa [hfix z hz.1]
              · intro hy; exact ⟨y, hy, hfix y hy.1⟩
            rwa [himg] at h2
        rw [hre, Set.mem_singleton_iff] at hAe_in
        exact hAe_in

/-- Theorem 25.5.6: Given projective frames `M, M'` in finite-rank Pappian projective spaces
`X, Y`, a profield isomorphism `I : Proscalar X ≃ Proscalar Y`, and a bijection `φ : M ≃ M'`,
there exists a unique isomorphism `Φ : LinerEquiv X Y` extending `φ` with
`Φ.mapProscalarEquiv = I`. -/
theorem existsUnique_linerEquiv_of_frame_equiv_pappian
    (hPSX : IsProjectiveSpace X) (hPSY : IsProjectiveSpace Y)
    (hPapX : IsPappian X) (hPapY : IsPappian Y)
    {M : Set X} {M' : Set Y} (hM : IsProjectiveFrame M) (hM' : IsProjectiveFrame M')
    (I : letI := proscalarProfield hPSX; letI := proscalarProfield hPSY;
      ProcorpsEquiv (Proscalar X) (Proscalar Y))
    (φ : M ≃ M') :
    ∃! Φ : LinerEquiv X Y,
      (∀ x : M, Φ x.1 = (φ x).1) ∧ Φ.mapProscalarEquiv hPSX hPSY = I := by
  let := proscalarProfield hPSX
  let := proscalarProfield hPSY
  have h2M : (2 : Cardinal.{u}) ≤ #M := by
    rw [hM.2.1]
    calc (2 : Cardinal.{u}) ≤ 3 := by norm_num
      _ ≤ rank (Set.univ : Set X) := hPSX.three_le_rank
      _ ≤ rank (Set.univ : Set X) + 1 := le_add_right le_rfl
  obtain ⟨o, ho, u, hu, hou⟩ := exists_pair_ne_of_two_le_mk h2M
  let o' : Y := (φ ⟨o, ho⟩).1
  let u' : Y := (φ ⟨u, hu⟩).1
  have ho' : o' ∈ M' := (φ ⟨o, ho⟩).2
  have hu' : u' ∈ M' := (φ ⟨u, hu⟩).2
  have hou' : o' ≠ u' := fun h => hou (congrArg Subtype.val (φ.injective (Subtype.ext h)))
  obtain ⟨r, hr_dom, hr_orig, hr_inter, hr_u⟩ :=
    exists_reper_of_isProjectiveFrame hPSX.isProjective hPSX.three_le_rank hM ho hu hou
  obtain ⟨r', hr'_dom, hr'_orig, hr'_inter, hr'_u⟩ :=
    exists_reper_of_isProjectiveFrame hPSY.isProjective hPSY.three_le_rank hM' ho' hu' hou'
  have hφ_dom : ∀ x : r.dom, (φ ⟨x.1, (hr_dom.subset x.2).1⟩).1 ∈ r'.dom := fun x => by
    rw [hr'_dom]
    refine ⟨(φ ⟨x.1, (hr_dom.subset x.2).1⟩).2, fun h => (hr_dom.subset x.2).2 ?_⟩
    exact congrArg Subtype.val (φ.injective (Subtype.ext h))
  have hφ_dom_inv : ∀ y : r'.dom, (φ.symm ⟨y.1, (hr'_dom.subset y.2).1⟩).1 ∈ r.dom := fun y => by
    rw [hr_dom]
    refine ⟨(φ.symm ⟨y.1, (hr'_dom.subset y.2).1⟩).2, fun h => (hr'_dom.subset y.2).2 ?_⟩
    have h1 : φ.symm ⟨y.1, (hr'_dom.subset y.2).1⟩ = ⟨u, hu⟩ := Subtype.ext h
    have h2 := congrArg φ h1
    rw [φ.apply_symm_apply] at h2
    exact congrArg Subtype.val h2
  -- Build the reper bijection `ψ : (r.dom ∪ r.rng) ≃ (r'.dom ∪ r'.rng)`
  classical
  let ψ_toFun : (r.dom ∪ r.rng : Set X) → (r'.dom ∪ r'.rng : Set Y) := fun x =>
    if hx : x.1 ∈ r.dom then ⟨(φ ⟨x.1, (hr_dom.subset hx).1⟩).1, Or.inl (hφ_dom ⟨x.1, hx⟩)⟩
    else
      have hxr : x.1 ∈ r.rng := x.2.resolve_left hx
      let e := Classical.choose hxr
      ⟨r'.toFun ⟨(φ ⟨e.1, (hr_dom.subset e.2).1⟩).1, hφ_dom e⟩, Or.inr ⟨_, rfl⟩⟩
  let ψ_invFun : (r'.dom ∪ r'.rng : Set Y) → (r.dom ∪ r.rng : Set X) := fun y =>
    if hy : y.1 ∈ r'.dom then
      ⟨(φ.symm ⟨y.1, (hr'_dom.subset hy).1⟩).1, Or.inl (hφ_dom_inv ⟨y.1, hy⟩)⟩
    else
      have hyr : y.1 ∈ r'.rng := y.2.resolve_left hy
      let e' := Classical.choose hyr
      ⟨r.toFun ⟨(φ.symm ⟨e'.1, (hr'_dom.subset e'.2).1⟩).1, hφ_dom_inv e'⟩, Or.inr ⟨_, rfl⟩⟩
  have hleft : Function.LeftInverse ψ_invFun ψ_toFun := by
    intro x
    apply Subtype.ext
    by_cases hx : x.1 ∈ r.dom
    · have h1 : ψ_toFun x = ⟨(φ ⟨x.1, (hr_dom.subset hx).1⟩).1, Or.inl (hφ_dom ⟨x.1, hx⟩)⟩ :=
        dite_eq_left hx
      rw [h1]
      change (ψ_invFun ⟨(φ ⟨x.1, (hr_dom.subset hx).1⟩).1, Or.inl (hφ_dom ⟨x.1, hx⟩)⟩).1 = x.1
      dsimp only [ψ_invFun]
      rw [dite_eq_left (hφ_dom ⟨x.1, hx⟩)]
      exact congrArg (Subtype.val : M → X) (φ.symm_apply_apply ⟨x.1, (hr_dom.subset hx).1⟩)
    · have hxr : x.1 ∈ r.rng := x.2.resolve_left hx
      let e := Classical.choose hxr
      have he : r.toFun e = x.1 := Classical.choose_spec hxr
      let e' : r'.dom := ⟨(φ ⟨e.1, (hr_dom.subset e.2).1⟩).1, hφ_dom e⟩
      have h1 : ψ_toFun x = ⟨r'.toFun e', Or.inr ⟨e', rfl⟩⟩ := dite_eq_right hx
      rw [h1]
      have hnot : r'.toFun e' ∉ r'.dom := by
        intro hmem
        have heo : e.1 ≠ r.origin := fun h => by
          have : e = ⟨r.origin, r.horigin⟩ := Subtype.ext h
          rw [this, r.map_origin] at he
          exact hx (he ▸ r.horigin)
        have he'_ne : e'.1 ≠ r'.origin := fun h => by
          apply heo
          have : (φ ⟨e.1, (hr_dom.subset e.2).1⟩) = φ ⟨o, ho⟩ := Subtype.ext (h.trans hr'_orig)
          exact (congrArg Subtype.val (φ.injective this)).trans hr_orig.symm
        have hmem_inter : r'.toFun e' ∈ r'.dom ∩ r'.rng := ⟨hmem, ⟨e', rfl⟩⟩
        rw [r'.dom_inter_rng, Set.mem_singleton_iff] at hmem_inter
        exact (r'.map_mem e' he'_ne).2.1 hmem_inter
      change (ψ_invFun ⟨r'.toFun e', Or.inr ⟨e', rfl⟩⟩).1 = x.1
      dsimp only [ψ_invFun]
      rw [dite_eq_right hnot]
      have hchoose : ∀ (h : r'.toFun e' ∈ r'.rng), Classical.choose h = e' :=
        fun h => r'.injective (Classical.choose_spec h)
      rw [hchoose]
      have hback : (⟨(φ.symm ⟨e'.1, (hr'_dom.subset e'.2).1⟩).1, hφ_dom_inv e'⟩ : r.dom) = e :=
        Subtype.ext (congrArg (Subtype.val : M → X)
          (φ.symm_apply_apply ⟨e.1, (hr_dom.subset e.2).1⟩))
      exact (congrArg r.toFun hback).trans he
  have hright : Function.RightInverse ψ_invFun ψ_toFun := by
    intro y
    apply Subtype.ext
    by_cases hy : y.1 ∈ r'.dom
    · have h1 : ψ_invFun y =
          ⟨(φ.symm ⟨y.1, (hr'_dom.subset hy).1⟩).1, Or.inl (hφ_dom_inv ⟨y.1, hy⟩)⟩ :=
          dite_eq_left hy
      rw [h1]
      change (ψ_toFun ⟨(φ.symm ⟨y.1, (hr'_dom.subset hy).1⟩).1,
        Or.inl (hφ_dom_inv ⟨y.1, hy⟩)⟩).1 = y.1
      dsimp only [ψ_toFun]
      rw [dite_eq_left (hφ_dom_inv ⟨y.1, hy⟩)]
      exact congrArg (Subtype.val : M' → Y) (φ.apply_symm_apply ⟨y.1, (hr'_dom.subset hy).1⟩)
    · have hyr : y.1 ∈ r'.rng := y.2.resolve_left hy
      let e' := Classical.choose hyr
      have he' : r'.toFun e' = y.1 := Classical.choose_spec hyr
      let e : r.dom := ⟨(φ.symm ⟨e'.1, (hr'_dom.subset e'.2).1⟩).1, hφ_dom_inv e'⟩
      have h1 : ψ_invFun y = ⟨r.toFun e, Or.inr ⟨e, rfl⟩⟩ := dite_eq_right hy
      rw [h1]
      have hnot : r.toFun e ∉ r.dom := by
        intro hmem
        have he'o : e'.1 ≠ r'.origin := fun h => by
          have : e' = ⟨r'.origin, r'.horigin⟩ := Subtype.ext h
          rw [this, r'.map_origin] at he'
          exact hy (he' ▸ r'.horigin)
        have he_ne : e.1 ≠ r.origin := fun h => by
          apply he'o
          have h1' : φ.symm ⟨e'.1, (hr'_dom.subset e'.2).1⟩ = ⟨o, ho⟩ :=
            Subtype.ext (h.trans hr_orig)
          have h2' := congrArg φ h1'
          rw [φ.apply_symm_apply] at h2'
          exact (congrArg Subtype.val h2').trans hr'_orig.symm
        have hmem_inter : r.toFun e ∈ r.dom ∩ r.rng := ⟨hmem, ⟨e, rfl⟩⟩
        rw [r.dom_inter_rng, Set.mem_singleton_iff] at hmem_inter
        exact (r.map_mem e he_ne).2.1 hmem_inter
      change (ψ_toFun ⟨r.toFun e, Or.inr ⟨e, rfl⟩⟩).1 = y.1
      dsimp only [ψ_toFun]
      rw [dite_eq_right hnot]
      have hchoose : ∀ (h : r.toFun e ∈ r.rng), Classical.choose h = e :=
        fun h => r.injective (Classical.choose_spec h)
      rw [hchoose]
      have hback : (⟨(φ ⟨e.1, (hr_dom.subset e.2).1⟩).1, hφ_dom e⟩ : r'.dom) = e' :=
        Subtype.ext (congrArg (Subtype.val : M' → Y)
          (φ.apply_symm_apply ⟨e'.1, (hr'_dom.subset e'.2).1⟩))
      exact (congrArg r'.toFun hback).trans he'
  let ψ : (r.dom ∪ r.rng : Set X) ≃ (r'.dom ∪ r'.rng : Set Y) :=
    { toFun := ψ_toFun, invFun := ψ_invFun, left_inv := hleft, right_inv := hright }
  have hψ_dom : ∀ x : r.dom, (ψ ⟨x.1, Or.inl x.2⟩).1 ∈ r'.dom := fun x => by
    change (ψ_toFun ⟨x.1, Or.inl x.2⟩).1 ∈ r'.dom
    dsimp only [ψ_toFun]; rw [dite_eq_left x.2]; exact hφ_dom x
  have hψ_comm : ∀ x : r.dom,
      (ψ ⟨r.toFun x, Or.inr ⟨x, rfl⟩⟩).1 = r'.toFun ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩ := by
    intro x
    have hψx : (⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩ : r'.dom) =
        ⟨(φ ⟨x.1, (hr_dom.subset x.2).1⟩).1, hφ_dom x⟩ := by
      apply Subtype.ext
      change (ψ_toFun ⟨x.1, Or.inl x.2⟩).1 = _
      dsimp only [ψ_toFun]; rw [dite_eq_left x.2]
    rw [hψx]
    change (ψ_toFun ⟨r.toFun x, Or.inr ⟨x, rfl⟩⟩).1 = _
    dsimp only [ψ_toFun]
    by_cases h1 : r.toFun x ∈ r.dom
    · rw [dite_eq_left h1]
      have hmem_inter : r.toFun x ∈ r.dom ∩ r.rng := ⟨h1, ⟨x, rfl⟩⟩
      rw [r.dom_inter_rng, Set.mem_singleton_iff] at hmem_inter
      have hx_eq : x = ⟨r.origin, r.horigin⟩ :=
        r.injective (hmem_inter.trans r.map_origin.symm)
      subst hx_eq
      have hφo : (⟨(φ ⟨r.origin, (hr_dom.subset r.horigin).1⟩).1,
          hφ_dom ⟨r.origin, r.horigin⟩⟩ : r'.dom) = ⟨r'.origin, r'.horigin⟩ := by
        apply Subtype.ext
        change (φ ⟨r.origin, (hr_dom.subset r.horigin).1⟩).1 = r'.origin
        have : (⟨r.origin, (hr_dom.subset r.horigin).1⟩ : M) = ⟨o, ho⟩ := Subtype.ext hr_orig
        rw [this]; exact hr'_orig.symm
      rw [hφo, r'.map_origin]
      change (φ ⟨r.toFun ⟨r.origin, r.horigin⟩, (hr_dom.subset h1).1⟩).1 = r'.origin
      have : (⟨r.toFun ⟨r.origin, r.horigin⟩, (hr_dom.subset h1).1⟩ : M) = ⟨o, ho⟩ :=
        Subtype.ext (r.map_origin.trans hr_orig)
      rw [this]; exact hr'_orig.symm
    · rw [dite_eq_right h1]
      have hchoose : ∀ (h : r.toFun x ∈ r.rng), Classical.choose h = x :=
        fun h => r.injective (Classical.choose_spec h)
      rw [hchoose]
  obtain ⟨Φ, ⟨hΦ_ext, hΦ_pro⟩, _⟩ :=
    existsUnique_linerEquiv_of_reper_equiv_pappian hPSX hPSY hPapX hPapY r r' I ψ hψ_dom hψ_comm
  have hΦ_M : ∀ x : M, Φ x.1 = (φ x).1 := by
    intro x
    by_cases hxu : x.1 = u
    · -- Show `Φ u = u'` via the intersection formula from Prop 18.8.7
      have hΦu_mem : Φ u ∈ ({u'} : Set Y) := by
        rw [hr'_u, Set.mem_iInter]
        rintro ⟨e', he'o⟩
        let e : r.dom := ⟨(φ.symm ⟨e'.1, (hr'_dom.subset e'.2).1⟩).1, hφ_dom_inv e'⟩
        have heo : e.1 ≠ o := fun h => by
          apply he'o
          have h1 : φ.symm ⟨e'.1, (hr'_dom.subset e'.2).1⟩ = ⟨o, ho⟩ := Subtype.ext h
          have h2 := congrArg φ h1
          rw [φ.apply_symm_apply] at h2
          exact congrArg Subtype.val h2
        have hu_mem : u ∈ flatHull (insert (r.toFun e) (M \ {o, u, e.1})) := by
          have := Set.mem_singleton u
          rw [hr_u, Set.mem_iInter] at this
          exact this ⟨e, heo⟩
        have hΦu : Φ u ∈ flatHull (Φ '' insert (r.toFun e) (M \ {o, u, e.1})) := by
          rw [← image_flatHull Φ]; exact ⟨u, hu_mem, rfl⟩
        have himg : Φ '' insert (r.toFun e) (M \ {o, u, e.1}) =
            insert (r'.toFun e') (M' \ {o', u', e'.1}) := by
          have hΦ_re : Φ (r.toFun e) = r'.toFun e' := by
            rw [hΦ_ext ⟨r.toFun e, Or.inr ⟨e, rfl⟩⟩, hψ_comm e]
            congr 1
            apply Subtype.ext
            change (ψ_toFun ⟨e.1, Or.inl e.2⟩).1 = e'.1
            dsimp only [ψ_toFun]; rw [dite_eq_left e.2]
            exact congrArg Subtype.val (φ.apply_symm_apply ⟨e'.1, (hr'_dom.subset e'.2).1⟩)
          rw [Set.image_insert_eq, hΦ_re]
          congr 1
          ext y
          simp only [Set.mem_image, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨z, ⟨hzM, hzn⟩, rfl⟩
            have hzu : z ≠ u := fun h => hzn (Or.inr (Or.inl h))
            have hz_dom : z ∈ r.dom := hr_dom.symm.subset ⟨hzM, hzu⟩
            have hΦz : Φ z = (φ ⟨z, hzM⟩).1 := by
              rw [hΦ_ext ⟨z, Or.inl hz_dom⟩]
              change (ψ_toFun ⟨z, Or.inl hz_dom⟩).1 = _
              dsimp only [ψ_toFun]; rw [dite_eq_left hz_dom]
            rw [hΦz]
            refine ⟨(φ ⟨z, hzM⟩).2, ?_⟩
            rintro (h | h | h)
            · exact hzn (Or.inl (congrArg Subtype.val (φ.injective (Subtype.ext h))))
            · exact hzu (congrArg Subtype.val (φ.injective (Subtype.ext h)))
            · apply hzn (Or.inr (Or.inr _))
              have h1 : (φ ⟨z, hzM⟩) = ⟨e'.1, (hr'_dom.subset e'.2).1⟩ := Subtype.ext h
              have h2 := congrArg φ.symm h1
              rw [φ.symm_apply_apply] at h2
              exact congrArg Subtype.val h2
          · rintro ⟨hyM', hyn⟩
            let z := φ.symm ⟨y, hyM'⟩
            have hzu : z.1 ≠ u := fun h => by
              apply hyn (Or.inr (Or.inl _))
              have h1 : z = ⟨u, hu⟩ := Subtype.ext h
              have h2 := congrArg φ h1
              rw [φ.apply_symm_apply] at h2
              exact congrArg Subtype.val h2
            have hz_dom : z.1 ∈ r.dom := hr_dom.symm.subset ⟨z.2, hzu⟩
            have hΦz : Φ z.1 = y := by
              rw [hΦ_ext ⟨z.1, Or.inl hz_dom⟩]
              change (ψ_toFun ⟨z.1, Or.inl hz_dom⟩).1 = y
              dsimp only [ψ_toFun]; rw [dite_eq_left hz_dom]
              exact congrArg Subtype.val (φ.apply_symm_apply ⟨y, hyM'⟩)
            refine ⟨z.1, ⟨z.2, ?_⟩, hΦz⟩
            rintro (h | h | h)
            · apply hyn (Or.inl _)
              have h1 : z = ⟨o, ho⟩ := Subtype.ext h
              have h2 := congrArg φ h1
              rw [φ.apply_symm_apply] at h2
              exact congrArg Subtype.val h2
            · exact hzu h
            · apply hyn (Or.inr (Or.inr _))
              have h1 : z = φ.symm ⟨e'.1, (hr'_dom.subset e'.2).1⟩ := Subtype.ext h
              have h2 := congrArg φ h1
              rw [φ.apply_symm_apply, φ.apply_symm_apply] at h2
              exact congrArg Subtype.val h2
        rwa [himg] at hΦu
      have hx_eq : x = ⟨u, hu⟩ := Subtype.ext hxu
      rw [hx_eq]
      exact Set.mem_singleton_iff.mp hΦu_mem
    · have hx_dom : x.1 ∈ r.dom := hr_dom.symm.subset ⟨x.2, hxu⟩
      rw [hΦ_ext ⟨x.1, Or.inl hx_dom⟩]
      change (ψ_toFun ⟨x.1, Or.inl hx_dom⟩).1 = (φ x).1
      dsimp only [ψ_toFun]; rw [dite_eq_left hx_dom]
  refine ⟨Φ, ⟨hΦ_M, hΦ_pro⟩, fun Ψ ⟨hΨ_M, hΨ_pro⟩ => ?_⟩
  let C : LinerEquiv X X :=
    { toEquiv := Ψ.toEquiv.trans Φ.symm.toEquiv
      map_L_iff := fun {x y z} => (Φ.symm.map_L_iff).trans Ψ.map_L_iff }
  have hC_ker : C ∈ (proscalarAutHom hPSX).ker := by
    rw [MonoidHom.mem_ker]
    apply ProcorpsEquiv.ext
    intro p
    apply Subtype.ext
    have hp : (Ψ.mapProscalarEquiv hPSX hPSY p).1 = (Φ.mapProscalarEquiv hPSX hPSY p).1 :=
      congrArg Subtype.val (DFunLike.congr_fun (hΨ_pro.trans hΦ_pro.symm) p)
    change quadConj C p.1 = p.1
    ext ⟨a, b, c, d⟩
    simp only [quadConj, Set.mem_ofPred_eq]
    have h1 : (Ψ.symm (Φ a), Ψ.symm (Φ b), Ψ.symm (Φ c), Ψ.symm (Φ d)) ∈ p.1 ↔
        (Φ a, Φ b, Φ c, Φ d) ∈ (Ψ.mapProscalarEquiv hPSX hPSY p).1 := Iff.rfl
    rw [hp] at h1
    simp only [LinerEquiv.mapProscalarEquiv_apply, quadConj, Set.mem_ofPred_eq,
      LinerEquiv.symm_apply_apply] at h1
    exact h1
  have hC_proj : IsProjectivity C := by
    rw [proscalarAutHom_ker hPSX] at hC_ker
    exact ((isProjectivity_tfae_of_isPappian hPSX hPapX C).out 3 1).mp hC_ker
  have hC_one : C = 1 := (eq_one_iff_fix_frame_of_isProjectivity hPSX hPapX hM hC_proj).mpr
    fun x hx => by
      change Φ.symm (Ψ x) = x
      rw [hΨ_M ⟨x, hx⟩, ← hΦ_M ⟨x, hx⟩, Φ.symm_apply_apply]
  ext x
  have hx : Φ.symm (Ψ x) = x := congrArg (fun f : LinerEquiv X X => f x) hC_one
  have := congrArg Φ hx
  rwa [Φ.apply_symm_apply] at this

/-- Corollary 25.5.7: Every bijection `φ : M ≃ M'` between projective frames in a finite-rank
Pappian projective space `X` extends to a unique projective automorphism `Φ : LinerEquiv X X`. -/
theorem existsUnique_projectivity_of_frame_equiv (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    {M M' : Set X} (hM : IsProjectiveFrame M) (hM' : IsProjectiveFrame M') (φ : M ≃ M') :
    ∃! Φ : LinerEquiv X X, IsProjectivity Φ ∧ ∀ x : M, Φ x.1 = (φ x).1 := by
  let := proscalarProfield hPS
  obtain ⟨Φ, ⟨hΦ_M, hΦ_pro⟩, hΦ_uniq⟩ :=
    existsUnique_linerEquiv_of_frame_equiv_pappian hPS hPS hPap hPap hM hM'
      (ProcorpsEquiv.refl (Proscalar X)) φ
  have hΦ_proj : IsProjectivity Φ := by
    have hker : Φ ∈ (proscalarAutHom hPS).ker := hΦ_pro
    rw [proscalarAutHom_ker hPS] at hker
    exact ((isProjectivity_tfae_of_isPappian hPS hPap Φ).out 3 1).mp hker
  refine ⟨Φ, ⟨hΦ_proj, hΦ_M⟩, fun Ψ ⟨hΨ_proj, hΨ_M⟩ => ?_⟩
  have hΨ_scal : IsProscalarity Ψ :=
    ((isProjectivity_tfae_of_isPappian hPS hPap Ψ).out 1 3).mp hΨ_proj
  have hΨ_ker : Ψ ∈ (proscalarAutHom hPS).ker := by
    rw [proscalarAutHom_ker hPS]; exact hΨ_scal
  exact hΦ_uniq Ψ ⟨hΨ_M, hΨ_ker⟩

end Repers

end Liner
