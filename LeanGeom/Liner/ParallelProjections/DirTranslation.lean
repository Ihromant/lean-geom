import LeanGeom.Liner.ParallelProjections.Translations
import Mathlib.GroupTheory.PGroup

/-!
# ∂-Translation Affine Spaces (Chapter 13, §13.6)

This file formalizes Section 13.6 of the textbook:
- `IsDirTranslation` (Definition 13.6.1);
- Prime-order equivalence of translation and ∂-translation affine spaces (Theorem 13.6.2);
- Commutativity, cardinality lower bound, and elementary Abelianness of `Tra(X)` for
  ∂-translation affine spaces (Proposition 13.6.4);
- Group characterizations of translation and ∂-translation affine spaces via `Sym_X^#(L)`
  (Corollary 13.6.5);
- Burnside's theorem on the non-trivial center of finite p-groups (Theorem 13.6.6).
-/

open scoped Cardinal

namespace Liner

section DirTranslation

variable {X : Type u} [Liner X]

/-- **Definition 13.6.1.** An affine space `X` is *∂-translation* if for every direction
`d : Boundary X`, there exists a translation `T : LinerEquiv X X` with `orbitLines T = d.1`. -/
def IsDirTranslation (X : Type u) [Liner X] : Prop :=
  ∀ d : Boundary X, ∃ T : LinerEquiv X X, IsTranslation T ∧ orbitLines T = d.1

lemma IsTranslation.ne_one_of_orbitLines_eq {T : LinerEquiv X X} (_ : IsTranslation T)
    {d : Boundary X} (horb : orbitLines T = d.1) : T ≠ 1 := by
  rintro rfl
  obtain ⟨x⟩ := d.nonempty_carrier
  have hmem : line x ((1 : LinerEquiv X X) x) ∈ d.1 := horb ▸ line_mem_orbitLines 1 x
  have hline : IsLine (line x x) := d.isSpread.1 _ hmem
  obtain ⟨a, ha, b, hb, hab⟩ := hline.exists_two_ne
  rw [line_self] at ha hb
  exact hab (ha.trans hb.symm)

lemma IsTranslation.orbitLines_eq_parallelClass (hAffSp : IsAffineSpace X)
    {T : LinerEquiv X X} (hT : IsTranslation T) (hTne : T ≠ 1)
    {L : Set X} (hL : L ∈ orbitLines T) :
    orbitLines T = parallelClass L := by
  have hLline : IsLine L := (hT.orbitLines_isSpread hTne).1 L hL
  ext M
  constructor
  · intro hM
    exact ⟨(hT.orbitLines_isSpread hTne).1 M hM,
      hT.orbitLines_isParallel hAffSp.isKRanked_three hTne hM hL⟩
  · rintro ⟨hMline, hparML⟩
    obtain ⟨z, hzM, _, _, _⟩ := hMline.exists_two_ne
    have hLz : line z (T z) ∈ orbitLines T := line_mem_orbitLines T z
    have hLz_line : IsLine (line z (T z)) := (hT.orbitLines_isSpread hTne).1 _ hLz
    have hpar_zL : IsParallel (line z (T z)) L :=
      hT.orbitLines_isParallel hAffSp.isKRanked_three hTne hLz hL
    have hpar_zM : IsParallel (line z (T z)) M :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        hLz_line hLline hMline hpar_zL (isParallel_symm hparML)
    have heq : line z (T z) = M :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLz_line) (isFlat_of_isLine hMline)
        ⟨z, refl_left z (T z), hzM⟩).mp hpar_zM
    exact heq ▸ hLz

lemma isDirTranslation_of_isTranslationLiner (hAffSp : IsAffineSpace X)
    (hTr : IsTranslationLiner X) : IsDirTranslation X := by
  intro d
  obtain ⟨x⟩ := d.nonempty_carrier
  set L := dirLine x d
  obtain ⟨y, hyL, hyx⟩ := (dirLine_isLine x d).exists_ne x
  obtain ⟨T, hT, hTxy⟩ := hTr x y
  have hTne : T ≠ 1 := fun h => hyx (by rw [← hTxy, h, LinerEquiv.one_apply])
  have hLeq : line x (T x) = L := by
    rw [hTxy]
    exact (dirLine_isLine x d).line_eq (mem_dirLine x d) hyL hyx.symm
  refine ⟨T, hT, ?_⟩
  rw [hT.orbitLines_eq_parallelClass hAffSp hTne (hLeq ▸ line_mem_orbitLines T x)]
  exact d.parallelClass_eq (dirLine_mem x d)

/-- **Theorem 13.6.2.** An affine space `X` of prime order `p` is a translation liner
if and only if it is ∂-translation. -/
theorem isTranslationLiner_iff_isDirTranslation_of_prime_order (hAffSp : IsAffineSpace X)
    {p : ℕ} (hp : Nat.Prime p) (h2 : IsKBalancedWith X 2 (p : Cardinal.{u})) :
    IsTranslationLiner X ↔ IsDirTranslation X := by
  constructor
  · exact isDirTranslation_of_isTranslationLiner hAffSp
  · intro hDir a b
    by_cases hab : a = b
    · exact ⟨1, isTranslation_one, hab⟩
    · set L := line a b
      have hL : IsLine L := ⟨a, b, hab, rfl⟩
      have hLcard : #L = (p : Cardinal.{u}) := h2.mk_line hL
      have : Finite L := Cardinal.lt_aleph0_iff_finite.mp (by
        rw [hLcard]; exact Cardinal.natCast_lt_aleph0)
      let tra := traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank
      let G : Subgroup (LinerEquiv X X) :=
        { carrier := {T | IsTranslation T ∧ T '' L = L}
          one_mem' := ⟨isTranslation_one, LinerEquiv.one_image L⟩
          mul_mem' := fun {A B} hA hB =>
            ⟨tra.mul_mem hA.1 hB.1, by rw [LinerEquiv.mul_image, hB.2, hA.2]⟩
          inv_mem' := fun {A} hA =>
            ⟨tra.inv_mem hA.1, by
              change A.symm '' L = L
              conv_lhs => rw [← hA.2]
              exact A.symm.image_symm_image L⟩ }
      have hG_free : ∀ (g₁ g₂ : G) (x : L), g₁.1 x.1 = g₂.1 x.1 → g₁ = g₂ := by
        intro g₁ g₂ x hEq
        exact Subtype.ext (g₁.2.1.eq_of_apply_eq (isProclus_of_isPlayfair hAffSp.isPlayfair)
          hAffSp.three_le_rank g₂.2.1 hEq)
      let act : G → L → L := fun g x =>
        ⟨g.1 x.1, (Set.ext_iff.mp g.2.2 (g.1 x.1)).mp ⟨x.1, x.2, rfl⟩⟩
      let aL : L := ⟨a, refl_left a b⟩
      let bL : L := ⟨b, refl_right a b⟩
      have h_inj : ∀ x : L, Function.Injective (fun g : G => act g x) := fun x g₁ g₂ hEq =>
        hG_free g₁ g₂ x (congrArg Subtype.val hEq)
      have : Finite G := Finite.of_injective (fun g : G => act g aL) (h_inj aL)
      let : Fintype L := Fintype.ofFinite L
      let : Fintype G := Fintype.ofFinite G
      classical
      let : MulAction G L :=
        { smul := act
          one_smul := fun x => Subtype.ext rfl
          mul_smul := fun g₁ g₂ x => Subtype.ext rfl }
      have hcard_L : Fintype.card L = p := by
        have h := Cardinal.mk_fintype L
        rw [hLcard] at h
        exact Nat.cast_injective h.symm
      have hstab : ∀ x : L, Fintype.card (MulAction.stabilizer G x) = 1 := by
        intro x
        rw [Fintype.card_eq_one_iff]
        refine ⟨1, fun ⟨g, hg⟩ => Subtype.ext (hG_free g 1 x (congrArg Subtype.val hg))⟩
      have horb_card : ∀ x : L, Fintype.card (MulAction.orbit G x) = Fintype.card G := by
        intro x
        have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
        rw [hstab x, mul_one] at h
        exact h
      have hdvd : Fintype.card G ∣ Fintype.card L := by
        -- Use orbitRel quotient
        have hpart : Fintype.card L =
            ∑ q : Quotient (MulAction.orbitRel G L),
              Fintype.card {x : L // Quotient.mk (MulAction.orbitRel G L) x = q} := by
          rw [← Fintype.card_sigma]
          exact Fintype.card_congr
            { toFun := fun x => ⟨Quotient.mk _ x, ⟨x, rfl⟩⟩
              invFun := fun p => p.2.1
              left_inv := fun _ => rfl
              right_inv := fun ⟨q, ⟨x, hx⟩⟩ => by subst hx; rfl }
        rw [hpart]
        refine Finset.dvd_sum fun q _ => ?_
        induction q using Quotient.inductionOn with
        | h x =>
          have heq : Fintype.card {y : L // Quotient.mk (MulAction.orbitRel G L) y =
              Quotient.mk (MulAction.orbitRel G L) x} = Fintype.card (MulAction.orbit G x) := by
            refine Fintype.card_congr
              { toFun := fun ⟨y, hy⟩ => ⟨y, Quotient.exact hy⟩
                invFun := fun ⟨y, hy⟩ => ⟨y, Quotient.sound hy⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [heq, horb_card x]
      rw [hcard_L] at hdvd
      -- Show 1 < Fintype.card G using IsDirTranslation
      let d : Boundary X := Boundary.ofSpreading (hAffSp.isSpreadingLine hL)
      obtain ⟨T₀, hT₀, hT₀orb⟩ := hDir d
      have hT₀ne : T₀ ≠ 1 := hT₀.ne_one_of_orbitLines_eq hT₀orb
      have hT₀L : T₀ '' L = L :=
        hT₀.orbitLines_map_eq hT₀ne (hT₀orb.symm ▸ Boundary.mem_ofSpreading
          (hAffSp.isSpreadingLine hL))
      have hG_gt1 : 1 < Fintype.card G :=
        Fintype.one_lt_card_iff.mpr ⟨1, ⟨T₀, hT₀, hT₀L⟩, fun h =>
          hT₀ne (congrArg Subtype.val h).symm⟩
      have hcard_G : Fintype.card G = p :=
        (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (ne_of_gt hG_gt1)
      have hsurj : Function.Surjective (fun g : G => act g aL) :=
        (Fintype.bijective_iff_injective_and_card (fun g : G => act g aL)).mpr
          ⟨h_inj aL, hcard_G.trans hcard_L.symm⟩ |>.2
      obtain ⟨g, hg⟩ := hsurj bL
      exact ⟨g.1, g.2.1, congrArg Subtype.val hg⟩

lemma rank_traOrbit_ge_three_of_isDirTranslation (hAffSp : IsAffineSpace X)
    (hDir : IsDirTranslation X) (o : X) :
    (3 : Cardinal.{u}) ≤ rank {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x} := by
  obtain ⟨L, hL, _, p, _, hpL⟩ :=
    exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hAffSp.three_le_rank
  obtain ⟨a, haL, b, hbL, hab⟩ := hL.exists_two_ne
  -- Pick two distinct lines L₁, L₂ through o
  obtain ⟨L₁, L₂, hL₁, hL₂, hoL₁, hoL₂, hne⟩ :
      ∃ L₁ L₂ : Set X, IsLine L₁ ∧ IsLine L₂ ∧ o ∈ L₁ ∧ o ∈ L₂ ∧ L₁ ≠ L₂ := by
    by_cases hoL : o ∈ L
    · have hop : o ≠ p := fun h => hpL (h ▸ hoL)
      exact ⟨L, line o p, hL, ⟨o, p, hop, rfl⟩, hoL,
        refl_left o p, fun h => hpL (h ▸ refl_right o p)⟩
    · have hoa : o ≠ a := fun h => hoL (h ▸ haL)
      have hob : o ≠ b := fun h => hoL (h ▸ hbL)
      refine ⟨line o a, line o b, ⟨o, a, hoa, rfl⟩, ⟨o, b, hob, rfl⟩,
        refl_left o a, refl_left o b, fun h => ?_⟩
      have hLeq : line o a = L :=
        (line_eq_of_mem (refl_right o a) (h ▸ refl_right o b) hab).symm.trans
        (hL.line_eq haL hbL hab)
      exact hoL (hLeq ▸ refl_left o a)
  obtain ⟨T₁, hT₁, hT₁orb⟩ := hDir (Boundary.ofSpreading (hAffSp.isSpreadingLine hL₁))
  obtain ⟨T₂, hT₂, hT₂orb⟩ := hDir (Boundary.ofSpreading (hAffSp.isSpreadingLine hL₂))
  have hT₁ne : T₁ ≠ 1 := hT₁.ne_one_of_orbitLines_eq hT₁orb
  have hT₂ne : T₂ ≠ 1 := hT₂.ne_one_of_orbitLines_eq hT₂orb
  have hT₁L₁ : T₁ '' L₁ = L₁ :=
    hT₁.orbitLines_map_eq hT₁ne (hT₁orb.symm ▸ Boundary.mem_ofSpreading
      (hAffSp.isSpreadingLine hL₁))
  have hT₂L₂ : T₂ '' L₂ = L₂ :=
    hT₂.orbitLines_map_eq hT₂ne (hT₂orb.symm ▸ Boundary.mem_ofSpreading
      (hAffSp.isSpreadingLine hL₂))
  have h1_in : T₁ o ∈ L₁ := hT₁L₁ ▸ ⟨o, hoL₁, rfl⟩
  have h2_in : T₂ o ∈ L₂ := hT₂L₂ ▸ ⟨o, hoL₂, rfl⟩
  have h2_not : T₂ o ∉ L₁ := fun h =>
    hne (hL₁.eq_of_mem_two hL₂ hoL₁ h hoL₂ h2_in (hT₂.apply_ne_self hT₂ne o).symm)
  have hsub : ({o, T₁ o, T₂ o} : Set X) ⊆
      {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x} := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨1, isTranslation_one, rfl⟩
    · exact ⟨T₁, hT₁, rfl⟩
    · exact ⟨T₂, hT₂, rfl⟩
  have hP : IsPlane (flatHull (insert (T₂ o) L₁)) := isPlane_flatHull_insert hL₁ h2_not
  have hL₁eq : line o (T₁ o) = L₁ := hL₁.line_eq hoL₁ h1_in (hT₁.apply_ne_self hT₁ne o).symm
  have hfl : flatHull ({o, T₁ o, T₂ o} : Set X) = flatHull (insert (T₂ o) L₁) := by
    rw [← hL₁eq, ← flatHull_pair o (T₁ o), flatHull_insert_flatHull]
    congr 1
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  calc (3 : Cardinal.{u}) = rank (flatHull (insert (T₂ o) L₁)) := hP.2.symm
    _ = rank ({o, T₁ o, T₂ o} : Set X) := by rw [← hfl, rank_flatHull]
    _ ≤ rank {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x} := rank_mono hsub

/-- **Proposition 13.6.4.** If an affine space `X` of order `μ` is ∂-translation, then:
(1) the translation group `Tra(X)` is commutative and has cardinality `≥ 2 + μ`;
(2) if `Tra(X)` contains a non-identity element of finite order, then `Tra(X)` is
    elementary Abelian (all translations have prime exponent `p`). -/
theorem isDirTranslation_props (hAffSp : IsAffineSpace X) (hDir : IsDirTranslation X)
    {μ : Cardinal.{u}} (h2 : IsKBalancedWith X 2 μ) :
    (∀ A B : LinerEquiv X X, IsTranslation A → IsTranslation B → A * B = B * A) ∧
    (2 + μ ≤ #{T : LinerEquiv X X | IsTranslation T}) ∧
    ((∃ T : LinerEquiv X X, IsTranslation T ∧ T ≠ 1 ∧ ∃ n : ℕ, 0 < n ∧ T ^ n = 1) →
      ∃ p : ℕ, Nat.Prime p ∧ ∀ A : LinerEquiv X X, IsTranslation A → A ^ p = 1) := by
  obtain ⟨L₀, hL₀, _, o, _, hoL₀⟩ :=
    exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hAffSp.three_le_rank
  have hrk_ne : rank {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x} ≠ 2 := by
    have h3 := rank_traOrbit_ge_three_of_isDirTranslation hAffSp hDir o
    intro h; rw [h] at h3; exact absurd h3 (by norm_num)
  refine ⟨fun A B hA hB => traSubgroup_comm hAffSp.isProaffine hAffSp.isRegular hrk_ne hA hB,
    ?_, fun htor => traSubgroup_elementary hAffSp.isProaffine hAffSp.isRegular hrk_ne htor⟩
  -- Cardinality bound: 2 + μ ≤ #{T | IsTranslation T}
  let P : Set X := flatHull (insert o L₀)
  have hP : IsPlane P := isPlane_flatHull_insert hL₀ hoL₀
  have hL₀P : L₀ ⊆ P := (Set.subset_insert o L₀).trans (subset_flatHull _)
  have hoP : o ∈ P := subset_flatHull _ (Set.mem_insert o L₀)
  have hpar_card : #(parallelLines P L₀ o) = 1 :=
    isPlayfair_iff_isKParallel_one.mp hAffSp.isPlayfair P L₀ hP hL₀ hL₀P o ⟨hoP, hoL₀⟩
  have hlines_P : #(linesInThrough P o) = 1 + μ := by
    rw [mk_linesInThrough_plane hP hL₀ hL₀P hoP hoL₀, hpar_card, h2.mk_line hL₀]
  -- Map Option (linesInThrough P o) ↪ {T | IsTranslation T}
  let chooseT : linesInThrough P o → {T : LinerEquiv X X | IsTranslation T} := fun L =>
    let d := Boundary.ofSpreading (hAffSp.isSpreadingLine L.2.1)
    ⟨Classical.choose (hDir d), (Classical.choose_spec (hDir d)).1⟩
  have hchoose_spec : ∀ L : linesInThrough P o,
      (chooseT L).1 ≠ 1 ∧ (chooseT L).1 o ∈ L.1 ∧ (chooseT L).1 o ≠ o := by
    intro L
    let d := Boundary.ofSpreading (hAffSp.isSpreadingLine L.2.1)
    have hspec := Classical.choose_spec (hDir d)
    have hne : (chooseT L).1 ≠ 1 := hspec.1.ne_one_of_orbitLines_eq hspec.2
    have hmap : (chooseT L).1 '' L.1 = L.1 :=
      hspec.1.orbitLines_map_eq hne (hspec.2.symm ▸ Boundary.mem_ofSpreading
        (hAffSp.isSpreadingLine L.2.1))
    exact ⟨hne, hmap ▸ ⟨o, L.2.2.1, rfl⟩, hspec.1.apply_ne_self hne o⟩
  let f : Option (linesInThrough P o) → {T : LinerEquiv X X | IsTranslation T} := fun x =>
    match x with
    | none => ⟨1, isTranslation_one⟩
    | some L => chooseT L
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ hEq
    cases x₁ with
    | none =>
      cases x₂ with
      | none => rfl
      | some L₂ =>
        exfalso
        exact (hchoose_spec L₂).1 (congrArg Subtype.val hEq).symm
    | some L₁ =>
      cases x₂ with
      | none =>
        exfalso
        exact (hchoose_spec L₁).1 (congrArg Subtype.val hEq)
      | some L₂ =>
        congr 1
        apply Subtype.ext
        have h1 := hchoose_spec L₁
        have h2 := hchoose_spec L₂
        have heq_pt : (chooseT L₁).1 o = (chooseT L₂).1 o := by
          rw [congrArg Subtype.val hEq]
        exact L₁.2.1.eq_of_mem_two L₂.2.1 L₁.2.2.1 h1.2.1 L₂.2.2.1 (heq_pt ▸ h2.2.1) h1.2.2.symm
  calc 2 + μ = 1 + (1 + μ) := by rw [← add_assoc]; norm_num
    _ = 1 + #(linesInThrough P o) := by rw [hlines_P]
    _ = #(Option (linesInThrough P o)) := by rw [Cardinal.mk_option, add_comm]
    _ ≤ #{T : LinerEquiv X X | IsTranslation T} := Cardinal.mk_le_of_injective hf_inj

/-- **Corollary 13.6.5 (1).** An affine space `X` is a translation liner if and only if
for every line `L`, the group `Sym_X^#(L)` of line translations of `L` is commutative. -/
theorem isTranslationLiner_iff_forall_lineTranslation_comm (hAffSp : IsAffineSpace X) :
    IsTranslationLiner X ↔
      ∀ L : Set X, IsLine L → ∀ S₁ S₂ : Set (X × X),
        IsLineTranslation S₁ → IsLineTranslation S₂ →
        Prod.fst '' S₁ = L → Prod.snd '' S₁ = L →
        Prod.fst '' S₂ = L → Prod.snd '' S₂ = L →
        relComp S₁ S₂ = relComp S₂ S₁ := by
  constructor
  · intro hTr
    exact ((thalesian_tfae hAffSp).out 1 2).mp (isThalesian_of_translationSpace hAffSp hTr)
  · intro hcomm
    exact translationSpace_of_isThalesian hAffSp (((thalesian_tfae hAffSp).out 2 1).mp hcomm)

/-- **Corollary 13.6.5 (2).** An affine space `X` is ∂-translation if and only if
for every line `L`, the group `Sym_X^#(L)` has non-trivial center. -/
theorem isDirTranslation_iff_forall_lineTranslation_center_nontrivial (hAffSp : IsAffineSpace X) :
    IsDirTranslation X ↔
      ∀ L : Set X, IsLine L →
        ∃ P : Set (X × X), IsLineTranslation P ∧
          Prod.fst '' P = L ∧ Prod.snd '' P = L ∧ P ≠ idRel L ∧
          ∀ S : Set (X × X), IsLineTranslation S →
            Prod.fst '' S = L → Prod.snd '' S = L →
            relComp S P = relComp P S := by
  constructor
  · intro hDir L hL
    let d := Boundary.ofSpreading (hAffSp.isSpreadingLine hL)
    obtain ⟨T, hT, hTorb⟩ := hDir d
    have hTne : T ≠ 1 := hT.ne_one_of_orbitLines_eq hTorb
    have hTL : T '' L = L :=
      hT.orbitLines_map_eq hTne (hTorb.symm ▸ Boundary.mem_ofSpreading (hAffSp.isSpreadingLine hL))
    obtain ⟨o, hoL, _, _, _⟩ := hL.exists_two_ne
    have hrk_ne : rank {x : X | ∃ A : LinerEquiv X X, IsTranslation A ∧ A o = x} ≠ 2 := by
      have h3 := rank_traOrbit_ge_three_of_isDirTranslation hAffSp hDir o
      intro h; rw [h] at h3; exact absurd h3 (by norm_num)
    have hP_ltra : IsLineTranslation (equivRestrict T L) :=
      hT.equivRestrict_isLineTranslation hAffSp hrk_ne hL
    have hPdom : Prod.fst '' equivRestrict T L = L := equivRestrict_fst_image T L
    have hPrng : Prod.snd '' equivRestrict T L = L := (equivRestrict_snd_image T L).trans hTL
    have hPne : equivRestrict T L ≠ idRel L := by
      intro h
      have hmem : (o, T o) ∈ idRel L := h ▸ ⟨hoL, rfl⟩
      exact hT.apply_ne_self hTne o hmem.2
    refine ⟨equivRestrict T L, hP_ltra, hPdom, hPrng, hPne, ?_⟩
    exact ((gleason_tfae hAffSp hL hP_ltra.1 hPdom hPrng).out 1 2).mp
      (Exists.intro T (And.intro hT rfl))
  · intro hcent d
    obtain ⟨x⟩ := d.nonempty_carrier
    set L := dirLine x d
    have hL : IsLine L := dirLine_isLine x d
    obtain ⟨P, hP, hPdom, hPrng, hPne, hPcomm⟩ := hcent L hL
    obtain ⟨T, hT, hTP⟩ := ((gleason_tfae hAffSp hL hP.1 hPdom hPrng).out 2 1).mp hPcomm
    have hTne : T ≠ 1 := fun h => hPne (by rw [← hTP, h, equivRestrict_one])
    have hTL : T '' L = L := by rw [← equivRestrict_snd_image T L, hTP, hPrng]
    have hTxL : T x ∈ L := hTL ▸ ⟨x, mem_dirLine x d, rfl⟩
    have hLeq : line x (T x) = L :=
      hL.line_eq (mem_dirLine x d) hTxL (hT.apply_ne_self hTne x).symm
    refine ⟨T, hT, ?_⟩
    rw [hT.orbitLines_eq_parallelClass hAffSp hTne (hLeq ▸ line_mem_orbitLines T x)]
    exact d.parallelClass_eq (dirLine_mem x d)

end DirTranslation

section Burnside

/-- **Theorem 13.6.6 (Burnside, 1897).** A finite group `G` of prime-power order `p ^ n`
(with `n > 0`) has non-trivial center. -/
theorem burnside_center_nontrivial {G : Type u} [Group G] [Fintype G]
    {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) (hcard : Fintype.card G = p ^ n) :
    Nontrivial (Subgroup.center G) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p G := IsPGroup.of_card (by rw [Nat.card_eq_fintype_card, hcard])
  have : Nontrivial G :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [hcard]; exact one_lt_pow₀ hp.one_lt hn.ne')
  exact hpg.center_nontrivial

end Burnside

end Liner
