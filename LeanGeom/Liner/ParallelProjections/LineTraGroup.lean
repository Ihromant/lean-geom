import LeanGeom.Liner.ParallelProjections.DirTranslation
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# The Group of Line Translations (Chapter 13, §13.7)

This file formalizes the Section 13.7 of the textbook:
- Direction projections `dirProjEquiv` between lines in a Playfair plane;
- The group `symSharp` ($\mathrm{Sym}_X^\#(L)$) of line translations of a line `L`
  and its bridge to relation-level line translations;
- The subsets `symSharpUV` ($\mathrm{Sym}_X^\#[L; u, v]$) and Exercise 13.7.1;
- Bijectivity and cardinality of `symSharpUV` (Proposition 13.7.2);
- Generation of `symSharp` (Lemma 13.7.3, Lemma 13.7.4, Corollary 13.7.5);
- Mutual commutativity of `symSharpUV` subgroups (Lemma 13.7.6);
- Divisibility of `|Sym_X^#(L)|` by `n ^ (n - 1)` (Proposition 13.7.7),
  non-trivial center (Corollary 13.7.8), and Gleason's Theorem 13.7.9;
- The subsets `symSharpHL` ($\mathrm{Sym}_X^\#[L; h, \Lambda]$) and Proposition 13.7.10;
- Generation of `symSharp` by `symSharpHL` (Lemma 13.7.11, Corollary 13.7.12);
- Mutual commutativity of `symSharpHL` subgroups (Lemma 13.7.13);
- Divisibility of `|Sym_X^#(L)|` by `n ^ (n - 1)` (Proposition 13.7.14),
  non-trivial center (Corollary 13.7.15), and Gleason's modified Theorem 13.7.16;
- The conjugated subsets `symDelta` ($\mathrm{Sym}[\Delta; U, h, V]$) and Proposition 13.7.17.
-/

open scoped Cardinal Pointwise

namespace Liner

section PlayfairPlaneProj

variable {X : Type u} [Liner X]

lemma isAffineSpace_of_isPlayfair_isPlaneLiner (hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X) :
    IsAffineSpace X := by
  have hrk3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := le_of_eq hPlane.symm
  have hcard : (2 : Cardinal.{u}) < #X := by
    have h1 : (3 : Cardinal.{u}) ≤ #X :=
      hrk3.trans ((rank_le_mk _).trans (le_of_eq Cardinal.mk_univ))
    exact lt_of_lt_of_le (by norm_num) h1
  have h2 := ((playfair_tfae hcard).out 1 2).mp hPlay
  have hReg : IsRegular X := by
    rw [isRegular_iff_isKRegular_rank_univ, hPlane]
    exact h2.2.1
  exact ⟨h2.2.2, h2.1, hReg, hrk3⟩

lemma existsUnique_inter_dirLine_of_isPlaneLiner (hAffSp : IsAffineSpace X)
    (hPlane : IsPlaneLiner X) {B : Set X} (hB : IsLine B) {d : Boundary X} (hdB : B ∉ d.1)
    (x : X) : ∃! y : X, y ∈ B ∧ dirLine x d = dirLine y d := by
  have hLx : IsLine (dirLine x d) := dirLine_isLine x d
  have hnotpar : ¬ IsParallel (dirLine x d) B := by
    intro hpar
    have hmem : B ∈ parallelClass (dirLine x d) := ⟨hB, isParallel_symm hpar⟩
    rw [d.parallelClass_eq (dirLine_mem x d)] at hmem
    exact hdB hmem
  have hne : dirLine x d ∩ B ≠ ∅ := by
    intro hemp
    have hrk : rank (dirLine x d ∪ B) ≤ 3 :=
      (rank_mono (Set.subset_univ _)).trans (le_of_eq hPlane)
    exact hnotpar ((isParallel_lines_iff hAffSp.isKRanked_three hLx hB).mpr ⟨hrk, Or.inr hemp⟩)
  obtain ⟨y, hyLx, hyB⟩ := Set.nonempty_iff_ne_empty.mpr hne
  refine ⟨y, ⟨hyB, (dirLine_eq_iff.mpr hyLx)⟩, ?_⟩
  rintro y' ⟨hy'B, hdir'⟩
  have hy'Lx : y' ∈ dirLine x d := dirLine_eq_iff.mp hdir'
  by_contra hne'
  have heq : dirLine x d = B := hLx.eq_of_mem_two hB hy'Lx hyLx hy'B hyB hne'
  exact hdB (heq ▸ dirLine_mem x d)

/-- In a Playfair plane `X`, for any two lines `A, B` not in direction `d`,
`dirProjEquiv` is the parallel projection bijection `A ≃ B` in direction `d`. -/
noncomputable def dirProjEquiv (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {A B : Set X} (hA : IsLine A) (hB : IsLine B) {d : Boundary X}
    (hdA : A ∉ d.1) (hdB : B ∉ d.1) : A ≃ B where
  toFun a :=
    ⟨Classical.choose (existsUnique_inter_dirLine_of_isPlaneLiner hAffSp hPlane hB hdB a.1),
     (Classical.choose_spec
     (existsUnique_inter_dirLine_of_isPlaneLiner hAffSp hPlane hB hdB a.1)).1.1⟩
  invFun b :=
    ⟨Classical.choose (existsUnique_inter_dirLine_of_isPlaneLiner hAffSp hPlane hA hdA b.1),
     (Classical.choose_spec
     (existsUnique_inter_dirLine_of_isPlaneLiner hAffSp hPlane hA hdA b.1)).1.1⟩
  left_inv a := by
    apply Subtype.ext
    have h1 :=
      (Classical.choose_spec
      (existsUnique_inter_dirLine_of_isPlaneLiner hAffSp hPlane hB hdB a.1)).1
    exact ((Classical.choose_spec
      (existsUnique_inter_dirLine_of_isPlaneLiner hAffSp hPlane hA hdA _)).2 a.1
      ⟨a.2, h1.2.symm⟩).symm
  right_inv b := by
    apply Subtype.ext
    have h1 :=
      (Classical.choose_spec
      (existsUnique_inter_dirLine_of_isPlaneLiner hAffSp hPlane hA hdA b.1)).1
    exact ((Classical.choose_spec
      (existsUnique_inter_dirLine_of_isPlaneLiner hAffSp hPlane hB hdB _)).2 b.1
      ⟨b.2, h1.2.symm⟩).symm

lemma dirProjEquiv_dirLine (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {A B : Set X} (hA : IsLine A) (hB : IsLine B) {d : Boundary X}
    (hdA : A ∉ d.1) (hdB : B ∉ d.1) (a : A) :
    dirLine a.1 d = dirLine (dirProjEquiv hAffSp hPlane hA hB hdA hdB a).1 d :=
  (Classical.choose_spec
    (existsUnique_inter_dirLine_of_isPlaneLiner hAffSp hPlane hB hdB a.1)).1.2

lemma dirProjEquiv_eq_iff (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {A B : Set X} (hA : IsLine A) (hB : IsLine B) {d : Boundary X}
    (hdA : A ∉ d.1) (hdB : B ∉ d.1) (a : A) (b : B) :
    dirProjEquiv hAffSp hPlane hA hB hdA hdB a = b ↔ dirLine a.1 d = dirLine b.1 d := by
  constructor
  · rintro rfl; exact dirProjEquiv_dirLine hAffSp hPlane hA hB hdA hdB a
  · intro hdir
    apply Subtype.ext
    exact ((Classical.choose_spec
      (existsUnique_inter_dirLine_of_isPlaneLiner hAffSp hPlane hB hdB a.1)).2 b.1
      ⟨b.2, hdir⟩).symm

lemma dirProjEquiv_symm (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {A B : Set X} (hA : IsLine A) (hB : IsLine B) {d : Boundary X}
    (hdA : A ∉ d.1) (hdB : B ∉ d.1) :
    (dirProjEquiv hAffSp hPlane hA hB hdA hdB).symm =
      dirProjEquiv hAffSp hPlane hB hA hdB hdA := rfl

lemma dirProjEquiv_refl (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {A : Set X} (hA : IsLine A) {d : Boundary X} (hdA : A ∉ d.1) :
    dirProjEquiv hAffSp hPlane hA hA hdA hdA = Equiv.refl A := by
  ext a
  have h := (dirProjEquiv_eq_iff hAffSp hPlane hA hA hdA hdA a a).mpr rfl
  exact congrArg Subtype.val h

lemma dirProjEquiv_trans (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {A B C : Set X} (hA : IsLine A) (hB : IsLine B) (hC : IsLine C) {d : Boundary X}
    (hdA : A ∉ d.1) (hdB : B ∉ d.1) (hdC : C ∉ d.1) :
    (dirProjEquiv hAffSp hPlane hA hB hdA hdB).trans
      (dirProjEquiv hAffSp hPlane hB hC hdB hdC) =
    dirProjEquiv hAffSp hPlane hA hC hdA hdC := by
  ext a
  symm
  have h1 := dirProjEquiv_dirLine hAffSp hPlane hA hB hdA hdB a
  have h2 := dirProjEquiv_dirLine hAffSp hPlane hB hC hdB hdC
    (dirProjEquiv hAffSp hPlane hA hB hdA hdB a)
  exact congrArg Subtype.val
    ((dirProjEquiv_eq_iff hAffSp hPlane hA hC hdA hdC a _).mpr (h1.trans h2))

/-- Relation graph of an equivalence `e : A ≃ B` between subsets of `X`. -/
def equivGraph {A B : Set X} (e : A ≃ B) : Set (X × X) :=
  {p : X × X | ∃ a : A, p = (a.1, (e a).1)}

omit [Liner X] in
lemma equivGraph_fst_image {A B : Set X} (e : A ≃ B) :
    Prod.fst '' equivGraph e = A := by
  ext x
  simp only [Set.mem_image, Prod.exists, equivGraph, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, ⟨u, rfl, rfl⟩, rfl⟩; exact u.2
  · intro hx; exact ⟨x, (e ⟨x, hx⟩).1, ⟨⟨x, hx⟩, rfl, rfl⟩, rfl⟩

omit [Liner X] in
lemma equivGraph_snd_image {A B : Set X} (e : A ≃ B) :
    Prod.snd '' equivGraph e = B := by
  ext y
  simp only [Set.mem_image, Prod.exists, equivGraph, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, ⟨u, rfl, rfl⟩, rfl⟩; exact (e u).2
  · intro hy
    refine ⟨(e.symm ⟨y, hy⟩).1, y, ⟨e.symm ⟨y, hy⟩, rfl, ?_⟩, rfl⟩
    simp [Equiv.apply_symm_apply]

omit [Liner X] in
lemma equivGraph_refl (A : Set X) : equivGraph (Equiv.refl A) = idRel A := by
  ext ⟨x, y⟩
  simp only [equivGraph, idRel, Set.mem_ofPred_eq, Prod.mk.injEq, Equiv.refl_apply]
  constructor
  · rintro ⟨a, rfl, rfl⟩; exact ⟨a.2, rfl⟩
  · rintro ⟨hx, rfl⟩; exact ⟨⟨y, hx⟩, rfl, rfl⟩

omit [Liner X] in
lemma equivGraph_symm {A B : Set X} (e : A ≃ B) :
    equivGraph e.symm = relInv (equivGraph e) := by
  ext ⟨x, y⟩
  simp only [equivGraph, relInv, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨b, rfl, rfl⟩
    exact ⟨e.symm b, rfl, by simp⟩
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨e a, rfl, by simp⟩

omit [Liner X] in
lemma equivGraph_trans {A B C : Set X} (e₁ : A ≃ B) (e₂ : B ≃ C) :
    equivGraph (e₁.trans e₂) = relComp (equivGraph e₂) (equivGraph e₁) := by
  ext ⟨x, y⟩
  simp only [equivGraph, relComp, Set.mem_ofPred_eq, Prod.mk.injEq, Equiv.trans_apply]
  constructor
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨(e₁ a).1, ⟨a, rfl, rfl⟩, ⟨e₁ a, rfl, rfl⟩⟩
  · rintro ⟨z, ⟨a, rfl, rfl⟩, ⟨b, hzb, rfl⟩⟩
    have hb : b = e₁ a := Subtype.ext hzb.symm
    subst hb
    exact ⟨a, rfl, rfl⟩

omit [Liner X] in
lemma equivGraph_mul {L : Set X} (f g : Equiv.Perm L) :
    equivGraph (f * g) = relComp (equivGraph f) (equivGraph g) :=
  equivGraph_trans g f

omit [Liner X] in
lemma equivGraph_injective {A B : Set X} : Function.Injective (@equivGraph X A B) := by
  intro e₁ e₂ h
  ext a
  have hmem : (a.1, (e₁ a).1) ∈ equivGraph e₂ := h ▸ ⟨a, rfl⟩
  obtain ⟨a', hEq⟩ := hmem
  have ha' : a' = a := Subtype.ext (congrArg Prod.fst hEq).symm
  subst ha'
  exact (congrArg Prod.snd hEq)

lemma equivGraph_dirProjEquiv (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {A B : Set X} (hA : IsLine A) (hB : IsLine B) {d : Boundary X}
    (hdA : A ∉ d.1) (hdB : B ∉ d.1) :
    equivGraph (dirProjEquiv hAffSp hPlane hA hB hdA hdB) = dirProjRel A B d := by
  ext ⟨x, y⟩
  simp only [equivGraph, dirProjRel, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨a.2, (dirProjEquiv hAffSp hPlane hA hB hdA hdB a).2,
      dirProjEquiv_dirLine hAffSp hPlane hA hB hdA hdB a⟩
  · rintro ⟨hx, hy, hdir⟩
    refine ⟨⟨x, hx⟩, rfl, ?_⟩
    exact congrArg Subtype.val
      ((dirProjEquiv_eq_iff hAffSp hPlane hA hB hdA hdB ⟨x, hx⟩ ⟨y, hy⟩).mpr hdir).symm

lemma isLineShift_equivGraph_dirProjEquiv (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {A B : Set X} (hA : IsLine A) (hB : IsLine B) (hpar : IsParallel A B) {d : Boundary X}
    (hdA : A ∉ d.1) (hdB : B ∉ d.1) :
    IsLineShift (equivGraph (dirProjEquiv hAffSp hPlane hA hB hdA hdB)) := by
  have hnotB : ¬ IsDirSubparallel d B := by
    intro hsub
    obtain ⟨b, hbB, _, _, _⟩ := hB.exists_two_ne
    have hsubB : dirLine b d ⊆ B :=
      (isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine hB)
        ⟨b, mem_dirLine b d, hbB⟩).mp (hsub _ (dirLine_mem b d))
    have heq : dirLine b d = B :=
      hAffSp.isRanked _ _ (isFlat_of_isLine (dirLine_isLine b d)) (isFlat_of_isLine hB) hsubB
        (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp (dirLine_isLine b d)).2,
                ((isLine_iff_isFlat_and_rank_eq_two _).mp hB).2])
        (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp (dirLine_isLine b d)).2]; norm_num)
    exact hdB (heq ▸ dirLine_mem b d)
  have hproj : IsParallelProj (equivGraph (dirProjEquiv hAffSp hPlane hA hB hdA hdB)) := by
    rw [equivGraph_dirProjEquiv]
    exact ⟨d, (dirProjRel_isParallelProjIn hAffSp (isFlat_of_isLine hA)
      (isFlat_of_isLine hB) hnotB).2⟩
  refine ⟨⟨hproj, ?_, ?_⟩, ?_⟩
  · rw [equivGraph_fst_image]; exact hA
  · rw [equivGraph_snd_image]; exact hB
  · rw [equivGraph_fst_image, equivGraph_snd_image]; exact hpar

end PlayfairPlaneProj

section SymSharp

variable {X : Type u} [Liner X]

/-- The group `Sym_X^#(L)` of line translations of a line `L`, as a subgroup of `Equiv.Perm L`. -/
def symSharp (hAffSp : IsAffineSpace X) {L : Set X} (hL : IsLine L) : Subgroup (Equiv.Perm L) where
  carrier := {f : Equiv.Perm L | IsLineTranslation (equivGraph f)}
  one_mem' := by
    change IsLineTranslation (equivGraph (Equiv.refl L))
    rw [equivGraph_refl]
    have hS := idRel_isLineShift hAffSp hL
    exact ⟨hS.1.isPartialInj hAffSp, hS.1.2.1, hS.1.2.2, .of_lineShift hS⟩
  mul_mem' {f g} hf hg := by
    change IsLineTranslation (equivGraph (f * g))
    rw [equivGraph_mul]
    refine ⟨isPartialInj_relComp hf.1 hg.1, ?_, ?_, .comp hf.2.2.2 hg.2.2.2⟩
    · rw [← equivGraph_mul, equivGraph_fst_image]; exact hL
    · rw [← equivGraph_mul, equivGraph_snd_image]; exact hL
  inv_mem' {f} hf := by
    change IsLineTranslation (equivGraph f.symm)
    rw [equivGraph_symm]
    refine ⟨⟨fun y x₁ x₂ h1 h2 => hf.1.2 x₁ x₂ y h1 h2,
      fun y₁ y₂ x h1 h2 => hf.1.1 x y₁ y₂ h1 h2⟩, ?_, ?_, hf.2.2.2.relInv hAffSp⟩
    · rw [relInv_fst_image, equivGraph_snd_image]; exact hL
    · rw [relInv_snd_image, equivGraph_fst_image]; exact hL

lemma exists_equiv_of_isLineTranslation {L : Set X} {S : Set (X × X)}
    (hS : IsLineTranslation S) (hdom : Prod.fst '' S = L) (hrng : Prod.snd '' S = L) :
    ∃ f : Equiv.Perm L, equivGraph f = S := by
  classical
  have hex : ∀ a : L, ∃! b : L, (a.1, b.1) ∈ S := by
    intro a
    obtain ⟨⟨a', b⟩, hab, ha'⟩ := (Set.ext_iff.mp hdom a.1).mpr a.2
    dsimp at ha'
    rw [ha'] at hab
    refine ⟨⟨b, hrng ▸ ⟨(a.1, b), hab, rfl⟩⟩, hab, ?_⟩
    intro b' hb'
    exact Subtype.ext (hS.1.1 a.1 b'.1 b hb' hab)
  have hex_inv : ∀ b : L, ∃! a : L, (a.1, b.1) ∈ S := by
    intro b
    obtain ⟨⟨a, b'⟩, hab, hb'⟩ := (Set.ext_iff.mp hrng b.1).mpr b.2
    dsimp at hb'
    rw [hb'] at hab
    refine ⟨⟨a, hdom ▸ ⟨(a, b.1), hab, rfl⟩⟩, hab, ?_⟩
    intro a' ha'
    exact Subtype.ext (hS.1.2 a'.1 a b.1 ha' hab)
  let f : Equiv.Perm L :=
    { toFun := fun a => Classical.choose (hex a)
      invFun := fun b => Classical.choose (hex_inv b)
      left_inv := fun a =>
        ((Classical.choose_spec (hex_inv _)).2 a (Classical.choose_spec (hex a)).1).symm
      right_inv := fun b =>
        ((Classical.choose_spec (hex _)).2 b (Classical.choose_spec (hex_inv b)).1).symm }
  refine ⟨f, ?_⟩
  ext ⟨x, y⟩
  simp only [equivGraph, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, rfl, rfl⟩
    exact (Classical.choose_spec (hex a)).1
  · intro hxy
    have hx : x ∈ L := hdom ▸ ⟨(x, y), hxy, rfl⟩
    have hy : y ∈ L := hrng ▸ ⟨(x, y), hxy, rfl⟩
    refine ⟨⟨x, hx⟩, rfl, ?_⟩
    exact congrArg Subtype.val ((Classical.choose_spec (hex ⟨x, hx⟩)).2 ⟨y, hy⟩ hxy)

lemma nontrivial_center_symSharp_iff (hAffSp : IsAffineSpace X) {L : Set X} (hL : IsLine L) :
    Nontrivial (Subgroup.center (symSharp hAffSp hL)) ↔
      ∃ P : Set (X × X), IsLineTranslation P ∧
        Prod.fst '' P = L ∧ Prod.snd '' P = L ∧ P ≠ idRel L ∧
        ∀ S : Set (X × X), IsLineTranslation S →
          Prod.fst '' S = L → Prod.snd '' S = L →
          relComp S P = relComp P S := by
  constructor
  · intro hnt
    obtain ⟨⟨⟨f, hf⟩, hfz⟩, hne⟩ := exists_ne (1 : Subgroup.center (symSharp hAffSp hL))
    have hf1 : f ≠ 1 := fun h => hne (Subtype.ext (Subtype.ext h))
    refine ⟨equivGraph f, hf, equivGraph_fst_image f, equivGraph_snd_image f, ?_, ?_⟩
    · intro hEq
      exact hf1 (equivGraph_injective (hEq.trans (equivGraph_refl L).symm))
    · intro S hS hSdom hSrng
      obtain ⟨g, rfl⟩ := exists_equiv_of_isLineTranslation hS hSdom hSrng
      have hcomm : (⟨g, hS⟩ : symSharp hAffSp hL) * ⟨f, hf⟩ = ⟨f, hf⟩ * ⟨g, hS⟩ :=
        Subgroup.mem_center_iff.mp hfz ⟨g, hS⟩
      have hfg : g * f = f * g := congrArg Subtype.val hcomm
      rw [← equivGraph_mul, ← equivGraph_mul, hfg]
  · rintro ⟨P, hP, hPdom, hPrng, hPne, hPcomm⟩
    obtain ⟨f, rfl⟩ := exists_equiv_of_isLineTranslation hP hPdom hPrng
    have hfz : (⟨f, hP⟩ : symSharp hAffSp hL) ∈ Subgroup.center (symSharp hAffSp hL) := by
      rw [Subgroup.mem_center_iff]
      intro ⟨g, hg⟩
      apply Subtype.ext
      apply equivGraph_injective
      change equivGraph (g * f) = equivGraph (f * g)
      rw [equivGraph_mul, equivGraph_mul]
      exact hPcomm (equivGraph g) hg (equivGraph_fst_image g) (equivGraph_snd_image g)
    have hf1 : (⟨⟨f, hP⟩, hfz⟩ : Subgroup.center (symSharp hAffSp hL)) ≠ 1 := by
      intro h
      have hf' : f = 1 := congrArg (fun x => x.1.1) h
      exact hPne (by rw [hf']; exact equivGraph_refl L)
    exact ⟨⟨⟨⟨f, hP⟩, hfz⟩, 1, hf1⟩⟩

/-- The subset `Sym_X^#[L; u, v]` of `Equiv.Perm L` consisting of all `u_{L, Λ} ∘ v_{Λ, L}`
for `Λ ∈ parallelClass L`. -/
def symSharpUV (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {L : Set X} (hL : IsLine L) {u v : Boundary X} (hu : L ∉ u.1) (hv : L ∉ v.1) :
    Set (Equiv.Perm L) :=
  {T : Equiv.Perm L | ∃ (Λ : Set X) (hΛ : Λ ∈ parallelClass L),
    have huΛ : Λ ∉ u.1 := fun h => hu (u.parallelClass_eq h ▸ ⟨hL, isParallel_symm hΛ.2⟩)
    have hvΛ : Λ ∉ v.1 := fun h => hv (v.parallelClass_eq h ▸ ⟨hL, isParallel_symm hΛ.2⟩)
    T = (dirProjEquiv hAffSp hPlane hL hΛ.1 hv hvΛ).trans
        (dirProjEquiv hAffSp hPlane hΛ.1 hL huΛ hu)}

lemma symSharpUV_subset_symSharp (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {L : Set X} (hL : IsLine L) {u v : Boundary X} (hu : L ∉ u.1) (hv : L ∉ v.1) :
    symSharpUV hAffSp hPlane hL hu hv ⊆ (symSharp hAffSp hL : Set (Equiv.Perm L)) := by
  rintro T ⟨Λ, hΛ, rfl⟩
  have huΛ : Λ ∉ u.1 := fun h => hu (u.parallelClass_eq h ▸ ⟨hL, isParallel_symm hΛ.2⟩)
  have hvΛ : Λ ∉ v.1 := fun h => hv (v.parallelClass_eq h ▸ ⟨hL, isParallel_symm hΛ.2⟩)
  change IsLineTranslation (equivGraph _)
  rw [equivGraph_trans]
  have hS1 :=
    isLineShift_equivGraph_dirProjEquiv hAffSp hPlane hL hΛ.1 (isParallel_symm hΛ.2) hv hvΛ
  have hS2 := isLineShift_equivGraph_dirProjEquiv hAffSp hPlane hΛ.1 hL hΛ.2 huΛ hu
  refine ⟨isPartialInj_relComp (hS2.1.isPartialInj hAffSp) (hS1.1.isPartialInj hAffSp), ?_, ?_,
    .comp (.of_lineShift hS2) (.of_lineShift hS1)⟩
  · rw [← equivGraph_trans, equivGraph_fst_image]; exact hL
  · rw [← equivGraph_trans, equivGraph_snd_image]; exact hL

lemma symSharpUV_self (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {L : Set X} (hL : IsLine L) {u : Boundary X} (hu : L ∉ u.1) :
    symSharpUV hAffSp hPlane hL hu hu = {1} := by
  ext T
  simp only [symSharpUV, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨Λ, hΛ, rfl⟩
    have huΛ : Λ ∉ u.1 := fun h => hu (u.parallelClass_eq h ▸ ⟨hL, isParallel_symm hΛ.2⟩)
    rw [dirProjEquiv_trans, dirProjEquiv_refl]
    rfl
  · rintro rfl
    refine ⟨L, mem_parallelClass_self hL, ?_⟩
    rw [dirProjEquiv_trans, dirProjEquiv_refl]
    rfl

/-- **Exercise 13.7.1.** `(Sym_X^#[L; u, v])⁻¹ = Sym_X^#[L; v, u]`. -/
theorem symSharpUV_inv (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {L : Set X} (hL : IsLine L) {u v : Boundary X} (hu : L ∉ u.1) (hv : L ∉ v.1) :
    (symSharpUV hAffSp hPlane hL hu hv)⁻¹ = symSharpUV hAffSp hPlane hL hv hu := by
  ext T
  simp only [Set.mem_inv, symSharpUV, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Λ, hΛ, hEq⟩
    refine ⟨Λ, hΛ, ?_⟩
    have := congrArg Equiv.symm hEq
    change T.symm.symm = _ at this
    simpa [Equiv.symm_trans_apply, dirProjEquiv_symm] using this
  · rintro ⟨Λ, hΛ, rfl⟩
    refine ⟨Λ, hΛ, ?_⟩
    ext a
    simp [dirProjEquiv_symm]

/-- **Proposition 13.7.2.** For every line `L` in a Playfair plane `X`, distinct directions
`u, v ∉ {L_∥}`, and point `o ∈ L`, the evaluation map `T ↦ T o` is a bijection
`Sym_X^#[L; u, v] → L`, and hence `#(Sym_X^#[L; u, v]) = #L`. -/
theorem symSharpUV_eval_bijective (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {L : Set X} (hL : IsLine L) {u v : Boundary X} (hu : L ∉ u.1) (hv : L ∉ v.1)
    (huv : u ≠ v) (o : L) :
    Function.Bijective (fun T : symSharpUV hAffSp hPlane hL hu hv => T.1 o) ∧
      #(symSharpUV hAffSp hPlane hL hu hv) = #L := by
  have hbij : Function.Bijective (fun T : symSharpUV hAffSp hPlane hL hu hv => T.1 o) := by
    constructor
    · rintro ⟨T₁, Λ₁, hΛ₁, rfl⟩ ⟨T₂, Λ₂, hΛ₂, rfl⟩ hEq
      apply Subtype.ext
      have hu₁ : Λ₁ ∉ u.1 := fun h => hu (u.parallelClass_eq h ▸ ⟨hL, isParallel_symm hΛ₁.2⟩)
      have hv₁ : Λ₁ ∉ v.1 := fun h => hv (v.parallelClass_eq h ▸ ⟨hL, isParallel_symm hΛ₁.2⟩)
      have hu₂ : Λ₂ ∉ u.1 := fun h => hu (u.parallelClass_eq h ▸ ⟨hL, isParallel_symm hΛ₂.2⟩)
      have hv₂ : Λ₂ ∉ v.1 := fun h => hv (v.parallelClass_eq h ▸ ⟨hL, isParallel_symm hΛ₂.2⟩)
      set z₁ := dirProjEquiv hAffSp hPlane hL hΛ₁.1 hv hv₁ o
      set z₂ := dirProjEquiv hAffSp hPlane hL hΛ₂.1 hv hv₂ o
      have hz1_v : dirLine o.1 v = dirLine z₁.1 v :=
        dirProjEquiv_dirLine hAffSp hPlane hL hΛ₁.1 hv hv₁ o
      have hz2_v : dirLine o.1 v = dirLine z₂.1 v :=
        dirProjEquiv_dirLine hAffSp hPlane hL hΛ₂.1 hv hv₂ o
      set y₁ := dirProjEquiv hAffSp hPlane hΛ₁.1 hL hu₁ hu z₁
      set y₂ := dirProjEquiv hAffSp hPlane hΛ₂.1 hL hu₂ hu z₂
      have hy12 : y₁ = y₂ := hEq
      have hz1_u : dirLine z₁.1 u = dirLine y₁.1 u :=
        dirProjEquiv_dirLine hAffSp hPlane hΛ₁.1 hL hu₁ hu z₁
      have hz2_u : dirLine z₂.1 u = dirLine y₂.1 u :=
        dirProjEquiv_dirLine hAffSp hPlane hΛ₂.1 hL hu₂ hu z₂
      have hz12 : z₁.1 = z₂.1 := by
        by_contra hne
        have h1 : line z₁.1 z₂.1 = dirLine o.1 v :=
          (dirLine_isLine o.1 v).line_eq (hz1_v ▸ mem_dirLine z₁.1 v)
            (hz2_v ▸ mem_dirLine z₂.1 v) hne
        have h2 : line z₁.1 z₂.1 = dirLine y₁.1 u :=
          (dirLine_isLine y₁.1 u).line_eq (hz1_u.symm ▸ mem_dirLine z₁.1 u)
            (by rw [hy12, ← hz2_u]; exact mem_dirLine z₂.1 u) hne
        exact huv (Boundary.eq_of_mem_mem (h2 ▸ dirLine_mem y₁.1 u)
          (h1 ▸ dirLine_mem o.1 v))
      have hΛeq : Λ₁ = Λ₂ := by
        have hpar : IsParallel Λ₁ Λ₂ :=
          isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
            hΛ₁.1 hL hΛ₂.1 hΛ₁.2 (isParallel_symm hΛ₂.2)
        exact (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hΛ₁.1) (isFlat_of_isLine hΛ₂.1)
          ⟨z₁.1, z₁.2, hz12 ▸ z₂.2⟩).mp hpar
      subst hΛeq
      rfl
    · intro y
      have hnotu : dirLine o.1 v ∉ u.1 := fun h =>
        huv (Boundary.eq_of_mem_mem h (dirLine_mem o.1 v))
      obtain ⟨z, ⟨hz_v, hzu⟩, _⟩ :=
        existsUnique_inter_dirLine_of_isPlaneLiner hAffSp hPlane (dirLine_isLine o.1 v) hnotu y.1
      let dL := Boundary.ofSpreading (hAffSp.isSpreadingLine hL)
      set Λ := dirLine z dL
      have hΛ : Λ ∈ parallelClass L := by
        rw [dL.parallelClass_eq (Boundary.mem_ofSpreading (hAffSp.isSpreadingLine hL))]
        exact dirLine_mem z dL
      have huΛ : Λ ∉ u.1 := fun h => hu (u.parallelClass_eq h ▸ ⟨hL, isParallel_symm hΛ.2⟩)
      have hvΛ : Λ ∉ v.1 := fun h => hv (v.parallelClass_eq h ▸ ⟨hL, isParallel_symm hΛ.2⟩)
      let T : Equiv.Perm L :=
        (dirProjEquiv hAffSp hPlane hL hΛ.1 hv hvΛ).trans
        (dirProjEquiv hAffSp hPlane hΛ.1 hL huΛ hu)
      refine ⟨⟨T, Λ, hΛ, rfl⟩, ?_⟩
      have hz1 : dirProjEquiv hAffSp hPlane hL hΛ.1 hv hvΛ o = ⟨z, mem_dirLine z dL⟩ :=
        (dirProjEquiv_eq_iff hAffSp hPlane hL hΛ.1 hv hvΛ o ⟨z, mem_dirLine z dL⟩).mpr
          (dirLine_eq_iff.mpr hz_v)
      change dirProjEquiv hAffSp hPlane hΛ.1 hL huΛ hu
        (dirProjEquiv hAffSp hPlane hL hΛ.1 hv hvΛ o) = y
      rw [hz1]
      exact (dirProjEquiv_eq_iff hAffSp hPlane hΛ.1 hL huΛ hu ⟨z, mem_dirLine z dL⟩ y).mpr hzu.symm
  exact ⟨hbij, Cardinal.mk_congr (Equiv.ofBijective _ hbij)⟩

private def listRelComp' : List (Set (X × X)) → Set (X × X)
  | [] => idRel Set.univ
  | S :: rest => relComp S (listRelComp' rest)

private lemma inLineTraMonoid_iff_list (F : Set (X × X)) :
    InLineTraMonoid F ↔
      ∃ l : List (Set (X × X)), (∀ S ∈ l, IsLineShift S) ∧ F = listRelComp' l := by
  constructor
  · intro hF
    induction hF with
    | id => exact ⟨[], by simp, rfl⟩
    | @of_lineShift P hS =>
      exact ⟨[P], by simp [hS], by simp [listRelComp', relComp_idRel_univ_right]⟩
    | comp _ _ ih1 ih2 =>
      obtain ⟨l1, hl1, rfl⟩ := ih1
      obtain ⟨l2, hl2, rfl⟩ := ih2
      refine ⟨l1 ++ l2, fun S hS => (List.mem_append.mp hS).elim (hl1 S) (hl2 S), ?_⟩
      have h_app : ∀ l₁ : List (Set (X × X)),
          relComp (listRelComp' l₁) (listRelComp' l2) = listRelComp' (l₁ ++ l2) := by
        intro l₁
        induction l₁ with
        | nil => simp [listRelComp', relComp_idRel_univ_left]
        | cons A as ih => simp [listRelComp', relComp_assoc, ih]
      exact h_app l1
  · rintro ⟨l, hl, rfl⟩
    induction l with
    | nil => exact .id
    | cons S rest ih =>
      exact .comp (.of_lineShift (hl S (List.mem_cons_self ..)))
        (ih fun R hR => hl R (List.mem_cons_of_mem S hR))

private lemma isLineShift_eq_dirProjEquiv (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {S : Set (X × X)} (hS : IsLineShift S) :
    ∃ (d : Boundary X) (hd1 : Prod.fst '' S ∉ d.1) (hd2 : Prod.snd '' S ∉ d.1),
      S = equivGraph (dirProjEquiv hAffSp hPlane hS.1.2.1 hS.1.2.2 hd1 hd2) := by
  obtain ⟨d, hSd⟩ := hS.1.1
  have hnot : ∀ A : Set X, IsLine A → (∀ L ∈ d.1, ¬ IsSubparallel L A) → A ∉ d.1 :=
    fun A _ h hmem => h A hmem (isSubparallel_of_subset (subset_refl A))
  have hd1 : Prod.fst '' S ∉ d.1 := by
    intro hmem
    have hInj := hS.1.isPartialInj hAffSp
    have hne : (relInv (dirProjRel (Prod.fst '' S) (Prod.snd '' S) d)).Nonempty := by
      obtain ⟨a, ha, _, _, _⟩ := hS.1.2.1.exists_two_ne
      obtain ⟨⟨a', b⟩, hab, rfl⟩ := ha
      exact ⟨(b, a'), hSd.2 ▸ hab⟩
    have hfun : IsPartialFun (relInv (dirProjRel (Prod.fst '' S) (Prod.snd '' S) d)) := by
      rw [← hSd.2]; exact fun y x₁ x₂ h1 h2 => hInj.2 x₁ x₂ y h1 h2
    exact not_isDirSubparallel_of_dirProjRel_inv_isPartialFun (isFlat_of_isLine hS.1.2.1) hne hfun
      ((isDirSubparallel_iff_exists_subset hAffSp.isProaffine hAffSp.isRegular
        (isFlat_of_isLine hS.1.2.1) ⟨_, (hS.1.2.1.exists_two_ne).choose_spec.1⟩).mpr
        ⟨Prod.fst '' S, hmem, subset_refl _⟩)
  have hd2 : Prod.snd '' S ∉ d.1 := fun h =>
    hd1 (d.parallelClass_eq h ▸ ⟨hS.1.2.1, hS.2⟩)
  refine ⟨d, hd1, hd2, ?_⟩
  rw [equivGraph_dirProjEquiv, ← hSd.2]

/-- **Lemma 13.7.3.** For every line `L` in a Playfair plane `X`, the group `Sym_X^#(L)` is
generated by `⋃ u v, Sym_X^#[L; u, v]`. -/
theorem symSharp_eq_closure_symSharpUV (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {L : Set X} (hL : IsLine L) :
    symSharp hAffSp hL =
      Subgroup.closure
        {T : Equiv.Perm L | ∃ (u v : Boundary X) (hu : L ∉ u.1) (hv : L ∉ v.1),
          T ∈ symSharpUV hAffSp hPlane hL hu hv} := by
  set Gen := Subgroup.closure
    {T : Equiv.Perm L | ∃ (u v : Boundary X) (hu : L ∉ u.1) (hv : L ∉ v.1),
      T ∈ symSharpUV hAffSp hPlane hL hu hv}
  apply le_antisymm
  · intro f hf
    obtain ⟨l, hl, hfeq⟩ := (inLineTraMonoid_iff_list (equivGraph f)).mp hf.2.2.2
    -- Strong induction on l.length
    have haux : ∀ (n : ℕ) (m : List (Set (X × X))), m.length ≤ n →
        (∀ S ∈ m, IsLineShift S) → ∀ g : Equiv.Perm L, equivGraph g = listRelComp' m →
        g ∈ Gen := by
      intro n
      induction n with
      | zero =>
        intro m hlen _ g hg
        cases m with
        | nil =>
          exfalso
          have hdom : Prod.fst '' equivGraph g = Set.univ := by
            rw [hg]; ext x; simp [listRelComp', idRel]
          rw [equivGraph_fst_image] at hdom
          have h3 := hAffSp.three_le_rank
          rw [← hdom, ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2] at h3
          exact absurd h3 (by norm_num)
        | cons _ _ => exact absurd hlen (by simp)
      | succ n ih =>
        intro m hlen hm g hg
        match m with
        | [] =>
          exact ih [] (Nat.zero_le n) hm g hg
        | [S] =>
          have hS : IsLineShift S := hm S (List.mem_cons_self ..)
          have hSeq : equivGraph g = S := by
            rw [hg]; simp [listRelComp', relComp_idRel_univ_right]
          have hdom : Prod.fst '' S = L := by rw [← hSeq, equivGraph_fst_image]
          have hrng : Prod.snd '' S = L := by rw [← hSeq, equivGraph_snd_image]
          obtain ⟨d, hSd⟩ := hS.1.1
          have hSid : S = idRel L :=
            by rw [← hdom]; exact hSd.eq_idRel_of_dom_eq_rng (hdom.trans hrng.symm)
          have hg1 : g = 1 :=
            equivGraph_injective (hSeq.trans (hSid.trans (equivGraph_refl L).symm))
          rw [hg1]; exact Gen.one_mem
        | [S₁, S₀] =>
          have hS₁ : IsLineShift S₁ := hm S₁ (List.mem_cons_self ..)
          have hS₀ : IsLineShift S₀ := hm S₀ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hSeq : equivGraph g = relComp S₁ S₀ := by
            rw [hg]; simp [listRelComp', relComp_idRel_univ_right]
          have hdom0 : Prod.fst '' S₀ = L := by
            have hsub : L ⊆ Prod.fst '' S₀ := by
              rw [← equivGraph_fst_image g, hSeq]
              rintro x ⟨⟨x', y'⟩, ⟨z, hxz, _⟩, rfl⟩; exact ⟨(x', z), hxz, rfl⟩
            obtain ⟨a, ha, b, hb, hab⟩ := hL.exists_two_ne
            exact hS₀.1.2.1.eq_of_mem_two hL (hsub ha) (hsub hb) ha hb hab
          have hrng1 : Prod.snd '' S₁ = L := by
            have hsub : L ⊆ Prod.snd '' S₁ := by
              rw [← equivGraph_snd_image g, hSeq]
              rintro y ⟨⟨x', y'⟩, ⟨z, _, hzy⟩, rfl⟩; exact ⟨(z, y'), hzy, rfl⟩
            obtain ⟨a, ha, b, hb, hab⟩ := hL.exists_two_ne
            exact hS₁.1.2.2.eq_of_mem_two hL (hsub ha) (hsub hb) ha hb hab
          have hmid : Prod.snd '' S₀ = Prod.fst '' S₁ := by
            obtain ⟨a, ha, b, hb, hab⟩ := hL.exists_two_ne
            have ha' : a ∈ Prod.fst '' relComp S₁ S₀ := by
              rw [← hSeq, equivGraph_fst_image]; exact ha
            have hb' : b ∈ Prod.fst '' relComp S₁ S₀ := by
              rw [← hSeq, equivGraph_fst_image]; exact hb
            obtain ⟨⟨a', ya⟩, ⟨za, haz, hzya⟩, rfl⟩ := ha'
            obtain ⟨⟨b', yb⟩, ⟨zb, hbz, hzyb⟩, rfl⟩ := hb'
            have hzab : za ≠ zb :=
              fun h => hab ((hS₀.1.isPartialInj hAffSp).2 a' b' za haz (h ▸ hbz))
            exact hS₀.1.2.2.eq_of_mem_two hS₁.1.2.1
              ⟨(a', za), haz, rfl⟩ ⟨(b', zb), hbz, rfl⟩
              ⟨(za, ya), hzya, rfl⟩ ⟨(zb, yb), hzyb, rfl⟩ hzab
          obtain ⟨v, hv1, hv2, hS₀eq⟩ := isLineShift_eq_dirProjEquiv hAffSp hPlane hS₀
          obtain ⟨u, hu1, hu2, hS₁eq⟩ := isLineShift_eq_dirProjEquiv hAffSp hPlane hS₁
          have hΛ : Prod.snd '' S₀ ∈ parallelClass L := ⟨hS₀.1.2.2, hdom0 ▸ isParallel_symm hS₀.2⟩
          have hvL : L ∉ v.1 := hdom0 ▸ hv1
          have huL : L ∉ u.1 := hrng1 ▸ hu2
          refine Subgroup.subset_closure ⟨u, v, huL, hvL, Prod.snd '' S₀, hΛ, ?_⟩
          apply equivGraph_injective
          have hS₀dir : S₀ = dirProjRel L (Prod.snd '' S₀) v := by
            conv_lhs => rw [hS₀eq, equivGraph_dirProjEquiv, hdom0]
          have hS₁dir : S₁ = dirProjRel (Prod.snd '' S₀) L u := by
            conv_lhs => rw [hS₁eq, equivGraph_dirProjEquiv, hrng1, ← hmid]
          rw [hSeq, equivGraph_trans, equivGraph_dirProjEquiv, equivGraph_dirProjEquiv]
          exact congrArg₂ relComp hS₁dir hS₀dir
        | S₁ :: S₂ :: S₃ :: rest' =>
          have hS₁ : IsLineShift S₁ := hm S₁ (List.mem_cons_self ..)
          have hS₂ : IsLineShift S₂ := hm S₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hrest : ∀ S ∈ S₃ :: rest', IsLineShift S :=
            fun S hS => hm S (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS))
          set B := listRelComp' (S₃ :: rest')
          have hB_pt : IsParallelTranslation B := by
            have haux_pt : ∀ (k : List (Set (X × X))) (_ : k ≠ []),
                (∀ Q ∈ k, IsLineShift Q) → IsParallelTranslation (listRelComp' k) := by
              intro k
              induction k with
              | nil => intro h; exact absurd rfl h
              | cons Q qs ihk =>
                intro _ hq
                cases qs with
                | nil =>
                  have : listRelComp' [Q] = Q := by simp [listRelComp', relComp_idRel_univ_right]
                  rw [this]; exact .of_shift (hq Q (List.mem_cons_self ..)).isParallelShift
                | cons Q' qs' =>
                  exact .comp (.of_shift (hq Q (List.mem_cons_self ..)).isParallelShift)
                    (ihk (List.cons_ne_nil _ _) fun P hP => hq P (List.mem_cons_of_mem Q hP))
            exact haux_pt (S₃ :: rest') (List.cons_ne_nil _ _) hrest
          have hSeq : equivGraph g = relComp S₁ (relComp S₂ B) := hg
          have hrng1 : Prod.snd '' S₁ = L := by
            have hsub : L ⊆ Prod.snd '' S₁ := by
              rw [← equivGraph_snd_image g, hSeq]
              rintro y ⟨⟨x', y'⟩, ⟨z, _, hzy⟩, rfl⟩; exact ⟨(z, y'), hzy, rfl⟩
            obtain ⟨a, ha, b, hb, hab⟩ := hL.exists_two_ne
            exact hS₁.1.2.2.eq_of_mem_two hL (hsub ha) (hsub hb) ha hb hab
          have hmid21 : Prod.snd '' S₂ = Prod.fst '' S₁ := by
            obtain ⟨a, ha, b, hb, hab⟩ := hL.exists_two_ne
            have ha' : a ∈ Prod.fst '' relComp S₁ (relComp S₂ B) := by
              rw [← hSeq, equivGraph_fst_image]; exact ha
            have hb' : b ∈ Prod.fst '' relComp S₁ (relComp S₂ B) := by
              rw [← hSeq, equivGraph_fst_image]; exact hb
            obtain ⟨⟨a', ya⟩, ⟨za, ⟨wa, hawa, hwza⟩, hzya⟩, rfl⟩ := ha'
            obtain ⟨⟨b', yb⟩, ⟨zb, ⟨wb, hbwb, hwzb⟩, hzyb⟩, rfl⟩ := hb'
            have hzab : za ≠ zb := fun h =>
              hab ((hB_pt.isPartialInj hAffSp).2 a' b' wa hawa
                (((hS₂.1.isPartialInj hAffSp).2 wa wb za hwza (h ▸ hwzb)) ▸ hbwb))
            exact hS₂.1.2.2.eq_of_mem_two hS₁.1.2.1
              ⟨(wa, za), hwza, rfl⟩ ⟨(wb, zb), hwzb, rfl⟩
              ⟨(za, ya), hzya, rfl⟩ ⟨(zb, yb), hzyb, rfl⟩ hzab
          obtain ⟨u, hu1, hu2, hS₁eq⟩ := isLineShift_eq_dirProjEquiv hAffSp hPlane hS₁
          obtain ⟨v, hv1, hv2, hS₂eq⟩ := isLineShift_eq_dirProjEquiv hAffSp hPlane hS₂
          have hL1_par : Prod.fst '' S₁ ∈ parallelClass L :=
            ⟨hS₁.1.2.1, hrng1 ▸ hS₁.2⟩
          have hL2_par : Prod.fst '' S₂ ∈ parallelClass L :=
            ⟨hS₂.1.2.1, isParallel_trans_lines_of_isProaffine_of_isRegular
              hAffSp.isProaffine hAffSp.isRegular hS₂.1.2.1 hS₁.1.2.1 hL
              (hmid21 ▸ hS₂.2) (hrng1 ▸ hS₁.2)⟩
          have huL : L ∉ u.1 := hrng1 ▸ hu2
          have hvL : L ∉ v.1 := fun h => hv2 (v.parallelClass_eq h ▸ ⟨hS₂.1.2.2,
            hmid21 ▸ hL1_par.2⟩)
          have hvL1 : Prod.fst '' S₁ ∉ v.1 := hmid21 ▸ hv2
          let T₁ : Equiv.Perm L :=
            (dirProjEquiv hAffSp hPlane hL hS₁.1.2.1 hvL hvL1).trans
            (dirProjEquiv hAffSp hPlane hS₁.1.2.1 hL hu1 huL)
          have hT₁_mem : T₁ ∈ Gen :=
            Subgroup.subset_closure ⟨u, v, huL, hvL, Prod.fst '' S₁, hL1_par, rfl⟩
          let S₂' := equivGraph (dirProjEquiv hAffSp hPlane hS₂.1.2.1 hL hv1 hvL)
          have hS₂'_shift : IsLineShift S₂' :=
            isLineShift_equivGraph_dirProjEquiv hAffSp hPlane hS₂.1.2.1 hL hL2_par.2 hv1 hvL
          have hS₁S₂_eq : relComp S₁ S₂ = relComp (equivGraph T₁) S₂' := by
            have h1 : S₁ = equivGraph (dirProjEquiv hAffSp hPlane hS₁.1.2.1 hL hu1 huL) := by
              conv_lhs => rw [hS₁eq]
              rw [equivGraph_dirProjEquiv, equivGraph_dirProjEquiv, hrng1]
            have h2 : S₂ = relComp
                (equivGraph (dirProjEquiv hAffSp hPlane hL hS₁.1.2.1 hvL hvL1)) S₂' := by
              conv_lhs => rw [hS₂eq]
              rw [← equivGraph_trans, dirProjEquiv_trans, equivGraph_dirProjEquiv,
                  equivGraph_dirProjEquiv, hmid21]
            rw [equivGraph_trans, relComp_assoc]
            exact congrArg₂ relComp h1 h2
          let g' : Equiv.Perm L := T₁⁻¹ * g
          have hg'_eq : equivGraph g' = listRelComp' (S₂' :: S₃ :: rest') := by
            change equivGraph (T₁⁻¹ * g) = relComp S₂' B
            rw [equivGraph_mul, hSeq, ← relComp_assoc S₁ S₂ B, hS₁S₂_eq,
                relComp_assoc (equivGraph T₁) S₂' B, ← relComp_assoc (equivGraph T₁⁻¹),
                ← equivGraph_mul, inv_mul_cancel,
                show equivGraph (1 : Equiv.Perm L) = idRel L from equivGraph_refl L]
            exact relComp_idRel_left (by
              rintro y ⟨⟨x, y'⟩, ⟨z, _, a, ha⟩, rfl⟩
              exact (congrArg Prod.snd ha).symm ▸
                (dirProjEquiv hAffSp hPlane hS₂.1.2.1 hL hv1 hvL a).2)
          have hg'_mem : g' ∈ Gen :=
            ih (S₂' :: S₃ :: rest') (by simp at hlen ⊢; omega)
              (fun S hS => (List.mem_cons.mp hS).elim (fun h => h ▸ hS₂'_shift) (hrest S))
              g' hg'_eq
          have hgeq : g = T₁ * g' := by simp [g']
          rw [hgeq]
          exact Gen.mul_mem hT₁_mem hg'_mem
    exact haux l.length l (le_refl _) hl f hfeq
  · rw [Subgroup.closure_le]
    rintro T ⟨u, v, hu, hv, hT⟩
    exact symSharpUV_subset_symSharp hAffSp hPlane hL hu hv hT

/-- **Lemma 13.7.4.** For every line `L` in a Playfair plane `X` and directions
`u, v, δ ∉ {L_∥}`, `Sym_X^#[L; u, v] ⊆ Sym_X^#[L; u, δ] * Sym_X^#[L; δ, v]`. -/
theorem symSharpUV_subset_mul (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {L : Set X} (hL : IsLine L) {u v δ : Boundary X}
    (hu : L ∉ u.1) (hv : L ∉ v.1) (hδ : L ∉ δ.1) :
    symSharpUV hAffSp hPlane hL hu hv ⊆
      symSharpUV hAffSp hPlane hL hu hδ * symSharpUV hAffSp hPlane hL hδ hv := by
  rintro T ⟨Λ, hΛ, rfl⟩
  have huΛ : Λ ∉ u.1 := fun h => hu (u.parallelClass_eq h ▸ ⟨hL, isParallel_symm hΛ.2⟩)
  have hvΛ : Λ ∉ v.1 := fun h => hv (v.parallelClass_eq h ▸ ⟨hL, isParallel_symm hΛ.2⟩)
  have hδΛ : Λ ∉ δ.1 := fun h => hδ (δ.parallelClass_eq h ▸ ⟨hL, isParallel_symm hΛ.2⟩)
  refine ⟨(dirProjEquiv hAffSp hPlane hL hΛ.1 hδ hδΛ).trans
            (dirProjEquiv hAffSp hPlane hΛ.1 hL huΛ hu), ⟨Λ, hΛ, rfl⟩,
          (dirProjEquiv hAffSp hPlane hL hΛ.1 hv hvΛ).trans
            (dirProjEquiv hAffSp hPlane hΛ.1 hL hδΛ hδ), ⟨Λ, hΛ, rfl⟩, ?_⟩
  ext a
  simp only [Equiv.Perm.mul_apply, Equiv.trans_apply]
  have hcancel :
      dirProjEquiv hAffSp hPlane hL hΛ.1 hδ hδΛ
        (dirProjEquiv hAffSp hPlane hΛ.1 hL hδΛ hδ
          (dirProjEquiv hAffSp hPlane hL hΛ.1 hv hvΛ a)) =
      dirProjEquiv hAffSp hPlane hL hΛ.1 hv hvΛ a := by
    rw [← dirProjEquiv_symm hAffSp hPlane hΛ.1 hL hδΛ hδ, Equiv.symm_apply_apply]
  rw [hcancel]

/-- **Corollary 13.7.5.** For every line `L` in a Playfair plane `X` and direction
`δ ∉ {L_∥}`, `Sym_X^#(L)` is generated by `⋃ u, (Sym_X^#[L; u, δ] ∪ Sym_X^#[L; δ, u])`. -/
theorem symSharp_eq_closure_symSharpUV_dir (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {L : Set X} (hL : IsLine L) {δ : Boundary X} (hδ : L ∉ δ.1) :
    symSharp hAffSp hL =
      Subgroup.closure
        {T : Equiv.Perm L | ∃ (u : Boundary X) (hu : L ∉ u.1),
          T ∈ symSharpUV hAffSp hPlane hL hu hδ ∨ T ∈ symSharpUV hAffSp hPlane hL hδ hu} := by
  rw [symSharp_eq_closure_symSharpUV hAffSp hPlane hL]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro T ⟨u, v, hu, hv, hT⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := symSharpUV_subset_mul hAffSp hPlane hL hu hv hδ hT
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure ⟨u, hu, Or.inl ha⟩)
      (Subgroup.subset_closure ⟨v, hv, Or.inr hb⟩)
  · rw [Subgroup.closure_le]
    rintro T ⟨u, hu, hT | hT⟩
    · exact Subgroup.subset_closure ⟨u, δ, hu, hδ, hT⟩
    · exact Subgroup.subset_closure ⟨δ, u, hδ, hu, hT⟩

/-- **Lemma 13.7.6.** If `Sym_X^#[L; v, δ]`, `Sym_X^#[L; δ, u]`, and `Sym_X^#[L; v, u]`
are subgroups of `Sym_X^#(L)`, then `Sym_X^#[L; u, δ]` and `Sym_X^#[L; δ, v]` commute
pointwise and the three pairwise products coincide. -/
theorem symSharpUV_mul_comm (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {L : Set X} (hL : IsLine L) {u v δ : Boundary X}
    (hu : L ∉ u.1) (hv : L ∉ v.1) (hδ : L ∉ δ.1)
    {Hvδ Hδu Hvu : Subgroup (Equiv.Perm L)}
    (hHvδ : (Hvδ : Set (Equiv.Perm L)) = symSharpUV hAffSp hPlane hL hv hδ)
    (hHδu : (Hδu : Set (Equiv.Perm L)) = symSharpUV hAffSp hPlane hL hδ hu)
    (hHvu : (Hvu : Set (Equiv.Perm L)) = symSharpUV hAffSp hPlane hL hv hu) :
    symSharpUV hAffSp hPlane hL hu hδ * symSharpUV hAffSp hPlane hL hδ hv =
      symSharpUV hAffSp hPlane hL hδ hv * symSharpUV hAffSp hPlane hL hu hδ := by
  have hinv_eq : ∀ {a b : Boundary X} (ha : L ∉ a.1) (hb : L ∉ b.1)
      (H : Subgroup (Equiv.Perm L)), (H : Set (Equiv.Perm L)) = symSharpUV hAffSp hPlane hL ha hb →
      symSharpUV hAffSp hPlane hL hb ha = symSharpUV hAffSp hPlane hL ha hb := by
    intro a b ha hb H hH
    rw [← symSharpUV_inv hAffSp hPlane hL ha hb, ← hH]
    ext x; simp
  have huδ_eq : symSharpUV hAffSp hPlane hL hu hδ = (Hδu : Set (Equiv.Perm L)) :=
    (hinv_eq hδ hu Hδu hHδu).trans hHδu.symm
  have hδv_eq : symSharpUV hAffSp hPlane hL hδ hv = (Hvδ : Set (Equiv.Perm L)) :=
    (hinv_eq hv hδ Hvδ hHvδ).trans hHvδ.symm
  have huv_eq : symSharpUV hAffSp hPlane hL hu hv = (Hvu : Set (Equiv.Perm L)) :=
    (hinv_eq hv hu Hvu hHvu).trans hHvu.symm
  have hsub : symSharpUV hAffSp hPlane hL hδ hv * symSharpUV hAffSp hPlane hL hu hδ ⊆
      symSharpUV hAffSp hPlane hL hu hδ * symSharpUV hAffSp hPlane hL hδ hv := by
    rintro _ ⟨β, ⟨B, hB, rfl⟩, α, ⟨A, hA, rfl⟩, rfl⟩
    have huA : A ∉ u.1 := fun h => hu (u.parallelClass_eq h ▸ ⟨hL, isParallel_symm hA.2⟩)
    have hvA : A ∉ v.1 := fun h => hv (v.parallelClass_eq h ▸ ⟨hL, isParallel_symm hA.2⟩)
    have hδA : A ∉ δ.1 := fun h => hδ (δ.parallelClass_eq h ▸ ⟨hL, isParallel_symm hA.2⟩)
    have huB : B ∉ u.1 := fun h => hu (u.parallelClass_eq h ▸ ⟨hL, isParallel_symm hB.2⟩)
    have hvB : B ∉ v.1 := fun h => hv (v.parallelClass_eq h ▸ ⟨hL, isParallel_symm hB.2⟩)
    have hδB : B ∉ δ.1 := fun h => hδ (δ.parallelClass_eq h ▸ ⟨hL, isParallel_symm hB.2⟩)
    let pB : Equiv.Perm L := (dirProjEquiv hAffSp hPlane hL hB.1 hv hvB).trans
      (dirProjEquiv hAffSp hPlane hB.1 hL huB hu)
    let pA : Equiv.Perm L := (dirProjEquiv hAffSp hPlane hL hA.1 hv hvA).trans
      (dirProjEquiv hAffSp hPlane hA.1 hL huA hu)
    have hpBA : pB * pA ∈ symSharpUV hAffSp hPlane hL hu hv := by
      rw [huv_eq]
      exact Hvu.mul_mem
        (SetLike.mem_coe.mp (huv_eq ▸ (⟨B, hB, rfl⟩ : pB ∈ symSharpUV hAffSp hPlane hL hu hv)))
        (SetLike.mem_coe.mp (huv_eq ▸ (⟨A, hA, rfl⟩ : pA ∈ symSharpUV hAffSp hPlane hL hu hv)))
    obtain ⟨C, hC, hCeq⟩ := hpBA
    have huC : C ∉ u.1 := fun h => hu (u.parallelClass_eq h ▸ ⟨hL, isParallel_symm hC.2⟩)
    have hvC : C ∉ v.1 := fun h => hv (v.parallelClass_eq h ▸ ⟨hL, isParallel_symm hC.2⟩)
    have hδC : C ∉ δ.1 := fun h => hδ (δ.parallelClass_eq h ▸ ⟨hL, isParallel_symm hC.2⟩)
    let qB : Equiv.Perm L := (dirProjEquiv hAffSp hPlane hL hB.1 hδ hδB).trans
      (dirProjEquiv hAffSp hPlane hB.1 hL huB hu)
    let qC1 : Equiv.Perm L := (dirProjEquiv hAffSp hPlane hL hC.1 hδ hδC).trans
      (dirProjEquiv hAffSp hPlane hC.1 hL huC hu)
    let qC2 : Equiv.Perm L := (dirProjEquiv hAffSp hPlane hL hC.1 hv hvC).trans
      (dirProjEquiv hAffSp hPlane hC.1 hL hδC hδ)
    let qA : Equiv.Perm L := (dirProjEquiv hAffSp hPlane hL hA.1 hv hvA).trans
      (dirProjEquiv hAffSp hPlane hA.1 hL hδA hδ)
    have hmul : qB * (((dirProjEquiv hAffSp hPlane hL hB.1 hv hvB).trans
        (dirProjEquiv hAffSp hPlane hB.1 hL hδB hδ)) *
        ((dirProjEquiv hAffSp hPlane hL hA.1 hδ hδA).trans
        (dirProjEquiv hAffSp hPlane hA.1 hL huA hu))) * qA = qC1 * qC2 := by
      have h1 : qB * (((dirProjEquiv hAffSp hPlane hL hB.1 hv hvB).trans
          (dirProjEquiv hAffSp hPlane hB.1 hL hδB hδ)) *
          ((dirProjEquiv hAffSp hPlane hL hA.1 hδ hδA).trans
          (dirProjEquiv hAffSp hPlane hA.1 hL huA hu))) * qA = pB * pA := by
        ext a
        simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, qB, qA, pB, pA]
        rw [← dirProjEquiv_symm hAffSp hPlane hA.1 hL hδA hδ, Equiv.symm_apply_apply,
            ← dirProjEquiv_symm hAffSp hPlane hB.1 hL hδB hδ, Equiv.symm_apply_apply]
      have h2 : qC1 * qC2 = (dirProjEquiv hAffSp hPlane hL hC.1 hv hvC).trans
          (dirProjEquiv hAffSp hPlane hC.1 hL huC hu) := by
        ext a
        simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, qC1, qC2]
        rw [← dirProjEquiv_symm hAffSp hPlane hC.1 hL hδC hδ, Equiv.symm_apply_apply]
      rw [h1, hCeq, h2]
    refine ⟨qB⁻¹ * qC1, ?_, qC2 * qA⁻¹, ?_, ?_⟩
    · rw [huδ_eq]
      exact Hδu.mul_mem
        (Hδu.inv_mem (by rw [← SetLike.mem_coe, ← huδ_eq]; exact ⟨B, hB, rfl⟩))
        (by rw [← SetLike.mem_coe, ← huδ_eq]; exact ⟨C, hC, rfl⟩)
    · rw [hδv_eq]
      exact Hvδ.mul_mem
        (by rw [← SetLike.mem_coe, ← hδv_eq]; exact ⟨C, hC, rfl⟩)
        (Hvδ.inv_mem (by rw [← SetLike.mem_coe, ← hδv_eq]; exact ⟨A, hA, rfl⟩))
    · calc (qB⁻¹ * qC1) * (qC2 * qA⁻¹) = qB⁻¹ * (qC1 * qC2) * qA⁻¹ := by group
        _ = qB⁻¹ * (qB * (((dirProjEquiv hAffSp hPlane hL hB.1 hv hvB).trans
            (dirProjEquiv hAffSp hPlane hB.1 hL hδB hδ)) *
            ((dirProjEquiv hAffSp hPlane hL hA.1 hδ hδA).trans
            (dirProjEquiv hAffSp hPlane hA.1 hL huA hu))) * qA) * qA⁻¹ := by rw [← hmul]
        _ = _ := by group
  apply Set.Subset.antisymm _ hsub
  rintro _ ⟨α, hα, β, hβ, rfl⟩
  have hα' : α⁻¹ ∈ symSharpUV hAffSp hPlane hL hu hδ := by
    rw [huδ_eq] at hα ⊢; exact Hδu.inv_mem hα
  have hβ' : β⁻¹ ∈ symSharpUV hAffSp hPlane hL hδ hv := by
    rw [hδv_eq] at hβ ⊢; exact Hvδ.inv_mem hβ
  obtain ⟨α₁, hα₁, β₁, hβ₁, hEq⟩ := hsub ⟨β⁻¹, hβ', α⁻¹, hα', rfl⟩
  refine ⟨β₁⁻¹, ?_, α₁⁻¹, ?_, ?_⟩
  · rw [hδv_eq] at hβ₁ ⊢; exact Hvδ.inv_mem hβ₁
  · rw [huδ_eq] at hα₁ ⊢; exact Hδu.inv_mem hα₁
  · calc β₁⁻¹ * α₁⁻¹ = (α₁ * β₁)⁻¹ := (mul_inv_rev α₁ β₁).symm
      _ = (β⁻¹ * α⁻¹)⁻¹ := congrArg Inv.inv hEq
      _ = α * β := by group

end SymSharp

section SubgroupProductDiv

/-- If `H, K` are finite subgroups of `G` with `(H : Set G) * K = (K : Set G) * H`,
then `H ⊔ K` has carrier `(H : Set G) * K` and its cardinality divides `|H| * |K|`. -/
lemma card_sup_dvd_mul_of_comm {G : Type u} [Group G] [Finite G]
    (H K : Subgroup G) (hcomm : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    (↑(H ⊔ K) : Set G) = (H : Set G) * (K : Set G) ∧
      Nat.card (H ⊔ K : Subgroup G) ∣ Nat.card H * Nat.card K := by
  classical
  let HK : Subgroup G :=
    { carrier := (H : Set G) * (K : Set G)
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, one_mul 1⟩
      mul_mem' := by
        rintro _ _ ⟨h₁, hh₁, k₁, hk₁, rfl⟩ ⟨h₂, hh₂, k₂, hk₂, rfl⟩
        have hkh : k₁ * h₂ ∈ (H : Set G) * (K : Set G) := by
          rw [hcomm]; exact ⟨k₁, hk₁, h₂, hh₂, rfl⟩
        obtain ⟨h₃, hh₃, k₃, hk₃, heq⟩ := hkh
        refine ⟨h₁ * h₃, H.mul_mem hh₁ hh₃, k₃ * k₂, K.mul_mem hk₃ hk₂, ?_⟩
        dsimp at heq
        calc (h₁ * h₃) * (k₃ * k₂) = h₁ * (h₃ * k₃) * k₂ := by group
          _ = h₁ * (k₁ * h₂) * k₂ := by rw [heq]
          _ = (h₁ * k₁) * (h₂ * k₂) := by group
      inv_mem' := by
        rintro _ ⟨h, hh, k, hk, rfl⟩
        rw [mul_inv_rev, hcomm]
        exact ⟨k⁻¹, K.inv_mem hk, h⁻¹, H.inv_mem hh, rfl⟩ }
  have hsup : H ⊔ K = HK := by
    apply le_antisymm
    · refine sup_le (fun h hh => ⟨h, hh, 1, K.one_mem, mul_one h⟩)
        (fun k hk => ⟨1, H.one_mem, k, hk, one_mul k⟩)
    · rintro _ ⟨h, hh, k, hk, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hk)
  refine ⟨congrArg SetLike.coe hsup, ?_⟩
  -- Map H × K → HK, (h, k) ↦ h * k, with every fiber of size Nat.card (H ⊓ K)
  have hcard : Nat.card (H ⊔ K : Subgroup G) * Nat.card (H ⊓ K : Subgroup G) =
    Nat.card H * Nat.card K := by
    rw [hsup]
    let : Fintype HK := Fintype.ofFinite HK
    let : Fintype H := Fintype.ofFinite H
    let : Fintype K := Fintype.ofFinite K
    let : Fintype (H ⊓ K : Subgroup G) := Fintype.ofFinite _
    simp only [Nat.card_eq_fintype_card]
    let φ : H × K → HK := fun p => ⟨p.1.1 * p.2.1, ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
    have hfib : ∀ y : HK, Fintype.card {p : H × K // φ p = y} =
        Fintype.card (H ⊓ K : Subgroup G) := by
      intro y
      obtain ⟨h₀, hh₀, k₀, hk₀, hy⟩ := y.2
      refine Fintype.card_congr
        { toFun := fun ⟨⟨h, k⟩, hp⟩ =>
            ⟨h₀⁻¹ * h.1, H.mul_mem (H.inv_mem hh₀) h.2, by
              have hEq : h.1 * k.1 = h₀ * k₀ := (congrArg Subtype.val hp).trans hy.symm
              have hEq' : h₀⁻¹ * h.1 = k₀ * k.1⁻¹ := by
                calc h₀⁻¹ * h.1 = h₀⁻¹ * (h.1 * k.1) * k.1⁻¹ := by group
                  _ = h₀⁻¹ * (h₀ * k₀) * k.1⁻¹ := by rw [hEq]
                  _ = k₀ * k.1⁻¹ := by group
              rw [hEq']; exact K.mul_mem hk₀ (K.inv_mem k.2)⟩
          invFun := fun ⟨z, hzH, hzK⟩ =>
            ⟨⟨⟨h₀ * z, H.mul_mem hh₀ hzH⟩, ⟨z⁻¹ * k₀, K.mul_mem (K.inv_mem hzK) hk₀⟩⟩,
             Subtype.ext (by change (h₀ * z) * (z⁻¹ * k₀) = y.1; rw [← hy]; group)⟩
          left_inv := fun ⟨⟨h, k⟩, hp⟩ => by
            apply Subtype.ext; apply Prod.ext
            · apply Subtype.ext; change h₀ * (h₀⁻¹ * h.1) = h.1; group
            · apply Subtype.ext
              have hEq : h.1 * k.1 = h₀ * k₀ := (congrArg Subtype.val hp).trans hy.symm
              change (h₀⁻¹ * h.1)⁻¹ * k₀ = k.1
              calc (h₀⁻¹ * h.1)⁻¹ * k₀ = h.1⁻¹ * (h₀ * k₀) := by group
                _ = h.1⁻¹ * (h.1 * k.1) := by rw [← hEq]
                _ = k.1 := by group
          right_inv := fun ⟨z, _, _⟩ => by
            apply Subtype.ext; change h₀⁻¹ * (h₀ * z) = z; group }
    have hsum : Fintype.card (H × K) = ∑ y : HK, Fintype.card {p : H × K // φ p = y} := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr
        { toFun := fun p => ⟨φ p, ⟨p, rfl⟩⟩
          invFun := fun q => q.2.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨y, ⟨p, hp⟩⟩ => by subst hp; rfl }
    rw [Fintype.card_prod] at hsum
    rw [hsum, Finset.sum_congr rfl (fun y _ => hfib y), Finset.sum_const, Finset.card_univ,
        smul_eq_mul]
  exact ⟨Nat.card (H ⊓ K : Subgroup G), hcard.symm⟩

/-- If `l` is a list of pairwise commuting subgroups of a finite group `G`, each of cardinality
dividing `n`, then the supremum of `l` has cardinality dividing `n ^ l.length`. -/
lemma card_list_sup_dvd_pow {G : Type u} [Group G] [Finite G] (n : ℕ)
    (l : List (Subgroup G))
    (hcomm : ∀ H ∈ l, ∀ K ∈ l, (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G))
    (hcard : ∀ H ∈ l, Nat.card H ∣ n) :
    Nat.card (l.foldr (· ⊔ ·) ⊥ : Subgroup G) ∣ n ^ l.length ∧
      ∀ K : Subgroup G, (∀ H ∈ l, (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) →
        (↑(l.foldr (· ⊔ ·) ⊥) : Set G) * (K : Set G) =
          (K : Set G) * (↑(l.foldr (· ⊔ ·) ⊥) : Set G) := by
  induction l with
  | nil =>
    refine ⟨by simp, fun K _ => ?_⟩
    ext x
    simp only [List.foldr_nil, Subgroup.coe_bot, Set.mem_mul, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, k, hk, rfl⟩; exact ⟨k, hk, 1, rfl, by simp⟩
    · rintro ⟨k, hk, _, rfl, rfl⟩; exact ⟨1, rfl, k, hk, by simp⟩
  | cons H rest ih =>
    have hrest_comm : ∀ A ∈ rest, ∀ B ∈ rest, (A : Set G) * (B : Set G) =
      (B : Set G) * (A : Set G) :=
      fun A hA B hB => hcomm A (List.mem_cons_of_mem H hA) B (List.mem_cons_of_mem H hB)
    have hrest_card : ∀ A ∈ rest, Nat.card A ∣ n :=
      fun A hA => hcard A (List.mem_cons_of_mem H hA)
    obtain ⟨hdvd_rest, hcomm_rest⟩ := ih hrest_comm hrest_card
    have hHR : (H : Set G) * (↑(rest.foldr (· ⊔ ·) ⊥) : Set G) =
        (↑(rest.foldr (· ⊔ ·) ⊥) : Set G) * (H : Set G) :=
      (hcomm_rest H fun A hA => hcomm A (List.mem_cons_of_mem H hA) H (List.mem_cons_self ..)).symm
    obtain ⟨hcoe, hdvd_sup⟩ := card_sup_dvd_mul_of_comm H (rest.foldr (· ⊔ ·) ⊥) hHR
    refine ⟨?_, ?_⟩
    · simp only [List.foldr_cons, List.length_cons, pow_succ']
      exact hdvd_sup.trans (mul_dvd_mul (hcard H (List.mem_cons_self ..)) hdvd_rest)
    · intro K hK
      simp only [List.foldr_cons]
      rw [hcoe, mul_assoc,
          hcomm_rest K (fun A hA => hK A (List.mem_cons_of_mem H hA)),
          ← mul_assoc, hK H (List.mem_cons_self ..), mul_assoc]

end SubgroupProductDiv

section GleasonMain

variable {X : Type u} [Liner X]

lemma mk_boundary_of_isPlaneLiner (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {μ : Cardinal.{u}} (h2 : IsKBalancedWith X 2 μ) :
    #(Boundary X) = 1 + μ := by
  obtain ⟨L₀, hL₀, _, o, _, hoL₀⟩ :=
    exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hAffSp.three_le_rank
  have hP : IsPlane (Set.univ : Set X) := ⟨isFlat_univ, hPlane⟩
  have hpar_card : #(parallelLines (Set.univ : Set X) L₀ o) = 1 :=
    isPlayfair_iff_isKParallel_one.mp hAffSp.isPlayfair Set.univ L₀ hP hL₀
      (Set.subset_univ _) o ⟨Set.mem_univ o, hoL₀⟩
  have hlines : #(linesInThrough (Set.univ : Set X) o) = 1 + μ := by
    rw [mk_linesInThrough_plane hP hL₀ (Set.subset_univ _) (Set.mem_univ o) hoL₀,
        hpar_card, h2.mk_line hL₀]
  rw [← hlines]
  refine Cardinal.mk_congr
    { toFun := fun d => ⟨dirLine o d, dirLine_isLine o d, mem_dirLine o d, Set.subset_univ _⟩
      invFun := fun L => Boundary.ofSpreading (hAffSp.isSpreadingLine L.2.1)
      left_inv := fun d => Boundary.eq_of_mem_mem
        (Boundary.mem_ofSpreading (hAffSp.isSpreadingLine (dirLine_isLine o d))) (dirLine_mem o d)
      right_inv := fun L => Subtype.ext
        (dirLine_eq_of_mem (Boundary.mem_ofSpreading (hAffSp.isSpreadingLine L.2.1)) L.2.2.1) }

/-- **Proposition 13.7.7.** Let `L` be a line in a finite Playfair plane `X` of order `n`.
If `Sym_X^#[L; u, v]` is a subgroup of `Sym_X^#(L)` for all `u, v ∉ {L_∥}`, then
`Nat.card (symSharp hAffSp hL) ∣ n ^ (n - 1)`. -/
theorem card_symSharp_dvd_pow (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {n : ℕ} (h2 : IsKBalancedWith X 2 (n : Cardinal.{u}))
    {L : Set X} (hL : IsLine L)
    (hsub : ∀ (u v : Boundary X) (hu : L ∉ u.1) (hv : L ∉ v.1),
      ∃ H : Subgroup (Equiv.Perm L), (H : Set (Equiv.Perm L)) = symSharpUV hAffSp hPlane hL hu hv) :
    Nat.card (symSharp hAffSp hL) ∣ n ^ (n - 1) := by
  classical
  have hLcard : #L = (n : Cardinal.{u}) := h2.mk_line hL
  have : Finite L :=
    Cardinal.lt_aleph0_iff_finite.mp (by rw [hLcard]; exact Cardinal.natCast_lt_aleph0)
  let : Fintype L := Fintype.ofFinite L
  have hBcard : #(Boundary X) = ((1 + n : ℕ) : Cardinal.{u}) := by
    rw [mk_boundary_of_isPlaneLiner hAffSp hPlane h2]; simp
  have : Finite (Boundary X) :=
    Cardinal.lt_aleph0_iff_finite.mp (by rw [hBcard]; exact Cardinal.natCast_lt_aleph0)
  let : Fintype (Boundary X) := Fintype.ofFinite (Boundary X)
  have hB_fintype : Fintype.card (Boundary X) = 1 + n := by
    have h := Cardinal.mk_fintype (Boundary X); rw [hBcard] at h; exact Nat.cast_injective h.symm
  have hL_fintype : Fintype.card L = n := by
    have h := Cardinal.mk_fintype L; rw [hLcard] at h; exact Nat.cast_injective h.symm
  have hn3 : 3 ≤ n := by
    have h3 : (3 : Cardinal.{u}) ≤ (n : Cardinal.{u}) := hLcard ▸ hAffSp.isLong_three L hL
    exact Nat.cast_le.mp h3
  let dL := Boundary.ofSpreading (hAffSp.isSpreadingLine hL)
  have hdL_iff : ∀ u : Boundary X, u ≠ dL ↔ L ∉ u.1 := fun u =>
    ⟨fun hne hmem => hne (Boundary.eq_of_mem_mem hmem (Boundary.mem_ofSpreading
      (hAffSp.isSpreadingLine hL))),
     fun hnot hEq => hnot (hEq ▸ Boundary.mem_ofSpreading (hAffSp.isSpreadingLine hL))⟩
  -- Pick a base direction δ ≠ dL
  have hex_δ : ∃ δ : Boundary X, δ ≠ dL := by
    have hgt : 1 < Fintype.card (Boundary X) := by omega
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hgt
    by_cases ha : a = dL
    · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
    · exact ⟨a, ha⟩
  obtain ⟨δ, hδ_ne⟩ := hex_δ
  have hδ : L ∉ δ.1 := (hdL_iff δ).mp hδ_ne
  -- Remaining directions S = univ \ {dL, δ} has cardinality n - 1
  let S : Finset (Boundary X) := (Finset.univ.erase dL).erase δ
  have hS_card : S.card = n - 1 := by
    have h1 : (Finset.univ.erase dL).card = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ dL), Finset.card_univ, hB_fintype]; omega
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hδ_ne, Finset.mem_univ δ⟩), h1]
  -- For each u ∈ S, let H(u) be the subgroup with carrier Sym_X^#[L; δ, u]
  let getH : ∀ u : Boundary X, L ∉ u.1 → Subgroup (Equiv.Perm L) :=
    fun u hu => Classical.choose (hsub δ u hδ hu)
  have hgetH : ∀ (u : Boundary X) (hu : L ∉ u.1),
      (getH u hu : Set (Equiv.Perm L)) = symSharpUV hAffSp hPlane hL hδ hu :=
    fun u hu => Classical.choose_spec (hsub δ u hδ hu)
  let l : List (Subgroup (Equiv.Perm L)) :=
    S.toList.attach.map fun ⟨u, huS⟩ =>
      have hu : L ∉ u.1 := (hdL_iff u).mp (Finset.mem_erase.mp (Finset.mem_erase.mp
        (Finset.mem_toList.mp huS)).2).1
      getH u hu
  have hl_len : l.length = n - 1 := by
    simp [l, hS_card]
  have hl_comm : ∀ H ∈ l, ∀ K ∈ l, (H : Set (Equiv.Perm L)) * (K : Set (Equiv.Perm L)) =
      (K : Set (Equiv.Perm L)) * (H : Set (Equiv.Perm L)) := by
    intro H hH K hK
    rw [List.mem_map] at hH hK
    obtain ⟨⟨u, huS⟩, _, rfl⟩ := hH
    obtain ⟨⟨v, hvS⟩, _, rfl⟩ := hK
    have hu : L ∉ u.1 := (hdL_iff u).mp (Finset.mem_erase.mp (Finset.mem_erase.mp
      (Finset.mem_toList.mp huS)).2).1
    have hv : L ∉ v.1 := (hdL_iff v).mp (Finset.mem_erase.mp (Finset.mem_erase.mp
      (Finset.mem_toList.mp hvS)).2).1
    obtain ⟨Hvδ, hHvδ⟩ := hsub v δ hv hδ
    obtain ⟨Hδu, hHδu⟩ := hsub δ u hδ hu
    obtain ⟨Hvu, hHvu⟩ := hsub v u hv hu
    have hsym : symSharpUV hAffSp hPlane hL hu hδ = symSharpUV hAffSp hPlane hL hδ hu := by
      rw [← symSharpUV_inv hAffSp hPlane hL hδ hu, ← hHδu]; ext x; simp
    rw [hgetH u hu, hgetH v hv, ← hsym]
    exact symSharpUV_mul_comm hAffSp hPlane hL hu hv hδ hHvδ hHδu hHvu
  have hl_card : ∀ H ∈ l, Nat.card H ∣ n := by
    intro H hH
    rw [List.mem_map] at hH
    obtain ⟨⟨u, huS⟩, _, rfl⟩ := hH
    have hu_ne_δ : u ≠ δ := (Finset.mem_erase.mp (Finset.mem_toList.mp huS)).1
    have hu : L ∉ u.1 := (hdL_iff u).mp (Finset.mem_erase.mp (Finset.mem_erase.mp
      (Finset.mem_toList.mp huS)).2).1
    obtain ⟨o, hoL, _, _, _⟩ := hL.exists_two_ne
    have hmk := (symSharpUV_eval_bijective hAffSp hPlane hL hδ hu hu_ne_δ.symm ⟨o, hoL⟩).2
    have hcard_eq : Nat.card (getH u hu) = n := by
      have h1 : #(getH u hu) = (n : Cardinal.{u}) := by
        rw [show #(getH u hu) = #(getH u hu : Set (Equiv.Perm L)) from rfl, hgetH u hu, hmk, hLcard]
      rw [Nat.card, h1, Cardinal.toNat_natCast]
    rw [hcard_eq]
  -- Show symSharp hAffSp hL = l.foldr (· ⊔ ·) ⊥
  have hle_foldr : ∀ (ks : List (Subgroup (Equiv.Perm L))) {H},
      H ∈ ks → H ≤ ks.foldr (· ⊔ ·) ⊥ := by
    intro ks H hH
    induction ks with
    | nil => simp at hH
    | cons A as ih =>
      rcases List.mem_cons.mp hH with rfl | h'
      · exact le_sup_left
      · exact (ih h').trans le_sup_right
  have hsup_eq : symSharp hAffSp hL = l.foldr (· ⊔ ·) ⊥ := by
    rw [symSharp_eq_closure_symSharpUV_dir hAffSp hPlane hL hδ]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro T ⟨u, hu, hT | hT⟩
      · have hT' : T ∈ symSharpUV hAffSp hPlane hL hδ hu := by
          obtain ⟨H, hH⟩ := hsub δ u hδ hu
          rw [← symSharpUV_inv hAffSp hPlane hL hδ hu, ← hH] at hT
          rw [← hH]; exact H.inv_mem_iff.mp hT
        by_cases huδ : u = δ
        · subst huδ
          rw [symSharpUV_self] at hT'
          rw [Set.mem_singleton_iff.mp hT']; exact Subgroup.one_mem _
        · have huS : u ∈ S := Finset.mem_erase.mpr ⟨huδ, Finset.mem_erase.mpr
            ⟨(hdL_iff u).mpr hu, Finset.mem_univ u⟩⟩
          have hmem_l : getH u hu ∈ l := List.mem_map.mpr
            ⟨⟨u, Finset.mem_toList.mpr huS⟩, List.mem_attach _ _, rfl⟩
          exact hle_foldr l hmem_l (by rw [← SetLike.mem_coe, hgetH u hu]; exact hT')
      · by_cases huδ : u = δ
        · subst huδ
          rw [symSharpUV_self] at hT
          rw [Set.mem_singleton_iff.mp hT]; exact Subgroup.one_mem _
        · have huS : u ∈ S := Finset.mem_erase.mpr ⟨huδ, Finset.mem_erase.mpr
            ⟨(hdL_iff u).mpr hu, Finset.mem_univ u⟩⟩
          have hmem_l : getH u hu ∈ l := List.mem_map.mpr
            ⟨⟨u, Finset.mem_toList.mpr huS⟩, List.mem_attach _ _, rfl⟩
          exact hle_foldr l hmem_l (by rw [← SetLike.mem_coe, hgetH u hu]; exact hT)
    · have hle_all : ∀ H ∈ l, H ≤ Subgroup.closure
          {T : Equiv.Perm L | ∃ (u : Boundary X) (hu : L ∉ u.1),
            T ∈ symSharpUV hAffSp hPlane hL hu hδ ∨ T ∈ symSharpUV hAffSp hPlane hL hδ hu} := by
        intro H hH
        rw [List.mem_map] at hH
        obtain ⟨⟨u, huS⟩, _, rfl⟩ := hH
        have hu : L ∉ u.1 := (hdL_iff u).mp (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_toList.mp huS)).2).1
        intro T hT
        exact Subgroup.subset_closure ⟨u, hu, Or.inr (hgetH u hu ▸ hT)⟩
      clear hl_len hl_comm hl_card
      generalize l = ks at hle_all ⊢
      induction ks with
      | nil => exact bot_le
      | cons A as iha =>
        exact sup_le (hle_all A (List.mem_cons_self ..))
          (iha fun B hB => hle_all B (List.mem_cons_of_mem A hB))
  rw [hsup_eq, ← hl_len]
  exact (card_list_sup_dvd_pow n l hl_comm hl_card).1

/-- **Corollary 13.7.8.** If `X` is a Playfair plane of prime-power order `p ^ k` and
`Sym_X^#[L; u, v]` is a subgroup for all `u, v ∉ {L_∥}`,then `Sym_X^#(L)` has non-trivial center. -/
theorem nontrivial_center_symSharp_of_prime_pow (hAffSp : IsAffineSpace X)
    (hPlane : IsPlaneLiner X) {p k : ℕ} (hp : Nat.Prime p)
    (h2 : IsKBalancedWith X 2 ((p ^ k : ℕ) : Cardinal.{u}))
    {L : Set X} (hL : IsLine L)
    (hsub : ∀ (u v : Boundary X) (hu : L ∉ u.1) (hv : L ∉ v.1),
      ∃ H : Subgroup (Equiv.Perm L), (H : Set (Equiv.Perm L)) = symSharpUV hAffSp hPlane hL hu hv) :
    Nontrivial (Subgroup.center (symSharp hAffSp hL)) := by
  classical
  have hLcard : #L = ((p ^ k : ℕ) : Cardinal.{u}) := h2.mk_line hL
  have : Finite L :=
    Cardinal.lt_aleph0_iff_finite.mp (by rw [hLcard]; exact Cardinal.natCast_lt_aleph0)
  let : Fintype L := Fintype.ofFinite L
  let : Fintype (symSharp hAffSp hL) := Fintype.ofFinite _
  have hdvd := card_symSharp_dvd_pow hAffSp hPlane h2 hL hsub
  rw [← pow_mul, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  -- Show Fintype.card (symSharp hAffSp hL) > 1 (so m > 0)
  obtain ⟨a, haL, b, hbL, hab⟩ := hL.exists_two_ne
  obtain ⟨S₁, S₂, _, _, hT, hTdom, hTrng, hTab⟩ :=
    exists_lineTranslation_two_shifts hAffSp hL hL (isParallel_refl L) haL hbL
  obtain ⟨f, hfeq⟩ := exists_equiv_of_isLineTranslation hT hTdom hTrng
  have hf_mem : f ∈ symSharp hAffSp hL := by
    change IsLineTranslation (equivGraph f)
    rw [hfeq]
    exact hT
  have hf_ne : (⟨f, hf_mem⟩ : symSharp hAffSp hL) ≠ 1 := by
    intro h
    have hf1 : f = Equiv.refl L := congrArg Subtype.val h
    have hmem : (a, b) ∈ idRel L := by rw [← equivGraph_refl L, ← hf1, hfeq]; exact hTab
    exact hab hmem.2.symm
  have hgt1 : 1 < Fintype.card (symSharp hAffSp hL) :=
    Fintype.one_lt_card_iff.mpr ⟨⟨f, hf_mem⟩, 1, hf_ne⟩
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
    rw [hm0, pow_zero] at hm
    omega
  exact burnside_center_nontrivial hp hm_pos hm

/-- **Theorem 13.7.9 (Gleason, 1956).** A Playfair plane `X` of prime-power order `p ^ k`
is ∂-translation whenever `Sym_X^#[L; u, v]` is a subgroup of `Sym_X^#(L)` for every line `L`
and all directions `u, v ∉ {L_∥}`. -/
theorem isDirTranslation_of_symSharpUV_subgroup (hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X)
    {p k : ℕ} (hp : Nat.Prime p) (h2 : IsKBalancedWith X 2 ((p ^ k : ℕ) : Cardinal.{u}))
    (hsub : ∀ (L : Set X) (hL : IsLine L) (u v : Boundary X) (hu : L ∉ u.1) (hv : L ∉ v.1),
      ∃ H : Subgroup (Equiv.Perm L),
        (H : Set (Equiv.Perm L)) =
          symSharpUV (isAffineSpace_of_isPlayfair_isPlaneLiner hPlay hPlane) hPlane hL hu hv) :
    IsDirTranslation X := by
  have hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hPlay hPlane
  rw [isDirTranslation_iff_forall_lineTranslation_center_nontrivial hAffSp]
  intro L hL
  exact (nontrivial_center_symSharp_iff hAffSp hL).mp
    (nontrivial_center_symSharp_of_prime_pow hAffSp hPlane hp h2 hL (hsub L hL))

end GleasonMain

section SymSharpHL

variable {X : Type u} [Liner X]

/-- The subset `Sym_X^#[L; h, Λ]` of `Equiv.Perm L` consisting of all `u_{L, Λ} ∘ h_{Λ, L}`
for `u ∈ ∂X \ {L_∥}`. -/
def symSharpHL (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : Λ ∈ parallelClass L) {h : Boundary X} (hh : L ∉ h.1) :
    Set (Equiv.Perm L) :=
  {T : Equiv.Perm L | ∃ (u : Boundary X) (hu : L ∉ u.1),
    have huΛ : Λ ∉ u.1 := fun hm => hu (u.parallelClass_eq hm ▸ ⟨hL, isParallel_symm hΛ.2⟩)
    have hhΛ : Λ ∉ h.1 := fun hm => hh (h.parallelClass_eq hm ▸ ⟨hL, isParallel_symm hΛ.2⟩)
    T = (dirProjEquiv hAffSp hPlane hL hΛ.1 hh hhΛ).trans
        (dirProjEquiv hAffSp hPlane hΛ.1 hL huΛ hu)}

lemma symSharpHL_subset_symSharp (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : Λ ∈ parallelClass L) {h : Boundary X} (hh : L ∉ h.1) :
    symSharpHL hAffSp hPlane hL hΛ hh ⊆ (symSharp hAffSp hL : Set (Equiv.Perm L)) := by
  rintro T ⟨u, hu, rfl⟩
  exact symSharpUV_subset_symSharp hAffSp hPlane hL hu hh ⟨Λ, hΛ, rfl⟩

lemma symSharpHL_self (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {L : Set X} (hL : IsLine L) {h : Boundary X} (hh : L ∉ h.1) :
    symSharpHL hAffSp hPlane hL (mem_parallelClass_self hL) hh = {1} := by
  ext T
  simp only [symSharpHL, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [dirProjEquiv_refl, dirProjEquiv_refl]
    rfl
  · rintro rfl
    refine ⟨h, hh, ?_⟩
    rw [dirProjEquiv_refl]
    rfl

/-- **Proposition 13.7.10.** For distinct parallel lines `L, Λ` in a Playfair plane `X`,
any direction `h ∉ {L_∥}`, and any point `o ∈ L`, the evaluation map `T ↦ T o` is a bijection
`Sym_X^#[L; h, Λ] → L`, and hence `#(Sym_X^#[L; h, Λ]) = #L`. -/
theorem symSharpHL_eval_bijective (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : Λ ∈ parallelClass L) (hne : L ≠ Λ)
    {h : Boundary X} (hh : L ∉ h.1) (o : L) :
    Function.Bijective (fun T : symSharpHL hAffSp hPlane hL hΛ hh => T.1 o) ∧
      #(symSharpHL hAffSp hPlane hL hΛ hh) = #L := by
  have hhΛ : Λ ∉ h.1 := fun hm => hh (h.parallelClass_eq hm ▸ ⟨hL, isParallel_symm hΛ.2⟩)
  set o' := dirProjEquiv hAffSp hPlane hL hΛ.1 hh hhΛ o
  have hdisj : L ∩ Λ = ∅ := by
    by_contra hne_int
    exact hne ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL)
      (isFlat_of_isLine hΛ.1) (Set.nonempty_iff_ne_empty.mpr hne_int)).mp (isParallel_symm hΛ.2))
  have ho'_not_L : o'.1 ∉ L := fun hm => Set.notMem_empty o'.1 (hdisj ▸ ⟨hm, o'.2⟩)
  have hbij : Function.Bijective (fun T : symSharpHL hAffSp hPlane hL hΛ hh => T.1 o) := by
    constructor
    · rintro ⟨T₁, u₁, hu₁, rfl⟩ ⟨T₂, u₂, hu₂, rfl⟩ hEq
      apply Subtype.ext
      have hu₁Λ : Λ ∉ u₁.1 := fun hm => hu₁ (u₁.parallelClass_eq hm ▸ ⟨hL, isParallel_symm hΛ.2⟩)
      have hu₂Λ : Λ ∉ u₂.1 := fun hm => hu₂ (u₂.parallelClass_eq hm ▸ ⟨hL, isParallel_symm hΛ.2⟩)
      set y₁ := dirProjEquiv hAffSp hPlane hΛ.1 hL hu₁Λ hu₁ o'
      set y₂ := dirProjEquiv hAffSp hPlane hΛ.1 hL hu₂Λ hu₂ o'
      have hy12 : y₁ = y₂ := hEq
      have hne_o'y : o'.1 ≠ y₁.1 := fun heq => ho'_not_L (heq ▸ y₁.2)
      have h1 : line o'.1 y₁.1 = dirLine o'.1 u₁ :=
        (dirLine_isLine o'.1 u₁).line_eq (mem_dirLine o'.1 u₁)
          ((dirProjEquiv_dirLine hAffSp hPlane hΛ.1 hL hu₁Λ hu₁ o') ▸ mem_dirLine y₁.1 u₁) hne_o'y
      have h2 : line o'.1 y₁.1 = dirLine o'.1 u₂ :=
        (dirLine_isLine o'.1 u₂).line_eq (mem_dirLine o'.1 u₂)
          (by rw [hy12]; exact (dirProjEquiv_dirLine hAffSp hPlane hΛ.1 hL hu₂Λ hu₂ o') ▸
            mem_dirLine y₂.1 u₂) hne_o'y
      have hu12 : u₁ = u₂ :=
        Boundary.eq_of_mem_mem (h1 ▸ dirLine_mem o'.1 u₁) (h2 ▸ dirLine_mem o'.1 u₂)
      subst hu12
      rfl
    · intro y
      have hne_o'y : o'.1 ≠ y.1 := fun heq => ho'_not_L (heq ▸ y.2)
      let u := Boundary.ofSpreading (hAffSp.isSpreadingLine ⟨o'.1, y.1, hne_o'y, rfl⟩)
      have huL : L ∉ u.1 := by
        intro hm
        have hpar : IsParallel (line o'.1 y.1) L :=
          (u.parallelClass_eq (Boundary.mem_ofSpreading
            (hAffSp.isSpreadingLine ⟨o'.1, y.1, hne_o'y, rfl⟩)) ▸ hm).2.symm
        have heq : line o'.1 y.1 = L :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine ⟨o'.1, y.1, hne_o'y, rfl⟩)
            (isFlat_of_isLine hL) ⟨y.1, refl_right o'.1 y.1, y.2⟩).mp hpar
        exact ho'_not_L (heq ▸ refl_left o'.1 y.1)
      have huΛ : Λ ∉ u.1 := fun hm => huL (u.parallelClass_eq hm ▸ ⟨hL, isParallel_symm hΛ.2⟩)
      refine ⟨⟨(dirProjEquiv hAffSp hPlane hL hΛ.1 hh hhΛ).trans
               (dirProjEquiv hAffSp hPlane hΛ.1 hL huΛ huL), u, huL, rfl⟩, ?_⟩
      change dirProjEquiv hAffSp hPlane hΛ.1 hL huΛ huL o' = y
      refine (dirProjEquiv_eq_iff hAffSp hPlane hΛ.1 hL huΛ huL o' y).mpr ?_
      have hmem_u : line o'.1 y.1 ∈ u.1 :=
        Boundary.mem_ofSpreading (hAffSp.isSpreadingLine ⟨o'.1, y.1, hne_o'y, rfl⟩)
      rw [dirLine_eq_of_mem hmem_u (refl_left o'.1 y.1),
          dirLine_eq_of_mem hmem_u (refl_right o'.1 y.1)]
  exact ⟨hbij, Cardinal.mk_congr (Equiv.ofBijective _ hbij)⟩

/-- **Lemma 13.7.11.** For every line `L` in a Playfair plane `X` and directions
`u, v, h ∉ {L_∥}`, `Sym_X^#[L; u, v] ⊆ ⋃ Λ ∈ L_∥, Sym_X^#[L; h, Λ] * (Sym_X^#[L; h, Λ])⁻¹`. -/
theorem symSharpUV_subset_iUnion_symSharpHL_mul_inv (hAffSp : IsAffineSpace X)
    (hPlane : IsPlaneLiner X) {L : Set X} (hL : IsLine L) {u v h : Boundary X}
    (hu : L ∉ u.1) (hv : L ∉ v.1) (hh : L ∉ h.1) :
    symSharpUV hAffSp hPlane hL hu hv ⊆
      ⋃ (Λ : Set X) (hΛ : Λ ∈ parallelClass L),
        symSharpHL hAffSp hPlane hL hΛ hh * (symSharpHL hAffSp hPlane hL hΛ hh)⁻¹ := by
  rintro T ⟨Λ, hΛ, rfl⟩
  have huΛ : Λ ∉ u.1 := fun hm => hu (u.parallelClass_eq hm ▸ ⟨hL, isParallel_symm hΛ.2⟩)
  have hvΛ : Λ ∉ v.1 := fun hm => hv (v.parallelClass_eq hm ▸ ⟨hL, isParallel_symm hΛ.2⟩)
  have hhΛ : Λ ∉ h.1 := fun hm => hh (h.parallelClass_eq hm ▸ ⟨hL, isParallel_symm hΛ.2⟩)
  refine Set.mem_iUnion₂.mpr ⟨Λ, hΛ, ?_⟩
  refine ⟨(dirProjEquiv hAffSp hPlane hL hΛ.1 hh hhΛ).trans
            (dirProjEquiv hAffSp hPlane hΛ.1 hL huΛ hu), ⟨u, hu, rfl⟩,
          ((dirProjEquiv hAffSp hPlane hL hΛ.1 hh hhΛ).trans
            (dirProjEquiv hAffSp hPlane hΛ.1 hL hvΛ hv))⁻¹,
          by simp only [Set.mem_inv, inv_inv]; exact ⟨v, hv, rfl⟩, ?_⟩
  ext a
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_trans_apply, Equiv.trans_apply,
    dirProjEquiv_symm]
  have hcancel :
      dirProjEquiv hAffSp hPlane hL hΛ.1 hh hhΛ
        (dirProjEquiv hAffSp hPlane hΛ.1 hL hhΛ hh
          (dirProjEquiv hAffSp hPlane hL hΛ.1 hv hvΛ a)) =
      dirProjEquiv hAffSp hPlane hL hΛ.1 hv hvΛ a := by
    rw [← dirProjEquiv_symm hAffSp hPlane hΛ.1 hL hhΛ hh, Equiv.symm_apply_apply]
  rw [hcancel]

/-- **Corollary 13.7.12.** For every line `L` in a Playfair plane `X` and direction `h ∉ {L_∥}`,
`Sym_X^#(L)` is generated by `⋃ Λ ∈ L_∥, Sym_X^#[L; h, Λ]`. -/
theorem symSharp_eq_closure_symSharpHL (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {L : Set X} (hL : IsLine L) {h : Boundary X} (hh : L ∉ h.1) :
    symSharp hAffSp hL =
      Subgroup.closure
        {T : Equiv.Perm L | ∃ (Λ : Set X) (hΛ : Λ ∈ parallelClass L),
          T ∈ symSharpHL hAffSp hPlane hL hΛ hh} := by
  rw [symSharp_eq_closure_symSharpUV hAffSp hPlane hL]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro T ⟨u, v, hu, hv, hT⟩
    have hmem := symSharpUV_subset_iUnion_symSharpHL_mul_inv hAffSp hPlane hL hu hv hh hT
    rcases Set.mem_iUnion₂.mp hmem with ⟨Λ, hΛ, a, ha, b, hb, rfl⟩
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure ⟨Λ, hΛ, ha⟩)
      (inv_inv b ▸ Subgroup.inv_mem _ (Subgroup.subset_closure ⟨Λ, hΛ, hb⟩))
  · rw [Subgroup.closure_le]
    rintro T ⟨Λ, hΛ, u, hu, rfl⟩
    exact Subgroup.subset_closure ⟨u, h, hu, hh, Λ, hΛ, rfl⟩

/-- **Lemma 13.7.13.** If `Sym_X^#[L; h, A]`, `Sym_X^#[L; h, B]`, and `Sym_X^#[B; h, A]`
are subgroups, then `Sym_X^#[L; h, A]` and `Sym_X^#[L; h, B]` commute pointwise. -/
theorem symSharpHL_mul_comm (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {L A B : Set X} (hL : IsLine L) (hA : A ∈ parallelClass L) (hB : B ∈ parallelClass L)
    {h : Boundary X} (hh : L ∉ h.1)
    (hBA : A ∈ parallelClass B) (hhB : B ∉ h.1)
    {HLA HLB : Subgroup (Equiv.Perm L)} {HBA_B : Subgroup (Equiv.Perm B)}
    (hHLA : (HLA : Set (Equiv.Perm L)) = symSharpHL hAffSp hPlane hL hA hh)
    (hHLB : (HLB : Set (Equiv.Perm L)) = symSharpHL hAffSp hPlane hL hB hh)
    (hHBA : (HBA_B : Set (Equiv.Perm B)) = symSharpHL hAffSp hPlane hB.1 hBA hhB) :
    symSharpHL hAffSp hPlane hL hA hh * symSharpHL hAffSp hPlane hL hB hh =
      symSharpHL hAffSp hPlane hL hB hh * symSharpHL hAffSp hPlane hL hA hh := by
  have hhA : A ∉ h.1 := fun hm => hh (h.parallelClass_eq hm ▸ ⟨hL, isParallel_symm hA.2⟩)
  have hsub : symSharpHL hAffSp hPlane hL hA hh * symSharpHL hAffSp hPlane hL hB hh ⊆
      symSharpHL hAffSp hPlane hL hB hh * symSharpHL hAffSp hPlane hL hA hh := by
    rintro _ ⟨α, ⟨a, ha, rfl⟩, β, hβ, rfl⟩
    have hβ_inv : β⁻¹ ∈ symSharpHL hAffSp hPlane hL hB hh := by
      rw [← hHLB] at hβ ⊢; exact HLB.inv_mem hβ
    obtain ⟨b, hb, hβ_eq⟩ := hβ_inv
    have haA : A ∉ a.1 := fun hm => ha (a.parallelClass_eq hm ▸ ⟨hL, isParallel_symm hA.2⟩)
    have haB : B ∉ a.1 := fun hm => ha (a.parallelClass_eq hm ▸ ⟨hL, isParallel_symm hB.2⟩)
    have hbA : A ∉ b.1 := fun hm => hb (b.parallelClass_eq hm ▸ ⟨hL, isParallel_symm hA.2⟩)
    have hbB : B ∉ b.1 := fun hm => hb (b.parallelClass_eq hm ▸ ⟨hL, isParallel_symm hB.2⟩)
    -- (a_{B,A} h_{A,B}) * (b_{B,A} h_{A,B}) ∈ Sym_X^#[B; h, A]
    let pA : Equiv.Perm B := (dirProjEquiv hAffSp hPlane hB.1 hA.1 hhB hhA).trans
      (dirProjEquiv hAffSp hPlane hA.1 hB.1 haA haB)
    let pB : Equiv.Perm B := (dirProjEquiv hAffSp hPlane hB.1 hA.1 hhB hhA).trans
      (dirProjEquiv hAffSp hPlane hA.1 hB.1 hbA hbB)
    have hpAB : pA * pB ∈ symSharpHL hAffSp hPlane hB.1 hBA hhB := by
      rw [← hHBA]
      exact HBA_B.mul_mem
        (by rw [← SetLike.mem_coe, hHBA]; exact ⟨a, haB, rfl⟩)
        (by rw [← SetLike.mem_coe, hHBA]; exact ⟨b, hbB, rfl⟩)
    obtain ⟨c, hcB, hcEq⟩ := hpAB
    have hc : L ∉ c.1 := fun hm => hcB (c.parallelClass_eq hm ▸ hB)
    have hcA : A ∉ c.1 := fun hm => hc (c.parallelClass_eq hm ▸ ⟨hL, isParallel_symm hA.2⟩)
    -- Build the two factors in Sym_X^#[L; h, B] and Sym_X^#[L; h, A]
    let g₁ : Equiv.Perm L :=
      ((dirProjEquiv hAffSp hPlane hL hB.1 hh hhB).trans
        (dirProjEquiv hAffSp hPlane hB.1 hL haB ha)) *
      ((dirProjEquiv hAffSp hPlane hL hB.1 hh hhB).trans
        (dirProjEquiv hAffSp hPlane hB.1 hL hcB hc))⁻¹
    let g₂ : Equiv.Perm L :=
      ((dirProjEquiv hAffSp hPlane hL hA.1 hh hhA).trans
        (dirProjEquiv hAffSp hPlane hA.1 hL hcA hc)) *
      ((dirProjEquiv hAffSp hPlane hL hA.1 hh hhA).trans
        (dirProjEquiv hAffSp hPlane hA.1 hL hbA hb))⁻¹
    refine ⟨g₁, ?_, g₂, ?_, ?_⟩
    · rw [← hHLB]
      exact HLB.mul_mem
        (by rw [← SetLike.mem_coe, hHLB]; exact ⟨a, ha, rfl⟩)
        (HLB.inv_mem (by rw [← SetLike.mem_coe, hHLB]; exact ⟨c, hc, rfl⟩))
    · rw [← hHLA]
      exact HLA.mul_mem
        (by rw [← SetLike.mem_coe, hHLA]; exact ⟨c, hc, rfl⟩)
        (HLA.inv_mem (by rw [← SetLike.mem_coe, hHLA]; exact ⟨b, hb, rfl⟩))
    · have hβ_val : β = (dirProjEquiv hAffSp hPlane hL hB.1 hb hbB).trans
          (dirProjEquiv hAffSp hPlane hB.1 hL hhB hh) := by
        have := congrArg Equiv.symm hβ_eq
        change β.symm.symm = _ at this
        simpa [Equiv.symm_trans_apply, dirProjEquiv_symm] using this
      ext x
      have htrans_h : ∀ (z : B),
          dirProjEquiv hAffSp hPlane hL hA.1 hh hhA
            (dirProjEquiv hAffSp hPlane hB.1 hL hhB hh z) =
          dirProjEquiv hAffSp hPlane hB.1 hA.1 hhB hhA z := fun z => by
        have := congrArg (fun e : B ≃ A => e z)
          (dirProjEquiv_trans hAffSp hPlane hB.1 hL hA.1 hhB hh hhA)
        exact this
      have htrans_a : ∀ (z : A),
          dirProjEquiv hAffSp hPlane hA.1 hL haA ha z =
          dirProjEquiv hAffSp hPlane hB.1 hL haB ha
            (dirProjEquiv hAffSp hPlane hA.1 hB.1 haA haB z) := fun z =>
        (congrArg (fun e : A ≃ L => e z)
          (dirProjEquiv_trans hAffSp hPlane hA.1 hB.1 hL haA haB ha)).symm
      have htrans_b : ∀ (z : L),
          dirProjEquiv hAffSp hPlane hL hB.1 hb hbB z =
          dirProjEquiv hAffSp hPlane hA.1 hB.1 hbA hbB
            (dirProjEquiv hAffSp hPlane hL hA.1 hb hbA z) := fun z =>
        (congrArg (fun e : L ≃ B => e z)
          (dirProjEquiv_trans hAffSp hPlane hL hA.1 hB.1 hb hbA hbB)).symm
      have htrans_c : ∀ (z : A),
          dirProjEquiv hAffSp hPlane hL hB.1 hc hcB
            (dirProjEquiv hAffSp hPlane hA.1 hL hcA hc z) =
          dirProjEquiv hAffSp hPlane hA.1 hB.1 hcA hcB z := fun z =>
        congrArg (fun e : A ≃ B => e z)
          (dirProjEquiv_trans hAffSp hPlane hA.1 hL hB.1 hcA hc hcB)
      have hcancel_hA : ∀ z : A,
          dirProjEquiv hAffSp hPlane hL hA.1 hh hhA
            (dirProjEquiv hAffSp hPlane hA.1 hL hhA hh z) = z := fun z => by
        rw [← dirProjEquiv_symm hAffSp hPlane hA.1 hL hhA hh, Equiv.symm_apply_apply]
      have hcancel_hB : ∀ z : B,
          dirProjEquiv hAffSp hPlane hL hB.1 hh hhB
            (dirProjEquiv hAffSp hPlane hB.1 hL hhB hh z) = z := fun z => by
        rw [← dirProjEquiv_symm hAffSp hPlane hB.1 hL hhB hh, Equiv.symm_apply_apply]
      have hcancel_hBA : ∀ z : A,
          dirProjEquiv hAffSp hPlane hB.1 hA.1 hhB hhA
            (dirProjEquiv hAffSp hPlane hA.1 hB.1 hhA hhB z) = z := fun z => by
        rw [← dirProjEquiv_symm hAffSp hPlane hA.1 hB.1 hhA hhB, Equiv.symm_apply_apply]
      have hc_apply := congrArg (fun e : Equiv.Perm B => e
        (dirProjEquiv hAffSp hPlane hA.1 hB.1 hhA hhB
          (dirProjEquiv hAffSp hPlane hL hA.1 hb hbA x))) hcEq
      simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, pA, pB, hcancel_hBA] at hc_apply
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_trans_apply,
        Equiv.trans_apply, dirProjEquiv_symm, g₁, g₂, hβ_val]
      rw [hcancel_hA, hcancel_hB, htrans_c, htrans_h, htrans_a, htrans_b, hc_apply]
  apply Set.Subset.antisymm hsub
  rintro _ ⟨β, hβ, α, hα, rfl⟩
  have hα' : α⁻¹ ∈ symSharpHL hAffSp hPlane hL hA hh := by
    rw [← hHLA] at hα ⊢; exact HLA.inv_mem hα
  have hβ' : β⁻¹ ∈ symSharpHL hAffSp hPlane hL hB hh := by
    rw [← hHLB] at hβ ⊢; exact HLB.inv_mem hβ
  obtain ⟨β₁, hβ₁, α₁, hα₁, hEq⟩ := hsub ⟨α⁻¹, hα', β⁻¹, hβ', rfl⟩
  refine ⟨α₁⁻¹, ?_, β₁⁻¹, ?_, ?_⟩
  · rw [← hHLA] at hα₁ ⊢; exact HLA.inv_mem hα₁
  · rw [← hHLB] at hβ₁ ⊢; exact HLB.inv_mem hβ₁
  · calc α₁⁻¹ * β₁⁻¹ = (β₁ * α₁)⁻¹ := (mul_inv_rev β₁ α₁).symm
      _ = (α⁻¹ * β⁻¹)⁻¹ := congrArg Inv.inv hEq
      _ = β * α := by group

lemma mk_parallelClass_of_isPlaneLiner (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {μ : Cardinal.{u}} (h2 : IsKBalancedWith X 2 μ) {L : Set X} (hL : IsLine L)
    {h : Boundary X} (hh : L ∉ h.1) :
    #(parallelClass L) = μ := by
  obtain ⟨o, hoL, _, _, _⟩ := hL.exists_two_ne
  let H := dirLine o h
  have hH : IsLine H := dirLine_isLine o h
  let dL := Boundary.ofSpreading (hAffSp.isSpreadingLine hL)
  have hdL_eq : parallelClass L = dL.1 :=
    (dL.parallelClass_eq (Boundary.mem_ofSpreading (hAffSp.isSpreadingLine hL))).symm
  have hH_not_dL : H ∉ dL.1 := fun hm =>
    hh (Boundary.eq_of_mem_mem hm (dirLine_mem o h) ▸
      Boundary.mem_ofSpreading (hAffSp.isSpreadingLine hL))
  rw [← h2.mk_line hH]
  refine Cardinal.mk_congr
    { toFun := fun Λ =>
        ⟨Classical.choose (existsUnique_inter_dirLine_of_isPlaneLiner hAffSp hPlane hH hH_not_dL
            (Classical.choose Λ.2.1.exists_two_ne)),
         (Classical.choose_spec (existsUnique_inter_dirLine_of_isPlaneLiner hAffSp hPlane hH
         hH_not_dL (Classical.choose Λ.2.1.exists_two_ne))).1.1⟩
      invFun := fun x => ⟨dirLine x.1 dL, hdL_eq ▸ dirLine_mem x.1 dL⟩
      left_inv := fun Λ => by
        apply Subtype.ext
        have hspec := (Classical.choose_spec (existsUnique_inter_dirLine_of_isPlaneLiner hAffSp
          hPlane hH hH_not_dL (Classical.choose Λ.2.1.exists_two_ne))).1
        have hΛ_dL : Λ.1 ∈ dL.1 := hdL_eq ▸ Λ.2
        dsimp only at hspec ⊢
        rw [← hspec.2]
        exact dirLine_eq_of_mem hΛ_dL (Classical.choose_spec Λ.2.1.exists_two_ne).1
      right_inv := fun x => by
        apply Subtype.ext
        have hspec := Classical.choose_spec (existsUnique_inter_dirLine_of_isPlaneLiner hAffSp
          hPlane hH hH_not_dL (Classical.choose (dirLine_isLine x.1 dL).exists_two_ne))
        have hdir : dirLine (Classical.choose (dirLine_isLine x.1 dL).exists_two_ne) dL =
            dirLine x.1 dL :=
          dirLine_eq_of_mem (dirLine_mem x.1 dL)
            (Classical.choose_spec (dirLine_isLine x.1 dL).exists_two_ne).1
        exact (hspec.2 x.1 ⟨x.2, hdir⟩).symm }

lemma boundary_isLine_of_mem {v : Boundary X} {L : Set X} (hL : L ∈ v.1) : IsLine L := by
  obtain ⟨L₀, _, hv⟩ := v.2
  exact (hv ▸ hL).1

/-- **Proposition 13.7.14.** Let `h, v` be distinct directions in a finite Playfair plane `X`
of order `n`. If `Sym_X^#[L; h, Λ]` is a subgroup of `Sym_X^#(L)` for all `L, Λ ∈ v`, then
`Nat.card (symSharp hAffSp hL) ∣ n ^ (n - 1)` for every `L ∈ v`. -/
theorem card_symSharp_dvd_pow_of_symSharpHL (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {n : ℕ} (h2 : IsKBalancedWith X 2 (n : Cardinal.{u}))
    {h v : Boundary X} (hhv : h ≠ v)
    (hsub : ∀ (L : Set X) (hL : L ∈ v.1) (Λ : Set X) (hΛ : Λ ∈ parallelClass L),
      ∃ H : Subgroup (Equiv.Perm L),
        (H : Set (Equiv.Perm L)) =
          symSharpHL hAffSp hPlane (boundary_isLine_of_mem hL) hΛ
            (fun hm => hhv (Boundary.eq_of_mem_mem hm hL)))
    {L : Set X} (hLv : L ∈ v.1) :
    Nat.card (symSharp hAffSp (boundary_isLine_of_mem hLv)) ∣ n ^ (n - 1) := by
  classical
  have hL : IsLine L := boundary_isLine_of_mem hLv
  have hh : L ∉ h.1 := fun hm => hhv (Boundary.eq_of_mem_mem hm hLv)
  have hLcard : #L = (n : Cardinal.{u}) := h2.mk_line hL
  have : Finite L :=
    Cardinal.lt_aleph0_iff_finite.mp (by rw [hLcard]; exact Cardinal.natCast_lt_aleph0)
  let : Fintype L := Fintype.ofFinite L
  have hPcard : #(parallelClass L) = (n : Cardinal.{u}) :=
    mk_parallelClass_of_isPlaneLiner hAffSp hPlane h2 hL hh
  have : Finite (parallelClass L) :=
    Cardinal.lt_aleph0_iff_finite.mp (by rw [hPcard]; exact Cardinal.natCast_lt_aleph0)
  let : Fintype (parallelClass L) := Fintype.ofFinite (parallelClass L)
  have hP_fintype : Fintype.card (parallelClass L) = n := by
    have h1 :=
      Cardinal.mk_fintype (parallelClass L); rw [hPcard] at h1; exact Nat.cast_injective h1.symm
  let L₀ : parallelClass L := ⟨L, mem_parallelClass_self hL⟩
  let S : Finset (parallelClass L) := Finset.univ.erase L₀
  have hS_card : S.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ L₀), Finset.card_univ, hP_fintype]
  let getH : ∀ Λ : parallelClass L, Subgroup (Equiv.Perm L) :=
    fun Λ => Classical.choose (hsub L hLv Λ.1 Λ.2)
  have hgetH : ∀ Λ : parallelClass L,
      (getH Λ : Set (Equiv.Perm L)) = symSharpHL hAffSp hPlane hL Λ.2 hh :=
    fun Λ => Classical.choose_spec (hsub L hLv Λ.1 Λ.2)
  let l : List (Subgroup (Equiv.Perm L)) := S.toList.map getH
  have hl_len : l.length = n - 1 := by simp [l, hS_card]
  have hl_comm : ∀ H ∈ l, ∀ K ∈ l, (H : Set (Equiv.Perm L)) * (K : Set (Equiv.Perm L)) =
      (K : Set (Equiv.Perm L)) * (H : Set (Equiv.Perm L)) := by
    intro H hH K hK
    rw [List.mem_map] at hH hK
    obtain ⟨A, _, rfl⟩ := hH
    obtain ⟨B, _, rfl⟩ := hK
    have hBv : B.1 ∈ v.1 := v.parallelClass_eq hLv ▸ B.2
    have hBA : A.1 ∈ parallelClass B.1 := v.parallelClass_eq hBv ▸ (v.parallelClass_eq hLv ▸ A.2)
    have hhB : B.1 ∉ h.1 := fun hm => hhv (Boundary.eq_of_mem_mem hm hBv)
    obtain ⟨HBA_B, hHBA_B⟩ := hsub B.1 hBv A.1 hBA
    rw [hgetH A, hgetH B]
    exact symSharpHL_mul_comm hAffSp hPlane hL A.2 B.2 hh hBA hhB
      (HLA := getH A) (HLB := getH B) (HBA_B := HBA_B)
      (hgetH A) (hgetH B) hHBA_B
  have hl_card : ∀ H ∈ l, Nat.card H ∣ n := by
    intro H hH
    rw [List.mem_map] at hH
    obtain ⟨Λ, hΛS, rfl⟩ := hH
    have hne : L ≠ Λ.1 := fun heq => (Finset.mem_erase.mp (Finset.mem_toList.mp hΛS)).1
      (Subtype.ext heq.symm)
    obtain ⟨o, hoL, _, _, _⟩ := hL.exists_two_ne
    have hmk := (symSharpHL_eval_bijective hAffSp hPlane hL Λ.2 hne hh ⟨o, hoL⟩).2
    have hcard_eq : Nat.card (getH Λ) = n := by
      have h1 : #(getH Λ) = (n : Cardinal.{u}) := by
        rw [show #(getH Λ) = #(getH Λ : Set (Equiv.Perm L)) from rfl, hgetH Λ, hmk, hLcard]
      rw [Nat.card, h1, Cardinal.toNat_natCast]
    rw [hcard_eq]
  have hle_foldr : ∀ (ks : List (Subgroup (Equiv.Perm L))) {H},
      H ∈ ks → H ≤ ks.foldr (· ⊔ ·) ⊥ := by
    intro ks H hH
    induction ks with
    | nil => simp at hH
    | cons A as ih =>
      rcases List.mem_cons.mp hH with rfl | h'
      · exact le_sup_left
      · exact (ih h').trans le_sup_right
  have hsup_eq : symSharp hAffSp hL = l.foldr (· ⊔ ·) ⊥ := by
    rw [symSharp_eq_closure_symSharpHL hAffSp hPlane hL hh]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro T ⟨Λ, hΛ, hT⟩
      by_cases hEq : Λ = L
      · subst hEq
        rw [symSharpHL_self] at hT
        rw [Set.mem_singleton_iff.mp hT]; exact Subgroup.one_mem _
      · have hΛS : (⟨Λ, hΛ⟩ : parallelClass L) ∈ S :=
          Finset.mem_erase.mpr ⟨fun h => hEq (congrArg Subtype.val h), Finset.mem_univ _⟩
        have hmem_l : getH ⟨Λ, hΛ⟩ ∈ l := List.mem_map.mpr ⟨⟨Λ, hΛ⟩, Finset.mem_toList.mpr hΛS, rfl⟩
        exact hle_foldr l hmem_l (by rw [← SetLike.mem_coe, hgetH ⟨Λ, hΛ⟩]; exact hT)
    · have hle_all : ∀ H ∈ l, H ≤ Subgroup.closure
          {T : Equiv.Perm L | ∃ (Λ : Set X) (hΛ : Λ ∈ parallelClass L),
            T ∈ symSharpHL hAffSp hPlane hL hΛ hh} := by
        intro H hH
        rw [List.mem_map] at hH
        obtain ⟨Λ, _, rfl⟩ := hH
        intro T hT
        exact Subgroup.subset_closure ⟨Λ.1, Λ.2, hgetH Λ ▸ hT⟩
      generalize l = ks at hle_all ⊢
      induction ks with
      | nil => exact bot_le
      | cons A as iha =>
        exact sup_le (hle_all A (List.mem_cons_self ..))
          (iha fun B hB => hle_all B (List.mem_cons_of_mem A hB))
  rw [hsup_eq, ← hl_len]
  exact (card_list_sup_dvd_pow n l hl_comm hl_card).1

/-- **Corollary 13.7.15.** If `X` is a Playfair plane of prime-power order `p ^ k` and
`Sym_X^#[L; h, Λ]` is a subgroup for all `L, Λ ∈ v` (with `h ≠ v`), then `Sym_X^#(L)` has
non-trivial center for every `L ∈ v`. -/
theorem nontrivial_center_symSharp_of_symSharpHL (hAffSp : IsAffineSpace X)
    (hPlane : IsPlaneLiner X) {p k : ℕ} (hp : Nat.Prime p)
    (h2 : IsKBalancedWith X 2 ((p ^ k : ℕ) : Cardinal.{u}))
    {h v : Boundary X} (hhv : h ≠ v)
    (hsub : ∀ (L : Set X) (hL : L ∈ v.1) (Λ : Set X) (hΛ : Λ ∈ parallelClass L),
      ∃ H : Subgroup (Equiv.Perm L),
        (H : Set (Equiv.Perm L)) =
          symSharpHL hAffSp hPlane (boundary_isLine_of_mem hL) hΛ
            (fun hm => hhv (Boundary.eq_of_mem_mem hm hL)))
    {L : Set X} (hLv : L ∈ v.1) :
    Nontrivial (Subgroup.center (symSharp hAffSp (boundary_isLine_of_mem hLv))) := by
  classical
  have hL : IsLine L := boundary_isLine_of_mem hLv
  have hLcard : #L = ((p ^ k : ℕ) : Cardinal.{u}) := h2.mk_line hL
  have : Finite L :=
    Cardinal.lt_aleph0_iff_finite.mp (by rw [hLcard]; exact Cardinal.natCast_lt_aleph0)
  let : Fintype L := Fintype.ofFinite L
  let : Fintype (symSharp hAffSp hL) := Fintype.ofFinite _
  have hdvd := card_symSharp_dvd_pow_of_symSharpHL hAffSp hPlane h2 hhv hsub hLv
  rw [← pow_mul, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  obtain ⟨a, haL, b, hbL, hab⟩ := hL.exists_two_ne
  obtain ⟨S₁, S₂, _, _, hT, hTdom, hTrng, hTab⟩ :=
    exists_lineTranslation_two_shifts hAffSp hL hL (isParallel_refl L) haL hbL
  obtain ⟨f, hfeq⟩ := exists_equiv_of_isLineTranslation hT hTdom hTrng
  have hf_mem : f ∈ symSharp hAffSp hL := by
    change IsLineTranslation (equivGraph f)
    rw [hfeq]; exact hT
  have hf_ne : (⟨f, hf_mem⟩ : symSharp hAffSp hL) ≠ 1 := by
    intro h1
    have hf1 : f = Equiv.refl L := congrArg Subtype.val h1
    have hmem : (a, b) ∈ idRel L := by rw [← equivGraph_refl L, ← hf1, hfeq]; exact hTab
    exact hab hmem.2.symm
  have hgt1 : 1 < Fintype.card (symSharp hAffSp hL) :=
    Fintype.one_lt_card_iff.mpr ⟨⟨f, hf_mem⟩, 1, hf_ne⟩
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
    rw [hm0, pow_zero] at hm
    omega
  exact burnside_center_nontrivial hp hm_pos hm

/-- **Theorem 13.7.16.** A Playfair plane `X` of prime-power order `p ^ k` is ∂-translation
whenever for all distinct directions `h, v ∈ ∂X` and all lines `L, Λ ∈ v`, the set
`Sym_X^#[L; h, Λ]` is a subgroup of `Sym_X^#(L)`. -/
theorem isDirTranslation_of_symSharpHL_subgroup (hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X)
    {p k : ℕ} (hp : Nat.Prime p) (h2 : IsKBalancedWith X 2 ((p ^ k : ℕ) : Cardinal.{u}))
    (hsub : ∀ (h v : Boundary X) (hhv : h ≠ v) (L : Set X) (hL : L ∈ v.1)
        (Λ : Set X) (hΛ : Λ ∈ parallelClass L),
      ∃ H : Subgroup (Equiv.Perm L),
        (H : Set (Equiv.Perm L)) =
          symSharpHL (isAffineSpace_of_isPlayfair_isPlaneLiner hPlay hPlane) hPlane
            (boundary_isLine_of_mem hL) hΛ (fun hm => hhv (Boundary.eq_of_mem_mem hm hL))) :
    IsDirTranslation X := by
  have hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hPlay hPlane
  rw [isDirTranslation_iff_forall_lineTranslation_center_nontrivial hAffSp]
  intro L hL
  let v := Boundary.ofSpreading (hAffSp.isSpreadingLine hL)
  have hLv : L ∈ v.1 := Boundary.mem_ofSpreading (hAffSp.isSpreadingLine hL)
  obtain ⟨a, haL, _, _, _⟩ := hL.exists_two_ne
  have ⟨b, hb⟩ : ∃ b : X, b ∉ L := by
    by_contra h
    push Not at h
    have h2 : rank L = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
    rw [Set.eq_univ_of_forall h, hPlane] at h2
    norm_num at h2
  have hab : a ≠ b := fun h => hb (h ▸ haL)
  let h := Boundary.ofSpreading (hAffSp.isSpreadingLine ⟨a, b, hab, rfl⟩)
  have hhv : h ≠ v := by
    intro heq
    have hpar : IsParallel (line a b) L := by
      have hmem : line a b ∈ parallelClass L := by
        rw [v.parallelClass_eq hLv, ← heq]
        exact Boundary.mem_ofSpreading (hAffSp.isSpreadingLine ⟨a, b, hab, rfl⟩)
      exact hmem.2
    have hline_eq : line a b = L :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine ⟨a, b, hab, rfl⟩)
        (isFlat_of_isLine hL) ⟨a, refl_left a b, haL⟩).mp hpar
    exact hb (hline_eq ▸ refl_right a b)
  exact (nontrivial_center_symSharp_iff hAffSp hL).mp
    (nontrivial_center_symSharp_of_symSharpHL hAffSp hPlane hp h2 hhv (hsub h v hhv) hLv)

end SymSharpHL

section SymDelta

variable {X : Type u} [Liner X]

/-- For distinct directions `h, v` in a Playfair plane `X`, lines `U, V ∈ v`, and a line `Δ ∉ h`,
`symDelta` is the subset `Sym[Δ; U, h, V] = {h_{Δ, U} ∘ x_{U, V} ∘ h_{V, Δ} : x ∈ ∂X \ {v}}`
of `Equiv.Perm Δ`. -/
def symDelta (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {h v : Boundary X} (hhv : h ≠ v) {Δ U V : Set X} (hΔ : IsLine Δ) (hΔh : Δ ∉ h.1)
    (hU : U ∈ v.1) (hV : V ∈ v.1) : Set (Equiv.Perm Δ) :=
  {f : Equiv.Perm Δ | ∃ (x : Boundary X) (hx : x ≠ v),
    have hUh : U ∉ h.1 := fun hm => hhv (Boundary.eq_of_mem_mem hm hU)
    have hVh : V ∉ h.1 := fun hm => hhv (Boundary.eq_of_mem_mem hm hV)
    have hUx : U ∉ x.1 := fun hm => hx (Boundary.eq_of_mem_mem hm hU)
    have hVx : V ∉ x.1 := fun hm => hx (Boundary.eq_of_mem_mem hm hV)
    f = ((dirProjEquiv hAffSp hPlane hΔ (boundary_isLine_of_mem hV) hΔh hVh).trans
         (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hV)
         (boundary_isLine_of_mem hU) hVx hUx)).trans
        (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hU) hΔ hUh hΔh)}

def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toFun f := (e.symm.trans f).trans e
  invFun g := (e.trans g).trans e.symm
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp
  map_mul' f g := by ext x; simp

lemma symDelta_eq_permCongr_symSharpHL (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {h v : Boundary X} (hhv : h ≠ v) {Δ U V : Set X} (hΔ : IsLine Δ) (hΔh : Δ ∉ h.1)
    (hU : U ∈ v.1) (hV : V ∈ v.1) :
    let hUh : U ∉ h.1 := fun hm => hhv (Boundary.eq_of_mem_mem hm hU)
    let hVU : V ∈ parallelClass U := v.parallelClass_eq hU ▸ hV
    symDelta hAffSp hPlane hhv hΔ hΔh hU hV =
      (permCongrMulEquiv (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hU) hΔ hUh hΔh)) ''
        symSharpHL hAffSp hPlane (boundary_isLine_of_mem hU) hVU hUh := by
  intro hUh hVU
  have hVh : V ∉ h.1 := fun hm => hhv (Boundary.eq_of_mem_mem hm hV)
  ext f
  simp only [symDelta, symSharpHL, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hUx : U ∉ x.1 := fun hm => hx (Boundary.eq_of_mem_mem hm hU)
    have hVx : V ∉ x.1 := fun hm => hx (Boundary.eq_of_mem_mem hm hV)
    refine ⟨(dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hU)
      (boundary_isLine_of_mem hV) hUh hVh).trans
      (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hV) (boundary_isLine_of_mem hU) hVx hUx),
      ⟨x, hUx, rfl⟩, ?_⟩
    ext d
    simp only [permCongrMulEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk, Equiv.trans_apply,
      dirProjEquiv_symm]
    have h1 := congrArg (fun e : Δ ≃ V => e d)
      (dirProjEquiv_trans hAffSp hPlane hΔ (boundary_isLine_of_mem hU)
      (boundary_isLine_of_mem hV) hΔh hUh hVh)
    simp only [Equiv.trans_apply] at h1
    exact congrArg Subtype.val
      (congrArg (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hU) hΔ hUh hΔh)
        (congrArg (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hV)
        (boundary_isLine_of_mem hU) hVx hUx) h1))
  · rintro ⟨_, ⟨x, hUx, rfl⟩, rfl⟩
    have hx : x ≠ v := fun heq => hUx (heq ▸ hU)
    have hVx : V ∉ x.1 := fun hm => hx (Boundary.eq_of_mem_mem hm hV)
    refine ⟨x, hx, ?_⟩
    ext d
    simp only [permCongrMulEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk, Equiv.trans_apply,
      dirProjEquiv_symm]
    have h1 := congrArg (fun e : Δ ≃ V => e d)
      (dirProjEquiv_trans hAffSp hPlane hΔ (boundary_isLine_of_mem hU)
      (boundary_isLine_of_mem hV) hΔh hUh hVh)
    simp only [Equiv.trans_apply] at h1
    exact (congrArg Subtype.val
      (congrArg (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hU) hΔ hUh hΔh)
        (congrArg (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hV)
        (boundary_isLine_of_mem hU) hVx hUx) h1)))

lemma symDelta_inv (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {h v : Boundary X} (hhv : h ≠ v) {Δ U V : Set X} (hΔ : IsLine Δ) (hΔh : Δ ∉ h.1)
    (hU : U ∈ v.1) (hV : V ∈ v.1) :
    (symDelta hAffSp hPlane hhv hΔ hΔh hU hV)⁻¹ = symDelta hAffSp hPlane hhv hΔ hΔh hV hU := by
  ext f
  simp only [Set.mem_inv, symDelta, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, hEq⟩
    refine ⟨x, hx, ?_⟩
    have := congrArg Equiv.symm hEq
    change f.symm.symm = _ at this
    ext d
    have h1 := congrArg (fun e : Equiv.Perm Δ => e d) this
    simpa [Equiv.symm_trans_apply, dirProjEquiv_symm] using congrArg Subtype.val h1
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    ext d
    simp [Equiv.Perm.inv_def, dirProjEquiv_symm]

/-- **Proposition 13.7.17.** For distinct directions `h, v` in a Playfair plane `X`,
a line `Δ ∉ h`, and lines `U, V, W ∈ v`:
1. `Sym[Δ; U, h, V] ⊆ Sym[Δ; U, h, W] * Sym[Δ; W, h, V]`;
2. If `Sym[Δ; U, h, V]`, `Sym[Δ; U, h, W]`, and `Sym[Δ; V, h, W]` are subgroups of `Equiv.Perm Δ`,
   then all six pairwise products among them coincide. -/
theorem symDelta_subset_mul (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {h v : Boundary X} (hhv : h ≠ v) {Δ U V W : Set X} (hΔ : IsLine Δ) (hΔh : Δ ∉ h.1)
    (hU : U ∈ v.1) (hV : V ∈ v.1) (hW : W ∈ v.1) :
    symDelta hAffSp hPlane hhv hΔ hΔh hU hV ⊆
      symDelta hAffSp hPlane hhv hΔ hΔh hU hW * symDelta hAffSp hPlane hhv hΔ hΔh hW hV := by
  have hUh : U ∉ h.1 := fun hm => hhv (Boundary.eq_of_mem_mem hm hU)
  have hVh : V ∉ h.1 := fun hm => hhv (Boundary.eq_of_mem_mem hm hV)
  have hWh : W ∉ h.1 := fun hm => hhv (Boundary.eq_of_mem_mem hm hW)
  rintro f ⟨x, hx, rfl⟩
  have hUx : U ∉ x.1 := fun hm => hx (Boundary.eq_of_mem_mem hm hU)
  have hVx : V ∉ x.1 := fun hm => hx (Boundary.eq_of_mem_mem hm hV)
  have hWx : W ∉ x.1 := fun hm => hx (Boundary.eq_of_mem_mem hm hW)
  refine ⟨((dirProjEquiv hAffSp hPlane hΔ (boundary_isLine_of_mem hW) hΔh hWh).trans
           (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hW)
           (boundary_isLine_of_mem hU) hWx hUx)).trans
          (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hU) hΔ hUh hΔh), ⟨x, hx, rfl⟩,
          ((dirProjEquiv hAffSp hPlane hΔ (boundary_isLine_of_mem hV) hΔh hVh).trans
           (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hV)
           (boundary_isLine_of_mem hW) hVx hWx)).trans
          (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hW) hΔ hWh hΔh), ⟨x, hx, rfl⟩, ?_⟩
  ext d
  simp only [Equiv.Perm.mul_apply, Equiv.trans_apply]
  have hcancel :
      dirProjEquiv hAffSp hPlane hΔ (boundary_isLine_of_mem hW) hΔh hWh
        (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hW) hΔ hWh hΔh
          (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hV)
          (boundary_isLine_of_mem hW) hVx hWx
            (dirProjEquiv hAffSp hPlane hΔ (boundary_isLine_of_mem hV) hΔh hVh d))) =
      dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hV) (boundary_isLine_of_mem hW) hVx hWx
        (dirProjEquiv hAffSp hPlane hΔ (boundary_isLine_of_mem hV) hΔh hVh d) := by
    rw [← dirProjEquiv_symm hAffSp hPlane (boundary_isLine_of_mem hW) hΔ hWh hΔh,
      Equiv.symm_apply_apply]
  rw [hcancel]
  have htrans := congrArg (fun e : V ≃ U => e (dirProjEquiv hAffSp hPlane hΔ
    (boundary_isLine_of_mem hV) hΔh hVh d))
    (dirProjEquiv_trans hAffSp hPlane (boundary_isLine_of_mem hV) (boundary_isLine_of_mem hW)
    (boundary_isLine_of_mem hU) hVx hWx hUx)
  simp only [Equiv.trans_apply] at htrans
  exact congrArg Subtype.val
    (congrArg (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hU) hΔ hUh hΔh) htrans)

theorem symDelta_mul_comm_and_eq (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {h v : Boundary X} (hhv : h ≠ v) {Δ U V W : Set X} (hΔ : IsLine Δ) (hΔh : Δ ∉ h.1)
    (hU : U ∈ v.1) (hV : V ∈ v.1) (hW : W ∈ v.1)
    {HUV HUW HVW : Subgroup (Equiv.Perm Δ)}
    (hHUV : (HUV : Set (Equiv.Perm Δ)) = symDelta hAffSp hPlane hhv hΔ hΔh hU hV)
    (hHUW : (HUW : Set (Equiv.Perm Δ)) = symDelta hAffSp hPlane hhv hΔ hΔh hU hW)
    (hHVW : (HVW : Set (Equiv.Perm Δ)) = symDelta hAffSp hPlane hhv hΔ hΔh hV hW) :
    symDelta hAffSp hPlane hhv hΔ hΔh hU hW * symDelta hAffSp hPlane hhv hΔ hΔh hU hV =
      symDelta hAffSp hPlane hhv hΔ hΔh hU hV * symDelta hAffSp hPlane hhv hΔ hΔh hU hW ∧
    symDelta hAffSp hPlane hhv hΔ hΔh hU hV * symDelta hAffSp hPlane hhv hΔ hΔh hU hW =
      symDelta hAffSp hPlane hhv hΔ hΔh hV hU * symDelta hAffSp hPlane hhv hΔ hΔh hV hW ∧
    symDelta hAffSp hPlane hhv hΔ hΔh hV hU * symDelta hAffSp hPlane hhv hΔ hΔh hV hW =
      symDelta hAffSp hPlane hhv hΔ hΔh hW hV * symDelta hAffSp hPlane hhv hΔ hΔh hW hU := by
  -- Helper: symmetry when a symDelta is a subgroup
  have hsym : ∀ {A B : Set X} (hA : A ∈ v.1) (hB : B ∈ v.1) (H : Subgroup (Equiv.Perm Δ)),
      (H : Set (Equiv.Perm Δ)) = symDelta hAffSp hPlane hhv hΔ hΔh hA hB →
      symDelta hAffSp hPlane hhv hΔ hΔh hB hA = symDelta hAffSp hPlane hhv hΔ hΔh hA hB := by
    intro A B hA hB H hH
    rw [← symDelta_inv hAffSp hPlane hhv hΔ hΔh hA hB, ← hH]
    ext x; simp
  -- Helper: pull back subgroup property along permCongr
  have hpull : ∀ {A B : Set X} (hA : A ∈ v.1) (hB : B ∈ v.1) (H : Subgroup (Equiv.Perm Δ)),
      (H : Set (Equiv.Perm Δ)) = symDelta hAffSp hPlane hhv hΔ hΔh hA hB →
      ∃ H' : Subgroup (Equiv.Perm A),
        (H' : Set (Equiv.Perm A)) = symSharpHL hAffSp hPlane (boundary_isLine_of_mem hA)
          (v.parallelClass_eq hA ▸ hB) (fun hm => hhv (Boundary.eq_of_mem_mem hm hA)) := by
    intro A B hA hB H hH
    have hAh : A ∉ h.1 := fun hm => hhv (Boundary.eq_of_mem_mem hm hA)
    let e := permCongrMulEquiv (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hA) hΔ hAh hΔh)
    refine ⟨H.comap e.toMonoidHom, ?_⟩
    have himg := symDelta_eq_permCongr_symSharpHL hAffSp hPlane hhv hΔ hΔh hA hB
    ext x
    simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
    rw [← SetLike.mem_coe, hH, himg]
    exact ⟨fun ⟨y, hy, hyx⟩ => (e.injective hyx) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  -- Helper: pairwise commutativity at any base line A
  have hcomm_at : ∀ {A B C : Set X} (hA : A ∈ v.1) (hB : B ∈ v.1) (hC : C ∈ v.1)
      (HAB HAC HBC : Subgroup (Equiv.Perm Δ)),
      (HAB : Set (Equiv.Perm Δ)) = symDelta hAffSp hPlane hhv hΔ hΔh hA hB →
      (HAC : Set (Equiv.Perm Δ)) = symDelta hAffSp hPlane hhv hΔ hΔh hA hC →
      (HBC : Set (Equiv.Perm Δ)) = symDelta hAffSp hPlane hhv hΔ hΔh hB hC →
      symDelta hAffSp hPlane hhv hΔ hΔh hA hC * symDelta hAffSp hPlane hhv hΔ hΔh hA hB =
        symDelta hAffSp hPlane hhv hΔ hΔh hA hB * symDelta hAffSp hPlane hhv hΔ hΔh hA hC := by
    intro A B C hA hB hC HAB HAC HBC hHAB hHAC hHBC
    have hAh : A ∉ h.1 := fun hm => hhv (Boundary.eq_of_mem_mem hm hA)
    have hBh : B ∉ h.1 := fun hm => hhv (Boundary.eq_of_mem_mem hm hB)
    obtain ⟨HAB', hHAB'⟩ := hpull hA hB HAB hHAB
    obtain ⟨HAC', hHAC'⟩ := hpull hA hC HAC hHAC
    obtain ⟨HBC', hHBC'⟩ := hpull hB hC HBC hHBC
    have hcomm' := symSharpHL_mul_comm hAffSp hPlane (boundary_isLine_of_mem hA)
      (v.parallelClass_eq hA ▸ hC) (v.parallelClass_eq hA ▸ hB) hAh
      (v.parallelClass_eq hB ▸ hC) hBh (HLA := HAC') (HLB := HAB') (HBA_B := HBC')
      hHAC' hHAB' hHBC'
    let e := permCongrMulEquiv (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hA) hΔ hAh hΔh)
    rw [symDelta_eq_permCongr_symSharpHL hAffSp hPlane hhv hΔ hΔh hA hC,
        symDelta_eq_permCongr_symSharpHL hAffSp hPlane hhv hΔ hΔh hA hB]
    have hmul_img : ∀ S₁ S₂ : Set (Equiv.Perm A), (e '' S₁) * (e '' S₂) = e '' (S₁ * S₂) := by
      intro S₁ S₂
      ext y; simp only [Set.mem_mul, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul e a b⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (map_mul e a b).symm⟩
    rw [hmul_img, hmul_img, hcomm']
  have hVU : symDelta hAffSp hPlane hhv hΔ hΔh hV hU = symDelta hAffSp hPlane hhv hΔ hΔh hU hV :=
    hsym hU hV HUV hHUV
  have hWU : symDelta hAffSp hPlane hhv hΔ hΔh hW hU = symDelta hAffSp hPlane hhv hΔ hΔh hU hW :=
    hsym hU hW HUW hHUW
  have hWV : symDelta hAffSp hPlane hhv hΔ hΔh hW hV = symDelta hAffSp hPlane hhv hΔ hΔh hV hW :=
    hsym hV hW HVW hHVW
  have hH_mul_self : ∀ {A B : Set X} (hA : A ∈ v.1) (hB : B ∈ v.1) (H : Subgroup (Equiv.Perm Δ)),
      (H : Set (Equiv.Perm Δ)) = symDelta hAffSp hPlane hhv hΔ hΔh hA hB →
      symDelta hAffSp hPlane hhv hΔ hΔh hA hB * symDelta hAffSp hPlane hhv hΔ hΔh hA hB =
        symDelta hAffSp hPlane hhv hΔ hΔh hA hB := by
    intro A B hA hB H hH
    rw [← hH]
    ext x; simp only [Set.mem_mul, SetLike.mem_coe]
    exact ⟨fun ⟨a, ha, b, hb, hab⟩ => hab ▸ H.mul_mem ha hb,
           fun hx => ⟨x, hx, 1, H.one_mem, mul_one x⟩⟩
  have hcU := hcomm_at hU hV hW HUV HUW HVW hHUV hHUW hHVW
  have hcV := hcomm_at hV hW hU HVW HUV HUW hHVW (hHUV.trans hVU.symm) (hHUW.trans hWU.symm)
  -- Cyclic inclusions: UV*UW ⊆ VU*VW ⊆ WV*WU ⊆ UV*UW
  have h1 : symDelta hAffSp hPlane hhv hΔ hΔh hU hV * symDelta hAffSp hPlane hhv hΔ hΔh hU hW ⊆
      symDelta hAffSp hPlane hhv hΔ hΔh hV hU * symDelta hAffSp hPlane hhv hΔ hΔh hV hW := by
    calc symDelta hAffSp hPlane hhv hΔ hΔh hU hV * symDelta hAffSp hPlane hhv hΔ hΔh hU hW
        ⊆ symDelta hAffSp hPlane hhv hΔ hΔh hU hV *
          (symDelta hAffSp hPlane hhv hΔ hΔh hU hV * symDelta hAffSp hPlane hhv hΔ hΔh hV hW) :=
            Set.mul_subset_mul_left (symDelta_subset_mul hAffSp hPlane hhv hΔ hΔh hU hW hV)
      _ = (symDelta hAffSp hPlane hhv hΔ hΔh hU hV * symDelta hAffSp hPlane hhv hΔ hΔh hU hV) *
            symDelta hAffSp hPlane hhv hΔ hΔh hV hW := (mul_assoc _ _ _).symm
      _ = symDelta hAffSp hPlane hhv hΔ hΔh hV hU * symDelta hAffSp hPlane hhv hΔ hΔh hV hW := by
            rw [hH_mul_self hU hV HUV hHUV, hVU]
  have h2 : symDelta hAffSp hPlane hhv hΔ hΔh hV hU * symDelta hAffSp hPlane hhv hΔ hΔh hV hW ⊆
      symDelta hAffSp hPlane hhv hΔ hΔh hW hV * symDelta hAffSp hPlane hhv hΔ hΔh hW hU := by
    calc symDelta hAffSp hPlane hhv hΔ hΔh hV hU * symDelta hAffSp hPlane hhv hΔ hΔh hV hW
        = symDelta hAffSp hPlane hhv hΔ hΔh hV hW * symDelta hAffSp hPlane hhv hΔ hΔh hV hU := hcV
      _ ⊆ symDelta hAffSp hPlane hhv hΔ hΔh hV hW *
          (symDelta hAffSp hPlane hhv hΔ hΔh hV hW * symDelta hAffSp hPlane hhv hΔ hΔh hW hU) :=
            Set.mul_subset_mul_left (symDelta_subset_mul hAffSp hPlane hhv hΔ hΔh hV hU hW)
      _ = (symDelta hAffSp hPlane hhv hΔ hΔh hV hW * symDelta hAffSp hPlane hhv hΔ hΔh hV hW) *
            symDelta hAffSp hPlane hhv hΔ hΔh hW hU := (mul_assoc _ _ _).symm
      _ = symDelta hAffSp hPlane hhv hΔ hΔh hW hV * symDelta hAffSp hPlane hhv hΔ hΔh hW hU := by
            rw [hH_mul_self hV hW HVW hHVW, hWV]
  have h3 : symDelta hAffSp hPlane hhv hΔ hΔh hW hV * symDelta hAffSp hPlane hhv hΔ hΔh hW hU ⊆
      symDelta hAffSp hPlane hhv hΔ hΔh hU hV * symDelta hAffSp hPlane hhv hΔ hΔh hU hW := by
    calc symDelta hAffSp hPlane hhv hΔ hΔh hW hV * symDelta hAffSp hPlane hhv hΔ hΔh hW hU
        ⊆ (symDelta hAffSp hPlane hhv hΔ hΔh hW hU * symDelta hAffSp hPlane hhv hΔ hΔh hU hV) *
            symDelta hAffSp hPlane hhv hΔ hΔh hW hU :=
            Set.mul_subset_mul_right (symDelta_subset_mul hAffSp hPlane hhv hΔ hΔh hW hV hU)
      _ = (symDelta hAffSp hPlane hhv hΔ hΔh hU hW * symDelta hAffSp hPlane hhv hΔ hΔh hU hV) *
            symDelta hAffSp hPlane hhv hΔ hΔh hU hW := by rw [hWU]
      _ = (symDelta hAffSp hPlane hhv hΔ hΔh hU hV * symDelta hAffSp hPlane hhv hΔ hΔh hU hW) *
            symDelta hAffSp hPlane hhv hΔ hΔh hU hW := by rw [hcU]
      _ = symDelta hAffSp hPlane hhv hΔ hΔh hU hV *
            (symDelta hAffSp hPlane hhv hΔ hΔh hU hW * symDelta hAffSp hPlane hhv hΔ hΔh hU hW) :=
            mul_assoc _ _ _
      _ = symDelta hAffSp hPlane hhv hΔ hΔh hU hV * symDelta hAffSp hPlane hhv hΔ hΔh hU hW := by
            rw [hH_mul_self hU hW HUW hHUW]
  exact ⟨hcU, Set.Subset.antisymm h1 (h2.trans h3), Set.Subset.antisymm h2 (h3.trans h1)⟩

end SymDelta

end Liner
