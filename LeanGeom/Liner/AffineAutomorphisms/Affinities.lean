import Mathlib.Algebra.Ring.Aut
import LeanGeom.Liner.Foundations
import LeanGeom.Liner.Axioms
import LeanGeom.Liner.Parallelity
import LeanGeom.Liner.Spread
import LeanGeom.Liner.Automorphisms
import LeanGeom.Liner.ParallelProjections
import LeanGeom.Liner.Vectors
import LeanGeom.Liner.Scalars
import LeanGeom.Liner.VectorAlgebra
import LeanGeom.Liner.Isomorphisms

/-!
# Affinities, Portionalities, and Scalarities in Affine Spaces (Chapter 19, §19.2)

This file formalizes §19.2 of *Liner Geometry*:
- Definition 19.2.1 & 19.2.5 (`IsAffinity`, `IsPortionality`, `IsScalarity`)
- Proposition 19.2.2 (`IsParacentral.isAffinity`, `IsAffinity.isPortionality`,
  `IsPortionality.isScalarity`)
- Theorem 19.2.3 (`isAffinity_tfae_of_isDesarguesian`)
- Proposition 19.2.6 (`affSubgroup`, `affPSubgroup`, `affSSubgroup` and normality)
- Proposition 19.2.12 (`scalarAutHom`, `scalarAutHom_ker`)
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- Definition 19.2.1 (1) & 19.2.5: An automorphism `A` of an affine space is an *affinity*
if for every line `L`, its restriction `equivRestrict A L` is a line affinity. -/
def IsAffinity (A : LinerEquiv X X) : Prop :=
  ∀ L : Set X, IsLine L → IsLineAffinity (equivRestrict A L)

/-- Definition 19.2.1 (2): An automorphism `A` of an affine space is a *portionality*
if `AffEquiv (A x) (A y) (A z) x y z` for every line triple `x, y, z`. -/
def IsPortionality (A : LinerEquiv X X) : Prop :=
  ∀ x y z : X, IsLineTriple x y z → AffEquiv (A x) (A y) (A z) x y z

/-- Definition 19.2.1 (3): An automorphism `A` of an affine space is a *scalarity*
if `AffEquiv (A x) (A y) (A z) x y z` for every Desarguesian line triple `x, y, z`. -/
def IsScalarity (A : LinerEquiv X X) : Prop :=
  ∀ x y z : X, IsDesarguesianTriple x y z → AffEquiv (A x) (A y) (A z) x y z

/-- Helper: if `A` is a paracentral automorphism and `d` is the direction of its moved lines,
then `A` fixes every line in `d` and its restriction to any line `L ∉ d` is a line projection. -/
private lemma paracentral_restrict_isLineProj (hAffSp : IsAffineSpace X)
    {A : LinerEquiv X X} {d : Boundary X} (hdir : ∀ x : X, dirLine x d = dirLine (A x) d)
    {L : Set X} (hL : IsLine L) (hLd : L ∉ d.1) :
    IsLineProj (equivRestrict A L) := by
  have hL' : IsLine (A '' L) := (A.isLine_image_iff L).mpr hL
  have hL'd : A '' L ∉ d.1 := by
    intro hmem
    have hsub : L ⊆ A '' L := by
      intro x hxL
      have hAx : A x ∈ A '' L := ⟨x, hxL, rfl⟩
      have hEq : dirLine (A x) d = A '' L := dirLine_eq_of_mem hmem hAx
      rw [← hdir x] at hEq
      exact hEq ▸ mem_dirLine x d
    have hEq : L = A '' L := by
      obtain ⟨a, ha, b, hb, hab⟩ := hL.exists_two_ne
      exact hL.eq_of_mem_two hL' ha hb (hsub ha) (hsub hb) hab
    exact hLd (hEq ▸ hmem)
  have hnotSub : ¬ IsDirSubparallel d (A '' L) := by
    rw [isDirSubparallel_iff_exists_subset hAffSp.isProaffine hAffSp.isRegular
      (isFlat_of_isLine hL') (by obtain ⟨a, ha, _⟩ := hL'.exists_two_ne; exact ⟨a, ha⟩)]
    rintro ⟨K, hKd, hKsub⟩
    have hK : IsLine K := boundary_isLine_of_mem hKd
    obtain ⟨a, ha, b, hb, hab⟩ := hK.exists_two_ne
    have hEq : K = A '' L := hK.eq_of_mem_two hL' ha hb (hKsub ha) (hKsub hb) hab
    exact hL'd (hEq ▸ hKd)
  have hEqRel : equivRestrict A L = dirProjRel L (A '' L) d := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨hxL, hy⟩
      dsimp only at hxL hy
      subst hy
      exact ⟨hxL, ⟨x, hxL, rfl⟩, hdir x⟩
    · rintro ⟨hxL, hyL', hxy⟩
      refine ⟨hxL, ?_⟩
      have hAx : A x ∈ A '' L := ⟨x, hxL, rfl⟩
      have hAx_d : A x ∈ dirLine x d := by rw [hdir x]; exact mem_dirLine (A x) d
      have hy_d : y ∈ dirLine x d := by rw [hxy]; exact mem_dirLine y d
      by_contra hne
      have hline_eq : A '' L = dirLine x d :=
        hL'.eq_of_mem_two (dirLine_isLine x d) hyL' hAx hy_d hAx_d hne
      exact hL'd (hline_eq ▸ dirLine_mem x d)
  have hproj := (dirProjRel_isParallelProjIn hAffSp (isFlat_of_isLine hL)
    (isFlat_of_isLine hL') hnotSub).2
  refine ⟨⟨d, hEqRel ▸ hproj⟩, ?_, ?_⟩
  · rw [equivRestrict_fst_image]; exact hL
  · rw [equivRestrict_snd_image]; exact hL'

/-- Proposition 19.2.2 (1): Every paracentral automorphism of an affine space is an affinity. -/
theorem IsParacentral.isAffinity (hAffSp : IsAffineSpace X) {A : LinerEquiv X X}
    (hA : IsParacentral A) : IsAffinity A := by
  intro L hL
  by_cases hA1 : A = 1
  · subst hA1
    rw [equivRestrict_one]
    exact idRel_isLineAffinity hAffSp hL
  · have hex : ∃ x₀ : X, A x₀ ≠ x₀ := by
      by_contra hall
      push Not at hall
      exact hA1 (LinerEquiv.ext hall)
    obtain ⟨x₀, hx₀⟩ := hex
    have hL₀ : IsLine (line x₀ (A x₀)) := ⟨x₀, A x₀, hx₀.symm, rfl⟩
    let d : Boundary X := Boundary.ofSpreading (hAffSp.isSpreadingLine hL₀)
    have hL₀d : line x₀ (A x₀) ∈ d.1 := Boundary.mem_ofSpreading (hAffSp.isSpreadingLine hL₀)
    have hdir : ∀ x : X, dirLine x d = dirLine (A x) d := by
      intro x
      by_cases hAx : A x = x
      · rw [hAx]
      · have hpar : IsParallel (line x (A x)) (line x₀ (A x₀)) :=
          hA (line x (A x)) ⟨x, hAx, rfl⟩ (line x₀ (A x₀)) ⟨x₀, hx₀, rfl⟩
        have hmem : line x (A x) ∈ d.1 := by
          rw [← d.parallelClass_eq hL₀d]
          exact ⟨⟨x, A x, Ne.symm hAx, rfl⟩, hpar⟩
        rw [dirLine_eq_of_mem hmem (refl_left x (A x)),
          dirLine_eq_of_mem hmem (refl_right x (A x))]
    by_cases hLd : L ∈ d.1
    · have hAL : A '' L = L := by
        have hsub : A '' L ⊆ L := by
          rintro _ ⟨x, hxL, rfl⟩
          have hEq : dirLine x d = L := dirLine_eq_of_mem hLd hxL
          rw [hdir x] at hEq
          exact hEq ▸ mem_dirLine (A x) d
        have hL' : IsLine (A '' L) := (A.isLine_image_iff L).mpr hL
        obtain ⟨a, ha, b, hb, hab⟩ := hL'.exists_two_ne
        exact hL'.eq_of_mem_two hL ha hb (hsub ha) (hsub hb) hab
      obtain ⟨o, ho, a, ha, hoa⟩ := hL.exists_two_ne
      have hne_univ : L ≠ Set.univ := by
        intro huniv
        have hrk2 : rank (Set.univ : Set X) = 2 := by
          rw [← huniv]
          exact ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
        have h3 := hAffSp.three_le_rank
        rw [hrk2] at h3
        norm_num at h3
      have hex_b : ∃ b : X, b ∉ L := by
        by_contra hall
        push Not at hall
        exact hne_univ (Set.eq_univ_of_forall hall)
      obtain ⟨b, hbL⟩ := hex_b
      have hob : o ≠ b := fun h => hbL (h ▸ ho)
      let Λ := line o b
      have hΛ : IsLine Λ := ⟨o, b, hob, rfl⟩
      have hΛd : Λ ∉ d.1 := by
        intro hmem
        have hEq : Λ = L := by
          rw [← dirLine_eq_of_mem hmem (refl_left o b), dirLine_eq_of_mem hLd ho]
        exact hbL (hEq ▸ refl_right o b)
      have haΛ : a ∉ Λ := by
        intro haΛ
        have hEq : L = Λ := hL.eq_of_mem_two hΛ ho ha (refl_left o b) haΛ hoa
        exact hbL (hEq ▸ refl_right o b)
      have hconc : Concurrent L Λ :=
        Concurrent.of_inter_nonempty_ne hL hΛ (fun h => hbL (h ▸ refl_right o b))
          ⟨o, ho, refl_left o b⟩
      obtain ⟨B, ⟨hBproj, hBdom, hBrng, _⟩, _⟩ :=
        existsUnique_lineProj_of_paraconcurrent hAffSp hL hΛ (Or.inl hconc) ha haΛ
          (refl_right o b) hbL
      have hA'proj : IsLineProj (equivRestrict A Λ) :=
        paracentral_restrict_isLineProj hAffSp hdir hΛ hΛd
      let C := relConj A (relInv B)
      have hCproj : IsLineProj C := A.isLineProj_relConj (hBproj.relInv hAffSp)
      have hBinj : IsPartialInj B := hBproj.isPartialInj hAffSp
      have hEq : equivRestrict A L = relComp C (relComp (equivRestrict A Λ) B) := by
        ext ⟨x, y⟩
        constructor
        · rintro ⟨hxL, hy⟩
          dsimp only at hxL hy
          subst hy
          have hxdom : x ∈ Prod.fst '' B := hBdom.symm ▸ hxL
          obtain ⟨⟨x₁, u⟩, hxuB, hx₁⟩ := hxdom
          simp only at hx₁; subst hx₁
          have huΛ : u ∈ Λ := hBrng ▸ ⟨(x₁, u), hxuB, rfl⟩
          refine ⟨A u, ⟨u, hxuB, huΛ, rfl⟩, ?_⟩
          change (A.symm (A x₁), A.symm (A u)) ∈ B
          rw [A.symm_apply_apply, A.symm_apply_apply]
          exact hxuB
        · rintro ⟨v, ⟨u, hxuB, huΛ, hv⟩, hvyC⟩
          have hxL : x ∈ L := hBdom ▸ ⟨(x, u), hxuB, rfl⟩
          have hvyB : (A.symm y, A.symm v) ∈ B := hvyC
          dsimp only at hv
          rw [hv, A.symm_apply_apply] at hvyB
          have hxy : A.symm y = x := hBinj.2 (A.symm y) x u hvyB hxuB
          refine ⟨hxL, ?_⟩
          rw [← hxy, A.apply_symm_apply]
      refine ⟨equivRestrict_isPartialInj A L, ?_, ?_, ?_⟩
      · rw [equivRestrict_fst_image]; exact hL
      · rw [equivRestrict_snd_image, hAL]; exact hL
      · rw [hEq]
        exact InLineAffMonoid.comp (InLineAffMonoid.of_lineProj hCproj)
          (InLineAffMonoid.comp (InLineAffMonoid.of_lineProj hA'proj)
            (InLineAffMonoid.of_lineProj hBproj))
    · have hproj := paracentral_restrict_isLineProj hAffSp hdir hL hLd
      exact ⟨hproj.isPartialInj hAffSp, hproj.2.1, hproj.2.2, InLineAffMonoid.of_lineProj hproj⟩

/-- Proposition 19.2.2 (2): Every affinity is a portionality. -/
theorem IsAffinity.isPortionality (hAffSp : IsAffineSpace X) {A : LinerEquiv X X}
    (hA : IsAffinity A) : IsPortionality A := by
  intro x y z hxyz
  have haff : IsLineAffinity (equivRestrict A (line x z)) := hA (line x z) hxyz.isLine
  have h1 : AffEquiv x y z (A x) (A y) (A z) :=
    ⟨equivRestrict A (line x z), haff, ⟨refl_left x z, rfl⟩, ⟨hxyz.2, rfl⟩, ⟨refl_right x z, rfl⟩⟩
  exact AffEquiv.symm hAffSp h1

/-- Proposition 19.2.2 (3): Every portionality is a scalarity. -/
theorem IsPortionality.isScalarity {A : LinerEquiv X X} (hA : IsPortionality A) :
    IsScalarity A :=
  fun x y z h => hA x y z h.1

/-- Theorem 19.2.3: In a Desarguesian affine space, affinities, portionalities, and scalarities
coincide. -/
theorem isAffinity_tfae_of_isDesarguesian (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    (A : LinerEquiv X X) :
    List.TFAE [IsAffinity A, IsPortionality A, IsScalarity A] := by
  tfae_have 1 → 2 := fun h => h.isPortionality hAffSp
  tfae_have 2 → 3 := fun h => h.isScalarity
  tfae_have 3 → 1 := by
    intro hSc L hL
    obtain ⟨o, ho, u, hu, hou⟩ := hL.exists_two_ne
    have hAoAu : A o ≠ A u := fun h => hou (A.injective h)
    obtain ⟨P₁, P₂, _, hB, hBdom, hBrng, hBo, hBu⟩ :=
      exists_lineAffinity_two_points hAffSp hou hAoAu
    set B := relComp P₂ P₁
    have hLou : line o u = L := hL.line_eq ho hu hou
    have hLA : line (A o) (A u) = A '' L := by
      rw [← A.image_line o u, hLou]
    rw [hLou] at hBdom
    rw [hLA] at hBrng
    have hEq : equivRestrict A L = B := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨hxL, hy⟩
        dsimp only at hxL hy
        subst hy
        have hxdom : x ∈ Prod.fst '' B := hBdom.symm ▸ hxL
        obtain ⟨⟨x₁, b⟩, hxbB, hx₁⟩ := hxdom
        simp only at hx₁; subst hx₁
        have hbAL : b ∈ A '' L := hBrng ▸ ⟨(x₁, b), hxbB, rfl⟩
        have hlt : IsLineTriple o x₁ u := ⟨hou, hLou.symm ▸ hxL⟩
        have hdt : IsDesarguesianTriple o x₁ u :=
          (isDesarguesian_iff_forall_isDesarguesianTriple hAffSp).mp hDes o x₁ u hlt
        have hAffA : AffEquiv (A o) (A x₁) (A u) o x₁ u := hSc o x₁ u hdt
        have hAffB : AffEquiv o x₁ u (A o) b (A u) := ⟨B, hB, hBo, hxbB, hBu⟩
        have hAffAB : AffEquiv (A o) (A x₁) (A u) (A o) b (A u) :=
          AffEquiv.trans hou hAffA hAffB
        have huniq :=
          (isDesarguesian_iff_existsUnique_affEquiv hAffSp).mp hDes (A o) b (A u) (A o) (A u)
            ⟨hAoAu, hLA.symm ▸ hbAL⟩ hAoAu
        have hAx_eq_b : A x₁ = b :=
          huniq.unique ⟨hLA.symm ▸ ⟨x₁, hxL, rfl⟩, hAffAB⟩
            ⟨hLA.symm ▸ hbAL, AffEquiv.refl hAffSp ⟨hAoAu, hLA.symm ▸ hbAL⟩⟩
        exact hAx_eq_b.symm ▸ hxbB
      · intro hxyB
        have hxL : x ∈ L := hBdom ▸ ⟨(x, y), hxyB, rfl⟩
        have hyAL : y ∈ A '' L := hBrng ▸ ⟨(x, y), hxyB, rfl⟩
        have hlt : IsLineTriple o x u := ⟨hou, hLou.symm ▸ hxL⟩
        have hdt : IsDesarguesianTriple o x u :=
          (isDesarguesian_iff_forall_isDesarguesianTriple hAffSp).mp hDes o x u hlt
        have hAffA : AffEquiv (A o) (A x) (A u) o x u := hSc o x u hdt
        have hAffB : AffEquiv o x u (A o) y (A u) := ⟨B, hB, hBo, hxyB, hBu⟩
        have hAffAB : AffEquiv (A o) (A x) (A u) (A o) y (A u) :=
          AffEquiv.trans hou hAffA hAffB
        have huniq :=
          (isDesarguesian_iff_existsUnique_affEquiv hAffSp).mp hDes (A o) y (A u) (A o) (A u)
            ⟨hAoAu, hLA.symm ▸ hyAL⟩ hAoAu
        have hAx_eq_y : A x = y :=
          huniq.unique ⟨hLA.symm ▸ ⟨x, hxL, rfl⟩, hAffAB⟩
            ⟨hLA.symm ▸ hyAL, AffEquiv.refl hAffSp ⟨hAoAu, hLA.symm ▸ hyAL⟩⟩
        exact ⟨hxL, hAx_eq_y.symm⟩
    rw [hEq]
    exact hB
  tfae_finish

/-- Helper: `equivRestrict A⁻¹ (A '' L) = relInv (equivRestrict A L)`. -/
private lemma equivRestrict_inv_image (A : LinerEquiv X X) (L : Set X) :
    equivRestrict A⁻¹ (A '' L) = relInv (equivRestrict A L) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨a, haL, hax⟩, hy⟩
    dsimp only at hax hy
    subst hax; subst hy
    refine ⟨?_, ?_⟩
    · change (A⁻¹ : LinerEquiv X X) (A a) ∈ L
      rw [LinerEquiv.inv_apply, A.symm_apply_apply]
      exact haL
    · change A a = A ((A⁻¹ : LinerEquiv X X) (A a))
      rw [LinerEquiv.inv_apply, A.symm_apply_apply]
  · rintro ⟨hyL, hxy⟩
    dsimp only at hyL hxy
    refine ⟨⟨y, hyL, hxy.symm⟩, ?_⟩
    dsimp only
    rw [LinerEquiv.inv_apply, hxy, A.symm_apply_apply]

/-- Helper: `relConj B (equivRestrict A L) = equivRestrict (B * A * B⁻¹) (B '' L)`. -/
private lemma relConj_equivRestrict (A B : LinerEquiv X X) (L : Set X) :
    relConj B (equivRestrict A L) = equivRestrict (B * A * B⁻¹) (B '' L) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hxL, hxy⟩
    refine ⟨⟨B.symm x, hxL, B.apply_symm_apply x⟩, ?_⟩
    rw [LinerEquiv.mul_apply, LinerEquiv.mul_apply, LinerEquiv.inv_apply, ← hxy,
      B.apply_symm_apply]
  · rintro ⟨⟨a, haL, hax⟩, hy⟩
    dsimp only at hax hy
    subst hax; subst hy
    refine ⟨by dsimp only; rw [B.symm_apply_apply]; exact haL, ?_⟩
    dsimp only
    rw [LinerEquiv.mul_apply, LinerEquiv.mul_apply, LinerEquiv.inv_apply,
      B.symm_apply_apply, B.symm_apply_apply]

/-- Proposition 19.2.6: The subgroup `Aff(X)` of all affinities of an affine space `X`. -/
def affSubgroup (hAffSp : IsAffineSpace X) : Subgroup (LinerEquiv X X) where
  carrier := {A | IsAffinity A}
  one_mem' L hL := by rw [equivRestrict_one]; exact idRel_isLineAffinity hAffSp hL
  mul_mem' {A B} hA hB L hL := by
    rw [equivRestrict_mul]
    have hBL : IsLine (B '' L) := (B.isLine_image_iff L).mpr hL
    have h1 := hB L hL
    have h2 := hA (B '' L) hBL
    exact h1.comp h2 (by rw [equivRestrict_snd_image, equivRestrict_fst_image])
  inv_mem' {A} hA L hL := by
    have hL' : IsLine (A.symm '' L) := (A.symm.isLine_image_iff L).mpr hL
    have hEq : A '' (A.symm '' L) = L := A.image_symm_image L
    have h1 := (hA (A.symm '' L) hL').relInv hAffSp
    rw [← equivRestrict_inv_image A (A.symm '' L), hEq] at h1
    exact h1

/-- Proposition 19.2.6: `Aff(X)` is a normal subgroup of `Aut(X)`. -/
theorem affSubgroup_normal (hAffSp : IsAffineSpace X) : (affSubgroup hAffSp).Normal where
  conj_mem A hA B L hL := by
    have hL' : IsLine (B.symm '' L) := (B.symm.isLine_image_iff L).mpr hL
    have h1 : IsLineAffinity (relConj B (equivRestrict A (B.symm '' L))) :=
      B.isLineAffinity_relConj (hA (B.symm '' L) hL')
    rw [relConj_equivRestrict, B.image_symm_image] at h1
    exact h1

/-- Proposition 19.2.6: The subgroup `Aff_P(X)` of all portionalities of an affine space `X`. -/
def affPSubgroup (hAffSp : IsAffineSpace X) : Subgroup (LinerEquiv X X) where
  carrier := {A | IsPortionality A}
  one_mem' x y z hxyz := AffEquiv.refl hAffSp hxyz
  mul_mem' {A B} hA hB x y z hxyz := by
    have hBxyz : IsLineTriple (B x) (B y) (B z) := (B.isLineTriple_iff x y z).mpr hxyz
    exact AffEquiv.trans hBxyz.ne (hA (B x) (B y) (B z) hBxyz) (hB x y z hxyz)
  inv_mem' {A} hA x y z hxyz := by
    have hAxyz : IsLineTriple (A.symm x) (A.symm y) (A.symm z) :=
      (A.symm.isLineTriple_iff x y z).mpr hxyz
    have h := hA (A.symm x) (A.symm y) (A.symm z) hAxyz
    rw [A.apply_symm_apply, A.apply_symm_apply, A.apply_symm_apply] at h
    exact AffEquiv.symm hAffSp h

/-- Proposition 19.2.6: `Aff_P(X)` is a normal subgroup of `Aut(X)`. -/
theorem affPSubgroup_normal (hAffSp : IsAffineSpace X) : (affPSubgroup hAffSp).Normal where
  conj_mem A hA B x y z hxyz := by
    have h1 := hA (B.symm x) (B.symm y) (B.symm z) ((B.symm.isLineTriple_iff x y z).mpr hxyz)
    have h2 := (B.affEquiv_iff _ _ _ _ _ _).mpr h1
    simpa only [LinerEquiv.mul_apply, LinerEquiv.inv_apply, B.apply_symm_apply] using h2

/-- Proposition 19.2.6: The subgroup `Aff_S(X)` of all scalarities of an affine space `X`. -/
def affSSubgroup (hAffSp : IsAffineSpace X) : Subgroup (LinerEquiv X X) where
  carrier := {A | IsScalarity A}
  one_mem' x y z hxyz := AffEquiv.refl hAffSp hxyz.1
  mul_mem' {A B} hA hB x y z hxyz := by
    have hBxyz : IsDesarguesianTriple (B x) (B y) (B z) :=
      (B.isDesarguesianTriple_iff x y z).mpr hxyz
    exact AffEquiv.trans hBxyz.1.ne (hA (B x) (B y) (B z) hBxyz) (hB x y z hxyz)
  inv_mem' {A} hA x y z hxyz := by
    have hAxyz : IsDesarguesianTriple (A.symm x) (A.symm y) (A.symm z) :=
      (A.symm.isDesarguesianTriple_iff x y z).mpr hxyz
    have h := hA (A.symm x) (A.symm y) (A.symm z) hAxyz
    rw [A.apply_symm_apply, A.apply_symm_apply, A.apply_symm_apply] at h
    exact AffEquiv.symm hAffSp h

/-- Proposition 19.2.6: `Aff_S(X)` is a normal subgroup of `Aut(X)`. -/
theorem affSSubgroup_normal (hAffSp : IsAffineSpace X) : (affSSubgroup hAffSp).Normal where
  conj_mem A hA B x y z hxyz := by
    have h1 := hA (B.symm x) (B.symm y) (B.symm z)
      ((B.symm.isDesarguesianTriple_iff x y z).mpr hxyz)
    have h2 := (B.affEquiv_iff _ _ _ _ _ _).mpr h1
    simpa only [LinerEquiv.mul_apply, LinerEquiv.inv_apply, B.apply_symm_apply] using h2

/-- Proposition 19.2.6: `Aff(X) ≤ Aff_P(X) ≤ Aff_S(X)`, with equality when `X` is Desarguesian. -/
theorem affSubgroup_le_and_eq (hAffSp : IsAffineSpace X) :
    affSubgroup hAffSp ≤ affPSubgroup hAffSp ∧
    affPSubgroup hAffSp ≤ affSSubgroup hAffSp ∧
    (IsDesarguesian X →
      affSubgroup hAffSp = affPSubgroup hAffSp ∧ affPSubgroup hAffSp = affSSubgroup hAffSp) := by
  refine ⟨fun _ h => h.isPortionality hAffSp, fun _ h => h.isScalarity, fun hDes => ?_⟩
  constructor
  · ext A
    exact (isAffinity_tfae_of_isDesarguesian hAffSp hDes A).out 1 2
  · ext A
    exact (isAffinity_tfae_of_isDesarguesian hAffSp hDes A).out 2 3

/-- Helper: `e.mapScalar` is a ring automorphism of `Scalar X` with `scalarDivisionRing hAffSp`
for any affine space `X` (Thalesian or not). -/
noncomputable def LinerEquiv.mapScalarRingAut (hAffSp : IsAffineSpace X) (A : LinerEquiv X X) :
    letI := scalarDivisionRing hAffSp
    RingAut (Scalar X) := by
  letI : DivisionRing (Scalar X) := scalarDivisionRing hAffSp
  by_cases hTh : IsThalesian X
  · have hprops := linerEquiv_map_props hAffSp hAffSp hTh A
    have hring : scalarDivisionRing hAffSp = thalesianScalarDivisionRing hAffSp hTh := by
      simp [scalarDivisionRing, hTh]
    refine { A.mapScalar with
      map_mul' := fun s t => by
        have hm := hprops.1 s t
        rwa [← hring] at hm
      map_add' := fun s t => by
        have ha := hprops.2.1 s t
        rwa [← hring] at ha }
  · have hEqId : A.mapScalar = Equiv.refl (Scalar X) := by
      refine Equiv.ext fun s => Subtype.ext ?_
      have h01 : s.1 = zeroScalar X ∨ s.1 = oneScalar X := by
        by_contra h
        push Not at h
        exact hTh (isThalesian_of_exists_scalar_ne_zero_ne_one hAffSp ⟨s.1, s.2, h.1, h.2⟩)
      rcases h01 with h0 | h1
      · change tripleConj A s.1 = s.1
        rw [h0, tripleConj_zeroScalar]
      · change tripleConj A s.1 = s.1
        obtain ⟨a, c, hac⟩ := hAffSp.exists_two_ne
        rw [h1, oneScalar_eq_portion hAffSp hac, tripleConj_portion]
        exact (oneScalar_eq_portion hAffSp (fun h => hac (A.injective h))).symm.trans
          (oneScalar_eq_portion hAffSp hac)
    exact { A.mapScalar with
      map_mul' := fun s t => by rw [hEqId]; rfl
      map_add' := fun s t => by rw [hEqId]; rfl }

lemma LinerEquiv.mapScalarRingAut_apply (hAffSp : IsAffineSpace X) (A : LinerEquiv X X)
    (s : Scalar X) :
    (A.mapScalarRingAut hAffSp s).1 = tripleConj A s.1 := by
  unfold LinerEquiv.mapScalarRingAut
  split_ifs <;> rfl

/-- Proposition 19.2.12: The group homomorphism `Aut(X) →* Aut(ℝ_X)`
induced by `A ↦ A.mapScalar`. -/
noncomputable def scalarAutHom (hAffSp : IsAffineSpace X) :
    letI := scalarDivisionRing hAffSp
    LinerEquiv X X →* RingAut (Scalar X) := by
  letI := scalarDivisionRing hAffSp
  exact
    { toFun := fun A => A.mapScalarRingAut hAffSp
      map_one' := RingEquiv.ext fun s => Subtype.ext <| by
        rw [LinerEquiv.mapScalarRingAut_apply]
        rfl
      map_mul' := fun A B => RingEquiv.ext fun s => Subtype.ext <| by
        rw [LinerEquiv.mapScalarRingAut_apply]
        change tripleConj (A * B) s.1 = (A.mapScalarRingAut hAffSp (B.mapScalarRingAut hAffSp s)).1
        rw [LinerEquiv.mapScalarRingAut_apply, LinerEquiv.mapScalarRingAut_apply]
        rfl }

/-- Proposition 19.2.12: The kernel of `scalarAutHom` coincides with the subgroup `Aff_S(X)`
of scalarities. -/
theorem scalarAutHom_ker (hAffSp : IsAffineSpace X) :
    (scalarAutHom hAffSp).ker = affSSubgroup hAffSp := by
  let := scalarDivisionRing hAffSp
  ext A
  simp only [MonoidHom.mem_ker]
  constructor
  · intro hA x y z hxyz
    let s : Scalar X := ⟨portion x y z, x, y, z, hxyz, rfl⟩
    have hs : (scalarAutHom hAffSp A s).1 = s.1 := congrArg (fun f => (f s).1) hA
    rw [show (scalarAutHom hAffSp A s).1 = tripleConj A s.1 from
      LinerEquiv.mapScalarRingAut_apply hAffSp A s] at hs
    rw [tripleConj_portion] at hs
    exact (portion_eq_portion_iff hAffSp ((A.isLineTriple_iff x y z).mpr hxyz.1) hxyz.1).mp hs
  · intro hSc
    refine RingEquiv.ext fun s => Subtype.ext ?_
    rw [show (scalarAutHom hAffSp A s).1 = tripleConj A s.1 from
      LinerEquiv.mapScalarRingAut_apply hAffSp A s]
    change tripleConj A s.1 = s.1
    obtain ⟨x, y, z, hxyz, hs_eq⟩ := s.2
    rw [hs_eq, tripleConj_portion]
    exact (portion_eq_portion_iff hAffSp ((A.isLineTriple_iff x y z).mpr hxyz.1) hxyz.1).mpr
      (hSc x y z hxyz)

end Liner
