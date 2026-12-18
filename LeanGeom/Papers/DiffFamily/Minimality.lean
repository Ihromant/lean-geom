import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import LeanGeom.Liner.Foundations.Morphisms
import LeanGeom.Papers.DiffFamily.BaseBlock

/-!
# Base Block and Difference Family Minimality (§2.4)

Formalization of Section 2.4 of I. Hetman,
*Algorithms for constructing difference families and Steiner systems S(2,k,v) on finite groups*.

## Main definitions
- `DiffFamily.invSet`: pointwise inverse `B⁻¹ = {b⁻¹ | b ∈ B}`.
- `DiffFamily.finsetLexLt`, `DiffFamily.finsetLexLe`: lexicographic order on `Finset G`
  matching `FixBS.compare` (the least element of the symmetric difference lies in the smaller set).
- `DiffFamily.IsMinimalNonAbelian` (Def 2.26): `B` is lex-minimal in `G[B]`.
- `DiffFamily.IsMinimalAbelian` (Def 2.25): `B` is lex-minimal in `G[B] ∪ G[B⁻¹]`.
- `DiffFamily.IsMirror` (Def 2.28): mirror of a family in an Abelian group.
- `DiffFamily.mapAut`: image of a family under a group automorphism `α : G ≃* G`.

## Main theorems
- `DiffFamily.diffSet_invSet` (Prop 2.24): in an Abelian group, `Δ(B⁻¹) = ΔB`.
- `DiffFamily.IsBaseBlock.map_invSet`: in an Abelian group, `B⁻¹` is a base block.
- `DiffFamily.IsDiffFamily.map_aut`: `Aut(G)` preserves difference families.
- `DiffFamily.IsDiffFamily.of_mirror`: mirrors preserve difference families in Abelian groups.
- `DiffFamily.toLiner_equiv_mapAut`, `DiffFamily.toLiner_equiv_nonAbelian_min`,
  `DiffFamily.toLiner_equiv_abelian_min` (Thm 2.30): `LinerEquiv` isomorphisms induced by
  automorphisms, left translations, and Abelian minimal forms.
-/

namespace DiffFamily

section InvSet

variable {G : Type*} [Group G] [DecidableEq G]

/-- Pointwise inverse `B⁻¹ = {b⁻¹ | b ∈ B}` of a finite subset `B ⊆ G`. -/
def invSet (B : Finset G) : Finset G :=
  B.image Inv.inv

@[simp]
lemma mem_invSet {x : G} {B : Finset G} : x ∈ invSet B ↔ x⁻¹ ∈ B := by
  simp only [invSet, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa only [inv_inv] using hb
  · intro h
    exact ⟨x⁻¹, h, inv_inv x⟩

@[simp]
lemma card_invSet (B : Finset G) : (invSet B).card = B.card :=
  Finset.card_image_of_injective B inv_injective

@[simp]
lemma invSet_invSet (B : Finset G) : invSet (invSet B) = B := by
  ext x
  simp

lemma invSet_nonempty {B : Finset G} (hB : B.Nonempty) : (invSet B).Nonempty :=
  hB.image Inv.inv

lemma invSet_leftTrans (g : G) (B : Finset G) :
    invSet (leftTrans g B) = rightTrans (invSet B) g⁻¹ := by
  ext x
  simp [mul_inv_rev]

end InvSet

section CommInvSet

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- Prop 2.24: In an Abelian group, `Δ(B⁻¹) = ΔB`. -/
theorem diffSet_invSet (B : Finset G) : diffSet (invSet B) = diffSet B := by
  ext d
  simp only [mem_diffSet, mem_invSet]
  constructor
  · rintro ⟨a, ha, c, hc, hne, rfl⟩
    refine ⟨c⁻¹, hc, a⁻¹, ha, fun h => hne (inv_injective h.symm), ?_⟩
    rw [inv_inv, mul_comm]
  · rintro ⟨a, ha, c, hc, hne, rfl⟩
    refine ⟨c⁻¹, by simpa using hc, a⁻¹, by simpa using ha,
      fun h => hne (inv_injective h.symm), ?_⟩
    rw [inv_inv, mul_comm]

lemma IsBaseBlock.map_invSet {B : Finset G} (hB : IsBaseBlock B) :
    IsBaseBlock (invSet B) := by
  refine ⟨invSet_nonempty hB.1, fun g hg => ?_⟩
  have hcard : (invSet B ∩ leftTrans g (invSet B)).card = (B ∩ leftTrans g⁻¹ B).card := by
    have heq : invSet B ∩ leftTrans g (invSet B) = invSet (B ∩ leftTrans g⁻¹ B) := by
      ext x
      simp [mul_comm]
    rw [heq, card_invSet]
  rw [hcard] at hg
  have hBeq := hB.2 g⁻¹ hg
  ext x
  have hx := Finset.ext_iff.mp hBeq x⁻¹
  simpa [mul_comm] using hx

end CommInvSet

section LexOrder

variable {G : Type*} [LinearOrder G]

/-- Lexicographic strict order on `Finset G` matching `FixBS.compare`:
`A < B` iff the smallest element where `A` and `B` differ belongs to `A`. -/
def finsetLexLt (A B : Finset G) : Prop :=
  ∃ x, x ∈ A ∧ x ∉ B ∧ ∀ y < x, (y ∈ A ↔ y ∈ B)

/-- Lexicographic non-strict order on `Finset G`. -/
def finsetLexLe (A B : Finset G) : Prop :=
  A = B ∨ finsetLexLt A B

lemma finsetLexLe_refl (A : Finset G) : finsetLexLe A A :=
  Or.inl rfl

lemma finsetLexLt_irrefl (A : Finset G) : ¬ finsetLexLt A A := by
  rintro ⟨x, hxA, hxnot, _⟩
  exact hxnot hxA

lemma finsetLexLt_asymm {A B : Finset G} (h : finsetLexLt A B) : ¬ finsetLexLt B A := by
  rintro ⟨y, hyB, hyA, hy⟩
  rcases h with ⟨x, hxA, hxB, hx⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hxB ((hy x hxy).mpr hxA)
  · exact hxB hyB
  · exact hyA ((hx y hyx).mpr hyB)

lemma finsetLexLt_trans {A B C : Finset G}
    (hAB : finsetLexLt A B) (hBC : finsetLexLt B C) : finsetLexLt A C := by
  rcases hAB with ⟨x, hxA, hxB, hx⟩
  rcases hBC with ⟨y, hyB, hyC, hy⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · refine ⟨x, hxA, fun hxC => hxB ((hy x hxy).mpr hxC), fun z hz => ?_⟩
    exact (hx z hz).trans (hy z (hz.trans hxy))
  · exact absurd hyB hxB
  · refine ⟨y, (hx y hyx).mpr hyB, hyC, fun z hz => ?_⟩
    exact (hx z (hz.trans hyx)).trans (hy z hz)

/-- Def 2.26: A block `B` is minimal (non-Abelian) if `B ≤ gB` for all `g ∈ G`. -/
def IsMinimalNonAbelian [Group G] [DecidableEq G] (B : Finset G) : Prop :=
  ∀ g : G, finsetLexLe B (leftTrans g B)

/-- Def 2.25: A block `B` is minimal (Abelian) if `B ≤ gB` and `B ≤ gB⁻¹` for all `g ∈ G`. -/
def IsMinimalAbelian [CommGroup G] [DecidableEq G] (B : Finset G) : Prop :=
  ∀ g : G, finsetLexLe B (leftTrans g B) ∧ finsetLexLe B (leftTrans g (invSet B))

end LexOrder

section AutomorphismsAndMirrors

variable {G : Type*} [Group G] [DecidableEq G]

/-- Image of a block under a group automorphism `α`. -/
def mapBlockAut (α : G ≃* G) (B : Finset G) : Finset G :=
  B.image α

/-- Image of a family of blocks under a group automorphism `α`. -/
def mapFamilyAut (α : G ≃* G) (ℱ : Finset (Finset G)) : Finset (Finset G) :=
  ℱ.image (mapBlockAut α)

@[simp]
lemma mem_mapBlockAut {α : G ≃* G} {B : Finset G} {x : G} :
    x ∈ mapBlockAut α B ↔ α.symm x ∈ B := by
  simp only [mapBlockAut, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa only [MulEquiv.symm_apply_apply] using hb
  · intro h
    exact ⟨α.symm x, h, α.apply_symm_apply x⟩

@[simp]
lemma card_mapBlockAut (α : G ≃* G) (B : Finset G) :
    (mapBlockAut α B).card = B.card :=
  Finset.card_image_of_injective B α.injective

lemma mapBlockAut_leftTrans (α : G ≃* G) (g : G) (B : Finset G) :
    mapBlockAut α (leftTrans g B) = leftTrans (α g) (mapBlockAut α B) := by
  ext x
  simp only [mem_mapBlockAut, mem_leftTrans]
  have : α.symm ((α g)⁻¹ * x) = g⁻¹ * α.symm x := by
    rw [map_mul, map_inv, MulEquiv.symm_apply_apply]
  rw [this]

lemma diffSet_mapBlockAut (α : G ≃* G) (B : Finset G) :
    diffSet (mapBlockAut α B) = (diffSet B).image α := by
  ext d
  simp only [mem_diffSet, mem_mapBlockAut, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, c, hc, hne, rfl⟩
    refine ⟨(α.symm a)⁻¹ * α.symm c, ?_, ?_⟩
    · exact ⟨α.symm a, ha, α.symm c, hc, fun h => hne (α.symm.injective h), rfl⟩
    · rw [map_mul, map_inv, α.apply_symm_apply, α.apply_symm_apply]
  · rintro ⟨e, ⟨a, ha, c, hc, hne, rfl⟩, rfl⟩
    refine ⟨α a, by simpa using ha, α c, by simpa using hc,
      fun h => hne (α.injective h), ?_⟩
    rw [map_mul, map_inv]

lemma IsBaseBlock.map_aut {B : Finset G} (hB : IsBaseBlock B) (α : G ≃* G) :
    IsBaseBlock (mapBlockAut α B) := by
  refine ⟨hB.1.image α, fun g hg => ?_⟩
  have hcard : (mapBlockAut α B ∩ leftTrans g (mapBlockAut α B)).card =
      (B ∩ leftTrans (α.symm g) B).card := by
    have heq : mapBlockAut α B ∩ leftTrans g (mapBlockAut α B) =
        mapBlockAut α (B ∩ leftTrans (α.symm g) B) := by
      ext x
      simp only [Finset.mem_inter, mem_mapBlockAut, mem_leftTrans]
      have : α.symm (g⁻¹ * x) = (α.symm g)⁻¹ * α.symm x := by rw [map_mul, map_inv]
      rw [this]
    rw [heq, card_mapBlockAut]
  rw [hcard] at hg
  have hBeq := hB.2 (α.symm g) hg
  calc mapBlockAut α B
      = mapBlockAut α (leftTrans (α.symm g) B) := by rw [← hBeq]
    _ = leftTrans (α (α.symm g)) (mapBlockAut α B) := mapBlockAut_leftTrans α _ B
    _ = leftTrans g (mapBlockAut α B) := by rw [α.apply_symm_apply]

lemma IsDiffFamily.map_aut [Fintype G] {ℱ : Finset (Finset G)} (hℱ : IsDiffFamily ℱ) (α : G ≃* G) :
    IsDiffFamily (mapFamilyAut α ℱ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro B' hB'
    rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
    exact (hℱ.1.1 B hB).map_aut α
  · intro B₁' hB₁' B₂' hB₂' hne
    rw [Finset.mem_coe, mapFamilyAut, Finset.mem_image] at hB₁' hB₂'
    rcases hB₁' with ⟨B₁, hB₁, rfl⟩
    rcases hB₂' with ⟨B₂, hB₂, rfl⟩
    have hBne : B₁ ≠ B₂ := fun h => hne (congrArg (mapBlockAut α) h)
    change Disjoint (diffSet (mapBlockAut α B₁)) (diffSet (mapBlockAut α B₂))
    rw [diffSet_mapBlockAut, diffSet_mapBlockAut, Finset.disjoint_left]
    intro d hd₁ hd₂
    rcases Finset.mem_image.mp hd₁ with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp hd₂ with ⟨e₂, he₂, heq⟩
    have he : e₁ = e₂ := α.injective heq.symm
    subst he
    exact Finset.disjoint_left.mp (hℱ.1.2 hB₁ hB₂ hBne) he₁ he₂
  · ext d
    simp only [familyDiffSet, mapFamilyAut, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, hd⟩
      rw [diffSet_mapBlockAut, Finset.mem_image] at hd
      rcases hd with ⟨e, he, rfl⟩
      intro h1
      have he1 : e = 1 := α.injective (h1.trans (map_one α).symm)
      exact one_not_mem_diffSet B (he1 ▸ he)
    · intro hd1
      have hsymm : α.symm d ∈ familyDiffSet ℱ := by
        rw [hℱ.2, Finset.mem_erase]
        refine ⟨fun h => hd1 ?_, Finset.mem_univ _⟩
        calc d = α (α.symm d) := (α.apply_symm_apply d).symm
          _ = α 1 := by rw [h]
          _ = 1 := map_one α
      rw [familyDiffSet, Finset.mem_biUnion] at hsymm
      rcases hsymm with ⟨B, hB, he⟩
      refine ⟨mapBlockAut α B, ⟨B, hB, rfl⟩, ?_⟩
      rw [diffSet_mapBlockAut, Finset.mem_image]
      exact ⟨α.symm d, he, α.apply_symm_apply d⟩

lemma lineFamily_leftTrans_replace {ℱ : Finset (Finset G)} (g : Finset G → G) :
    lineFamily (ℱ.image (fun B => leftTrans (g B) B)) = lineFamily ℱ := by
  ext S
  simp only [lineFamily, blockOrbit, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, h, rfl⟩
    exact ⟨B, hB, h * g B, by rw [leftTrans_mul]⟩
  · rintro ⟨B, hB, h, rfl⟩
    exact ⟨leftTrans (g B) B, ⟨B, hB, rfl⟩, h * (g B)⁻¹, by
      rw [← leftTrans_mul, inv_mul_cancel_right]⟩

/-- Helper: two difference families with identical `lineFamily` produce isomorphic liners. -/
noncomputable def toLinerEquivOfLineFamilyEq [Fintype G] {ℱ₁ ℱ₂ : Finset (Finset G)}
    (hℱ₁ : IsDiffFamily ℱ₁) (hc₁ : ∀ B ∈ ℱ₁, 2 ≤ B.card)
    (hℱ₂ : IsDiffFamily ℱ₂) (hc₂ : ∀ B ∈ ℱ₂, 2 ≤ B.card)
    (hline : lineFamily ℱ₁ = lineFamily ℱ₂) :
    @Liner.LinerEquiv G G (toLiner ℱ₁ hℱ₁ hc₁) (toLiner ℱ₂ hℱ₂ hc₂) :=
  @Liner.LinerEquiv.mk G G (toLiner ℱ₁ hℱ₁ hc₁) (toLiner ℱ₂ hℱ₂ hc₂) (Equiv.refl G) (by
    intro x y z
    change @Liner.L G (toLiner ℱ₂ hℱ₂ hc₂) x y z ↔ @Liner.L G (toLiner ℱ₁ hℱ₁ hc₁) x y z
    have h1 := (@Liner.lines_axioms G (toLiner ℱ₁ hℱ₁ hc₁)).2.2 x y z
    have h2 := (@Liner.lines_axioms G (toLiner ℱ₂ hℱ₂ hc₂)).2.2 x y z
    simp only [h2, h1, toLiner_isLine_iff, hline])

/-- Thm 2.30 (automorphism part): Applying `α ∈ Aut(G)` to a difference family produces
an isomorphic `k`-liner. -/
noncomputable def toLinerEquivMapAut [Fintype G] {ℱ : Finset (Finset G)}
    (hℱ : IsDiffFamily ℱ) (hc : ∀ B ∈ ℱ, 2 ≤ B.card) (α : G ≃* G) :
    @Liner.LinerEquiv G G (toLiner ℱ hℱ hc)
      (toLiner (mapFamilyAut α ℱ) (hℱ.map_aut α) (by
        intro B' hB'
        rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
        simpa [card_mapBlockAut] using hc B hB)) :=
  @Liner.LinerEquiv.mk G G (toLiner ℱ hℱ hc)
    (toLiner (mapFamilyAut α ℱ) (hℱ.map_aut α) _) α.toEquiv (by
    intro x y z
    have hc' : ∀ B' ∈ mapFamilyAut α ℱ, 2 ≤ B'.card := by
      intro B' hB'
      rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
      simpa [card_mapBlockAut] using hc B hB
    change @Liner.L G (toLiner (mapFamilyAut α ℱ) (hℱ.map_aut α) hc') (α x) (α y) (α z) ↔
      @Liner.L G (toLiner ℱ hℱ hc) x y z
    have h1 := (@Liner.lines_axioms G (toLiner ℱ hℱ hc)).2.2 x y z
    have h2 := (@Liner.lines_axioms G (toLiner (mapFamilyAut α ℱ) (hℱ.map_aut α) hc')).2.2
      (α x) (α y) (α z)
    rw [h1, h2]
    have hxz : α x = α z ↔ x = z := α.injective.eq_iff
    have hxy : α y = α x ↔ y = x := α.injective.eq_iff
    simp only [hxz, hxy, toLiner_isLine_iff]
    refine and_congr Iff.rfl (imp_congr (not_congr hxz) ?_)
    constructor
    · rintro ⟨S, hS, hxS, hyS, hzS⟩
      rcases Set.mem_iUnion₂.mp hS with ⟨B', hB', g, rfl⟩
      rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
      refine ⟨(leftTrans (α.symm g) B : Set G),
        Set.mem_iUnion₂.mpr ⟨B, hB, α.symm g, rfl⟩, ?_, ?_, ?_⟩
      · rw [Finset.mem_coe, mem_leftTrans] at hxS ⊢
        have hmem := mem_mapBlockAut.mp hxS
        simpa [map_mul, map_inv, MulEquiv.symm_apply_apply] using hmem
      · rw [Finset.mem_coe, mem_leftTrans] at hyS ⊢
        have hmem := mem_mapBlockAut.mp hyS
        simpa [map_mul, map_inv, MulEquiv.symm_apply_apply] using hmem
      · rw [Finset.mem_coe, mem_leftTrans] at hzS ⊢
        have hmem := mem_mapBlockAut.mp hzS
        simpa [map_mul, map_inv, MulEquiv.symm_apply_apply] using hmem
    · rintro ⟨S, hS, hxS, hyS, hzS⟩
      rcases Set.mem_iUnion₂.mp hS with ⟨B, hB, g, rfl⟩
      refine ⟨(leftTrans (α g) (mapBlockAut α B) : Set G),
        Set.mem_iUnion₂.mpr ⟨mapBlockAut α B, Finset.mem_image_of_mem _ hB, α g, rfl⟩,
        ?_, ?_, ?_⟩
      · rw [Finset.mem_coe, mem_leftTrans] at hxS ⊢
        rw [mem_mapBlockAut, map_mul, map_inv, MulEquiv.symm_apply_apply,
          MulEquiv.symm_apply_apply]
        exact hxS
      · rw [Finset.mem_coe, mem_leftTrans] at hyS ⊢
        rw [mem_mapBlockAut, map_mul, map_inv, MulEquiv.symm_apply_apply,
          MulEquiv.symm_apply_apply]
        exact hyS
      · rw [Finset.mem_coe, mem_leftTrans] at hzS ⊢
        rw [mem_mapBlockAut, map_mul, map_inv, MulEquiv.symm_apply_apply,
          MulEquiv.symm_apply_apply]
        exact hzS)

end AutomorphismsAndMirrors

section AbelianMirrors

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- Def 2.28: `ℱ'` is a mirror of `ℱ` if each block `B ∈ ℱ` is replaced by `B` or `B⁻¹`. -/
def IsMirror (ℱ ℱ' : Finset (Finset G)) : Prop :=
  ∃ μ : Finset G → Bool, ℱ' = ℱ.image (fun B => if μ B then invSet B else B)

/-- In an Abelian group, any mirror of a difference family is a difference family. -/
theorem IsDiffFamily.of_mirror {ℱ ℱ' : Finset (Finset G)}
    (hℱ : IsDiffFamily ℱ) (hm : IsMirror ℱ ℱ') : IsDiffFamily ℱ' := by
  rcases hm with ⟨μ, rfl⟩
  have hdiff : ∀ B : Finset G, diffSet (if μ B then invSet B else B) = diffSet B := by
    intro B
    cases μ B <;> simp [diffSet_invSet]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro B' hB'
    rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
    cases μ B
    · exact hℱ.1.1 B hB
    · exact (hℱ.1.1 B hB).map_invSet
  · intro B₁' hB₁' B₂' hB₂' hne
    rw [Finset.mem_coe, Finset.mem_image] at hB₁' hB₂'
    rcases hB₁' with ⟨B₁, hB₁, rfl⟩
    rcases hB₂' with ⟨B₂, hB₂, rfl⟩
    have hBne : B₁ ≠ B₂ := fun h => hne (by subst h; rfl)
    change Disjoint (diffSet _) (diffSet _)
    rw [hdiff B₁, hdiff B₂]
    exact hℱ.1.2 hB₁ hB₂ hBne
  · ext d
    simp only [familyDiffSet, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, hd⟩
      rw [hdiff B] at hd
      rw [← hℱ.2]
      exact Finset.mem_biUnion.mpr ⟨B, hB, hd⟩
    · intro hd
      rw [← hℱ.2, familyDiffSet, Finset.mem_biUnion] at hd
      rcases hd with ⟨B, hB, hdB⟩
      refine ⟨if μ B then invSet B else B, ⟨B, hB, rfl⟩, ?_⟩
      rwa [hdiff B]

end AbelianMirrors

end DiffFamily
