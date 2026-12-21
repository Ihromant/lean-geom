import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import LeanGeom.Liner.Foundations.Morphisms
import LeanGeom.Papers.DiffFamily.Minimality
import LeanGeom.Papers.GSpace.BaseBlock

/-!
# Minimality and Semilinear Automorphisms on Finite G-Spaces (§3 & §5)

Formalization of block minimality, semilinear `G`-space automorphisms, and
Theorem `iso-min` of I. Hetman, T. Banakh, A. Ravsky,
*Algorithms for constructing Steiner systems on finite G-spaces*.

## Main definitions
- `GSpace.GSpaceAut`: semilinear `G`-space automorphism `(toEquiv : X ≃ X, autG : G ≃* G)`
  satisfying `toEquiv (g • x) = autG g • toEquiv x`.
- `GSpace.mapBlock`, `GSpace.mapFamily`: action of `GSpaceAut` on blocks and families.
- `GSpace.IsMinimal`: `B` is lex-minimal in its `G`-orbit `Orb(B)`.
- `GSpace.IsMinimized`: every block in `ℱ` is minimal.

## Main theorems
- `GSpace.IsBaseBlock.map_aut`: `GSpaceAut` preserves base blocks.
- `GSpace.IsDiffFamily.map_aut`: `GSpaceAut` preserves difference families.
- `GSpace.toLinerEquivOfLineFamilyEq`: families with identical `lineFamily` give
  isomorphic liners.
- `GSpace.toLinerEquivMapAut` (Theorem `iso-min`): applying `φ : GSpaceAut G X` to a
  difference family produces an isomorphic liner.
-/

namespace GSpace

section GSpaceAut

/-- A semilinear automorphism of a `G`-space `X`: a bijection `toEquiv : X ≃ X` paired
with a group automorphism `autG : G ≃* G` such that `toEquiv (g • x) = autG g • toEquiv x`.
When `autG = MulEquiv.refl G`, this is an ordinary `G`-equivariant automorphism. -/
structure GSpaceAut (G X : Type*) [Group G] [MulAction G X] where
  toEquiv : X ≃ X
  autG : G ≃* G
  map_smul' : ∀ (g : G) (x : X), toEquiv (g • x) = autG g • toEquiv x

variable {G X : Type*} [Group G] [MulAction G X]

lemma GSpaceAut.map_smul (φ : GSpaceAut G X) (g : G) (x : X) :
    φ.toEquiv (g • x) = φ.autG g • φ.toEquiv x :=
  φ.map_smul' g x

lemma GSpaceAut.symm_map_smul (φ : GSpaceAut G X) (g : G) (x : X) :
    φ.toEquiv.symm (g • x) = φ.autG.symm g • φ.toEquiv.symm x := by
  apply φ.toEquiv.injective
  rw [φ.toEquiv.apply_symm_apply, φ.map_smul, φ.autG.apply_symm_apply,
    φ.toEquiv.apply_symm_apply]

/-- Image of a block under a semilinear `G`-space automorphism `φ`. -/
def mapBlock [DecidableEq X] (φ : GSpaceAut G X) (B : Finset X) : Finset X :=
  B.image φ.toEquiv

/-- Image of a family of blocks under `φ`. -/
def mapFamily [DecidableEq X] (φ : GSpaceAut G X) (ℱ : Finset (Finset X)) : Finset (Finset X) :=
  ℱ.image (mapBlock φ)

@[simp]
lemma mem_mapBlock [DecidableEq X] {φ : GSpaceAut G X} {B : Finset X} {x : X} :
    x ∈ mapBlock φ B ↔ φ.toEquiv.symm x ∈ B := by
  simp only [mapBlock, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa only [Equiv.symm_apply_apply] using hb
  · intro h
    exact ⟨φ.toEquiv.symm x, h, φ.toEquiv.apply_symm_apply x⟩

@[simp]
lemma card_mapBlock [DecidableEq X] (φ : GSpaceAut G X) (B : Finset X) :
    (mapBlock φ B).card = B.card :=
  Finset.card_image_of_injective B φ.toEquiv.injective

lemma mapBlock_smulBlock [DecidableEq X] (φ : GSpaceAut G X) (g : G) (B : Finset X) :
    mapBlock φ (smulBlock g B) = smulBlock (φ.autG g) (mapBlock φ B) := by
  ext x
  simp only [mem_mapBlock, mem_smulBlock]
  rw [φ.symm_map_smul, map_inv, MulEquiv.symm_apply_apply]

lemma IsBaseBlock.map_aut [DecidableEq X] {B : Finset X} (hB : IsBaseBlock G B)
    (φ : GSpaceAut G X) : IsBaseBlock G (mapBlock φ B) := by
  intro g hg
  have hcard : (mapBlock φ B ∩ smulBlock g (mapBlock φ B)).card =
      (B ∩ smulBlock (φ.autG.symm g) B).card := by
    have heq : mapBlock φ B ∩ smulBlock g (mapBlock φ B) =
        mapBlock φ (B ∩ smulBlock (φ.autG.symm g) B) := by
      ext x
      simp only [Finset.mem_inter, mem_mapBlock, mem_smulBlock]
      rw [φ.symm_map_smul, map_inv]
    rw [heq, card_mapBlock]
  rw [hcard] at hg
  have hBeq := hB (φ.autG.symm g) hg
  calc smulBlock g (mapBlock φ B)
      = smulBlock (φ.autG (φ.autG.symm g)) (mapBlock φ B) := by rw [φ.autG.apply_symm_apply]
    _ = mapBlock φ (smulBlock (φ.autG.symm g) B) := (mapBlock_smulBlock φ _ B).symm
    _ = mapBlock φ B := by rw [hBeq]

lemma diffSet_mapBlock [Fintype G] [DecidableEq X] (φ : GSpaceAut G X) (B : Finset X) :
    diffSet G (mapBlock φ B) = (diffSet G B).image (fun p => (φ.toEquiv p.1, φ.toEquiv p.2)) := by
  ext ⟨a, b⟩
  simp only [mem_diffSet, mem_mapBlock, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨g, x, hx, y, hy, hne, rfl, rfl⟩
    refine ⟨φ.toEquiv.symm (g • x), φ.toEquiv.symm (g • y), ?_,
      Prod.ext (φ.toEquiv.apply_symm_apply _) (φ.toEquiv.apply_symm_apply _)⟩
    refine ⟨φ.autG.symm g, φ.toEquiv.symm x, hx, φ.toEquiv.symm y, hy,
      fun h => hne (φ.toEquiv.symm.injective h), ?_, ?_⟩
    · exact (φ.symm_map_smul g x).symm
    · exact (φ.symm_map_smul g y).symm
  · rintro ⟨u, v, ⟨g, x, hx, y, hy, hne, rfl, rfl⟩, heq⟩
    have ha : φ.toEquiv (g • x) = a := congrArg Prod.fst heq
    have hb : φ.toEquiv (g • y) = b := congrArg Prod.snd heq
    refine ⟨φ.autG g, φ.toEquiv x, by simpa using hx, φ.toEquiv y, by simpa using hy,
      fun h => hne (φ.toEquiv.injective h), ?_, ?_⟩
    · rw [← φ.map_smul, ha]
    · rw [← φ.map_smul, hb]

lemma IsDiffFamily.map_aut [Fintype G] [Fintype X] [DecidableEq X]
    {ℱ : Finset (Finset X)} (hℱ : IsDiffFamily G ℱ) (φ : GSpaceAut G X) :
    IsDiffFamily G (mapFamily φ ℱ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro B' hB'
    rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
    exact (hℱ.1.1 B hB).map_aut φ
  · intro B₁' hB₁' B₂' hB₂' hne
    rw [Finset.mem_coe, mapFamily, Finset.mem_image] at hB₁' hB₂'
    rcases hB₁' with ⟨B₁, hB₁, rfl⟩
    rcases hB₂' with ⟨B₂, hB₂, rfl⟩
    have hBne : B₁ ≠ B₂ := fun h => hne (congrArg (mapBlock φ) h)
    change Disjoint (diffSet G (mapBlock φ B₁)) (diffSet G (mapBlock φ B₂))
    rw [diffSet_mapBlock, diffSet_mapBlock, Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨q₂, hq₂, heq⟩
    have hq : q₁ = q₂ := Prod.ext
      (φ.toEquiv.injective (congrArg Prod.fst heq.symm))
      (φ.toEquiv.injective (congrArg Prod.snd heq.symm))
    subst hq
    exact Finset.disjoint_left.mp (hℱ.1.2 hB₁ hB₂ hBne) hq₁ hq₂
  · ext ⟨a, b⟩
    simp only [familyDiffSet, mapFamily, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_offDiag, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, hd⟩
      rw [diffSet_mapBlock, Finset.mem_image] at hd
      rcases hd with ⟨⟨u, v⟩, huv, heq⟩
      have ha : φ.toEquiv u = a := congrArg Prod.fst heq
      have hb : φ.toEquiv v = b := congrArg Prod.snd heq
      rcases (mem_diffSet G).mp huv with ⟨g, x, _, y, _, hxy, h1, h2⟩
      dsimp only at h1 h2
      intro hab
      apply hxy
      apply MulAction.injective g
      dsimp only
      rw [h1, h2]
      exact φ.toEquiv.injective (ha.trans (hab.trans hb.symm))
    · intro hab
      have hsymm : (φ.toEquiv.symm a, φ.toEquiv.symm b) ∈ familyDiffSet G ℱ := by
        rw [hℱ.2, Finset.mem_offDiag]
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, fun h => hab (φ.toEquiv.symm.injective h)⟩
      rw [familyDiffSet, Finset.mem_biUnion] at hsymm
      rcases hsymm with ⟨B, hB, hd⟩
      refine ⟨mapBlock φ B, ⟨B, hB, rfl⟩, ?_⟩
      rw [diffSet_mapBlock, Finset.mem_image]
      exact ⟨(φ.toEquiv.symm a, φ.toEquiv.symm b), hd,
        Prod.ext (φ.toEquiv.apply_symm_apply a) (φ.toEquiv.apply_symm_apply b)⟩

end GSpaceAut

section Minimality

variable (G : Type*) {X : Type*} [Group G] [MulAction G X] [LinearOrder X] [DecidableEq X]

/-- A block `B` is minimal in `X` if `B ≤_{lex} g • B` for all `g ∈ G`. -/
def IsMinimal (B : Finset X) : Prop :=
  ∀ g : G, DiffFamily.finsetLexLe B (smulBlock g B)

/-- A family `ℱ` is minimized if every block in `ℱ` is minimal. -/
def IsMinimized (ℱ : Finset (Finset X)) : Prop :=
  ∀ B ∈ ℱ, IsMinimal G B

end Minimality

section LinerEquiv

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X] [Fintype X] [DecidableEq X]

/-- Two difference families with identical `lineFamily` produce isomorphic liners. -/
noncomputable def toLinerEquivOfLineFamilyEq {ℱ₁ ℱ₂ : Finset (Finset X)}
    (hℱ₁ : IsDiffFamily G ℱ₁) (hc₁ : ∀ B ∈ ℱ₁, 2 ≤ B.card)
    (hℱ₂ : IsDiffFamily G ℱ₂) (hc₂ : ∀ B ∈ ℱ₂, 2 ≤ B.card)
    (hline : lineFamily G ℱ₁ = lineFamily G ℱ₂) :
    @Liner.LinerEquiv X X (toLiner G ℱ₁ hℱ₁ hc₁) (toLiner G ℱ₂ hℱ₂ hc₂) :=
  @Liner.LinerEquiv.mk X X (toLiner G ℱ₁ hℱ₁ hc₁) (toLiner G ℱ₂ hℱ₂ hc₂) (Equiv.refl X) (by
    intro x y z
    change @Liner.L X (toLiner G ℱ₂ hℱ₂ hc₂) x y z ↔ @Liner.L X (toLiner G ℱ₁ hℱ₁ hc₁) x y z
    have h1 := (@Liner.lines_axioms X (toLiner G ℱ₁ hℱ₁ hc₁)).2.2 x y z
    have h2 := (@Liner.lines_axioms X (toLiner G ℱ₂ hℱ₂ hc₂)).2.2 x y z
    simp only [h2, h1, toLiner_isLine_iff, hline])

/-- Theorem `iso-min`: Applying any semilinear `G`-space automorphism `φ : GSpaceAut G X`
to a difference family produces an isomorphic liner. -/
noncomputable def toLinerEquivMapAut {ℱ : Finset (Finset X)}
    (hℱ : IsDiffFamily G ℱ) (hc : ∀ B ∈ ℱ, 2 ≤ B.card) (φ : GSpaceAut G X) :
    @Liner.LinerEquiv X X (toLiner G ℱ hℱ hc)
      (toLiner G (mapFamily φ ℱ) (hℱ.map_aut φ) (by
        intro B' hB'
        rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
        simpa [card_mapBlock] using hc B hB)) :=
  @Liner.LinerEquiv.mk X X (toLiner G ℱ hℱ hc)
    (toLiner G (mapFamily φ ℱ) (hℱ.map_aut φ) _) φ.toEquiv (by
    intro x y z
    have hc' : ∀ B' ∈ mapFamily φ ℱ, 2 ≤ B'.card := by
      intro B' hB'
      rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
      simpa [card_mapBlock] using hc B hB
    change @Liner.L X (toLiner G (mapFamily φ ℱ) (hℱ.map_aut φ) hc')
        (φ.toEquiv x) (φ.toEquiv y) (φ.toEquiv z) ↔
      @Liner.L X (toLiner G ℱ hℱ hc) x y z
    have h1 := (@Liner.lines_axioms X (toLiner G ℱ hℱ hc)).2.2 x y z
    have h2 := (@Liner.lines_axioms X (toLiner G (mapFamily φ ℱ) (hℱ.map_aut φ) hc')).2.2
      (φ.toEquiv x) (φ.toEquiv y) (φ.toEquiv z)
    rw [h1, h2]
    have hxz : φ.toEquiv x = φ.toEquiv z ↔ x = z := φ.toEquiv.injective.eq_iff
    have hxy : φ.toEquiv y = φ.toEquiv x ↔ y = x := φ.toEquiv.injective.eq_iff
    simp only [hxz, hxy, toLiner_isLine_iff]
    refine and_congr Iff.rfl (imp_congr (not_congr hxz) ?_)
    constructor
    · rintro ⟨S, hS, hxS, hyS, hzS⟩
      rcases Set.mem_iUnion₂.mp hS with ⟨B', hB', g, rfl⟩
      rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
      refine ⟨(smulBlock (φ.autG.symm g) B : Set X),
        Set.mem_iUnion₂.mpr ⟨B, hB, φ.autG.symm g, rfl⟩, ?_, ?_, ?_⟩
      · rw [Finset.mem_coe, mem_smulBlock] at hxS ⊢
        have hmem := mem_mapBlock.mp hxS
        simpa [φ.symm_map_smul, map_inv, Equiv.symm_apply_apply] using hmem
      · rw [Finset.mem_coe, mem_smulBlock] at hyS ⊢
        have hmem := mem_mapBlock.mp hyS
        simpa [φ.symm_map_smul, map_inv, Equiv.symm_apply_apply] using hmem
      · rw [Finset.mem_coe, mem_smulBlock] at hzS ⊢
        have hmem := mem_mapBlock.mp hzS
        simpa [φ.symm_map_smul, map_inv, Equiv.symm_apply_apply] using hmem
    · rintro ⟨S, hS, hxS, hyS, hzS⟩
      rcases Set.mem_iUnion₂.mp hS with ⟨B, hB, g, rfl⟩
      refine ⟨(smulBlock (φ.autG g) (mapBlock φ B) : Set X),
        Set.mem_iUnion₂.mpr ⟨mapBlock φ B, Finset.mem_image_of_mem _ hB, φ.autG g, rfl⟩,
        ?_, ?_, ?_⟩
      · rw [Finset.mem_coe, mem_smulBlock] at hxS ⊢
        rw [mem_mapBlock, φ.symm_map_smul, map_inv, MulEquiv.symm_apply_apply,
          Equiv.symm_apply_apply]
        exact hxS
      · rw [Finset.mem_coe, mem_smulBlock] at hyS ⊢
        rw [mem_mapBlock, φ.symm_map_smul, map_inv, MulEquiv.symm_apply_apply,
          Equiv.symm_apply_apply]
        exact hyS
      · rw [Finset.mem_coe, mem_smulBlock] at hzS ⊢
        rw [mem_mapBlock, φ.symm_map_smul, map_inv, MulEquiv.symm_apply_apply,
          Equiv.symm_apply_apply]
        exact hzS)

end LinerEquiv

end GSpace
