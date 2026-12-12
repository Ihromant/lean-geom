import Mathlib.Data.Set.Basic

/-!
# Kline (1916): Axioms and Definitions for Double Elliptic Geometry

Formalization of Section 2 (Axioms I–X and Definitions 1–7) and Definition 8 of:
J. R. Kline, *Double Elliptic Geometry in Terms of Point and Order Alone*,
Annals of Mathematics, Vol. 18, No. 1 (Sep., 1916), pp. 31–44.

## Architecture
- `OrderRel P`: primitive ternary order relation `Betw A B C` ("A, B, C are in order ABC").
- Geometric definitions (`IsOpposite`, `segment`, `line`, `Collinear`, `triangleSides`,
  `triangleBoundary`, `triangleInterior`, `plane`, `Coplanar`, `NonCoplanar`,
  `tetrahedronFaces`, `tetrahedronInterior`, `space`) depend only on `OrderRel P`,
  so each axiom can be stated and tested independently in Section 8.
- Layered typeclasses (`KlineOrder` → `KlinePasch` → `KlinePlane` → `KlineSpace` →
  `KlineGeometry`) mirror Kline's exact section boundaries (Sections 3–6).
-/

namespace LeanGeom.Papers.Kline1916

/-- Primitive ternary order relation `Betw A B C` ("the points A, B, C are in order ABC"). -/
class OrderRel (P : Type*) where
  Betw : P → P → P → Prop

export OrderRel (Betw)

section Definitions

variable {P : Type*} [OrderRel P]

/-- Definition 1: `B` is an opposite of `A` if `A ≠ B` and `Betw A B C` is false for all `C`. -/
def IsOpposite (A B : P) : Prop :=
  A ≠ B ∧ ∀ C : P, ¬ Betw A B C

/-- Definition 2 (segment): the open segment `AB` is `{X | Betw A X B}`. -/
def segment (A B : P) : Set P :=
  {X | Betw A X B}

/-- Definition 2 (line): the line `AB` consists of `A`, `B`, their opposites, and all `X`
satisfying `XAB`, `AXB`, `ABX`, or `AX'B` for some opposite `X'` of `X`. -/
def line (A B : P) : Set P :=
  {X | X = A ∨ IsOpposite A X ∨ X = B ∨ IsOpposite B X ∨
    Betw X A B ∨ Betw A X B ∨ Betw A B X ∨
    ∃ X', IsOpposite X X' ∧ Betw A X' B}

/-- A set of points is a line if it equals `line A B` for distinct non-opposite `A, B`. -/
def IsLine (l : Set P) : Prop :=
  ∃ A B : P, A ≠ B ∧ ¬ IsOpposite A B ∧ l = line A B

/-- Three points are collinear if they lie on a common line. -/
def Collinear (A B C : P) : Prop :=
  ∃ l : Set P, IsLine l ∧ A ∈ l ∧ B ∈ l ∧ C ∈ l

/-- Definition 3 (sides): the union of the three open segments `AB`, `BC`, `CA`. -/
def triangleSides (A B C : P) : Set P :=
  segment A B ∪ segment B C ∪ segment C A

/-- Definition 3 (boundary / perimeter): the vertices and sides of triangle `ABC`. -/
def triangleBoundary (A B C : P) : Set P :=
  {A, B, C} ∪ triangleSides A B C

/-- Definition 4: the interior of triangle `ABC` is the set of points lying on a segment
whose endpoints belong to two different sides of `ABC`. -/
def triangleInterior (A B C : P) : Set P :=
  {X | ∃ M N : P,
    ((M ∈ segment A B ∧ N ∈ segment B C) ∨
     (M ∈ segment B C ∧ N ∈ segment C A) ∨
     (M ∈ segment C A ∧ N ∈ segment A B)) ∧
    (Betw M X N ∨ Betw N X M)}

/-- Definition 5: the plane `ABC` consists of all points collinear with two distinct
non-opposite points of the sides of triangle `ABC`. -/
def plane (A B C : P) : Set P :=
  {X | ∃ M N : P, M ∈ triangleSides A B C ∧ N ∈ triangleSides A B C ∧
    M ≠ N ∧ ¬ IsOpposite M N ∧ X ∈ line M N}

/-- A set of points is a plane if it equals `plane A B C` for three distinct non-collinear
points `A, B, C`. -/
def IsPlane (π : Set P) : Prop :=
  ∃ A B C : P, A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ ¬ Collinear A B C ∧ π = plane A B C

/-- Four points are coplanar if they lie in a common plane. -/
def Coplanar (A B C D : P) : Prop :=
  ∃ π : Set P, IsPlane π ∧ A ∈ π ∧ B ∈ π ∧ C ∈ π ∧ D ∈ π

/-- Four points are in general position (distinct, neither collinear nor coplanar). -/
def NonCoplanar (A B C D : P) : Prop :=
  A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D ∧
    ¬ (∃ l : Set P, IsLine l ∧ A ∈ l ∧ B ∈ l ∧ C ∈ l ∧ D ∈ l) ∧
    ¬ Coplanar A B C D

/-- Definition 6: the union of the four open faces of tetrahedron `ABCD`. -/
def tetrahedronFaces (A B C D : P) : Set P :=
  triangleInterior A B C ∪ triangleInterior B C D ∪
    triangleInterior C D A ∪ triangleInterior D A B

/-- Definition 7: the space `ABCD` consists of all points collinear with two distinct
non-opposite points of the faces of tetrahedron `ABCD`. -/
def space (A B C D : P) : Set P :=
  {X | ∃ M N : P, M ∈ tetrahedronFaces A B C D ∧ N ∈ tetrahedronFaces A B C D ∧
    M ≠ N ∧ ¬ IsOpposite M N ∧ X ∈ line M N}

/-- Definition 8: a point is interior to tetrahedron `ABCD` if it lies between two points
of different faces of `ABCD`. -/
def tetrahedronInterior (A B C D : P) : Set P :=
  {X | ∃ F G : P,
    ((F ∈ triangleInterior A B C ∧ G ∈ triangleInterior B C D) ∨
     (F ∈ triangleInterior A B C ∧ G ∈ triangleInterior C D A) ∨
     (F ∈ triangleInterior A B C ∧ G ∈ triangleInterior D A B) ∨
     (F ∈ triangleInterior B C D ∧ G ∈ triangleInterior C D A) ∨
     (F ∈ triangleInterior B C D ∧ G ∈ triangleInterior D A B) ∨
     (F ∈ triangleInterior C D A ∧ G ∈ triangleInterior D A B)) ∧
    (Betw F X G ∨ Betw G X F)}

end Definitions

section AxiomPredicates

variable (P : Type*) [OrderRel P]

/-- Axiom I: Every point has at least one opposite. -/
def AxiomI : Prop :=
  ∀ A : P, ∃ A' : P, IsOpposite A A'

/-- Axiom II: There exist two distinct non-opposite points. -/
def AxiomII : Prop :=
  ∃ A B : P, A ≠ B ∧ ¬ IsOpposite A B

/-- Axiom III: Order is symmetric (`ABC → CBA`). -/
def AxiomIII : Prop :=
  ∀ A B C : P, Betw A B C → Betw C B A

/-- Axiom IV: `ABC` and `A'` opposite to `A` imply `A'CB`. -/
def AxiomIV : Prop :=
  ∀ A B C A' : P, Betw A B C → IsOpposite A A' → Betw A' C B

/-- Axiom V: Transitivity (`ABC ∧ ACD → ABD`). -/
def AxiomV : Prop :=
  ∀ A B C D : P, Betw A B C → Betw A C D → Betw A B D

/-- Axiom VI: Existence of three non-collinear points (assuming three pairwise
distinct, pairwise non-opposite points exist). -/
def AxiomVI : Prop :=
  (∃ X Y Z : P, X ≠ Y ∧ Y ≠ Z ∧ X ≠ Z ∧
    ¬ IsOpposite X Y ∧ ¬ IsOpposite Y X ∧
    ¬ IsOpposite Y Z ∧ ¬ IsOpposite Z Y ∧
    ¬ IsOpposite X Z ∧ ¬ IsOpposite Z X) →
  ∃ A B C : P, A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ ¬ IsOpposite B A ∧ C ∉ line A B

/-- Axiom VII (Pasch-type axiom). -/
def AxiomVII : Prop :=
  ∀ A B C D E : P, D ∉ line A B → Betw A B C → Betw B E D →
    (∃ F : P, Betw D F A) → ∃ G : P, Betw C E G ∧ Betw D G A

/-- Axiom VIII: Existence of a point outside a plane (dimension ≥ 3). -/
def AxiomVIII : Prop :=
  (∃ X Y Z : P, X ≠ Y ∧ Y ≠ Z ∧ X ≠ Z ∧ ¬ Collinear X Y Z) →
    ∃ A B C D : P, A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ ¬ Collinear A B C ∧ D ∉ plane A B C

/-- Axiom IX: Closure in dimension ≤ 3. -/
def AxiomIX : Prop :=
  (∃ A B C D : P, NonCoplanar A B C D) →
    ∃ A B C D : P, NonCoplanar A B C D ∧
      ∀ X : P, ∃ M N : P, M ∈ space A B C D ∧ N ∈ space A B C D ∧
        M ≠ N ∧ ¬ IsOpposite M N ∧ X ∈ line M N

/-- Axiom X (Dedekind completeness on segments). -/
def AxiomX : Prop :=
  ∀ U V : P, ∀ S₁ S₂ : Set P,
    S₁ ∪ S₂ = segment U V →
    Disjoint S₁ S₂ →
    (∀ X ∈ S₁, ∀ Y ∈ S₂, ∀ Z ∈ S₂, ¬ Betw Y X Z) →
    (∀ X ∈ S₂, ∀ Y ∈ S₁, ∀ Z ∈ S₁, ¬ Betw Y X Z) →
    ∃ H : P, ∀ A ∈ S₁, A ≠ H → ∀ B ∈ S₂, B ≠ H → Betw A H B

end AxiomPredicates

section Typeclasses

/-- Axioms I–V (Section 3: linear order and antipodal structure). -/
class KlineOrder (P : Type*) extends OrderRel P where
  axiomI : ∀ A : P, ∃ A' : P, IsOpposite A A'
  axiomII : ∃ A B : P, A ≠ B ∧ ¬ IsOpposite A B
  axiomIII : ∀ {A B C : P}, Betw A B C → Betw C B A
  axiomIV : ∀ {A B C A' : P}, Betw A B C → IsOpposite A A' → Betw A' C B
  axiomV : ∀ {A B C D : P}, Betw A B C → Betw A C D → Betw A B D

/-- Axioms I–V and VII (Section 4: line determination). -/
class KlinePasch (P : Type*) extends KlineOrder P where
  axiomVII : ∀ {A B C D E : P}, D ∉ line A B → Betw A B C → Betw B E D →
    (∃ F : P, Betw D F A) → ∃ G : P, Betw C E G ∧ Betw D G A

/-- Axioms I–VII (Section 5: plane geometry). -/
class KlinePlane (P : Type*) extends KlinePasch P where
  axiomVI : (∃ X Y Z : P, X ≠ Y ∧ Y ≠ Z ∧ X ≠ Z ∧
      ¬ IsOpposite X Y ∧ ¬ IsOpposite Y X ∧
      ¬ IsOpposite Y Z ∧ ¬ IsOpposite Z Y ∧
      ¬ IsOpposite X Z ∧ ¬ IsOpposite Z X) →
    ∃ A B C : P, A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ ¬ IsOpposite B A ∧ C ∉ line A B

/-- Axioms I–IX (Section 6: 3-dimensional double elliptic space). -/
class KlineSpace (P : Type*) extends KlinePlane P where
  axiomVIII : (∃ X Y Z : P, X ≠ Y ∧ Y ≠ Z ∧ X ≠ Z ∧ ¬ Collinear X Y Z) →
    ∃ A B C D : P, A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ ¬ Collinear A B C ∧ D ∉ plane A B C
  axiomIX : (∃ A B C D : P, NonCoplanar A B C D) →
    ∃ A B C D : P, NonCoplanar A B C D ∧
      ∀ X : P, ∃ M N : P, M ∈ space A B C D ∧ N ∈ space A B C D ∧
        M ≠ N ∧ ¬ IsOpposite M N ∧ X ∈ line M N

/-- Axioms I–X (full categorical double elliptic 3-space). -/
class KlineGeometry (P : Type*) extends KlineSpace P where
  axiomX : ∀ U V : P, ∀ S₁ S₂ : Set P,
    S₁ ∪ S₂ = segment U V →
    Disjoint S₁ S₂ →
    (∀ X ∈ S₁, ∀ Y ∈ S₂, ∀ Z ∈ S₂, ¬ Betw Y X Z) →
    (∀ X ∈ S₂, ∀ Y ∈ S₁, ∀ Z ∈ S₁, ¬ Betw Y X Z) →
    ∃ H : P, ∀ A ∈ S₁, A ≠ H → ∀ B ∈ S₂, B ≠ H → Betw A H B

end Typeclasses

end LeanGeom.Papers.Kline1916
