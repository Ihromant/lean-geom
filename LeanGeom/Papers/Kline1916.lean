import LeanGeom.Papers.Kline1916.Axioms
import LeanGeom.Papers.Kline1916.LinearOrder
import LeanGeom.Papers.Kline1916.Triangles
import LeanGeom.Papers.Kline1916.Plane
import LeanGeom.Papers.Kline1916.Tetrahedra
import LeanGeom.Papers.Kline1916.Space

/-!
# Kline (1916): Double Elliptic Geometry in Terms of Point and Order Alone

Barrel file and full API index for the Lean 4 formalization of Sections 2–6 (Axioms I–X,
Definitions 1–8, and Theorems 1–46) of:
J. R. Kline, *Double Elliptic Geometry in Terms of Point and Order Alone*,
Annals of Mathematics, Vol. 18, No. 1 (Sep., 1916), pp. 31–44.

## Modules
- `LeanGeom.Papers.Kline1916.Axioms` — Primitive `OrderRel`, Definitions 1–8, Axioms I–X,
  and layered typeclasses `KlineOrder` → `KlinePasch` → `KlinePlane` → `KlineSpace` →
  `KlineGeometry`.
- `LeanGeom.Papers.Kline1916.LinearOrder` — Sections 3–4 (Theorems 1–20): antipodal map `opp`,
  linear order, and line determination.
- `LeanGeom.Papers.Kline1916.Triangles` — Section 5 (Theorems 21–32): order trichotomy,
  Pasch's theorems, and triangle interiors.
- `LeanGeom.Papers.Kline1916.Plane` — Section 5 (Theorems 33–36): plane determination,
  line-in-plane closure, and coplanar line intersection.
- `LeanGeom.Papers.Kline1916.Tetrahedra` — Section 6 (Theorems 37–39): points outside planes
  and tetrahedron interiors.
- `LeanGeom.Papers.Kline1916.Space` — Section 6 (Theorems 40–46): tetrahedron surfaces,
  3-space closure and uniqueness, and plane intersection.

## API Index (`LeanGeom.Papers.Kline1916`)

### `Axioms.lean` (Section 2: Definitions 1–8, Axioms I–X, Typeclasses)
- `class OrderRel (P : Type*)`: `Betw : P → P → P → Prop` (exported).
- `def IsOpposite (A B : P) : Prop := A ≠ B ∧ ∀ C : P, ¬ Betw A B C` (Def 1).
- `def segment (A B : P) : Set P := {X | Betw A X B}` (Def 2).
- `def line (A B : P) : Set P` (Def 2): `{X | X = A ∨ IsOpposite A X ∨ X = B ∨ IsOpposite B X ∨`
  `Betw X A B ∨ Betw A X B ∨ Betw A B X ∨ ∃ X', IsOpposite X X' ∧ Betw A X' B}`.
- `def IsLine (l : Set P) : Prop := ∃ A B : P, A ≠ B ∧ ¬ IsOpposite A B ∧ l = line A B`.
- `def Collinear (A B C : P) : Prop := ∃ l : Set P, IsLine l ∧ A ∈ l ∧ B ∈ l ∧ C ∈ l`.
- `def triangleSides (A B C : P) : Set P := segment A B ∪ segment B C ∪ segment C A` (Def 3).
- `def triangleBoundary (A B C : P) : Set P := {A, B, C} ∪ triangleSides A B C` (Def 3).
- `def triangleInterior (A B C : P) : Set P` (Def 4): points on a segment joining two different
  sides of `ABC`.
- `def plane (A B C : P) : Set P` (Def 5): `{X | ∃ M N : P, M ∈ triangleSides A B C ∧`
  `N ∈ triangleSides A B C ∧ M ≠ N ∧ ¬ IsOpposite M N ∧ X ∈ line M N}`.
- `def IsPlane (π : Set P) : Prop`: `∃ A B C : P, A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ ¬ Collinear A B C ∧`
  `π = plane A B C`.
- `def Coplanar (A B C D : P) : Prop := ∃ π : Set P, IsPlane π ∧ A ∈ π ∧ B ∈ π ∧ C ∈ π ∧ D ∈ π`.
- `def NonCoplanar (A B C D : P) : Prop`: pairwise distinct, not all on one line, `¬ Coplanar`.
- `def tetrahedronFaces (A B C D : P) : Set P` (Def 6):
  `triangleInterior A B C ∪ triangleInterior B C D`
  `∪ triangleInterior C D A ∪ triangleInterior D A B`.
- `def space (A B C D : P) : Set P` (Def 7): `{X | ∃ M N : P, M ∈ tetrahedronFaces A B C D ∧`
  `N ∈ tetrahedronFaces A B C D ∧ M ≠ N ∧ ¬ IsOpposite M N ∧ X ∈ line M N}`.
- `def tetrahedronInterior (A B C D : P) : Set P` (Def 8): points between two points of different
  faces of `ABCD`.
- `AxiomI`–`AxiomX (P : Type*) [OrderRel P] : Prop`: standalone predicates for Axioms I–X.
- `class KlineOrder (P : Type*) extends OrderRel P`: Axioms I–V.
- `class KlinePasch (P : Type*) extends KlineOrder P`: adds Axiom VII.
- `class KlinePlane (P : Type*) extends KlinePasch P`: adds Axiom VI.
- `class KlineSpace (P : Type*) extends KlinePlane P`: adds Axioms VIII–IX.
- `class KlineGeometry (P : Type*) extends KlineSpace P`: adds Axiom X.

### `LinearOrder.lean` (Sections 3–4: Theorems 1–20)
- `exists_betw_of_ne_of_not_isOpposite {A B : P} (hne : A ≠ B) (hnopp : ¬ IsOpposite A B) :`
  `∃ C : P, Betw A B C` (Thm 1).
- `IsOpposite.symm {A A₁ : P} (h : IsOpposite A A₁) : IsOpposite A₁ A` (Thm 2).
- `betw_ne_of_left {A B C : P} (h : Betw A B C) : C ≠ A` (Thm 3.I).
- `betw_not_isOpposite_left {A B C : P} (h : Betw A B C) : ¬ IsOpposite A C` (Thm 3.II).
- `betw_ne_right {A B C : P} (h : Betw A B C) : C ≠ B` (Thm 3.III).
- `betw_not_isOpposite_right {A B C : P} (h : Betw A B C) : ¬ IsOpposite B C` (Thm 3.IV).
- `not_betw_cyc {A B C : P} (h : Betw A B C) : ¬ Betw B C A` (Thm 4).
- `isOpposite_of_isOpposite_of_isOpposite {A A₁ A₂ : P} (hne : A₁ ≠ A₂)`
  `(h1 : IsOpposite A A₁) (h2 : IsOpposite A A₂) : IsOpposite A₁ A₂` (Thm 5).
- `exists_ne_not_isOpposite (X : P) : ∃ Y : P, Y ≠ X ∧ ¬ IsOpposite X Y` (Thm 6).
- `IsOpposite.unique {C C₁ C₂ : P} (h1 : IsOpposite C C₁) (h2 : IsOpposite C C₂) : C₁ = C₂`
  (Thm 7).
- `noncomputable def opp (A : P) : P`: unique opposite of `A`.
- `isOpposite_opp (A : P) : IsOpposite A (opp A)`.
- `opp_eq_of_isOpposite {A B : P} (h : IsOpposite A B) : opp A = B`.
- `isOpposite_iff_eq_opp {A B : P} : IsOpposite A B ↔ B = opp A`.
- `@[simp] opp_opp (A : P) : opp (opp A) = A`.
- `opp_ne (A : P) : opp A ≠ A`; `ne_opp (A : P) : A ≠ opp A`.
- `@[simp] opp_inj {A B : P} : opp A = opp B ↔ A = B`.
- `eq_opp_iff_opp_eq {A B : P} : A = opp B ↔ opp A = B`.
- `not_betw_opp (A C : P) : ¬ Betw A (opp A) C`.
- `betw_opp_left {A B C : P} (h : Betw A B C) : Betw (opp A) C B`.
- `betw_opp_right {A B C : P} (h : Betw A B C) : Betw B A (opp C)`.
- `betw_opp_all {A B C : P} (h : Betw A B C) : Betw (opp A) (opp B) (opp C)`.
- `betw_opp_mid_swap {A B C : P} (h : Betw A (opp B) C) : Betw A (opp C) B`.
- `betw_ne_left {A B C : P} (h : Betw A B C) : B ≠ A` (Thm 8).
- `betw_ne_opp_left {A B C : P} (h : Betw A B C) : C ≠ opp A`.
- `betw_ne_opp_right {A B C : P} (h : Betw A B C) : C ≠ opp B`.
- `betw_ne_opp_mid_left {A B C : P} (h : Betw A B C) : B ≠ opp A`.
- `not_betw_cyc' {A B C : P} (h : Betw A B C) : ¬ Betw C A B` (Thm 9).
- `exists_betw_mid {A B : P} (hne : A ≠ B) (hnopp : B ≠ opp A) : ∃ C : P, Betw A C B` (Thm 10).
- `not_betw_opp_mid {A B C : P} (h : Betw A B C) : ¬ Betw A (opp B) C` (Thm 11).
- `betw_trans_right {A B C D : P} (h1 : Betw A B C) (h2 : Betw A C D) : Betw B C D` (Thm 12).
- `infinite_points : Infinite P` (Thm 13).
- `mem_line_iff {A B X : P} : X ∈ line A B ↔`
  `X = A ∨ X = opp A ∨ X = B ∨ X = opp B ∨ Betw X A B ∨ Betw A X B ∨ Betw A B X ∨ Betw A (opp X) B`.
- `left_mem_line (A B : P) : A ∈ line A B`; `right_mem_line (A B : P) : B ∈ line A B`.
- `line_comm (A B : P) : line A B = line B A` (Thm 14.1).
- `line_opp_left (A B : P) : line A B = line (opp A) B` (Thm 14.2).
- `line_opp_right (A B : P) : line A B = line A (opp B)` (Thm 14.3).
- `line_opp_opp (A B : P) : line A B = line (opp A) (opp B)` (Thm 14.4).
- `opp_mem_line {A B C : P} (h : C ∈ line A B) : opp C ∈ line A B` (Thm 15).
- `mem_line_swap {A B C : P} (hC : C ∈ line A B) (hCA : C ≠ A) (hCA' : C ≠ opp A) : B ∈ line A C`
  (Thm 16).
- `mem_line_of_betw_betw {A B C D : P} (h1 : Betw A B C) (h2 : Betw B C D) : D ∈ line A B`
  (Thm 17).
- `mem_line_of_mem_line_of_mem_line {A B C D : P} (hC : C ∈ line A B) (hD : D ∈ line A B)`
  `(hCD : C ≠ D) (hCD' : D ≠ opp C) : A ∈ line C D` (Thm 18).
- `line_eq_of_mem_of_mem {A B C D : P} (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∈ line A B)`
  `(hD : D ∈ line A B) (hCD : C ≠ D) (hCD' : D ≠ opp C) : line C D = line A B` (Thm 19).
- `eq_or_eq_opp_of_mem_inter_line {l₁ l₂ : Set P} (hl₁ : IsLine l₁) (hl₂ : IsLine l₂)`
  `(hne : l₁ ≠ l₂) {X Y : P} (hX1 : X ∈ l₁) (hX2 : X ∈ l₂) (hY1 : Y ∈ l₁) (hY2 : Y ∈ l₂) :`
  `Y = X ∨ Y = opp X` (Thm 20).

### `Triangles.lean` (Section 5: Theorems 21–32)
- `exists_not_mem_line {K E : P} (hKE : K ≠ E) (hKE' : E ≠ opp K) : ∃ C : P, C ∉ line K E`
  (Thm 21).
- `betw_or_betw_opp_of_betw_betw {A B C D : P} (h1 : Betw A B C) (h2 : Betw B C D)`
  `(hDA' : D ≠ opp A) : Betw A B D ∨ Betw A (opp B) D` (Thm 22).
- `betw_or_betw_of_betw_betw_right {A B C D : P} (h1 : Betw A B C) (h2 : Betw A B D)`
  `(hDC : D ≠ C) : Betw B C D ∨ Betw B D C` (Thm 23).
- `betw_or_betw_of_betw_betw_mid {A B C D : P} (h1 : Betw A B C) (h2 : Betw A B D)`
  `(hDC : D ≠ C) : Betw A C D ∨ Betw A D C` (Thm 24).
- `betw_or_betw_of_betw_betw_left {A B C D : P} (h1 : Betw A B D) (h2 : Betw A C D)`
  `(hBC : B ≠ C) : Betw A B C ∨ Betw A C B` (Thm 25).
- `pasch_inner {A B C E F : P} (hC : C ∉ line A B) (hABE : Betw A B E) (hAFC : Betw A F C) :`
  `∃ G : P, Betw F G E ∧ Betw B G C` (Thm 26).
- `pasch_outer {A B C E F : P} (hC : C ∉ line A B) (hAFB : Betw A F B) (hAEC : Betw A E C) :`
  `∃ D : P, Betw B C D ∧ Betw F E D` (Thm 27).
- `not_meet_third_side {A B C E F G : P} (hC : C ∉ line A B) (hAFB : Betw A F B)`
  `(hAEC : Betw A E C) (hG : G ∈ line F E) : ¬ Betw B G C` (Thm 28).
- `exists_betw_of_mem_triangleInterior {A B C O : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)`
  `(hC : C ∉ line A B) (hO : O ∈ triangleInterior A B C) : ∃ Q : P, Betw A O Q ∧ Betw B Q C`
  (Thm 29).
- `not_opp_mem_triangleInterior {A B C X : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)`
  `(hC : C ∉ line A B) (hX : X ∈ triangleInterior A B C) : opp X ∉ triangleInterior A B C`
  (Thm 30).
- `mem_triangleInterior_of_betw_betw {A B C X F : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)`
  `(hC : C ∉ line A B) (hAXF : Betw A X F) (hBFC : Betw B F C) : X ∈ triangleInterior A B C`
  (Thm 31).
- `opp_mem_triangleInterior_opp {A B C X : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)`
  `(hC : C ∉ line A B) (hX : X ∈ triangleInterior A B C) :`
  `opp X ∈ triangleInterior (opp A) (opp B) (opp C)` (Thm 32).

### `Plane.lean` (Section 5: Theorems 33–36)
- `exists_mem_triangleBoundary_of_mem_plane {A B C O P₀ : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)`
  `(hC : C ∉ line A B) (hO : O ∈ plane A B C) (hP : P₀ ∈ triangleSides A B C)`
  `(hOP : O ≠ P₀) (hOP' : P₀ ≠ opp O) : ∃ Q ∈ triangleBoundary A B C, Q ∈ line O P₀ ∧ Q ≠ P₀`
  (Thm 33).
- `opp_mem_plane {A B C O : P} (hO : O ∈ plane A B C) : opp O ∈ plane A B C`.
- `plane_perm (A B C : P) : plane A B C = plane B C A`.
- `plane_swap (A B C : P) : plane A B C = plane B A C`.
- `line_AB_subset_plane {A B C : P} (hAB : A ≠ B) (hAB' : B ≠ opp A) : line A B ⊆ plane A B C`.
- `line_BC_subset_plane {A B C : P} (hBC : B ≠ C) (hBC' : C ≠ opp B) : line B C ⊆ plane A B C`.
- `line_CA_subset_plane {A B C : P} (hCA : C ≠ A) (hCA' : A ≠ opp C) : line C A ⊆ plane A B C`.
- `line_subset_plane_of_mem_sides {A B C O P₀ : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)`
  `(hC : C ∉ line A B) (hO : O ∈ plane A B C) (hP : P₀ ∈ triangleSides A B C)`
  `(hOP : O ≠ P₀) (hOP' : P₀ ≠ opp O) : line O P₀ ⊆ plane A B C`.
- `plane_eq_of_nonCollinear {A B C D E F : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)`
  `(hC : C ∉ line A B) (hDE : D ≠ E) (hDE' : E ≠ opp D) (hF : F ∉ line D E)`
  `(hD : D ∈ plane A B C) (hE : E ∈ plane A B C) (hF_pl : F ∈ plane A B C) :`
  `plane D E F = plane A B C` (Thm 34).
- `line_subset_plane {A B C X Y : P} (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)`
  `(hX : X ∈ plane A B C) (hY : Y ∈ plane A B C) (hXY : X ≠ Y) (hXY' : Y ≠ opp X) :`
  `line X Y ⊆ plane A B C` (Thm 35).
- `exists_inter_of_coplanar_lines {U V W A B C D : P} (hUV : U ≠ V) (hUV' : V ≠ opp U)`
  `(hW : W ∉ line U V) (hAB : A ≠ B) (hAB' : B ≠ opp A) (hCD : C ≠ D) (hCD' : D ≠ opp C)`
  `(hA : A ∈ plane U V W) (hB : B ∈ plane U V W) (hC : C ∈ plane U V W)`
  `(hD : D ∈ plane U V W) :`
  `∃ H : P, H ∈ line A B ∧ H ∈ line C D ∧ opp H ∈ line A B ∧ opp H ∈ line C D` (Thm 36).

### `Tetrahedra.lean` (Section 6: Theorems 37–39)
- `not_collinear_of_not_mem_line {A B C : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)`
  `(hC : C ∉ line A B) : ¬ Collinear A B C`.
- `not_mem_line_of_not_collinear {A B C : P} (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C)`
  `(hnc : ¬ Collinear A B C) : B ≠ opp A ∧ C ∉ line A B`.
- `triangleInterior_subset_plane {A B C : P} : triangleInterior A B C ⊆ plane A B C`.
- `exists_not_mem_plane {K E F : P} (hKE : K ≠ E) (hKE' : E ≠ opp K) (hF : F ∉ line K E) :`
  `∃ D : P, D ∉ plane K E F` (Thm 37).
- `exists_betw_of_mem_tetrahedronInterior {A B C D O : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)`
  `(hC : C ∉ line A B) (hD : D ∉ plane A B C) (hO : O ∈ tetrahedronInterior A B C D) :`
  `∃ P₀ ∈ triangleInterior B C D, Betw A O P₀` (Thm 38).
- `not_opp_mem_tetrahedronInterior {A B C D O : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)`
  `(hC : C ∉ line A B) (hD : D ∉ plane A B C) (hO : O ∈ tetrahedronInterior A B C D) :`
  `opp O ∉ tetrahedronInterior A B C D` (Thm 39).

### `Space.lean` (Section 6: Theorems 40–46)
- `def tetrahedronSurface (A B C D : P) : Set P`: union of the four triangle boundaries and
  `tetrahedronFaces A B C D`.
- `exists_betw_triangleBoundary_of_mem_triangleInterior {A B C O X : P} (hAB : A ≠ B)`
  `(hAB' : B ≠ opp A) (hC : C ∉ line A B) (hO : O ∈ triangleInterior A B C)`
  `(hX : X ∈ plane A B C) (hOX : O ≠ X) (hOX' : X ≠ opp O) :`
  `∃ Q ∈ triangleBoundary A B C, ∃ R ∈ triangleBoundary A B C, Q ∈ line O X ∧ R ∈ line O X ∧`
  `Betw Q O R`.
- `exists_betw_tetrahedronSurface_of_mem_tetrahedronInterior {A B C D O P₀ : P} (hAB : A ≠ B)`
  `(hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)`
  `(hO : O ∈ tetrahedronInterior A B C D)`
  `(hP : P₀ ∈ tetrahedronSurface A B C D ∨ P₀ ∈ tetrahedronInterior A B C D)`
  `(hOP : O ≠ P₀) (hOP' : P₀ ≠ opp O) :`
  `∃ Q ∈ tetrahedronSurface A B C D, ∃ R ∈ tetrahedronSurface A B C D,`
  `Q ∈ line O P₀ ∧ R ∈ line O P₀ ∧ Betw Q O R` (Thm 40).
- `exists_mem_tetrahedronSurface_of_betw_faces {A B C D M N O P₀ : P} (hAB : A ≠ B)`
  `(hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)`
  `(hM : M ∈ tetrahedronFaces A B C D) (hN : N ∈ tetrahedronFaces A B C D)`
  `(hdiff : ...) (hMNO : Betw M N O) (hP : P₀ ∈ tetrahedronFaces A B C D)`
  `(hOP : O ≠ P₀) (hOP' : P₀ ≠ opp O) :`
  `∃ Q ∈ tetrahedronSurface A B C D, Q ∈ line O P₀ ∧ Q ≠ P₀ ∧ Q ≠ opp P₀` (Thm 41).
- `opp_mem_space {A B C D O : P} (hO : O ∈ space A B C D) : opp O ∈ space A B C D`.
- `plane_ABC_subset_space`, `plane_BCD_subset_space`, `plane_CDA_subset_space`,
  `plane_DAB_subset_space`: each face plane of tetrahedron `ABCD` is a subset of `space A B C D`.
- `line_subset_space {A B C D X Y : P} (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)`
  `(hD : D ∉ plane A B C) (hX : X ∈ space A B C D) (hY : Y ∈ space A B C D)`
  `(hXY : X ≠ Y) (hXY' : Y ≠ opp X) : line X Y ⊆ space A B C D` (Thm 42).
- `space_eq_of_nonCoplanar {A B C D E F G H : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)`
  `(hC : C ∉ line A B) (hD : D ∉ plane A B C) (hEF : E ≠ F) (hEF' : F ≠ opp E)`
  `(hG : G ∉ line E F) (hH : H ∉ plane E F G) (hE : E ∈ space A B C D)`
  `(hF : F ∈ space A B C D) (hG_sp : G ∈ space A B C D) (hH_sp : H ∈ space A B C D) :`
  `space E F G H = space A B C D` (Thm 43).
- `space_eq_univ {A B C D : P} (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)`
  `(hD : D ∉ plane A B C) : space A B C D = Set.univ` (Thm 44).
- `exists_inter_of_planes_of_mem {A B C D E F O : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)`
  `(hC : C ∉ line A B) (hDE : D ≠ E) (hDE' : E ≠ opp D) (hF : F ∉ line D E)`
  `(hO1 : O ∈ plane A B C) (hO2 : O ∈ plane D E F) :`
  `∃ P₀ : P, P₀ ∈ plane A B C ∧ P₀ ∈ plane D E F ∧ P₀ ≠ O ∧ P₀ ≠ opp O` (Thm 45).
- `exists_line_inter_planes {A B C D E F : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)`
  `(hC : C ∉ line A B) (hDE : D ≠ E) (hDE' : E ≠ opp D) (hF : F ∉ line D E) :`
  `∃ R S : P, R ≠ S ∧ S ≠ opp R ∧ line R S ⊆ plane A B C ∧ line R S ⊆ plane D E F` (Thm 46).
-/
