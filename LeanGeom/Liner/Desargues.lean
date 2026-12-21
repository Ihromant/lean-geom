import LeanGeom.Liner.Desargues.Affine
import LeanGeom.Liner.Desargues.Proclus
import LeanGeom.Liner.Desargues.Projective
import LeanGeom.Liner.Desargues.Basic
import LeanGeom.Liner.Desargues.AffineDesargues
import LeanGeom.Liner.Desargues.Moufang
import LeanGeom.Liner.Desargues.MoufangComplete
import LeanGeom.Liner.Desargues.Inverse
import LeanGeom.Liner.Desargues.Parallel
import LeanGeom.Liner.Desargues.Completion

/-!
# Desarguesian Liners (Chapter 10, §10.1–§10.9)

Topic barrel re-exporting all submodules of `LeanGeom/Liner/Desargues/`.

## API Index

All declarations live in `namespace Liner` with `{X : Type u} [Liner X]` unless noted.

---
### §10.1 Desargues' Theorem for Affine Liners (`Desargues/Affine.lean`)

* `def AreConcurrent (ℱ : Set (Set X)) : Prop :=`
  `(∀ L ∈ ℱ, IsLine L) ∧ ∃! o : X, ∀ L ∈ ℱ, o ∈ L` (§10.1)
* `def AreParallel (ℱ : Set (Set X)) : Prop :=`
  `(∀ L ∈ ℱ, IsLine L) ∧ ∀ L ∈ ℱ, ∀ M ∈ ℱ, IsParallel L M` (§10.1)
* `def AreParaconcurrent (ℱ : Set (Set X)) : Prop := AreParallel ℱ ∨ AreConcurrent ℱ` (§10.1)
* `lemma AreParaconcurrent.isLine {ℱ : Set (Set X)} (h : AreParaconcurrent ℱ)`
  `{L : Set X} (hL : L ∈ ℱ) : IsLine L`
* `lemma AreParallel.inter_eq_empty_of_ne {ℱ : Set (Set X)} (h : AreParallel ℱ)`
  `{L M : Set X} (hL : L ∈ ℱ) (hM : M ∈ ℱ) (hne : L ≠ M) : L ∩ M = ∅`
* `lemma AreParaconcurrent.rank_union_le_three {ℱ : Set (Set X)} (h3rk : IsKRanked X 3)`
  `(h : AreParaconcurrent ℱ) {L M : Set X} (hL : L ∈ ℱ) (hM : M ∈ ℱ) :`
  `rank (L ∪ M) ≤ 3`
* `lemma AreParaconcurrent.rank_union_eq_three {ℱ : Set (Set X)} (h3rk : IsKRanked X 3)`
  `(h : AreParaconcurrent ℱ) {L M : Set X} (hL : L ∈ ℱ) (hM : M ∈ ℱ) (hne : L ≠ M) :`
  `rank (L ∪ M) = 3`
* `theorem claim_10_1_2 (h3long : IsLong X 3) (hAff : IsAffine X) (hReg : IsRegular X)`
  `(hrk4 : (4 : Cardinal.{u}) ≤ rank (Set.univ : Set X))`
  `{A B C : Set X} (hpara : AreParaconcurrent ({A, B, C} : Set (Set X))) (hAB : A ≠ B) :`
  `∃ D : Set X, AreParaconcurrent ({A, B, C, D} : Set (Set X)) ∧`
  `D ∩ flatHull (A ∪ C) = A ∩ B ∩ C` (Claim 10.1.2)
* `theorem claim_10_1_3 (h3long : IsLong X 3) (hAff : IsAffine X) (hReg : IsRegular X)`
  `(hrk4 : (4 : Cardinal.{u}) ≤ rank (Set.univ : Set X))`
  `{A B C : Set X} (hpara : AreParaconcurrent ({A, B, C} : Set (Set X)))`
  `{a a' b b' c c' : X}`
  `(ha : a ∈ A \ (B ∪ C)) (ha' : a' ∈ A \ (B ∪ C))`
  `(hb : b ∈ B \ (A ∪ C)) (hb' : b' ∈ B \ (A ∪ C))`
  `(hc : c ∈ C \ (A ∪ B)) (hc' : c' ∈ C \ (A ∪ B))`
  `(hab : IsParallel (line a b) (line a' b'))`
  `(hbc : IsParallel (line b c) (line b' c')) :`
  `∃ D : Set X, ∃ d ∈ D \ flatHull (A ∪ C), ∃ d' ∈ D \ flatHull (A ∪ C),`
  `IsParallel (line a d) (line a' d') ∧ IsParallel (line c d) (line c' d') ∧`
  `AreParaconcurrent ({A, B, C, D} : Set (Set X))` (Claim 10.1.3)
* `theorem desargues_affine (hAff : IsAffine X) (hReg : IsRegular X)`
  `(hrk4 : (4 : Cardinal.{u}) ≤ rank (Set.univ : Set X))`
  `{A B C : Set X} (hpara : AreParaconcurrent ({A, B, C} : Set (Set X)))`
  `{a a' b b' c c' : X}`
  `(ha : a ∈ A \ (B ∪ C)) (ha' : a' ∈ A \ (B ∪ C))`
  `(hb : b ∈ B \ (A ∪ C)) (hb' : b' ∈ B \ (A ∪ C))`
  `(hc : c ∈ C \ (A ∪ B)) (hc' : c' ∈ C \ (A ∪ B))`
  `(hab : IsParallel (line a b) (line a' b'))`
  `(hbc : IsParallel (line b c) (line b' c')) :`
  `IsParallel (line a c) (line a' c')` (Thm 10.1.1)

---
### §10.2 Desargues' Theorem for Proclus Liners (`Desargues/Proclus.lean`)

* `theorem claim_10_2_2 (hRank : IsRanked X)`
  `{A B C : Set X} (hpara : AreParaconcurrent ({A, B, C} : Set (Set X)))`
  `{a a' b b' c c' : X}`
  `(ha : a ∈ A \ (B ∪ C)) (ha' : a' ∈ A \ (B ∪ C)) (haa' : a ≠ a')`
  `(hb : b ∈ B \ (A ∪ C)) (hb' : b' ∈ B \ (A ∪ C)) (hbb' : b ≠ b')`
  `(hc : c ∈ C \ (A ∪ B)) (hc' : c' ∈ C \ (A ∪ B)) (hcc' : c ≠ c')`
  `(hP : IsPlane (flatHull ({a, b, c} : Set X)))`
  `(hQ : IsPlane (flatHull ({a', b', c'} : Set X)))`
  `(hPQ : flatHull ({a, b, c} : Set X) ≠ flatHull ({a', b', c'} : Set X)) :`
  `({a, b, c} : Set X) ∩ flatHull ({a', b', c'} : Set X) = ∅ ∧`
  `({a', b', c'} : Set X) ∩ flatHull ({a, b, c} : Set X) = ∅` (Claim 10.2.2)
* `theorem desargues_proclus (hProclus : IsProclus X) (hWM : IsWeaklyModular X)`
  `{A B C : Set X} (hpara : AreParaconcurrent ({A, B, C} : Set (Set X)))`
  `{a a' b b' c c' : X}`
  `(ha : a ∈ A \ (B ∪ C)) (ha' : a' ∈ A \ (B ∪ C)) (haa' : a ≠ a')`
  `(hb : b ∈ B \ (A ∪ C)) (hb' : b' ∈ B \ (A ∪ C)) (hbb' : b ≠ b')`
  `(hc : c ∈ C \ (A ∪ B)) (hc' : c' ∈ C \ (A ∪ B)) (hcc' : c ≠ c')`
  `(hP : IsPlane (flatHull ({a, b, c} : Set X)))`
  `(hQ : IsPlane (flatHull ({a', b', c'} : Set X)))`
  `(hPQ : flatHull ({a, b, c} : Set X) ≠ flatHull ({a', b', c'} : Set X)) :`
  `let T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c');`
  `rank T = 0 ∨ rank T = 2` (Thm 10.2.1)
* `theorem desargues_proaffine (hPA : IsProaffine X) (hReg : IsRegular X)`
  `{A B C : Set X} (hpara : AreParaconcurrent ({A, B, C} : Set (Set X)))`
  `{a a' b b' c c' : X}`
  `(ha : a ∈ A \ (B ∪ C)) (ha' : a' ∈ A \ (B ∪ C)) (haa' : a ≠ a')`
  `(hb : b ∈ B \ (A ∪ C)) (hb' : b' ∈ B \ (A ∪ C)) (hbb' : b ≠ b')`
  `(hc : c ∈ C \ (A ∪ B)) (hc' : c' ∈ C \ (A ∪ B)) (hcc' : c ≠ c')`
  `(hP : IsPlane (flatHull ({a, b, c} : Set X)))`
  `(hQ : IsPlane (flatHull ({a', b', c'} : Set X)))`
  `(hPQ : flatHull ({a, b, c} : Set X) ≠ flatHull ({a', b', c'} : Set X)) :`
  `let T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c');`
  `rank T = 0 ∨ rank T = 2` (Cor 10.2.3)

---
### §10.3 Desargues' Theorem for Projective Liners (`Desargues/Projective.lean`)

* `def DisjointTriangles (a b c a' b' c' : X) : Prop :=`
  `({a, b, c} : Set X) ∩ {a', b', c'} = ∅` (Def 10.3.2)
* `def ArePerspectiveFrom (o a b c a' b' c' : X) : Prop :=`
  `IsTriangle a b c ∧ IsTriangle a' b' c' ∧`
  `IsLine (line o a) ∧ IsLine (line o b) ∧ IsLine (line o c) ∧`
  `line o a = line o a' ∧ line o b = line o b' ∧ line o c = line o c' ∧`
  `line o a ≠ line o b ∧ line o a ≠ line o c ∧ line o b ≠ line o c` (Def 10.3.2)
* `def AreCentrallyPerspective (a b c a' b' c' : X) : Prop :=`
  `∃ o : X, ArePerspectiveFrom o a b c a' b' c'` (Def 10.3.2)
* `lemma ArePerspectiveFrom.ne_oa {o a b c a' b' c' : X}`
  `(h : ArePerspectiveFrom o a b c a' b' c') : o ≠ a`
* `lemma ArePerspectiveFrom.ne_ob {o a b c a' b' c' : X}`
  `(h : ArePerspectiveFrom o a b c a' b' c') : o ≠ b`
* `lemma ArePerspectiveFrom.ne_oc {o a b c a' b' c' : X}`
  `(h : ArePerspectiveFrom o a b c a' b' c') : o ≠ c`
* `lemma ArePerspectiveFrom.ne_oa' {o a b c a' b' c' : X}`
  `(h : ArePerspectiveFrom o a b c a' b' c') : o ≠ a'`
* `lemma ArePerspectiveFrom.ne_ob' {o a b c a' b' c' : X}`
  `(h : ArePerspectiveFrom o a b c a' b' c') : o ≠ b'`
* `lemma ArePerspectiveFrom.ne_oc' {o a b c a' b' c' : X}`
  `(h : ArePerspectiveFrom o a b c a' b' c') : o ≠ c'`
* `lemma ArePerspectiveFrom.o_not_mem_ab {o a b c a' b' c' : X}`
  `(h : ArePerspectiveFrom o a b c a' b' c') : o ∉ line a b`
* `lemma ArePerspectiveFrom.o_not_mem_bc {o a b c a' b' c' : X}`
  `(h : ArePerspectiveFrom o a b c a' b' c') : o ∉ line b c`
* `lemma ArePerspectiveFrom.o_not_mem_ac {o a b c a' b' c' : X}`
  `(h : ArePerspectiveFrom o a b c a' b' c') : o ∉ line a c`
* `lemma ArePerspectiveFrom.o_not_mem_a'b' {o a b c a' b' c' : X}`
  `(h : ArePerspectiveFrom o a b c a' b' c') : o ∉ line a' b'`
* `lemma ArePerspectiveFrom.o_not_mem_b'c' {o a b c a' b' c' : X}`
  `(h : ArePerspectiveFrom o a b c a' b' c') : o ∉ line b' c'`
* `lemma ArePerspectiveFrom.o_not_mem_a'c' {o a b c a' b' c' : X}`
  `(h : ArePerspectiveFrom o a b c a' b' c') : o ∉ line a' c'`
* `lemma projective_inter_unique_of_subset_plane (hProj : IsProjective X)`
  `{P L₁ L₂ : Set X} (hP : IsPlane P) (hL₁ : IsLine L₁) (hL₂ : IsLine L₂)`
  `(h₁P : L₁ ⊆ P) (h₂P : L₂ ⊆ P) (hne : L₁ ≠ L₂) : ∃ t : X, L₁ ∩ L₂ = {t}`
* `theorem desargues_projective (h3long : IsLong X 3) (hProj : IsProjective X)`
  `(hrk_ne3 : rank (Set.univ : Set X) ≠ 3) {a b c a' b' c' : X}`
  `(hdisj : DisjointTriangles a b c a' b' c')`
  `(hpersp : AreCentrallyPerspective a b c a' b' c') :`
  `let T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c');`
  `#T = 3 ∧ rank T = 2` (Thm 10.3.3)

---
### §10.4 Desarguesian Liners (`Desargues/Basic.lean`)

* `def IsDesarguesian (X : Type u) [Liner X] : Prop :=`
  `∀ (P : Set X), IsPlane P → ∀ (a b c a' b' c' : X),`
  `a ∈ P → b ∈ P → c ∈ P → a' ∈ P → b' ∈ P → c' ∈ P →`
  `DisjointTriangles a b c a' b' c' → AreCentrallyPerspective a b c a' b' c' →`
  `let T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c');`
  `rank T = 0 ∨ rank T = 2` (Def 10.4.1)
* `theorem LinerEquiv.isDesarguesian_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :`
  `IsDesarguesian X ↔ IsDesarguesian Y`
* `theorem isDesarguesian_of_rank_univ_le_two (hrk : rank (Set.univ : Set X) ≤ 2) :`
  `IsDesarguesian X`
* `theorem isDesarguesian_iff_of_isProclus_isWeaklyModular`
  `(hProclus : IsProclus X) (hWM : IsWeaklyModular X) :`
  `IsDesarguesian X ↔ ∀ (a b c a' b' c' : X),`
  `DisjointTriangles a b c a' b' c' → AreCentrallyPerspective a b c a' b' c' →`
  `let T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c');`
  `rank T = 0 ∨ rank T = 2` (Thm 10.4.2)
* `theorem isDesarguesian_iff_forall_threeLong_plane_of_isProclus (hProclus : IsProclus X) :`
  `IsDesarguesian X ↔ ∀ P : Set X, IsPlane P → IsLong P 3 → IsDesarguesian P` (Thm 10.4.3)
* `theorem isDesarguesian_sdiff_of_isProjective {Y : Type u} [Liner Y]`
  `(hProj : IsProjective Y) (hDes : IsDesarguesian Y) {H : Set Y} (hH : IsFlat H) :`
  `IsDesarguesian ((Set.univ \ H : Set Y))` (Thm 10.4.4)
* `theorem isDesarguesian_of_isLong_three_isProaffine_isRegular_rank_ne_three`
  `(h3long : IsLong X 3) (hPA : IsProaffine X) (hReg : IsRegular X)`
  `(hrk : rank (Set.univ : Set X) ≠ 3) : IsDesarguesian X` (Thm 10.4.5)
* `theorem isDesarguesian_of_isBalanced_isRegular_rank_ne_three`
  `(hBal : IsBalanced X) (hReg : IsRegular X) (hrk : rank (Set.univ : Set X) ≠ 3)`
  `{m₃ : ℕ} (h3 : IsKBalancedWith X 3 (m₃ : Cardinal.{u})) : IsDesarguesian X` (Thm 10.4.6)
* `theorem isDesarguesian_of_isAffine_mk_line_le_three (hAff : IsAffine X)`
  `(hle3 : ∀ L : Set X, IsLine L → #L ≤ 3) : IsDesarguesian X` (Prop 10.4.7)
* `theorem isDesarguesian_of_isAffine_rank_ne_three (hAff : IsAffine X)`
  `(hrk : rank (Set.univ : Set X) ≠ 3) : IsDesarguesian X` (Cor 10.4.8)
* `theorem isDesarguesian_of_isSteiner_isKRegular_three (hS : IsSteiner X)`
  `(h3Reg : IsKRegular X 3) : IsDesarguesian X` (Prop 10.4.9)

---
### §10.5 Desarguesian Affine Liners (`Desargues/AffineDesargues.lean`)

* `def HasAffineDesargues (X : Type u) [Liner X] : Prop :=`
  `∀ (P : Set X), IsPlane P → ∀ (a b c a' b' c' : X),`
  `a ∈ P → b ∈ P → c ∈ P → a' ∈ P → b' ∈ P → c' ∈ P →`
  `AreCentrallyPerspective a b c a' b' c' →`
  `line a b ∩ line a' b' = ∅ → line b c ∩ line b' c' = ∅ →`
  `line a c ∩ line a' c' = ∅` (ADA, §10.5)
* `theorem hasAffineDesargues_of_isDesarguesian (hDes : IsDesarguesian X) :`
  `HasAffineDesargues X` (Lem 10.5.2)
* `theorem hasAffineDesargues_iff_parallel_of_isKRanked_three (h3rk : IsKRanked X 3) :`
  `HasAffineDesargues X ↔`
  `∀ (P A B C : Set X), IsPlane P → AreConcurrent ({A, B, C} : Set (Set X)) →`
  `A ⊆ P → B ⊆ P → C ⊆ P → ∀ (a a' b b' c c' : X),`
  `a ∈ A \ (B ∪ C) → a' ∈ A \ (B ∪ C) → b ∈ B \ (A ∪ C) → b' ∈ B \ (A ∪ C) →`
  `c ∈ C \ (A ∪ B) → c' ∈ C \ (A ∪ B) → IsTriangle a b c → IsTriangle a' b' c' →`
  `IsParallel (line a b) (line a' b') → IsParallel (line b c) (line b' c') →`
  `IsParallel (line a c) (line a' c')` (Lem 10.5.3)
* `theorem lemma_10_5_4_in_plane (hAff : IsAffine X) (hADA : HasAffineDesargues X)`
  `{P : Set X} (hP : IsPlane P) {a b c a' b' c' x : X}`
  `(ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (ha' : a' ∈ P) (hb' : b' ∈ P) (hc' : c' ∈ P)`
  `(hpersp : AreCentrallyPerspective a b c a' b' c')`
  `(hac : line a c ∩ line a' c' = ∅) (hab : line a b ∩ line a' b' = {x}) :`
  `∃ y : X, line b c ∩ line b' c' = {y} ∧ IsSubparallel (line x y) (line a c)`
  (Lem 10.5.4, in-plane)
* `theorem lemma_10_5_4 (hAff : IsAffine X) (hPlane : IsPlaneLiner X)`
  `(hADA : HasAffineDesargues X) {a b c a' b' c' x : X}`
  `(hpersp : AreCentrallyPerspective a b c a' b' c')`
  `(hac : line a c ∩ line a' c' = ∅) (hab : line a b ∩ line a' b' = {x}) :`
  `∃ y : X, line b c ∩ line b' c' = {y} ∧ IsSubparallel (line x y) (line a c)` (Lem 10.5.4)
* `theorem isDesarguesian_of_isAffine_hasAffineDesargues (hAff : IsAffine X)`
  `(hADA : HasAffineDesargues X) : IsDesarguesian X` (Lem 10.5.5)
* `theorem isDesarguesian_iff_hasAffineDesargues_of_isAffine (hAff : IsAffine X) :`
  `IsDesarguesian X ↔ HasAffineDesargues X` (Thm 10.5.1, Prażmowska)

---
### §10.6 Moufang Liners (`Desargues/Moufang.lean`, `Desargues/MoufangComplete.lean`)

* `def IsMoufang (X : Type u) [Liner X] : Prop :=`
  `∀ (a b c a' b' c' : X), DisjointTriangles a b c a' b' c' →`
  `AreCentrallyPerspective a b c a' b' c' → b' ∈ line a c →`
  `let T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c');`
  `rank T = 0 ∨ rank T = 2` (Def 10.6.1)
* `theorem isMoufang_iff_forall_plane :`
  `IsMoufang X ↔ ∀ P : Set X, IsPlane P → IsMoufang P` (Prop 10.6.3)
* `theorem isMoufang_iff_forall_threeLong_plane_of_isProclus (hProclus : IsProclus X) :`
  `IsMoufang X ↔ ∀ P : Set X, IsPlane P → IsLong P 3 → IsMoufang P` (Prop 10.6.4)
* `theorem isMoufang_of_isDesarguesian (hDes : IsDesarguesian X) : IsMoufang X` (Prop 10.6.5)
* `theorem isMoufang_sdiff_of_isProjective {Y : Type u} [Liner Y]`
  `(hProj : IsProjective Y) (hM : IsMoufang Y) {H : Set Y} (hH : IsFlat H) :`
  `IsMoufang ((Set.univ \ H : Set Y))` (Prop 10.6.6)
* `theorem isFlat_horizon_of_isLong_four_isMoufang {Y : Type u} [Liner Y]`
  `{S : Set Y} (hPC : IsProjectiveCompletion S) (h4Y : IsLong Y 4) (hM : IsMoufang S) :`
  `IsFlat (Set.univ \ S : Set Y)` (helper for Prop 10.6.7 & Cor 10.9.5)
* `theorem isFlat_horizon_and_isCompletelyRegular_of_isMoufang {Y : Type u} [Liner Y]`
  `{S : Set Y} (hPC : IsProjectiveCompletion S) (h3S : IsLong S 3) (hM : IsMoufang S) :`
  `IsFlat (Set.univ \ S : Set Y) ∧ IsCompletelyRegular S` (Prop 10.6.7)
* `theorem isLong_aleph0_of_infinite_proclus_regular_plane [Infinite X]`
  `(h3 : IsLong X 3) (hProcl : IsProclus X) (hReg : IsRegular X) (hPlane : IsPlaneLiner X) :`
  `IsLong X ℵ₀` (Claim 10.6.9)
* `theorem subsingleton_all_intersecting_of_isMoufang (hInf : IsLong X ℵ₀)`
  `(hProcl : IsProclus X) (hPlane : IsPlaneLiner X) (hM : IsMoufang X)`
  `{L L' : Set X} (hL : IsLine L) (hL' : IsLine L') (hdisj : Disjoint L L') :`
  `{x : X | x ∉ L' ∧ ∀ y : X, y ≠ x → (line x y ∩ L').Nonempty}.Subsingleton` (Claim 10.6.10)
* `theorem claim_10_6_12 (hInf : IsLong X ℵ₀) (hProcl : IsProclus X) (hPlane : IsPlaneLiner X)`
  `(hM : IsMoufang X) {L L' : Set X} (hL : IsLine L) (hL' : IsLine L') (hdisj : Disjoint L L')`
  `{a : X} (haL : a ∉ L) (haL' : a ∉ L')`
  `(haI : ∀ w : X, w ≠ a → (line a w ∩ L').Nonempty)`
  `{b y : X} (hbL' : b ∈ L') (hyL : y ∈ L) (hy_ab : y ∉ line a b) :`
  `{z : X | z ∈ L' ∧ z ≠ b ∧ ∀ w : X, w ≠ z → (line w z ∩ line b y).Nonempty}.Subsingleton`
  (Claim 10.6.12)
* `theorem claim_10_6_13 (hInf : IsLong X ℵ₀) (hProcl : IsProclus X) (hPlane : IsPlaneLiner X)`
  `(hM : IsMoufang X) {L L' : Set X} (hL : IsLine L) (hL' : IsLine L') (hdisj : Disjoint L L')`
  `{a : X} (haL : a ∉ L) (haL' : a ∉ L')`
  `(haI : ∀ w : X, w ≠ a → (line a w ∩ L').Nonempty) {b : X} (hbL' : b ∈ L') :`
  `{z : X | z ∈ L' ∧ z ≠ b ∧ ∀ w : X, w ≠ z → (line w z ∩ line a b).Nonempty}.Subsingleton`
  (Claim 10.6.13)
* `theorem isParaPlayfair_of_aleph0_proclus_plane_isMoufang (hInf : IsLong X ℵ₀)`
  `(hProcl : IsProclus X) (hPlane : IsPlaneLiner X) (hM : IsMoufang X) :`
  `IsParaPlayfair X` (Lem 10.6.11)
* `theorem isBiBolyai_of_aleph0_proclus_plane_isMoufang (hInf : IsLong X ℵ₀)`
  `(hProcl : IsProclus X) (hPlane : IsPlaneLiner X) (hM : IsMoufang X) :`
  `IsBiBolyai X` (Lem 10.6.14)
* `theorem isCompletelyRegular_of_isMoufang_isProaffine_isRegular (hM : IsMoufang X)`
  `(hPA : IsProaffine X) (hReg : IsRegular X) : IsCompletelyRegular X` (Thm 10.6.8)
* `theorem isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular`
  `(hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X) :`
  `IsCompletelyRegular X` (Cor 10.6.15)

---
### §10.7 Inverse Desargues Theorems (`Desargues/Inverse.lean`)

* `theorem theorem_10_7_1 (hDes : IsDesarguesian X) (hProcl : IsProclus X)`
  `(hPlane : IsPlaneLiner X) {a b c a' b' c' x : X}`
  `(hdisj : DisjointTriangles a b c a' b' c')`
  `(hpersp : AreCentrallyPerspective a b c a' b' c')`
  `(hac : line a c ∩ line a' c' = ∅) (hab : line a b ∩ line a' b' = {x}) :`
  `∃ y : X, y ≠ x ∧ line b c ∩ line b' c' = {y} ∧`
  `line x y ∩ line a c = ∅ ∧ line x y ∩ line a' c' = ∅` (Thm 10.7.1)
* `def AreParaperspective (a b c a' b' c' : X) : Prop :=`
  `IsTriangle a b c ∧ IsTriangle a' b' c' ∧`
  `∃ A B C : Set X, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧`
  `AreParaconcurrent ({A, B, C} : Set (Set X)) ∧`
  `a ∈ A ∧ a' ∈ A ∧ b ∈ B ∧ b' ∈ B ∧ c ∈ C ∧ c' ∈ C` (Def 10.7.2)
* `theorem areParaperspective_iff_of_disjoint {a b c a' b' c' : X}`
  `(hT1 : IsTriangle a b c) (hT2 : IsTriangle a' b' c')`
  `(hdisj : DisjointTriangles a b c a' b' c') :`
  `AreParaperspective a b c a' b' c' ↔`
  `line a a' ≠ line b b' ∧ line a a' ≠ line c c' ∧ line b b' ≠ line c c' ∧`
  `AreParaconcurrent ({line a a', line b b', line c c'} : Set (Set X))` (Ex 10.7.3)
* `theorem areParaperspective_of_parallel_sides (hPA : IsProaffine X) (hReg : IsRegular X)`
  `(hADA : HasAffineDesargues X) {a b c a' b' c' : X}`
  `(hT1 : IsTriangle a b c) (hT2 : IsTriangle a' b' c')`
  `(hdisj : DisjointTriangles a b c a' b' c')`
  `(hAB : line a a' ≠ line b b') (hAC : line a a' ≠ line c c') (hBC : line b b' ≠ line c c')`
  `(hab : IsParallel (line a b) (line a' b')) (hbc : IsParallel (line b c) (line b' c'))`
  `(hac : IsParallel (line a c) (line a' c')) : AreParaperspective a b c a' b' c'` (Thm 10.7.4)
* `theorem areParaperspective_of_parallel_sides_of_isDesarguesian`
  `(hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X)`
  `{a b c a' b' c' : X} (hT1 : IsTriangle a b c) (hT2 : IsTriangle a' b' c')`
  `(hdisj : DisjointTriangles a b c a' b' c')`
  `(hAB : line a a' ≠ line b b') (hAC : line a a' ≠ line c c') (hBC : line b b' ≠ line c c')`
  `(hab : IsParallel (line a b) (line a' b')) (hbc : IsParallel (line b c) (line b' c'))`
  `(hac : IsParallel (line a c) (line a' c')) : AreParaperspective a b c a' b' c'` (Cor 10.7.5)
* `theorem theorem_10_7_1_in_plane (hDes : IsDesarguesian X) (hProcl : IsProclus X)`
  `{P : Set X} (hP : IsPlane P) {a b c a' b' c' x : X}`
  `(haP : a ∈ P) (hbP : b ∈ P) (hcP : c ∈ P)`
  `(ha'P : a' ∈ P) (hb'P : b' ∈ P) (hc'P : c' ∈ P)`
  `(hdisj : DisjointTriangles a b c a' b' c')`
  `(hpersp : AreCentrallyPerspective a b c a' b' c')`
  `(hac : line a c ∩ line a' c' = ∅) (hab : line a b ∩ line a' b' = {x}) :`
  `∃ y : X, y ≠ x ∧ line b c ∩ line b' c' = {y} ∧`
  `line x y ∩ line a c = ∅ ∧ line x y ∩ line a' c' = ∅` (Thm 10.7.1, in-plane)
* `theorem areParaperspective_of_parallel_axis`
  `(hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X)`
  `{a b c a' b' c' x y : X} (hT1 : IsTriangle a b c) (hT2 : IsTriangle a' b' c')`
  `(hdisj : DisjointTriangles a b c a' b' c') (hAC : line a a' ≠ line c c')`
  `(hac : IsParallel (line a c) (line a' c')) (hab : line a b ∩ line a' b' = {x})`
  `(hbc : line b c ∩ line b' c' = {y}) (hxy : IsParallel (line x y) (line a c)) :`
  `AreParaperspective a b c a' b' c'` (Thm 10.7.6)
* `theorem areParaperspective_of_collinear_axis`
  `(hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X)`
  `{a b c a' b' c' x y z : X} (hT1 : IsTriangle a b c) (hT2 : IsTriangle a' b' c')`
  `(hdisj : DisjointTriangles a b c a' b' c')`
  `(hAB : line a a' ≠ line b b') (hAC : line a a' ≠ line c c') (hBC : line b b' ≠ line c c')`
  `(hab : line a b ∩ line a' b' = {x}) (hbc : line b c ∩ line b' c' = {y})`
  `(hac : line a c ∩ line a' c' = {z})`
  `(hx_not : x ∉ ({a, a', b, b', c, c'} : Set X))`
  `(hy_not : y ∉ ({a, a', b, b', c, c'} : Set X))`
  `(hz_not : z ∉ ({a, a', b, b', c, c'} : Set X))`
  `(hcol : rank ({x, y, z} : Set X) ≤ 2) : AreParaperspective a b c a' b' c'` (Thm 10.7.7)

---
### §10.8 Parallel Desargues Theorems (`Desargues/Parallel.lean`)

* `theorem parallel_desargues_sides`
  `(hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X)`
  `{A B C : Set X} (hpar : AreParallel ({A, B, C} : Set (Set X)))`
  `(hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) {a a' b b' c c' : X}`
  `(ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (hc : c ∈ C) (hc' : c' ∈ C)`
  `(hab : IsParallel (line a b) (line a' b')) (hbc : IsParallel (line b c) (line b' c')) :`
  `IsParallel (line a c) (line a' c')` (Thm 10.8.1)
* `theorem parallel_desargues_axis`
  `(hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X)`
  `{A B C : Set X} (hpar : AreParallel ({A, B, C} : Set (Set X)))`
  `(hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) {a a' b b' c c' x : X}`
  `(ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (hc : c ∈ C) (hc' : c' ∈ C)`
  `(hac : IsParallel (line a c) (line a' c')) (hab : line a b ∩ line a' b' = {x}) :`
  `∃! y : X, line b c ∩ line b' c' = {y} ∧ IsSubparallel (line x y) (line a c)` (Thm 10.8.2)
* `theorem parallel_desargues_collinear`
  `(hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X)`
  `{A B C : Set X} (hpar : AreParallel ({A, B, C} : Set (Set X)))`
  `(hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) {a a' b b' c c' x y z : X}`
  `(ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (hc : c ∈ C) (hc' : c' ∈ C)`
  `(hab : line a b ∩ line a' b' = {x}) (hbc : line b c ∩ line b' c' = {y})`
  `(hac : line a c ∩ line a' c' = {z}) : rank ({x, y, z} : Set X) ≤ 2` (Thm 10.8.5)
* `theorem collinear_axis_iff_areParaperspective`
  `(hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X)`
  `{a b c a' b' c' x y z : X} (hT1 : IsTriangle a b c) (hT2 : IsTriangle a' b' c')`
  `(hdisj : DisjointTriangles a b c a' b' c')`
  `(hAB : line a a' ≠ line b b') (hAC : line a a' ≠ line c c') (hBC : line b b' ≠ line c c')`
  `(hab : line a b ∩ line a' b' = {x}) (hbc : line b c ∩ line b' c' = {y})`
  `(hac : line a c ∩ line a' c' = {z})`
  `(hx_not : x ∉ ({a, a', b, b', c, c'} : Set X))`
  `(hy_not : y ∉ ({a, a', b, b', c, c'} : Set X))`
  `(hz_not : z ∉ ({a, a', b, b', c, c'} : Set X)) :`
  `rank ({x, y, z} : Set X) ≤ 2 ↔ AreParaperspective a b c a' b' c'` (Cor 10.8.13)

---
### §10.9 Completions of Desarguesian Proaffine Liners (`Desargues/Completion.lean`)

* `theorem isDesarguesian_spreadCompletion (hDes : IsDesarguesian X)`
  `(hCR : IsCompletelyRegular X) :`
  `letI := spreadCompletionLiner hCR.1; IsDesarguesian (SpreadCompletion X)` (Thm 10.9.1)
* `theorem isDesarguesian_of_isProjectiveCompletion {Y : Type u} [Liner Y] {S : Set Y}`
  `(hPC : IsProjectiveCompletion S) (hDes : IsDesarguesian S) : IsDesarguesian Y` (Cor 10.9.5)
* `theorem desarguesian_spreadCompletion_tfae : List.TFAE [...]` (Thm 10.9.6, 1-based):
  1. `IsDesarguesian X ∧ IsProaffine X ∧ IsRegular X`
  2. `IsCompletely IsDesarguesian X`
  3. `∃ h3rk : IsKRanked X 3, letI := spreadCompletionLiner h3rk;`
     `IsDesarguesian (SpreadCompletion X) ∧ IsProjective (SpreadCompletion X)`
* `theorem isCompletely_isDesarguesian_iff :`
  `IsCompletely IsDesarguesian X ↔ IsDesarguesian X ∧ IsProaffine X ∧ IsRegular X` (Cor 10.9.7)
* `theorem isCompleteProperty_isDesarguesian : IsCompleteProperty IsDesarguesian` (Cor 10.9.8)
* `theorem isDesarguesian_projective_tfae (hProj : IsProjective X) : List.TFAE [...]`
  (Thm 10.9.9, Pt 1, 1-based):
  1. `IsDesarguesian X`
  2. `∀ H : Set X, IsFlat H → IsDesarguesian ((Set.univ \ H : Set X))`
  3. `∀ H : Set X, IsHyperplane H (Set.univ : Set X) → IsDesarguesian ((Set.univ \ H : Set X))`
* `theorem isDesarguesian_projective_threeLong_tfae (hProj : IsProjective X)`
  `(h3 : IsLong X 3) [Nonempty X] : List.TFAE [...]` (Thm 10.9.9, Pt 2, 1-based):
  1. `IsDesarguesian X`
  2. `∀ H : Set X, IsFlat H → IsDesarguesian ((Set.univ \ H : Set X))`
  3. `∀ H : Set X, IsHyperplane H (Set.univ : Set X) → IsDesarguesian ((Set.univ \ H : Set X))`
  4. `∃ H : Set X, IsHyperplane H (Set.univ : Set X) ∧ IsDesarguesian ((Set.univ \ H : Set X))`
  5. `∃ H : Set X, IsFlat H ∧ H ≠ Set.univ ∧ IsDesarguesian ((Set.univ \ H : Set X))`
* `theorem isDesarguesian_iff_isEverywhere_of_isProjective (hProj : IsProjective X) :`
  `IsDesarguesian X ↔ IsEverywhere IsDesarguesian X` (Cor 10.9.10, Pt 1)
* `theorem isDesarguesian_iff_isSomewhere_of_isProjective (hProj : IsProjective X)`
  `(h3 : IsLong X 3) [Nonempty X] :`
  `IsDesarguesian X ↔ IsSomewhere IsDesarguesian X` (Cor 10.9.10, Pt 2)
-/
