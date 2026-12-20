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

* `AreConcurrent (ℱ : Set (Set X)) : Prop`
  `(∀ L ∈ ℱ, IsLine L) ∧ ∃! o : X, ∀ L ∈ ℱ, o ∈ L`
* `AreParallel (ℱ : Set (Set X)) : Prop`
  `(∀ L ∈ ℱ, IsLine L) ∧ ∀ L ∈ ℱ, ∀ M ∈ ℱ, IsParallel L M`
* `AreParaconcurrent (ℱ : Set (Set X)) : Prop := AreParallel ℱ ∨ AreConcurrent ℱ`
* `AreParaconcurrent.isLine (h : AreParaconcurrent ℱ) (hL : L ∈ ℱ) : IsLine L`
* `AreParallel.inter_eq_empty_of_ne (h : AreParallel ℱ) (hL : L ∈ ℱ) (hM : M ∈ ℱ)`
  `(hne : L ≠ M) : L ∩ M = ∅`
* `AreParaconcurrent.rank_union_le_three (h3rk : IsKRanked X 3)`
  `(h : AreParaconcurrent ℱ) (hL : L ∈ ℱ) (hM : M ∈ ℱ) : rank (L ∪ M) ≤ 3`
* `AreParaconcurrent.rank_union_eq_three (h3rk : IsKRanked X 3)`
  `(h : AreParaconcurrent ℱ) (hL : L ∈ ℱ) (hM : M ∈ ℱ) (hne : L ≠ M) : rank (L ∪ M) = 3`
* `claim_10_1_2 (h3long : IsLong X 3) (hAff : IsAffine X) (hReg : IsRegular X)`
  `(hrk4 : (4 : Cardinal.{u}) ≤ rank (Set.univ : Set X))`
  `(hpara : AreParaconcurrent {A, B, C}) (hAB : A ≠ B) :`
  `∃ D, AreParaconcurrent {A, B, C, D} ∧ D ∩ flatHull (A ∪ C) = A ∩ B ∩ C` (Claim 10.1.2)
* `claim_10_1_3 (h3long) (hAff) (hReg) (hrk4) (hpara) (ha ha' hb hb' hc hc')`
  `(hab : IsParallel (line a b) (line a' b')) (hbc : IsParallel (line b c) (line b' c')) :`
  `∃ D, ∃ d ∈ D \ flatHull (A ∪ C), ∃ d' ∈ D \ flatHull (A ∪ C),`
  `  IsParallel (line a d) (line a' d') ∧ IsParallel (line c d) (line c' d') ∧`
  `  AreParaconcurrent {A, B, C, D}` (Claim 10.1.3)
* `desargues_affine (hAff : IsAffine X) (hReg : IsRegular X)`
  `(hrk4 : (4 : Cardinal.{u}) ≤ rank (Set.univ : Set X))`
  `(hpara : AreParaconcurrent {A, B, C}) (ha ha' hb hb' hc hc')`
  `(hab : IsParallel (line a b) (line a' b')) (hbc : IsParallel (line b c) (line b' c')) :`
  `IsParallel (line a c) (line a' c')` (Thm 10.1.1)

---
### §10.2 Desargues' Theorem for Proclus Liners (`Desargues/Proclus.lean`)

* `claim_10_2_2 (hRank : IsRanked X) (hpara : AreParaconcurrent {A, B, C})`
  `(ha ha' haa' hb hb' hbb' hc hc' hcc') (hP : IsPlane (flatHull {a, b, c}))`
  `(hQ : IsPlane (flatHull {a', b', c'})) (hPQ : flatHull {a, b, c} ≠ flatHull {a', b', c'}) :`
  `{a, b, c} ∩ flatHull {a', b', c'} = ∅ ∧ {a', b', c'} ∩ flatHull {a, b, c} = ∅`
  (Claim 10.2.2)
* `desargues_proclus (hProclus : IsProclus X) (hWM : IsWeaklyModular X)`
  `(hpara) (ha ha' haa' hb hb' hbb' hc hc' hcc') (hP hQ hPQ) :`
  `let T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c');`
  `rank T = 0 ∨ rank T = 2` (Thm 10.2.1)
* `desargues_proaffine (hPA : IsProaffine X) (hReg : IsRegular X)`
  `(hpara) (ha ha' haa' hb hb' hbb' hc hc' hcc') (hP hQ hPQ) :`
  `let T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c');`
  `rank T = 0 ∨ rank T = 2` (Cor 10.2.3)

---
### §10.3 Desargues' Theorem for Projective Liners (`Desargues/Projective.lean`)

* `DisjointTriangles (a b c a' b' c' : X) : Prop := ({a, b, c} : Set X) ∩ {a', b', c'} = ∅`
  (Def 10.3.2)
* `ArePerspectiveFrom (o a b c a' b' c' : X) : Prop` (Def 10.3.2)
  `ArePerspectiveFrom.ne_oa`, `ne_ob`, `ne_oc`, `ne_oa'`, `ne_ob'`, `ne_oc'`,
  `o_not_mem_ab`, `o_not_mem_bc`, `o_not_mem_ac`,
  `o_not_mem_a'b'`, `o_not_mem_b'c'`, `o_not_mem_a'c'`
* `AreCentrallyPerspective (a b c a' b' c' : X) : Prop := ∃ o, ArePerspectiveFrom o a b c a' b' c'`
  (Def 10.3.2)
* `projective_inter_unique_of_subset_plane (hProj : IsProjective X)`
  `(hP : IsPlane P) (hL₁ : IsLine L₁) (hL₂ : IsLine L₂)`
  `(h₁P : L₁ ⊆ P) (h₂P : L₂ ⊆ P) (hne : L₁ ≠ L₂) : ∃ t : X, L₁ ∩ L₂ = {t}`
* `desargues_projective (h3long : IsLong X 3) (hProj : IsProjective X)`
  `(hrk_ne3 : rank (Set.univ : Set X) ≠ 3) (hdisj : DisjointTriangles a b c a' b' c')`
  `(hpersp : AreCentrallyPerspective a b c a' b' c') :`
  `let T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c');`
  `#T = 3 ∧ rank T = 2` (Thm 10.3.3)

---
### §10.4 Desarguesian Liners (`Desargues/Basic.lean`)

* `IsDesarguesian (X : Type u) [Liner X] : Prop` (Def 10.4.1)
* `LinerEquiv.isDesarguesian_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :`
  `IsDesarguesian X ↔ IsDesarguesian Y`
* `isDesarguesian_of_rank_univ_le_two (hrk : rank (Set.univ : Set X) ≤ 2) : IsDesarguesian X`
* `isDesarguesian_iff_of_isProclus_isWeaklyModular (hProclus : IsProclus X)`
  `(hWM : IsWeaklyModular X) : IsDesarguesian X ↔ ...` (Thm 10.4.2)
* `isDesarguesian_iff_forall_threeLong_plane_of_isProclus (hProclus : IsProclus X) :`
  `IsDesarguesian X ↔ ∀ P : Set X, IsPlane P → IsLong P 3 → IsDesarguesian P` (Thm 10.4.3)
* `isDesarguesian_sdiff_of_isProjective {Y : Type u} [Liner Y] (hProj : IsProjective Y)`
  `(hDes : IsDesarguesian Y) {H : Set Y} (hH : IsFlat H) :`
  `IsDesarguesian ((Set.univ \ H : Set Y))` (Thm 10.4.4)
* `isDesarguesian_of_isLong_three_isProaffine_isRegular_rank_ne_three`
  `(h3long : IsLong X 3) (hPA : IsProaffine X) (hReg : IsRegular X)`
  `(hrk : rank (Set.univ : Set X) ≠ 3) : IsDesarguesian X` (Thm 10.4.5)
* `isDesarguesian_of_isBalanced_isRegular_rank_ne_three (hBal : IsBalanced X)`
  `(hReg : IsRegular X) (hrk : rank (Set.univ : Set X) ≠ 3)`
  `{m₃ : ℕ} (h3 : IsKBalancedWith X 3 (m₃ : Cardinal.{u})) : IsDesarguesian X` (Thm 10.4.6)
* `isDesarguesian_of_isAffine_mk_line_le_three (hAff : IsAffine X)`
  `(hle3 : ∀ L : Set X, IsLine L → #L ≤ 3) : IsDesarguesian X` (Prop 10.4.7)
* `isDesarguesian_of_isAffine_rank_ne_three (hAff : IsAffine X)`
  `(hrk : rank (Set.univ : Set X) ≠ 3) : IsDesarguesian X` (Cor 10.4.8)
* `isDesarguesian_of_isSteiner_isKRegular_three (hS : IsSteiner X)`
  `(h3Reg : IsKRegular X 3) : IsDesarguesian X` (Prop 10.4.9)

---
### §10.5 Desarguesian Affine Liners (`Desargues/AffineDesargues.lean`)

* `HasAffineDesargues (X : Type u) [Liner X] : Prop` (ADA, §10.5)
* `hasAffineDesargues_of_isDesarguesian (hDes : IsDesarguesian X) : HasAffineDesargues X`
  (Lem 10.5.2)
* `hasAffineDesargues_iff_parallel_of_isKRanked_three (h3rk : IsKRanked X 3) :`
  `HasAffineDesargues X ↔ ...` (Lem 10.5.3)
* `lemma_10_5_4_in_plane` / `lemma_10_5_4` (Lem 10.5.4)
* `isDesarguesian_of_isAffine_hasAffineDesargues (hAff : IsAffine X)`
  `(hADA : HasAffineDesargues X) : IsDesarguesian X` (Lem 10.5.5)
* `isDesarguesian_iff_hasAffineDesargues_of_isAffine (hAff : IsAffine X) :`
  `IsDesarguesian X ↔ HasAffineDesargues X` (Thm 10.5.1, Prażmowska)

---
### §10.6 Moufang Liners (`Desargues/Moufang.lean`, `Desargues/MoufangComplete.lean`)

* `IsMoufang (X : Type u) [Liner X] : Prop` (Def 10.6.1)
* `isMoufang_iff_forall_plane : IsMoufang X ↔ ∀ P : Set X, IsPlane P → IsMoufang P` (Prop 10.6.3)
* `isMoufang_iff_forall_threeLong_plane_of_isProclus (hProclus : IsProclus X) :`
  `IsMoufang X ↔ ∀ P : Set X, IsPlane P → IsLong P 3 → IsMoufang P` (Prop 10.6.4)
* `isMoufang_of_isDesarguesian (hDes : IsDesarguesian X) : IsMoufang X` (Prop 10.6.5)
* `isMoufang_sdiff_of_isProjective {Y : Type u} [Liner Y] (hProj : IsProjective Y)`
  `(hM : IsMoufang Y) {H : Set Y} (hH : IsFlat H) : IsMoufang ((Set.univ \ H : Set Y))`
  (Prop 10.6.6)
* `isFlat_horizon_of_isLong_four_isMoufang {Y : Type u} [Liner Y] {S : Set Y}`
  `(hPC : IsProjectiveCompletion S) (h4Y : IsLong Y 4) (hM : IsMoufang S) :`
  `IsFlat (Set.univ \ S : Set Y)`
* `isFlat_horizon_and_isCompletelyRegular_of_isMoufang {Y : Type u} [Liner Y] {S : Set Y}`
  `(hPC : IsProjectiveCompletion S) (h3S : IsLong S 3) (hM : IsMoufang S) :`
  `IsFlat (Set.univ \ S : Set Y) ∧ IsCompletelyRegular S` (Prop 10.6.7)
* `isLong_aleph0_of_infinite_proclus_regular_plane [Infinite X]`
  `(h3 : IsLong X 3) (hProcl : IsProclus X) (hReg : IsRegular X) (hPlane : IsPlaneLiner X) :`
  `IsLong X ℵ₀` (Claim 10.6.9)
* `subsingleton_all_intersecting_of_isMoufang` (Claim 10.6.10),
  `claim_10_6_12` (Claim 10.6.12), `claim_10_6_13` (Claim 10.6.13)
* `isParaPlayfair_of_aleph0_proclus_plane_isMoufang` (Lem 10.6.11)
* `isBiBolyai_of_aleph0_proclus_plane_isMoufang` (Lem 10.6.14)
* `isCompletelyRegular_of_isMoufang_isProaffine_isRegular (hM : IsMoufang X)`
  `(hPA : IsProaffine X) (hReg : IsRegular X) : IsCompletelyRegular X` (Thm 10.6.8)
* `isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular (hDes : IsDesarguesian X)`
  `(hPA : IsProaffine X) (hReg : IsRegular X) : IsCompletelyRegular X` (Cor 10.6.15)

---
### §10.7 Inverse Desargues Theorems (`Desargues/Inverse.lean`)

* `theorem_10_7_1` / `theorem_10_7_1_in_plane` (Thm 10.7.1)
* `AreParaperspective (a b c a' b' c' : X) : Prop` (Def 10.7.2)
* `areParaperspective_iff_of_disjoint (hT1 : IsTriangle a b c) (hT2 : IsTriangle a' b' c')`
  `(hdisj : DisjointTriangles a b c a' b' c') :`
  `AreParaperspective a b c a' b' c' ↔ ...` (Ex 10.7.3)
* `areParaperspective_of_parallel_sides` (Thm 10.7.4)
* `areParaperspective_of_parallel_sides_of_isDesarguesian` (Cor 10.7.5)
* `areParaperspective_of_parallel_axis` (Thm 10.7.6)
* `areParaperspective_of_collinear_axis` (Thm 10.7.7)

---
### §10.8 Parallel Desargues Theorems (`Desargues/Parallel.lean`)

* `parallel_desargues_sides` (Thm 10.8.1)
* `parallel_desargues_axis` (Thm 10.8.2)
* `parallel_desargues_collinear` (Thm 10.8.5)
* `collinear_axis_iff_areParaperspective` (Cor 10.8.13)

---
### §10.9 Completions of Desarguesian Proaffine Liners (`Desargues/Completion.lean`)

* `isDesarguesian_spreadCompletion (hDes : IsDesarguesian X) (hCR : IsCompletelyRegular X) :`
  `letI := spreadCompletionLiner hCR.1; IsDesarguesian (SpreadCompletion X)` (Thm 10.9.1)
* `isDesarguesian_of_isProjectiveCompletion {Y : Type u} [Liner Y] {S : Set Y}`
  `(hPC : IsProjectiveCompletion S) (hDes : IsDesarguesian S) : IsDesarguesian Y` (Cor 10.9.5)
* `desarguesian_spreadCompletion_tfae : List.TFAE [...]` (Thm 10.9.6)
* `isCompletely_isDesarguesian_iff :`
  `IsCompletely IsDesarguesian X ↔ IsDesarguesian X ∧ IsProaffine X ∧ IsRegular X` (Cor 10.9.7)
* `isCompleteProperty_isDesarguesian : IsCompleteProperty IsDesarguesian` (Cor 10.9.8)
* `isDesarguesian_projective_tfae (hProj : IsProjective X) : List.TFAE [...]` (Thm 10.9.9, Pt 1)
* `isDesarguesian_projective_threeLong_tfae (hProj : IsProjective X) (h3 : IsLong X 3)`
  `[Nonempty X] : List.TFAE [...]` (Thm 10.9.9, Pt 2)
* `isDesarguesian_iff_isEverywhere_of_isProjective (hProj : IsProjective X) :`
  `IsDesarguesian X ↔ IsEverywhere IsDesarguesian X` (Cor 10.9.10, Pt 1)
* `isDesarguesian_iff_isSomewhere_of_isProjective (hProj : IsProjective X) (h3 : IsLong X 3)`
  `[Nonempty X] : IsDesarguesian X ↔ IsSomewhere IsDesarguesian X` (Cor 10.9.10, Pt 2)
-/
