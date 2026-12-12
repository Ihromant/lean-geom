import LeanGeom.Liner.Axioms.Helpers
import LeanGeom.Liner.Axioms.Regularity
import LeanGeom.Liner.Axioms.Parallelity
import LeanGeom.Liner.Axioms.Balanced
import LeanGeom.Liner.Axioms.Projective
import LeanGeom.Liner.Axioms.Proclus
import LeanGeom.Liner.Axioms.Affine
import LeanGeom.Liner.Axioms.Injective

/-!
# Regularity and Parallelity Axioms (Chapter 3, §3.1–3.8)

Barrel module re-exporting `LeanGeom.Liner.Axioms.*`.
All declarations live in `namespace Liner` with `{X : Type u} [Liner X]`.

## `Helpers`
- Cardinal helpers:
  - `mk_pair_le_two (a b : X) : #({a, b} : Set X) ≤ 2`
  - `mk_pair_eq_two {a b : X} (hab : a ≠ b) : #({a, b} : Set X) = 2`
  - `mk_triple_le_three (a b c : X) : #({a, b, c} : Set X) ≤ 3`
  - `mk_triple_eq_three {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :`
    `#({a, b, c} : Set X) = 3`
  - `mk_quad_le_four (a b c d : X) : #({a, b, c, d} : Set X) ≤ 4`
  - `mk_quad_eq_four {a b c d : X} (hab hac had hbc hbd hcd) : #({a, b, c, d} : Set X) = 4`
  - `cardinal_eq_nat_of_le_of_lt {c : Cardinal.{u}} {n : ℕ} (hle : (n : Cardinal.{u}) ≤ c)`
    `(hlt : c < ((n + 1 : ℕ) : Cardinal.{u})) : c = (n : Cardinal.{u})`
  - `cardinal_eq_succ_of_lt_of_le {c : Cardinal.{u}} {n : ℕ} (hlt : (n : Cardinal.{u}) < c)`
    `(hle : c ≤ ((n + 1 : ℕ) : Cardinal.{u})) : c = ((n + 1 : ℕ) : Cardinal.{u})`
  - `exists_pair_ne_of_two_le_mk {S : Set X} (h2 : (2 : Cardinal.{u}) ≤ #S) :`
    `∃ a ∈ S, ∃ b ∈ S, a ≠ b`
  - `exists_third_ne_of_two_lt_mk {S : Set X} (h2 : (2 : Cardinal.{u}) < #S) (a b : X) :`
    `∃ c ∈ S, c ≠ a ∧ c ≠ b`
  - `exists_pair_eq_of_two_le_mk_lt_three {A : Set X} (h2 : (2 : Cardinal.{u}) ≤ #A)`
    `(h3 : #A < 3) : ∃ a₁ a₂ : X, a₁ ≠ a₂ ∧ A = {a₁, a₂}`
  - `not_mem_of_inter_eq_empty {A B : Set X} (h : A ∩ B = ∅) {x : X}`
    `(hxA : x ∈ A) (hxB : x ∈ B) : False`
  - `mk_eq_of_rel_bijection {A B : Set X} (R : X → X → Prop)`
    `(hAB : ∀ a ∈ A, ∃! b, b ∈ B ∧ R a b) (hBA : ∀ b ∈ B, ∃! a, a ∈ A ∧ R a b) : #A = #B`
- Line & plane helpers:
  - `IsLine.line_eq {L : Set X} (hL : IsLine L) {a b : X}`
    `(ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) : line a b = L`
  - `IsLine.eq_of_mem_two {L₁ L₂ : Set X} (hL₁ : IsLine L₁) (hL₂ : IsLine L₂) {a b : X}`
    `(ha₁ : a ∈ L₁) (hb₁ : b ∈ L₁) (ha₂ : a ∈ L₂) (hb₂ : b ∈ L₂) (hab : a ≠ b) : L₁ = L₂`
  - `mem_line_right_of_mem {a b c : X} (hc : c ∈ line a b) (hac : a ≠ c) : b ∈ line a c`
  - `mem_line_left_of_mem {a b c : X} (hc : c ∈ line a b) (hbc : b ≠ c) : a ∈ line b c`
  - `mem_line_left_of_mem' {a b c : X} (hc : c ∈ line a b) (hcb : c ≠ b) : a ∈ line c b`
  - `IsLine.exists_ne {L : Set X} (hL : IsLine L) (x : X) : ∃ y ∈ L, y ≠ x`
  - `IsLine.exists_two_ne {L : Set X} (hL : IsLine L) : ∃ a ∈ L, ∃ b ∈ L, a ≠ b`
  - `isFlat_univ : IsFlat (Set.univ : Set X)`
  - `isFlat_line (a b : X) : IsFlat (line a b)`
  - `IsLine.exists_mem_not_mem_of_ne {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)`
    `(hne : L ≠ Λ) : ∃ x ∈ L, x ∉ Λ`
  - `IsLine.two_le_mk {L : Set X} (hL : IsLine L) : (2 : Cardinal.{u}) ≤ #L`
  - `exists_third_point_of_three_le_mk {a b : X} (h3 : (3 : Cardinal.{u}) ≤ #(line a b)) :`
    `∃ c ∈ line a b, c ≠ a ∧ c ≠ b`
  - `IsLong.exists_third_point (h3 : IsLong X 3) {a b : X} (hab : a ≠ b) :`
    `∃ c ∈ line a b, c ≠ a ∧ c ≠ b`
  - `exists_third_point_of_line_ne_pair {o p : X} (hne : line o p ≠ {o, p}) :`
    `∃ q ∈ line o p, q ≠ o ∧ q ≠ p`
  - `line_self_inter_eq_empty {p : X} {S : Set X} (hp : p ∉ S) : line p p ∩ S = ∅`
  - `isFlat_insert_of_line_eq_pair {F : Set X} (hF : IsFlat F) {x : X}`
    `(hall : ∀ a ∈ F, line a x = {a, x}) : IsFlat (insert x F)`
  - `mem_lineUnion {S T : Set X} {z : X} : z ∈ lineUnion S T ↔ ∃ s ∈ S, ∃ t ∈ T, z ∈ line s t`
  - `lineUnion_line_subset_flatHull_insert {A : Set X} {a b : X} (ha : a ∈ A) :`
    `lineUnion A (line a b) ⊆ flatHull (insert b A)`
  - `Concurrent.of_inter_nonempty_ne {L₁ L₂ : Set X} (hL₁ : IsLine L₁) (hL₂ : IsLine L₂)`
    `(hne : L₁ ≠ L₂) (hinter : (L₁ ∩ L₂).Nonempty) : Concurrent L₁ L₂`
  - `exists_line_and_point_not_mem_of_three_le_rank {F : Set X} (hF : IsFlat F)`
    `(h3 : (3 : Cardinal.{u}) ≤ rank F) : ∃ Λ : Set X, IsLine Λ ∧ Λ ⊆ F ∧ ∃ x ∈ F, x ∉ Λ`
  - `exists_line_and_point_not_mem_of_isPlane {P : Set X} (hP : IsPlane P) :`
    `∃ Λ : Set X, IsLine Λ ∧ Λ ⊆ P ∧ ∃ x ∈ P, x ∉ Λ`
  - `IsRanked.isKRanked (h : IsRanked X) (κ : Cardinal.{u}) : IsKRanked X κ`
  - `plane_eq_flatHull_insert_of_isKRanked_three (h3rk : IsKRanked X 3) {P L : Set X}`
    `(hP : IsPlane P) (hL : IsLine L) (hLP : L ⊆ P) {p : X} (hpP : p ∈ P) (hpL : p ∉ L) :`
    `P = flatHull (insert p L)`
- Constructors:
  - `ofThirdPoint {Y : Type u} (third : Y → Y → Y) (hcomm : ∀ a b, third a b = third b a)`
    `(hinvol : ∀ {a b}, a ≠ b → third a (third a b) = b)`
    `(hne_left : ∀ {a b}, a ≠ b → third a b ≠ a) : Liner Y`
  - `ofStrictCollinear {Y : Type u} (P : Y → Y → Y → Prop)`
    `(hperm : ∀ {x y z}, P x y z → P x z y ∧ P y x z)`
    `(htrans : ∀ {a b x y}, a ≠ b → x ≠ y → P a x b → P a y b → P x a y ∧ P x b y) : Liner Y`
  - `ofThirdPoint_mk_line {Y : Type u} (third hcomm hinvol hne_left) {a b : Y} (hab : a ≠ b) :`
    `#(@line Y (ofThirdPoint third hcomm hinvol hne_left) a b) = 3`

## `Regularity` (§3.1)
- Definitions (Def 3.1.1, Def 3.1.3):
  - `IsStronglyRegular X : Prop := ∀ A, IsFlat A → A.Nonempty →`
    `∀ b ∉ A, flatHull (insert b A) = lineUnion A {b}`
  - `IsRegular X : Prop := ∀ A, IsFlat A → ∀ a ∈ A, ∀ b ∉ A,`
    `flatHull (insert b A) = lineUnion A (line a b)`
  - `IsProregular X : Prop := ∀ A, IsFlat A → ∀ a ∈ A, ∀ b ∉ A, line a b ≠ {a, b} →`
    `flatHull (insert b A) = lineUnion A (line a b)`
  - `IsWeaklyRegular X : Prop := ∀ A, IsFlat A → ∀ a ∈ A, ∀ b ∉ A,`
    `flatHull (insert b A) = ⋃ x ∈ A, flatHull ({a, b, x} : Set X)`
  - `IsKRegular X κ : Prop := ∀ A, #A < κ → ∀ o ∈ flatHull A, ∀ p ∉ flatHull A,`
    `flatHull (insert p A) = lineUnion (flatHull A) (line o p)`
  - `IsKProregular X κ : Prop := ∀ A, #A < κ → ∀ o ∈ flatHull A, ∀ p ∉ flatHull A,`
    `line o p ≠ {o, p} → flatHull (insert p A) = lineUnion (flatHull A) (line o p)`
- Results:
  - `isRegular_of_isStronglyRegular (h : IsStronglyRegular X) : IsRegular X` (Prop 3.1.2)
  - `isProregular_and_isWeaklyRegular_of_isRegular (h : IsRegular X) :`
    `IsProregular X ∧ IsWeaklyRegular X` (Prop 3.1.2)
  - `isKRegular_mono {κ₁ κ₂ : Cardinal.{u}} (h : κ₁ ≤ κ₂) (hX : IsKRegular X κ₂) :`
    `IsKRegular X κ₁`
  - `isKProregular_of_isKRegular {κ : Cardinal.{u}} (hX : IsKRegular X κ) : IsKProregular X κ`
  - `isRegular_iff_forall_isKRegular : IsRegular X ↔ ∀ κ : Cardinal.{u}, IsKRegular X κ`
  - `isProregular_iff_forall_isKProregular :`
    `IsProregular X ↔ ∀ κ : Cardinal.{u}, IsKProregular X κ`
  - `isKRegular_iff_isKProregular_of_isLong_three (h3 : IsLong X 3) (κ : Cardinal.{u}) :`
    `IsKRegular X κ ↔ IsKProregular X κ` (Ex 3.1.4)
  - `isKRegular_two : IsKRegular X 2` (Ex 3.1.5)
  - `isKRanked_and_hasKExchange_of_isKProregular {κ : Cardinal.{u}} (hX : IsKProregular X κ) :`
    `IsKRanked X κ ∧ HasKExchange X κ` (Prop 3.1.6)
  - `isRanked_and_hasExchange_of_isProregular (hX : IsProregular X) :`
    `IsRanked X ∧ HasExchange X` (Cor 3.1.8)
  - `hasExchange_iff_hasKExchange_three_of_isWeaklyRegular (hW : IsWeaklyRegular X) :`
    `HasExchange X ↔ HasKExchange X 3` (Prop 3.1.9)
  - `isRegular_iff_isWeaklyRegular_and_isKRegular_three :`
    `IsRegular X ↔ IsWeaklyRegular X ∧ IsKRegular X 3` (Prop 3.1.10)
  - `AxiomOfRegularity X : Prop := ∀ o a b u v x y z : X,`
    `L o v u → L a x v → L b y u → L x z y →`
    `∃ s t c w : X, L a s o ∧ L b t o ∧ L s c t ∧ L o w u ∧ L c z w` (Thm 3.1.11)
  - `isRegular_iff_isKRegular_four_and_AR :`
    `(IsRegular X ↔ IsKRegular X 4) ∧ (IsKRegular X 4 ↔ AxiomOfRegularity X)` (Thm 3.1.11)
  - `isRegular_iff_isKRegular_rank_univ :`
    `IsRegular X ↔ IsKRegular X (rank (Set.univ : Set X))` (Cor 3.1.12)
  - `isRegular_iff_lineUnion_three_lines_isFlat : IsRegular X ↔ ∀ A B C : Set X,`
    `IsLine A → IsLine B → IsLine C → (A ∩ B ∩ C).Nonempty →`
    `IsFlat (lineUnion (lineUnion A B) C)` (Ex 3.1.13)
  - `Axiom3Proregular X : Prop := ∀ o a b u v x y z p : X,`
    `L o v u → L a x u → L b y v → L o b a → L x z y → L o p u → o ≠ p → p ≠ u →`
    `∃ s w : X, L o s a ∧ L o w u ∧ L s z w` (Prop 3.1.14)
  - `isKProregular_three_iff_axiom3Proregular : IsKProregular X 3 ↔ Axiom3Proregular X`
    (Prop 3.1.14)
  - `isWeaklyRegular_iff : IsWeaklyRegular X ↔ ∀ o x y z : X,`
    `∀ p ∈ flatHull {o, x, z}, ∀ q ∈ flatHull {o, y, z}, ∀ r ∈ line p q,`
    `∃ s ∈ flatHull {x, o, y}, r ∈ flatHull {o, s, z}` (Ex 3.1.15)
  - `regularity_invariance (e : LinerEquiv X Y) (κ : Cardinal.{u}) :`
    `(IsRegular X ↔ IsRegular Y) ∧ (IsStronglyRegular X ↔ IsStronglyRegular Y) ∧`
    `(IsWeaklyRegular X ↔ IsWeaklyRegular Y) ∧ (IsProregular X ↔ IsProregular Y) ∧`
    `(IsKRegular X κ ↔ IsKRegular Y κ) ∧ (IsKProregular X κ ↔ IsKProregular Y κ)` (Ex 3.1.16)

## `Parallelity` (§3.2)
- `parallelLines (P L : Set X) (x : X) : Set (Set X) := {Λ | IsLine Λ ∧ x ∈ Λ ∧ Λ ⊆ P \ L}`
  - `line_mem_parallelLines {P L : Set X} (hP : IsPlane P) {v p : X}`
    `(hvP : v ∈ P) (hpP : p ∈ P) (hvp : v ≠ p) (hdisj : line v p ∩ L = ∅) :`
    `line v p ∈ parallelLines P L p`
  - `parallelLines.inter_eq_empty {P L Λ : Set X} {p : X} (hΛ : Λ ∈ parallelLines P L p) :`
    `Λ ∩ L = ∅`
- Postulates (Def 3.2.1–3.2.2) — all quantify `∀ P L, IsPlane P → IsLine L → L ⊆ P → ∀ x ∈ P \ L`:
  - `IsProclus X` (`(parallelLines P L x).Subsingleton`)
  - `IsPlayfair X` (`∃! Λ, Λ ∈ parallelLines P L x`)
  - `IsBolyai X` (`(parallelLines P L x).Nonempty`)
  - `IsLobachevsky X` (`∃ Λ₁ Λ₂, Λ₁ ∈ ... ∧ Λ₂ ∈ ... ∧ Λ₁ ≠ Λ₂`)
  - `IsKHypoparallel X κ` (`#(parallelLines P L x) ≤ κ`)
  - `IsKParallel X κ` (`#(parallelLines P L x) = κ`)
  - `IsKHyperparallel X κ` (`κ ≤ #(parallelLines P L x)`)
  - `isKParallel_iff_hypo_and_hyper (κ : Cardinal.{u}) :`
    `IsKParallel X κ ↔ IsKHypoparallel X κ ∧ IsKHyperparallel X κ`
  - `isProclus_iff_isKHypoparallel_one : IsProclus X ↔ IsKHypoparallel X 1`
  - `isPlayfair_iff_isKParallel_one : IsPlayfair X ↔ IsKParallel X 1`
  - `isBolyai_iff_isKHyperparallel_one : IsBolyai X ↔ IsKHyperparallel X 1`
  - `isLobachevsky_iff_isKHyperparallel_two : IsLobachevsky X ↔ IsKHyperparallel X 2`
- First-order axioms (Def 3.2.3):
  - `IsProjective X : Prop := ∀ o x y, ∀ p ∈ line x y, ∀ v ∈ line o y \ {p},`
    `(line v p ∩ line o x).Nonempty`
  - `IsProaffine X : Prop := ∀ o x y, ∀ p ∈ line x y \ line o x,`
    `∃ u ∈ line o y, ∀ v ∈ line o y \ {u}, (line v p ∩ line o x).Nonempty`
  - `IsAffine X : Prop := ∀ o x y, ∀ p ∈ line x y \ line o x,`
    `∃ u ∈ line o y, ∀ v ∈ line o y, u = v ↔ line v p ∩ line o x = ∅`
  - `IsHyperaffine X : Prop := ∀ o x y, ∀ p ∈ line x y \ line o x,`
    `∃ u ∈ line o y, line u p ∩ line o x = ∅`
  - `IsHyperbolic X : Prop := ∀ o x y, ∀ p ∈ line x y \ (line o x ∪ line o y),`
    `∃ u ∈ line o y, ∃ v ∈ line o y, u ≠ v ∧ line u p ∩ line o x = ∅ ∧ line v p ∩ line o x = ∅`
  - `IsInjective X : Prop := ∀ o x y, ∀ p ∈ line x y \ (line o x ∪ line o y),`
    `∀ u ∈ line o y \ ({o, y} : Set X), line u p ∩ line o x = ∅`
- Implications (Ex 3.2.6–3.2.7):
  - `isHyperaffine_of_isLong_three_and_isInjective (h3 : IsLong X 3) (hInj : IsInjective X) :`
    `IsHyperaffine X` (Ex 3.2.6)
  - `isHyperbolic_of_isLong_four_and_isInjective (h4 : IsLong X 4) (hInj : IsInjective X) :`
    `IsHyperbolic X` (Ex 3.2.6)
  - `isKHypoparallel_zero_iff_isKParallel_zero : IsKHypoparallel X 0 ↔ IsKParallel X 0`
  - `isProclus_of_isKHypoparallel_zero (h : IsKHypoparallel X 0) : IsProclus X`
  - `isProclus_of_isPlayfair (h : IsPlayfair X) : IsProclus X`
  - `isBolyai_of_isPlayfair (h : IsPlayfair X) : IsBolyai X`
  - `isBolyai_of_isLobachevsky (h : IsLobachevsky X) : IsBolyai X`
  - `isProaffine_of_isProjective (h : IsProjective X) : IsProaffine X`
  - `isProaffine_of_isAffine (h : IsAffine X) : IsProaffine X`
  - `isHyperaffine_of_isAffine (h : IsAffine X) : IsHyperaffine X`
  - `isHyperaffine_of_isHyperbolic (h : IsHyperbolic X) : IsHyperaffine X`
  - `isStronglyRegular_of_isProjective (hProj : IsProjective X) : IsStronglyRegular X`
  - `isKHypoparallel_zero_of_isStronglyRegular (hSR : IsStronglyRegular X) : IsKHypoparallel X 0`
  - `isKParallel_zero_iff_isProjective : IsKParallel X 0 ↔ IsProjective X`
  - `IsProjective.inter_nonempty_of_subset_plane (hProj : IsProjective X) {P L₁ L₂ : Set X}`
    `(hP : IsPlane P) (hL₁ : IsLine L₁) (hL₂ : IsLine L₂) (h₁P : L₁ ⊆ P) (h₂P : L₂ ⊆ P) :`
    `(L₁ ∩ L₂).Nonempty`
  - `isProaffine_of_isKHypoparallel_one (h : IsKHypoparallel X 1) : IsProaffine X`
  - `isAffine_of_isProaffine_and_isHyperaffine (hProaff : IsProaffine X)`
    `(hHyp : IsHyperaffine X) : IsAffine X`
  - `isHyperaffine_of_isProclus_and_exists_parallel (hProclus : IsProclus X)`
    `(hex : ∀ {L : Set X} {p : X}, IsLine L → p ∉ L → flatHull (insert p L) ≠ insert p L →`
    `(parallelLines (flatHull (insert p L)) L p).Nonempty) : IsHyperaffine X`
  - `isAffine_of_isKParallel_one (h : IsKParallel X 1) : IsAffine X`
  - `isBolyai_of_isLong_three_and_isHyperaffine (h3 : IsLong X 3) (hHyp : IsHyperaffine X) :`
    `IsBolyai X`
  - `isLobachevsky_of_isLong_three_and_isHyperbolic (h3 : IsLong X 3) (hHyp : IsHyperbolic X) :`
    `IsLobachevsky X`
- `isKRanked_three_of_isKParallel_finite {κ : Cardinal.{u}} (hPar : IsKParallel X κ)`
  `(hfin : κ < ℵ₀) : IsKRanked X 3` (Prop 3.2.8)
- `isInjective_iff_no_four_pairwise_concurrent : IsInjective X ↔ ∀ L₁ L₂ L₃ L₄ : Set X,`
  `IsLine L₁ → IsLine L₂ → IsLine L₃ → IsLine L₄ →`
  `L₁ ≠ L₂ → L₁ ≠ L₃ → L₁ ≠ L₄ → L₂ ≠ L₃ → L₂ ≠ L₄ → L₃ ≠ L₄ →`
  `L₁ ∩ L₂ ∩ L₃ = ∅ → L₁ ∩ L₂ ∩ L₄ = ∅ → L₁ ∩ L₃ ∩ L₄ = ∅ → L₂ ∩ L₃ ∩ L₄ = ∅ →`
  `Disjoint L₁ L₂ ∨ Disjoint L₁ L₃ ∨ Disjoint L₁ L₄ ∨`
  `Disjoint L₂ L₃ ∨ Disjoint L₂ L₄ ∨ Disjoint L₃ L₄` (Prop 3.2.9)
- `LinerEquiv.mk_parallelLines_image (e : LinerEquiv X Y) (P L : Set X) (x : X) :`
  `#(parallelLines (e '' P) (e '' L) (e x)) = #(parallelLines P L x)`
- `parallelity_invariance (e : LinerEquiv X Y) (κ : Cardinal.{u}) :`
  `(IsProjective X ↔ IsProjective Y) ∧ (IsProaffine X ↔ IsProaffine Y) ∧`
  `(IsAffine X ↔ IsAffine Y) ∧ (IsHyperaffine X ↔ IsHyperaffine Y) ∧`
  `(IsHyperbolic X ↔ IsHyperbolic Y) ∧ (IsInjective X ↔ IsInjective Y) ∧`
  `(IsProclus X ↔ IsProclus Y) ∧ (IsPlayfair X ↔ IsPlayfair Y) ∧`
  `(IsBolyai X ↔ IsBolyai Y) ∧ (IsLobachevsky X ↔ IsLobachevsky Y) ∧`
  `(IsKHypoparallel X κ ↔ IsKHypoparallel Y κ) ∧ (IsKParallel X κ ↔ IsKParallel Y κ) ∧`
  `(IsKHyperparallel X κ ↔ IsKHyperparallel Y κ)` (Ex 3.2.16)

## `Balanced` (§3.3)
- Definitions (Def 3.3.1, Rem 3.3.5, Rem 3.3.20, Rem 3.3.33):
  - `IsKBalancedWith X κ μ : Prop := ∀ A : Set X, IsFlat A → rank A = κ → #A = μ`
  - `IsKBalanced X κ : Prop := ∃ μ : Cardinal.{u}, IsKBalancedWith X κ μ`
  - `IsBalanced X : Prop := ∀ κ : Cardinal.{u}, IsKBalanced X κ`
  - `allLines X : Set (Set X) := {L | IsLine L}`
  - `linesInThrough (F : Set X) (x : X) : Set (Set X) := {L | IsLine L ∧ x ∈ L ∧ L ⊆ F}`
  - `cardSubOne (κ : Cardinal.{u}) : Cardinal.{u}` (predecessor: `n ↦ n - 1`, `κ ≥ ℵ₀ ↦ κ`)
  - `IsAdmissible (k v : ℕ) : Prop := (k - 1) ∣ (v - 1) ∧ (k - 1) * k ∣ (v - 1) * v`
  - `affineOrder X (hAff : IsAffine X) : Cardinal.{u}` (common line cardinality of `X`)
  - `HasProjectiveOrder X (n : ℕ) : Prop := IsProjective X ∧ IsKBalancedWith X 2 (n + 1 : ℕ)`
- Basic balanced & line lemmas:
  - `isKBalancedWith_one : IsKBalancedWith X 1 1` (Rem 3.3.2)
  - `isKBalancedWith_two_iff (μ : Cardinal.{u}) :`
    `IsKBalancedWith X 2 μ ↔ ∀ L : Set X, IsLine L → #L = μ` (Rem 3.3.2)
  - `IsKBalancedWith.mk_line {μ} (h2 : IsKBalancedWith X 2 μ) {L} (hL : IsLine L) : #L = μ`
  - `IsKBalancedWith.mk_line_pair {μ} (h2 : IsKBalancedWith X 2 μ) {a b : X} (hab : a ≠ b) :`
    `#(line a b) = μ`
  - `two_le_of_isKBalancedWith_two_of_isLine {μ} (h2 : IsKBalancedWith X 2 μ) {L}`
    `(hL : IsLine L) : (2 : Cardinal.{u}) ≤ μ`
  - `line_eq_pair_of_isKBalancedWith_two_lt_three {μ} (h2 : IsKBalancedWith X 2 μ)`
    `(hμ : μ < 3) (a b : X) : line a b = {a, b}`
  - `line_eq_pair_of_isKBalanced_two_of_not_isLong_three (h2 : IsKBalanced X 2)`
    `(hnot3 : ¬ IsLong X 3) (a b : X) : line a b = {a, b}`
  - `isFlat_of_forall_line_eq_pair (h : ∀ u v : X, line u v = {u, v}) (A : Set X) : IsFlat A`
- Concurrent & equicardinality:
  - `Concurrent.symm {L₁ L₂} (h : Concurrent L₁ L₂) : Concurrent L₂ L₁`
  - `Concurrent.ne {L₁ L₂} (h : Concurrent L₁ L₂) : L₁ ≠ L₂`
  - `Concurrent.exists_mem_not_mem {L₁ L₂} (h : Concurrent L₁ L₂) : ∃ x ∈ L₁, x ∉ L₂`
  - `Concurrent.isPlane_flatHull_union {L₁ L₂} (h : Concurrent L₁ L₂) :`
    `IsPlane (flatHull (L₁ ∪ L₂))`
  - `mk_eq_of_concurrent_eq (hconc : ∀ {L Λ}, Concurrent L Λ → #L = #Λ)`
    `{L Λ} (hL : IsLine L) (hΛ : IsLine Λ) : #L = #Λ`
  - `isKBalanced_two_of_concurrent_eq (hconc : ∀ {L Λ}, Concurrent L Λ → #L = #Λ) :`
    `IsKBalanced X 2`
- Flat-subliner transfer:
  - `val_image_line_of_isFlat {F : Set X} (hF : IsFlat F) (a b : F) :`
    `Subtype.val '' (line a b : Set F) = line a.1 b.1`
  - `mk_line_subliner_of_isFlat {F : Set X} (hF : IsFlat F) (a b : F) :`
    `#(line a b : Set F) = #(line a.1 b.1)`
  - `IsKBalancedWith.subliner_two {μ} (h2 : IsKBalancedWith X 2 μ) {F : Set X} (hF : IsFlat F) :`
    `IsKBalancedWith F 2 μ`
  - `IsProjective.subliner (hProj : IsProjective X) {F : Set X} (hF : IsFlat F) : IsProjective F`
  - `allLinesSublinerEquiv {F : Set X} (hF : IsFlat F) :`
    `allLines F ≃ {L : Set X | IsLine L ∧ L ⊆ F}`
  - `mk_allLines_subliner_of_isFlat {F : Set X} (hF : IsFlat F) :`
    `#(allLines F) = #{L : Set X | IsLine L ∧ L ⊆ F}`
  - `mk_linesInThrough_subliner_of_isFlat {F : Set X} (hF : IsFlat F) (x : F) :`
    `#(linesInThrough (Set.univ : Set F) x) = #(linesInThrough F x.1)`
  - `rank_univ_subliner_of_isFlat {F : Set X} (hF : IsFlat F)`
    `(hEx : HasKExchange X (rank F)) : rank (Set.univ : Set F) = rank F`
- Cardinal arithmetic:
  - `cardSubOne_nat (n : ℕ) : cardSubOne (n : Cardinal.{u}) = ((n - 1 : ℕ) : Cardinal.{u})`
  - `cardSubOne_of_aleph0_le {κ} (h : ℵ₀ ≤ κ) : cardSubOne κ = κ`
  - `cardSubOne_add_one {κ} (h : 1 ≤ κ) : cardSubOne κ + 1 = κ`
  - `cardSubOne_le (κ) : cardSubOne κ ≤ κ`
  - `one_le_cardSubOne {κ} (h : 2 ≤ κ) : 1 ≤ cardSubOne κ`
  - `cardinal_add_right_cancel {a b c} (h : a + c = b + c) (hc : c < ℵ₀ ∨ c < a + c) : a = b`
  - `cardinal_add_left_cancel {a b c} (h : c + a = c + b) (hc : c < ℵ₀ ∨ c < c + a) : a = b`
  - `mk_sdiff_singleton_eq_sub_one {S : Set X} {x : X} (hx : x ∈ S) :`
    `#(S \ {x} : Set X) = cardSubOne #S`
  - `cardinal_mul_right_cancel {a b c} (hc0 : c ≠ 0) (h : a * c = b * c)`
    `(hc : c < ℵ₀ ∨ c < a * c ∨ (c ≤ a ∧ c ≤ b)) : a = b`
  - `cardinal_one_add_mul_right_cancel {a b c} (hc0 : c ≠ 0) (h : 1 + a * c = 1 + b * c)`
    `(hc : c < ℵ₀ ∨ c < 1 + a * c ∨ (c ≤ a ∧ c ≤ b)) : a = b`
  - `cardinal_one_add_mul_left_cancel {a b c} (hc0 : c ≠ 0) (h : 1 + c * a = 1 + c * b)`
    `(hc : c < ℵ₀ ∨ c < 1 + c * a ∨ (c ≤ a ∧ c ≤ b)) : a = b`
- Partitions:
  - `mk_flat_eq_one_add_mul_linesInThrough {μ} (h2 : IsKBalancedWith X 2 μ) {F : Set X}`
    `(hF : IsFlat F) {x : X} (hx : x ∈ F) : #F = 1 + #(linesInThrough F x) * cardSubOne μ`
  - `mk_linesInThrough_plane {P Λ : Set X} (hP : IsPlane P) (hΛ : IsLine Λ) (hΛP : Λ ⊆ P)`
    `{x : X} (hxP : x ∈ P) (hxΛ : x ∉ Λ) : #(linesInThrough P x) = #(parallelLines P Λ x) + #Λ`
  - `exists_plane_of_three_le_rank_univ (h3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) :`
    `∃ P : Set X, IsPlane P`
- Main theorems:
  - `balanced2_incidence_equations {μ} (h2 : IsKBalancedWith X 2 μ) (hlt : μ < #X) :`
    `(∀ x : X, #X = 1 + cardSubOne μ * #(linesInThrough Set.univ x)) ∧`
    `(∀ x y : X, #(linesInThrough Set.univ x) = #(linesInThrough Set.univ y)) ∧`
    `(∀ x : X, μ * #(allLines X) = #X * #(linesInThrough Set.univ x))` (Thm 3.3.3)
  - `isKBalanced_two_iff_forall_isPlane_isKBalanced_two :`
    `IsKBalanced X 2 ↔ ∀ P : Set X, IsPlane P → IsKBalanced P 2` (Prop 3.3.3)
  - `balanced2_finite_dvd [Finite X] {k : ℕ} (h2 : IsKBalancedWith X 2 (k : Cardinal.{u}))`
    `(hlt : (k : Cardinal.{u}) < #X) (x : X) {r : ℕ}`
    `(hr : #(linesInThrough Set.univ x) = (r : Cardinal.{u})) : k ∣ (r - 1) * r` (Thm 3.3.4)
  - `isKBalancedWith_three_of_isKBalancedWith_two_and_isKParallel {μ κ}`
    `(h2 : IsKBalancedWith X 2 μ) (hPar : IsKParallel X κ) :`
    `IsKBalancedWith X 3 (1 + (κ + μ) * cardSubOne μ)` (Thm 3.3.8)
  - `balanced2_balanced3_structure {μ ν} (hrank3 : (3 : Cardinal.{u}) ≤ rank Set.univ)`
    `(h2 : IsKBalancedWith X 2 μ) (h3 : IsKBalancedWith X 3 ν) :`
    `(∃! lam, μ ≤ lam ∧ ν = 1 + lam * cardSubOne μ) ∧`
    `(μ < ν → ∃! κ, IsKParallel X κ ∧ ν = 1 + (κ + μ) * cardSubOne μ) ∧`
    `(ν < ℵ₀ → ∀ k n : ℕ, μ = k → ν = n → ∀ lam κ : ℕ, n = 1 + lam * (k - 1) →`
    `lam = κ + k → k ∣ (lam - 1) * lam ∧ k ∣ (κ - 1) * κ)` (Prop 3.3.9)
  - `exists_point_outside_concurrent_lines {κ} (hPar : IsKParallel X κ)`
    `(hcond : 0 < κ ∨ IsLong X 3) {Λ Λ'} (hconc : Concurrent Λ Λ') :`
    `∃ z ∈ flatHull (Λ ∪ Λ'), z ∉ Λ ∧ z ∉ Λ'` (Claim 3.3.11)
  - `isKBalanced_two_and_three_of_isKParallel_finite {κ} (hPar : IsKParallel X κ)`
    `(hfin : κ < ℵ₀) (hcond : 0 < κ ∨ IsLong X 3) : ∃ μ, IsKBalancedWith X 2 μ ∧`
    `IsKBalancedWith X 3 (1 + (κ + μ) * cardSubOne μ) ∧`
    `(3 ≤ rank (Set.univ : Set X) → ∀ k m : ℕ, μ = k → κ = m → k ∣ (m - 1) * m)` (Thm 3.3.9)
  - `finite_threeLong_parallel_iff_balanced23 [Finite X] (h3long : IsLong X 3)`
    `(hrank3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) :`
    `((∃ κ, IsKParallel X κ) ↔ (IsKBalanced X 2 ∧ IsKBalanced X 3)) ∧`
    `((IsKBalanced X 2 ∧ IsKBalanced X 3) ↔ ∃ μ ν, IsKBalancedWith X 2 μ ∧`
    `IsKBalancedWith X 3 ν ∧ ∃! κ, IsKParallel X κ ∧ ν = 1 + (κ + μ) * cardSubOne μ)`
    (Cor 3.3.12)
  - `exists_line_disjoint_of_concurrent_of_isKParallel_ge_two [Finite X] {k κ : ℕ}`
    `(h2 : IsKBalancedWith X 2 (k : Cardinal.{u})) (hPar : IsKParallel X (κ : Cardinal.{u}))`
    `(hκ2 : 2 ≤ κ) {V H} (hconc : Concurrent V H) :`
    `∃ D, IsLine D ∧ D ⊆ flatHull (V ∪ H) ∧ Disjoint D V ∧ Disjoint D H` (Prop 3.3.14)
  - `isKBalancedWith_infinite_of_isKBalancedWith_two {μ κ} (h2 : IsKBalancedWith X 2 μ)`
    `(hinf : ℵ₀ ≤ κ) : IsKBalancedWith X κ (max κ μ)` (Prop 3.3.15)
  - `isBalanced_of_isWeaklyRegular_isKRanked_three_isKBalanced_two_isKParallel {μ κ}`
    `(hW : IsWeaklyRegular X) (h3rk : IsKRanked X 3) (h2 : IsKBalancedWith X 2 μ)`
    `(hPar : IsKParallel X κ) : IsBalanced X ∧ ∀ n : ℕ, 2 ≤ n →`
    `IsKBalancedWith X (n : Cardinal.{u})`
    `(1 + cardSubOne μ * ∑ r ∈ Finset.range (n - 1), (κ + cardSubOne μ) ^ r)` (Thm 3.3.16)
  - `isRanked_and_isPlaneLiner_of_isKBalancedWith_two_lt {k : ℕ}`
    `(h2 : IsKBalancedWith X 2 (k : Cardinal.{u})) (hlt1 : (k : Cardinal.{u}) < #X)`
    `(hlt2 : #X < ((k ^ 3 - 2 * k ^ 2 + 2 * k : ℕ) : Cardinal.{u})) :`
    `IsRanked X ∧ IsPlaneLiner X` (Prop 3.3.18)
  - `isKBalanced_two_of_isAffine (hAff : IsAffine X) : IsKBalanced X 2` (Thm 3.3.19)
  - `mk_line_of_inter_of_isProaffine_or_isProjective {L Λ : Set X} (hL : IsLine L)`
    `(hΛ : IsLine Λ) (hinter : (L ∩ Λ).Nonempty) (hne : flatHull (L ∪ Λ) ≠ L ∪ Λ) :`
    `(IsProaffine X → #L ≤ #Λ + 1) ∧ (IsProjective X → #L = #Λ)` (Prop 3.3.24)
  - `flatHull_union_ne_union_of_isLong_three (h3 : IsLong X 3) {L Λ : Set X}`
    `(hL : IsLine L) (hΛ : IsLine Λ) (hne : L ≠ Λ) : flatHull (L ∪ Λ) ≠ L ∪ Λ` (Prop 3.3.25)
  - `isKBalanced_two_of_isLong_three_and_isProjective (h3 : IsLong X 3)`
    `(hProj : IsProjective X) : IsKBalanced X 2` (Cor 3.3.26)
  - `mk_line_le_add_two_of_isLong_three_and_isProaffine (h3 : IsLong X 3)`
    `(hProaff : IsProaffine X) {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ) : #L ≤ #Λ + 2`
    (Cor 3.3.28)
  - `isKBalanced_two_of_isLong_aleph0_and_isProaffine (hInf : IsLong X ℵ₀)`
    `(hProaff : IsProaffine X) : IsKBalanced X 2` (Cor 3.3.29)
  - `isProaffine_of_mk_line_le_three (h3 : ∀ L : Set X, IsLine L → #L ≤ 3) : IsProaffine X`
    (Ex 3.3.30)

## `Projective` (§3.4–3.5)
- `projective_tfae : List.TFAE` (Thm 3.4.1):
  1. `IsKHypoparallel X 0`
  2. `IsKParallel X 0`
  3. `∀ L Λ : Set X, IsLine L → IsLine Λ → Disjoint L Λ → rank (L ∪ Λ) = 4`
  4. `IsProjective X`
  5. `IsStronglyRegular X`
- `isRanked_and_hasExchange_of_isProjective (hProj : IsProjective X) :`
  `IsRanked X ∧ HasExchange X` (Cor 3.4.2)
- `isProjective_iff_isKBalancedWith_three_of_isKBalancedWith_two {k : ℕ}`
  `(h2 : IsKBalancedWith X 2 (k : Cardinal.{u})) :`
  `IsProjective X ↔ IsKBalancedWith X 3 ((k ^ 2 - k + 1 : ℕ) : Cardinal.{u})` (Cor 3.4.3)
- `mk_eq_geom_sum_of_hasProjectiveOrder {l r : ℕ} (hOrd : HasProjectiveOrder X l)`
  `(hrank : rank (Set.univ : Set X) = (r : Cardinal.{u})) :`
  `#X = ((∑ k ∈ Finset.range r, l ^ k : ℕ) : Cardinal.{u}) ∧`
  `(l - 1) * (∑ k ∈ Finset.range r, l ^ k) = l ^ r - 1` (Cor 3.4.4)
- `IsLongFlat (B : Set X) (κ : Cardinal.{u}) : Prop :=`
  `IsFlat B ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → κ ≤ #(line x y)` (Def 3.4.5)
- `IsMaximalLongFlat (B : Set X) (κ : Cardinal.{u}) : Prop :=`
  `IsLongFlat B κ ∧ ∀ A : Set X, IsLongFlat A κ → B ⊆ A → A = B` (Def 3.4.5)
- `isLongFlat_of_subsingleton {F : Set X} (hF : IsFlat F) (hsub : F.Subsingleton)`
  `(κ : Cardinal.{u}) : IsLongFlat F κ` (Rem 3.4.6)
- `exists_maximalLongFlat_superset {B : Set X} {κ : Cardinal.{u}} (hB : IsLongFlat B κ) :`
  `∃ M : Set X, B ⊆ M ∧ IsMaximalLongFlat M κ` (Rem 3.4.6)
- `exists_maximalLongFlat_mem (x : X) (κ : Cardinal.{u}) :`
  `∃ M : Set X, x ∈ M ∧ IsMaximalLongFlat M κ` (Rem 3.4.6)
- `line_eq_pair_of_isMaximalLongFlat_three (hProj : IsProjective X) {M : Set X}`
  `(hM : IsMaximalLongFlat M 3) {o x : X} (ho : o ∈ M) (hx : x ∉ M) : line o x = {o, x}`
  (Lem 3.4.7)
- `maximalLongFlat_three_disjoint_and_L_eq (hProj : IsProjective X) :`
  `(∀ M M' : Set X, IsMaximalLongFlat M 3 → IsMaximalLongFlat M' 3 → M ≠ M' → Disjoint M M') ∧`
  `(∀ x y z : X, L x y z ↔ y = x ∨ y = z ∨`
  `∃ M : Set X, IsMaximalLongFlat M 3 ∧ L x y z ∧ x ∈ M ∧ y ∈ M ∧ z ∈ M)` (Thm 3.4.11)
- `IsNearPencil X : Prop := ∃ L : Set X, IsLine L ∧ ∃ x : X, (Set.univ : Set X) \ L = {x}`
  (Def 3.4.12)
- `isNearPencil_iff_isProjective_and_isPlaneLiner_and_not_isLong_three :`
  `IsNearPencil X ↔ IsProjective X ∧ IsPlaneLiner X ∧ ¬ IsLong X 3` (Thm 3.4.13)
- `inter_nonempty_of_relRank_lt_rank (hProj : IsProjective X) {A B : Set X}`
  `(hA : IsFlat A) (hB : IsFlat B) (hlt : relRank B A < rank A) : (A ∩ B).Nonempty` (Prop 3.4.14)
- `relRank_eq_rank_of_disjoint (hProj : IsProjective X) {A B : Set X}`
  `(hA : IsFlat A) (hB : IsFlat B) (hdisj : Disjoint A B) : relRank B A = rank A` (Cor 3.4.15)
- `line_inter_hyperplane_nonempty (hProj : IsProjective X) {L H : Set X}`
  `(hL : IsLine L) (hH : IsHyperplane H (Set.univ : Set X)) : (L ∩ H).Nonempty` (Cor 3.4.16)
- `exists_projective_liner_iff {Y : Type u} (R : Y → Y → Y → Prop) :`
  `(∃ inst : Liner Y, inst.L = R ∧ @IsProjective Y inst) ↔`
  `(∀ {x y}, R x y x → x = y) ∧ (∀ x y, R x x y ∧ R x y y) ∧`
  `(∀ {a b x y}, R a x b → R a y b → x ≠ y → R x a y ∧ R x b y) ∧`
  `(∀ o x y p u, R x p y → R y u o → p ≠ u → ∃ v, R o v x ∧ R u v p)` (Thm 3.4.17)
- `bruck_subplane_order {n p : ℕ} (hX : HasProjectiveOrder X n) {P : Set X}`
  `(hP : HasProjectiveOrder P p) (hlt : p < n)`
  `(hrankP : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set P)) : n = p ^ 2 ∨ p ^ 2 + p ≤ n`
  (Thm 3.5.1)

## `Proclus` (§3.6)
- `isProaffine_of_isProclus (hProclus : IsProclus X) : IsProaffine X` (Claim 3.6.2)
- `isKProregular_three_of_isProclus (hProclus : IsProclus X) : IsKProregular X 3` (Claim 3.6.3)
- `isProaffine_of_proclus_cond3 (h3 : ∀ L, IsLine L → ∀ o ∈ L, ∀ x ∉ L,`
  `∀ y ∈ flatHull (insert x L), {u | u ∈ line o x ∧ line u y ∩ L = ∅}.Subsingleton) :`
  `IsProaffine X` (Claim 3.6.4)
- `hasKExchange_and_isKRanked_three_of_proclus_cond3 (h3) : HasKExchange X 3 ∧ IsKRanked X 3`
  (Claim 3.6.5)
- `claim_3_6_6 (h3) {P L Λ} (hP : IsPlane P) (hL : IsLine L) (hLP : L ⊆ P) {p o lam y : X}`
  `(hpP : p ∈ P) (hpL : p ∉ L) (hΛ : Λ ∈ parallelLines P L p) (hoL : o ∈ L)`
  `(hlamΛ : lam ∈ Λ) (hlamp : lam ≠ p) (hyop : y ∈ line o p) (hyo : y ≠ o) (hyp : y ≠ p) :`
  `∃ x ∈ line lam y ∩ L, x ≠ o` (Claim 3.6.6)
- `claim_3_6_7 (h3) {P L Λ} (hP : IsPlane P) (hL : IsLine L) (hLP : L ⊆ P) {p o x y : X}`
  `(hpP : p ∈ P) (hpL : p ∉ L) (hΛ : Λ ∈ parallelLines P L p) (hoL : o ∈ L)`
  `(hxL : x ∈ L) (hxo : x ≠ o) (hyop : y ∈ line o p) (hyo : y ≠ o) (hyp : y ≠ p) :`
  `∃ q ∈ line x y ∩ Λ, q ≠ p` (Claim 3.6.7)
- `proclus_tfae : List.TFAE` (Thm 3.6.1):
  1. `IsProclus X`
  2. `IsProaffine X ∧ IsKProregular X 3`
  3. `∀ L : Set X, IsLine L → ∀ o ∈ L, ∀ x ∉ L, ∀ y ∈ flatHull (insert x L),`
     `{u : X | u ∈ line o x ∧ line u y ∩ L = ∅}.Subsingleton`
- `isProclus_iff_firstOrder : IsProclus X ↔`
  `(∀ o x y p : X, (L x p y ∧ ¬ L o p x) →`
  `∃ u : X, L o u y ∧ ∀ v : X, (L o v y ∧ v ≠ u) → ∃ t : X, L v t p ∧ L o t x) ∧`
  `Axiom3Proregular X` (Prop 3.6.8)
- `proclus_postulate (hProclus : IsProclus X) {P L L' Λ : Set X}`
  `(hP : IsPlane P) (hL : IsLine L) (hL' : IsLine L') (hΛ : IsLine Λ)`
  `(hLP : L ⊆ P) (hL'P : L' ⊆ P) (hΛP : Λ ⊆ P)`
  `(hdisj : Disjoint L L') (hinter : ∃! o : X, o ∈ Λ ∩ L) : ∃! y : X, y ∈ Λ ∩ L'` (Prop 3.6.11)
- `mk_eq_of_disjoint_of_rank_union_le_three (hProclus : IsProclus X) {L Λ : Set X}`
  `(hL : IsLine L) (hΛ : IsLine Λ) (hdisj : Disjoint L Λ) (hrank : rank (L ∪ Λ) ≤ 3) :`
  `#L = #Λ` (Cor 3.6.12)

## `Affine` (§3.7)
- `flatHull_insert_eq_insert_of_cond4 (h4 : ∀ L, IsLine L → ∀ p ∉ L,`
  `flatHull (insert p L) ≠ insert p L → ∃! Λ, IsLine Λ ∧ p ∈ Λ ∧ Λ ⊆ flatHull (insert p L) \ L)`
  `{L} (hL : IsLine L) {x y} (hxL : x ∉ L) (hyP : y ∈ flatHull (insert x L))`
  `(hyL : y ∉ L) (hxQ : x ∉ flatHull (insert y L)) : flatHull (insert y L) = insert y L`
- `hasKExchange_three_of_cond4 (h4) : HasKExchange X 3`
- `affine_regular_tfae : List.TFAE` (Thm 3.7.1):
  1. `IsAffine X ∧ IsKProregular X 3`
  2. `IsAffine X ∧ IsKRegular X 3`
  3. `∀ L : Set X, IsLine L → ∀ o ∈ L, ∀ y ∉ L, ∀ z ∈ flatHull (insert y L) \ L,`
     `∃! u : X, u ∈ line o y ∧ line u z ∩ L = ∅`
  4. `∀ L : Set X, IsLine L → ∀ p ∉ L, flatHull (insert p L) ≠ insert p L →`
     `∃! Λ : Set X, IsLine Λ ∧ p ∈ Λ ∧ Λ ⊆ flatHull (insert p L) \ L`
- `playfair_tfae (hcard : (2 : Cardinal.{u}) < #X) : List.TFAE` (Thm 3.7.2):
  1. `IsPlayfair X`
  2. `IsAffine X ∧ IsKRegular X 3 ∧ IsLong X 3`
  3. `∀ L : Set X, IsLine L → ∀ x ∉ L,`
     `∃! Λ : Set X, IsLine Λ ∧ x ∈ Λ ∧ Λ ⊆ flatHull (insert x L) \ L`
- `isKBalanced_two_and_mk_eq_pow_dim_of_isLong_three_isAffine_isRegular`
  `(h3long : IsLong X 3) (hAff : IsAffine X) (hReg : IsRegular X) {d : ℕ} (hd : 1 ≤ d)`
  `(hdim : dim (Set.univ : Set X) = (d : Cardinal.{u})) :`
  `∃ μ : Cardinal.{u}, IsKBalancedWith X 2 μ ∧ #X = μ ^ d` (Cor 3.7.3)
- `mk_eq_pow_dim_of_isAffine_isRegular (hAff : IsAffine X) (hReg : IsRegular X) {n d : ℕ}`
  `(hn : 3 ≤ n) (h2 : IsKBalancedWith X 2 (n : Cardinal.{u}))`
  `(hdim : dim (Set.univ : Set X) = (d : Cardinal.{u})) :`
  `#X = ((n ^ d : ℕ) : Cardinal.{u})` (Ex 3.3.21)
- `isPlayfair_iff_balanced23 :`
  `(IsPlayfair X → ∃ μ, IsKBalancedWith X 2 μ ∧ IsKBalancedWith X 3 (μ ^ 2)) ∧`
  `(LineFinite X → (IsPlayfair X ↔ ∃ μ, IsKBalancedWith X 2 μ ∧ IsKBalancedWith X 3 (μ ^ 2)))`
  (Cor 3.7.4)
- `isPlayfair_and_isPlaneLiner_iff : (IsPlayfair X ∧ IsPlaneLiner X) ↔`
  `IsLong X 3 ∧ (2 : Cardinal.{u}) < rank (Set.univ : Set X) ∧`
  `∀ L : Set X, IsLine L → ∀ x ∉ L,`
  `∃! Λ : Set X, IsLine Λ ∧ x ∈ Λ ∧ Λ ⊆ (Set.univ : Set X) \ L` (Prop 3.7.5)
- `Axiom3Regular X : Prop := ∀ o a b u v x y z : X,`
  `(L o v u ∧ L a x u ∧ L o b a ∧ L b y v ∧ L x z y) →`
  `∃ s w : X, L o s a ∧ L o w u ∧ L s z w` (Prop 3.7.6)
- `isKRegular_three_iff_axiom3Regular : IsKRegular X 3 ↔ Axiom3Regular X` (Prop 3.7.6)
- `isPlayfair_iff_firstOrder : IsPlayfair X ↔`
  `(∀ x y : X, (x ≠ y ∧ ∃ z : X, x ≠ z ∧ z ≠ y) → ∃ z : X, L x z y ∧ x ≠ z ∧ z ≠ y) ∧`
  `(∀ o x y p : X, (L x p y ∧ ¬ L o p x) →`
  `∃ u : X, L o u y ∧ ∀ v : X, L o v y → (u ≠ v ↔ ∃ t : X, L v t p ∧ L o t x)) ∧`
  `Axiom3Regular X` (Prop 3.7.6)

## `Injective` (§3.8)
- `exists_not_mem_finset_lines (hInf : IsLong X ℵ₀) (hPlane : IsPlaneLiner X) (S : Finset X) :`
  `∃ z : X, z ∉ S ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → z ∉ line x y`
- `exists_point_on_line_avoiding_finset (hInf : IsLong X ℵ₀) {a b : X} (hab : a ≠ b)`
  `(Z : Finset X) : ∃ p ∈ line a b, p ∉ Z ∧`
  `∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → line x y ≠ line a b → p ∉ line x y`
- `exists_injective_subliner_of_isLong_aleph0_plane (hInf : IsLong X ℵ₀)`
  `(hPlane : IsPlaneLiner X) {lam : Cardinal.{u}} (h3 : (3 : Cardinal.{u}) ≤ lam)`
  `(hle : lam ≤ ℵ₀) : ∃ Y : Set X, IsInjective Y ∧ IsBalanced Y ∧ #Y = ℵ₀ ∧`
  `rank (Set.univ : Set Y) = ℵ₀ ∧ IsKBalancedWith Y 2 lam ∧`
  `(∀ κ : Cardinal.{u}, 3 ≤ κ → IsKBalancedWith Y κ ℵ₀)` (Thm 3.8.14)
-/
