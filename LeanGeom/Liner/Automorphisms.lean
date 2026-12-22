import LeanGeom.Liner.Automorphisms.Dilations
import LeanGeom.Liner.Automorphisms.Translations
import LeanGeom.Liner.Automorphisms.Krauz
import LeanGeom.Liner.Automorphisms.TranslationLiners
import LeanGeom.Liner.Automorphisms.Central
import LeanGeom.Liner.Automorphisms.Hyperfixed
import LeanGeom.Liner.Automorphisms.Projective
import LeanGeom.Liner.Automorphisms.Affine
import LeanGeom.Liner.Automorphisms.Shear
import LeanGeom.Liner.Automorphisms.Hypersymmetric

/-!
# Special Automorphisms of Liners (Chapter 12, §12.1–§12.9)

Topic barrel re-exporting all submodules of `LeanGeom/Liner/Automorphisms/`.

## API Index

All declarations live in `namespace Liner` with `{X : Type u} [Liner X]` unless noted.

---
### §12.1 Dilations (`Automorphisms/Dilations.lean`)

* `LinerEquiv.ext {Y : Type u} [Liner Y] {A B : LinerEquiv X Y} (h : ∀ x : X, A x = B x) : A = B`
* `instGroupLinerEquiv : Group (LinerEquiv X X)`
  (`(A * B) x = A (B x)`, `1 x = x`, `A⁻¹ = A.symm`)
* `LinerEquiv.one_apply (x : X) : (1 : LinerEquiv X X) x = x`
* `LinerEquiv.mul_apply (A B : LinerEquiv X X) (x : X) : (A * B) x = A (B x)`
* `LinerEquiv.inv_eq_symm (A : LinerEquiv X X) : A⁻¹ = A.symm`
* `LinerEquiv.inv_apply (A : LinerEquiv X X) (x : X) : (A⁻¹ : LinerEquiv X X) x = A.symm x`
* `LinerEquiv.one_image (S : Set X) : (1 : LinerEquiv X X) '' S = S`
* `LinerEquiv.mul_image (A B : LinerEquiv X X) (S : Set X) : (A * B) '' S = A '' (B '' S)`
* `LinerEquiv.isFlatFun {Y : Type u} [Liner Y] (A : LinerEquiv X Y) : IsFlatFun A`
* `LinerEquiv.isParallel_image {Y : Type u} [Liner Y] (A : LinerEquiv X Y)`
  `{S T : Set X} (hpar : IsParallel S T) : IsParallel (A '' S) (A '' T)`
* `def IsDilation (A : LinerEquiv X X) : Prop :=` (Def 12.1.1)
  `∀ L : Set X, IsLine L → IsParallel (A '' L) L`
* `isDilation_one : IsDilation (1 : LinerEquiv X X)`
* `IsDilation.inv {A : LinerEquiv X X} (hA : IsDilation A) : IsDilation A⁻¹`
* `IsDilation.mul (hPA : IsProaffine X) (hReg : IsRegular X) {A B : LinerEquiv X X}`
  `(hA : IsDilation A) (hB : IsDilation B) : IsDilation (A * B)`
* `IsDilation.conj {D : LinerEquiv X X} (hD : IsDilation D) (A : LinerEquiv X X) :`
  `IsDilation (A * D * A⁻¹)`
* `def dilSubgroup (hPA : IsProaffine X) (hReg : IsRegular X) : Subgroup (LinerEquiv X X)`
  (`carrier := {A | IsDilation A}`, Prop 12.1.2)
* `dilSubgroup_normal (hPA : IsProaffine X) (hReg : IsRegular X) :`
  `(dilSubgroup hPA hReg).Normal` (Prop 12.1.2)
* `def fixSet (F : X → X) : Set X := {x : X | F x = x}`
* `mem_fixSet {F : X → X} {x : X} : x ∈ fixSet F ↔ F x = x`
* `IsDilation.apply_eq_self_of_not_mem_line {A : LinerEquiv X X} (hA : IsDilation A)`
  `{a b x : X} (hab : a ≠ b) (ha : A a = a) (hb : A b = b) (hx : x ∉ line a b) : A x = x`
  (Lem 12.1.3)
* `IsDilation.eq_one_of_two_fixed (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))`
  `{A : LinerEquiv X X} (hA : IsDilation A) {a b : X} (hab : a ≠ b)`
  `(ha : A a = a) (hb : A b = b) : A = 1` (Thm 12.1.4)
* `IsDilation.fixSet_subsingleton_of_ne_one (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))`
  `{A : LinerEquiv X X} (hA : IsDilation A) (hne : A ≠ 1) : (fixSet A).Subsingleton` (Thm 12.1.4)
* `IsDilation.isBolyaiLine_of_not_mem_line_apply (hPP : IsParaPlayfair X) (hReg : IsRegular X)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) {D : LinerEquiv X X} (hD : IsDilation D)`
  `{a b : X} (ha : D a ≠ a) (hb : b ∉ line a (D a)) : IsBolyaiLine (line a b)` (Claim 12.1.6)
* `isPlayfair_of_isCompletelyRegular_of_exists_dilation_ne_one (hCR : IsCompletelyRegular X)`
  `(hD : ∃ D : LinerEquiv X X, IsDilation D ∧ D ≠ 1) : IsPlayfair X` (Prop 12.1.5)
* `def IsTranslation (A : LinerEquiv X X) : Prop :=` (Def 12.1.8 (1))
  `IsDilation A ∧ (A = 1 ∨ fixSet A = ∅)`
* `def IsHomothety (A : LinerEquiv X X) : Prop :=` (Def 12.1.8 (2))
  `IsDilation A ∧ (A = 1 ∨ ∃! o : X, A o = o)`
* `isTranslation_one : IsTranslation (1 : LinerEquiv X X)`
* `isHomothety_one : IsHomothety (1 : LinerEquiv X X)`
* `IsTranslation.isDilation {A : LinerEquiv X X} (hA : IsTranslation A) : IsDilation A`
* `IsHomothety.isDilation {A : LinerEquiv X X} (hA : IsHomothety A) : IsDilation A`
* `isDilation_iff_isTranslation_or_isHomothety`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) (A : LinerEquiv X X) :`
  `IsDilation A ↔ IsTranslation A ∨ IsHomothety A`

---
### §12.2 Translations (`Automorphisms/Translations.lean`, `Automorphisms/Krauz.lean`)

* `def orbitLines (A : LinerEquiv X X) : Set (Set X) := {L : Set X | ∃ x : X, L = line x (A x)}`
* `line_mem_orbitLines (A : LinerEquiv X X) (x : X) : line x (A x) ∈ orbitLines A`
* `IsTranslation.apply_ne_self {T : LinerEquiv X X} (hT : IsTranslation T) (hne : T ≠ 1)`
  `(x : X) : T x ≠ x`
* `IsTranslation.orbitLines_map_eq {T : LinerEquiv X X} (hT : IsTranslation T) (hne : T ≠ 1)`
  `{L : Set X} (hL : L ∈ orbitLines T) : T '' L = L` (Prop 12.2.1)
* `IsTranslation.orbitLines_isSpread {T : LinerEquiv X X} (hT : IsTranslation T) (hne : T ≠ 1) :`
  `IsSpread (orbitLines T)` (Prop 12.2.1)
* `IsTranslation.orbitLines_isParallel (h3rk : IsKRanked X 3) {T : LinerEquiv X X}`
  `(hT : IsTranslation T) (hne : T ≠ 1) {L Λ : Set X}`
  `(hL : L ∈ orbitLines T) (hΛ : Λ ∈ orbitLines T) : IsParallel L Λ` (Prop 12.2.1)
* `IsTranslation.pow_apply_mem_line {T : LinerEquiv X X} (hT : IsTranslation T) (hne : T ≠ 1)`
  `(n : ℕ) (x : X) : (T ^ n) x ∈ line x (T x)`
* `IsTranslation.orbitLines_pow_eq {T : LinerEquiv X X} (hT : IsTranslation T) (hne : T ≠ 1)`
  `{n : ℕ} (hfix : fixSet (T ^ n) = ∅) : orbitLines (T ^ n) = orbitLines T` (Prop 12.2.2)
* `IsTranslation.apply_eq_of_not_mem_line (hProcl : IsProclus X) {A B : LinerEquiv X X}`
  `(hA : IsTranslation A) (hB : IsTranslation B) {x y : X}`
  `(hxy : A x = B x) (hy : y ∉ line x (A x)) : A y = B y` (Claim 12.2.5)
* `IsTranslation.eq_of_apply_eq (hProcl : IsProclus X)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) {A B : LinerEquiv X X}`
  `(hA : IsTranslation A) (hB : IsTranslation B) {x : X} (hxy : A x = B x) : A = B` (Prop 12.2.4)
* `def traSubgroup (hPA : IsProaffine X) (hReg : IsRegular X)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) : Subgroup (LinerEquiv X X)`
  (`carrier := {T | IsTranslation T}`, Prop 12.2.6)
* `traSubgroup_normal (hPA : IsProaffine X) (hReg : IsRegular X)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) : (traSubgroup hPA hReg hrk).Normal`
  (Prop 12.2.6)
* `IsTranslation.comm_of_orbitLines_ne (hPA : IsProaffine X) (hReg : IsRegular X)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) {A B : LinerEquiv X X}`
  `(hA : IsTranslation A) (hB : IsTranslation B) (hAne : A ≠ 1) (hBne : B ≠ 1)`
  `(hne : orbitLines A ≠ orbitLines B) : A * B = B * A` (Claim 12.2.8)
* `traSubgroup_comm (hPA : IsProaffine X) (hReg : IsRegular X) {o : X}`
  `(hrk_orb : rank {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x} ≠ 2)`
  `{A B : LinerEquiv X X} (hA : IsTranslation A) (hB : IsTranslation B) : A * B = B * A`
  (Claim 12.2.9, Thm 12.2.7)
* `IsTranslation.pow_eq_one_iff_of_orbitLines_ne (hPA : IsProaffine X) (hReg : IsRegular X)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) {A B : LinerEquiv X X}`
  `(hA : IsTranslation A) (hB : IsTranslation B) (hAne : A ≠ 1) (hBne : B ≠ 1)`
  `(hne : orbitLines A ≠ orbitLines B) (n : ℕ) : A ^ n = 1 ↔ B ^ n = 1` (Claim 12.2.10)
* `traSubgroup_elementary (hPA : IsProaffine X) (hReg : IsRegular X) {o : X}`
  `(hrk_orb : rank {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x} ≠ 2)`
  `(htor : ∃ T : LinerEquiv X X, IsTranslation T ∧ T ≠ 1 ∧ ∃ n : ℕ, 0 < n ∧ T ^ n = 1) :`
  `∃ p : ℕ, Nat.Prime p ∧ ∀ A : LinerEquiv X X, IsTranslation A → A ^ p = 1`
  (Claim 12.2.11, Thm 12.2.7)
* `def GTransversal {G : Type u} [Group G] {K : Type u} (ℱ : Set (K ≃ G)) : Prop :=`
  `∀ F ∈ ℱ, ∀ F' ∈ ℱ, F ≠ F' → ∀ g : G, ∃! x : K, F x = g * F' x`
* `exists_initial_wellOrder (G : Type u) [Infinite G] :`
  `∃ (K : Type u) (_ : LinearOrder K) (_ : WellFoundedLT K),`
  `  #K = #G ∧ ∀ a : K, #{b : K | b < a} < #G`
* `exists_transversal_extension {G : Type u} [Group G] [Infinite G]`
  `{K : Type u} [LinearOrder K] [WellFoundedLT K]`
  `(hKG : #K = #G) (hinit : ∀ a : K, #{b : K | b < a} < #G)`
  `{ℱ : Set (K ≃ G)} (hℱ_ne : ℱ.Nonempty) (hℱ_tr : GTransversal ℱ) (hℱ_card : #ℱ < #G)`
  `{φ : Set (K × G)} (hφ_fun : ∀ p ∈ φ, ∀ q ∈ φ, p.1 = q.1 → p.2 = q.2)`
  `(hφ_inj : ∀ p ∈ φ, ∀ q ∈ φ, p.2 = q.2 → p.1 = q.1) (hφ_card : #φ < #G)`
  `(hφ_inter : ∀ F ∈ ℱ, ∀ g : G, {p ∈ φ | p.2 = g * F p.1}.Subsingleton) :`
  `∃ Φ : K ≃ G, (∀ p ∈ φ, Φ p.1 = p.2) ∧ GTransversal (insert Φ ℱ)` (Lem 12.2.14)
* `exists_krauz_family {G : Type u} [Group G] [Infinite G]`
  `{K : Type u} [LinearOrder K] [WellFoundedLT K]`
  `(hKG : #K = #G) (hinit : ∀ a : K, #{b : K | b < a} < #G) (k₀ : K) :` (Lem 12.2.16)
  `∃ ℱ : Set (K ≃ G), GTransversal ℱ ∧`
  `  (∀ x₁ x₂ : K, x₁ ≠ x₂ → ∀ y₁ y₂ : G, y₁ ≠ y₂ →`
  `    ∃ Φ ∈ ℱ, ∃ g : G, g * Φ x₁ = y₁ ∧ g * Φ x₂ = y₂) ∧`
  `  (∀ x₁ x₂ x₃ : K, k₀ ≠ x₁ → k₀ ≠ x₂ → k₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →`
  `    ∀ y₁ y₂ y₃ : G, ∃ Φ ∈ ℱ, Φ k₀ = 1 ∧ Φ x₃ ≠ Φ x₂ * y₂⁻¹ * Φ x₁ * y₁⁻¹ * y₃) ∧`
  `  (∀ x₀ : K, ∀ y₀ y₁ y₂ y₃ : G, y₀ ≠ y₁ → y₀ ≠ y₂ → y₀ ≠ y₃ → y₁ ≠ y₂ → y₂ ≠ y₃ →`
  `    ∃ Φ₁ ∈ ℱ, ∃ Φ₂ ∈ ℱ, ∃ x₁ x₂ : K, x₁ ≠ x₂ ∧ Φ₁ x₀ = y₀ ∧ Φ₁ x₁ = y₁ ∧ Φ₁ x₂ = y₂ ∧`
  `      Φ₂ x₀ = y₀ ∧ Φ₂ x₁ = y₂ ∧ Φ₂ x₂ ≠ y₃)`
* `exists_playfair_plane_dil_eq_tra_iso (G : Type u) [Group G] [Infinite G] :` (Thm 12.2.13)
  `∃ (X : Type u) (_ : Liner X), #X = #G ∧ IsPlayfair X ∧ IsPlaneLiner X ∧`
  `  (∀ A : LinerEquiv X X, IsDilation A ↔ IsTranslation A) ∧`
  `  ∃ (hPA : IsProaffine X) (hReg : IsRegular X)`
  `    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)),`
  `    Nonempty (G ≃* traSubgroup hPA hReg hrk)`

---
### §12.3 Translation and Dilation Liners (`Automorphisms/TranslationLiners.lean`)

* `def IsTranslationLiner (X : Type u) [Liner X] : Prop :=` (Def 12.3.1)
  `∀ x y : X, ∃ T : LinerEquiv X X, IsTranslation T ∧ T x = y`
* `isTranslationLiner_of_rank_le_two (hrk : rank (Set.univ : Set X) ≤ 2) : IsTranslationLiner X`
  (Prop 12.3.2)
* `isBolyai_of_isTranslationLiner (hTr : IsTranslationLiner X) : IsBolyai X` (Prop 12.3.3)
* `isPlayfair_of_isTranslationLiner_of_isProclus (hTr : IsTranslationLiner X)`
  `(hProcl : IsProclus X) : IsPlayfair X` (Prop 12.3.3)
* `isThalesian_of_isTranslationLiner_of_isProclus (hTr : IsTranslationLiner X)`
  `(hProcl : IsProclus X) : IsThalesian X` (Thm 12.3.4)
* `isTranslationLiner_traSubgroup_comm (hTr : IsTranslationLiner X) (hPA : IsProaffine X)`
  `(hReg : IsRegular X) (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))`
  `{A B : LinerEquiv X X} (hA : IsTranslation A) (hB : IsTranslation B) : A * B = B * A`
  (Cor 12.3.6)
* `def dilPointSubgroup (hPA : IsProaffine X) (hReg : IsRegular X) (o : X) :`
  `Subgroup (LinerEquiv X X)` (`carrier := {D | IsDilation D ∧ D o = o}`)
* `dilPointSubgroup_inter_traSubgroup (hPA : IsProaffine X) (hReg : IsRegular X)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) (o : X) {A : LinerEquiv X X}`
  `(hD : A ∈ dilPointSubgroup hPA hReg o) (hT : A ∈ traSubgroup hPA hReg hrk) : A = 1`
* `isTranslationLiner_dil_eq_tra_mul_dilPoint (hTr : IsTranslationLiner X)`
  `(hPA : IsProaffine X) (hReg : IsRegular X)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) (o : X)`
  `{D : LinerEquiv X X} (hD : IsDilation D) :` (Prop 12.3.7)
  `∃ H : LinerEquiv X X, H ∈ dilPointSubgroup hPA hReg o ∧`
  `  (∃ T : LinerEquiv X X, T ∈ traSubgroup hPA hReg hrk ∧ D = T * H) ∧`
  `  (∃ T' : LinerEquiv X X, T' ∈ traSubgroup hPA hReg hrk ∧ D = H * T')`
* `noncomputable def isTranslationLiner_dilPoint_equiv_quotient (hTr : IsTranslationLiner X)`
  `(hPA : IsProaffine X) (hReg : IsRegular X)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) (o : X) :` (Prop 12.3.7)
  `let dil := dilSubgroup hPA hReg;`
  `let traInDil : Subgroup dil := (traSubgroup hPA hReg hrk).subgroupOf dil;`
  `haveI : (traSubgroup hPA hReg hrk).Normal := traSubgroup_normal hPA hReg hrk;`
  `haveI : traInDil.Normal := Subgroup.normal_subgroupOf;`
  `(dilPointSubgroup hPA hReg o) ≃* (dil ⧸ traInDil)`
* `def IsDilationLiner (X : Type u) [Liner X] : Prop :=` (Def 12.3.10)
  `∀ o x y : X, o ≠ x → o ≠ y → x ≠ y → y ∈ line o x →`
  `  ∃ D : LinerEquiv X X, IsDilation D ∧ D o = o ∧ D x = y`

---
### §12.4 Central and Paracentral Automorphisms (`Automorphisms/Central.lean`)

* `def IsCentre (A : LinerEquiv X X) (c : X) : Prop := ∀ x : X, A '' line x c = line x c`
  (Def 12.4.1 (1))
* `def IsCentral (A : LinerEquiv X X) : Prop := ∃ c : X, IsCentre A c` (Def 12.4.1 (2))
* `isCentre_one (c : X) : IsCentre (1 : LinerEquiv X X) c` (Ex 12.4.2)
* `IsCentre.apply_self {A : LinerEquiv X X} {c : X} (hc : IsCentre A c) : A c = c`
* `IsCentre.inv {A : LinerEquiv X X} {c : X} (hc : IsCentre A c) : IsCentre A⁻¹ c`
* `IsCentre.apply_eq_self_of_not_mem_line {A : LinerEquiv X X} {a b x : X}`
  `(hab : a ≠ b) (ha : IsCentre A a) (hb : IsCentre A b) (hx : x ∉ line a b) : A x = x`
  (Claim 12.4.4)
* `IsCentre.of_not_mem_line (h3 : IsLong X 3) {A : LinerEquiv X X} {a b c : X}`
  `(hab : a ≠ b) (ha : IsCentre A a) (hb : IsCentre A b) (hc : c ∉ line a b) : IsCentre A c`
  (Claim 12.4.5)
* `IsCentre.eq_one_of_two_centres (h3 : IsLong X 3)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) {A : LinerEquiv X X} {a b : X}`
  `(hab : a ≠ b) (ha : IsCentre A a) (hb : IsCentre A b) : A = 1` (Prop 12.4.3)
* `IsCentral.centre_unique (h3 : IsLong X 3)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) {A : LinerEquiv X X} (hne : A ≠ 1)`
  `{a b : X} (ha : IsCentre A a) (hb : IsCentre A b) : a = b` (Prop 12.4.3)
* `IsHomothety.isCentral [Nonempty X] {A : LinerEquiv X X} (hA : IsHomothety A) : IsCentral A`
  (Thm 12.4.6)
* `IsCentral.isDilation (h3rk : IsKRanked X 3) (hHyp : IsHyperaffine X)`
  `{A : LinerEquiv X X} (hA : IsCentral A) : IsDilation A` (Thm 12.4.6)
* `IsCentral.isHomothety (h3rk : IsKRanked X 3) (hHyp : IsHyperaffine X)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) {A : LinerEquiv X X} (hA : IsCentral A) :`
  `IsHomothety A` (Thm 12.4.6)
* `def movedLines (A : LinerEquiv X X) : Set (Set X) :=`
  `{L : Set X | ∃ x : X, A x ≠ x ∧ L = line x (A x)}`
* `def IsConcurrentFamily (ℱ : Set (Set X)) : Prop := ∃ c : X, ∀ L ∈ ℱ, c ∈ L`
* `def IsParallelFamily (ℱ : Set (Set X)) : Prop := ∀ L ∈ ℱ, ∀ Λ ∈ ℱ, IsParallel L Λ`
* `def IsParaconcurrentFamily (ℱ : Set (Set X)) : Prop :=`
  `IsParallelFamily ℱ ∨ IsConcurrentFamily ℱ`
* `apply_eq_self_of_mem_movedLines (h3 : IsLong X 3)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) {A : LinerEquiv X X} {c : X}`
  `(hc : ∀ L ∈ movedLines A, c ∈ L) : A c = c` (Claim 12.4.8)
* `isCentral_iff_isConcurrentFamily_movedLines (h3 : IsLong X 3)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) (A : LinerEquiv X X) :`
  `IsCentral A ↔ IsConcurrentFamily (movedLines A)` (Prop 12.4.7)
* `def IsParacentral (A : LinerEquiv X X) : Prop := IsParallelFamily (movedLines A)` (Def 12.4.9)
* `isTranslation_iff_isParacentral_and_fixSet (h3rk : IsKRanked X 3) (A : LinerEquiv X X) :`
  `IsTranslation A ↔ IsParacentral A ∧ (fixSet A = ∅ ∨ fixSet A = Set.univ)` (Thm 12.4.10)
* `def LinerEquiv.restrictSubliner {Y : Type u} [Liner Y] (A : LinerEquiv Y Y)`
  `(S : Set Y) (hAS : A '' S = S) : LinerEquiv S S`
* `isCentral_iff_restrict_isCentral_or_isParacentral {Y : Type u} [Liner Y] {S : Set Y}`
  `(hPC : IsProjectiveCompletion S) (hFlat : IsFlat (Set.univ \ S))`
  `(h3S : IsLong S 3) (h3rkS : IsKRanked S 3)`
  `(hrkS : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set S))`
  `{A : LinerEquiv Y Y} (hAS : A '' S = S) :` (Prop 12.4.11)
  `IsCentral A ↔`
  `  IsCentral (A.restrictSubliner S hAS) ∨ IsParacentral (A.restrictSubliner S hAS)`

---
### §12.5 Hyperfixed Automorphisms (`Automorphisms/Hyperfixed.lean`)

* `def IsHyperfixed (A : LinerEquiv X X) : Prop :=` (Def 12.5.1)
  `∃ H : Set X, IsHyperplane H Set.univ ∧ H ⊆ fixSet A`
* `isHyperfixed_one (hH : ∃ H : Set X, IsHyperplane H Set.univ) :`
  `IsHyperfixed (1 : LinerEquiv X X)` (Ex 12.5.2)
* `IsHyperfixed.fixSet_sdiff_subsingleton (h3 : IsLong X 3) (hPA : IsProaffine X)`
  `(hReg : IsRegular X) (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))`
  `{A : LinerEquiv X X} (hne : A ≠ 1) {H : Set X} (hH : IsHyperplane H Set.univ)`
  `(hHfix : H ⊆ fixSet A) : (fixSet A \ H).Subsingleton` (Prop 12.5.4)
* `IsHyperfixed.hyperplane_unique (h3 : IsLong X 3) (hPA : IsProaffine X)`
  `(hReg : IsRegular X) (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))`
  `{A : LinerEquiv X X} (hne : A ≠ 1) {H H' : Set X}`
  `(hH : IsHyperplane H Set.univ) (hHfix : H ⊆ fixSet A)`
  `(hH' : IsHyperplane H' Set.univ) (hH'fix : H' ⊆ fixSet A) : H = H'` (Prop 12.5.4)
* `IsHyperfixed.isCentral_of_not_isHyperplane (hPA : IsProaffine X) (hReg : IsRegular X)`
  `{A : LinerEquiv X X} (hHyp : IsHyperfixed A)`
  `(hnot : ¬ IsHyperplane (fixSet A) Set.univ) : IsCentral A` (Prop 12.5.6)
* `IsHyperfixed.isCentral_or_isParacentral (hPA : IsProaffine X) (hReg : IsRegular X)`
  `{A : LinerEquiv X X} (hHyp : IsHyperfixed A) : IsCentral A ∨ IsParacentral A` (Thm 12.5.7)

---
### §12.6 Central and Hyperfixed Automorphisms of Projective Spaces
    (`Automorphisms/Projective.lean`)

* `isCentral_iff_isHyperfixed_of_isProjective (hProj : IsProjective X) (h3 : IsLong X 3)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) (A : LinerEquiv X X) :`
  `IsCentral A ↔ IsHyperfixed A` (Thm 12.6.1)
* `isHyperfixed_iff_isCentral_or_isParacentral_of_isCompletelyRegular`
  `(hCR : IsCompletelyRegular X) (h3 : IsLong X 3)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))`
  `(hNotAff : ¬ IsAffine X) (A : LinerEquiv X X) :`
  `IsHyperfixed A ↔ IsCentral A ∨ IsParacentral A` (Cor 12.6.6)

---
### §12.7 Hyperfixed and Paracentral Automorphisms of Affine Spaces (`Automorphisms/Affine.lean`)

* `IsHyperfixed.isParacentral_of_isAffine (hAff : IsAffine X) (hReg : IsRegular X)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))`
  `{A : LinerEquiv X X} (hHyp : IsHyperfixed A) : IsParacentral A` (Prop 12.7.1)
* `IsHyperfixed.isHyperplane_fixSet_of_isAffine (hAff : IsAffine X) (hReg : IsRegular X)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))`
  `{A : LinerEquiv X X} (hHyp : IsHyperfixed A) (hne : A ≠ 1) :`
  `IsHyperplane (fixSet A) Set.univ` (Prop 12.7.1)
* `IsHyperfixed.isFlat_fixSet_of_isAffine (hAff : IsAffine X) (hReg : IsRegular X)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))`
  `{A : LinerEquiv X X} (hHyp : IsHyperfixed A) : IsFlat (fixSet A)` (Prop 12.7.1)
* `def IsHypershear (A : LinerEquiv X X) : Prop :=` (Def 12.7.2 (1))
  `IsHyperfixed A ∧ ∀ x : X, x ∉ fixSet A → IsSubparallel (line x (A x)) (fixSet A)`
* `def IsHyperscale (A : LinerEquiv X X) : Prop :=` (Def 12.7.2 (2))
  `IsHyperfixed A ∧ ∀ x : X, x ∉ fixSet A → ¬ IsSubparallel (line x (A x)) (fixSet A)`
* `isHyperfixed_iff_isHypershear_or_isHyperscale (hAff : IsAffine X) (hReg : IsRegular X)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) (A : LinerEquiv X X) :`
  `IsHyperfixed A ↔ IsHypershear A ∨ IsHyperscale A` (Prop 12.7.3)
* `isParacentral_iff_isTranslation_or_isHypershear_or_isHyperscale`
  `(h3 : IsLong X 3) (hAff : IsAffine X) (hReg : IsRegular X)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) (A : LinerEquiv X X) :`
  `IsParacentral A ↔ IsTranslation A ∨ IsHypershear A ∨ IsHyperscale A` (Prop 12.7.4)

---
### §12.8 Shear Liners (`Automorphisms/Shear.lean`)

* `def IsShearLiner (X : Type u) [Liner X] : Prop :=` (Def 12.8.1)
  `∀ H : Set X, IsHyperplane H Set.univ → ∀ x y : X, x ∉ H → y ∉ H → x ≠ y →`
  `  line x y ∩ H = ∅ → ∃ A : LinerEquiv X X, A x = y ∧ fixSet A = H`
* `IsHypershear.mul_isTranslation_and_comm (hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X)`
  `{A B : LinerEquiv X X} (hA : IsHypershear A) (hB : IsHypershear B)`
  `(hdisj : fixSet A ∩ fixSet B = ∅) {a b : X} (haB : a ∈ fixSet B) (hbA : b ∈ fixSet A)`
  `(hpar_ab : IsParallel (line a b) (line (A a) (B b))) :`
  `A * B = B * A ∧ IsTranslation (A * B)` (Lem 12.8.3)
* `isTranslationLiner_of_isShearLiner_of_isPlayfair_plane (hShear : IsShearLiner X)`
  `(hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X) : IsTranslationLiner X` (Thm 12.8.2)
* `IsShearLiner.exists_equiv_map_pair (hShear : IsShearLiner X) (hPlay : IsPlayfair X)`
  `(hPlane : IsPlaneLiner X) {x y x' y' : X} (hxy : x ≠ y) (hxy' : x' ≠ y') :`
  `∃ A : LinerEquiv X X, A x = x' ∧ A y = y'` (Prop 12.8.6)

---
### §12.9 Hypersymmetric Liners (`Automorphisms/Hypersymmetric.lean`)

* `def IsHypersymmetric (X : Type u) [Liner X] : Prop :=` (Def 12.9.1)
  `∀ a b c : X, IsTriangle a b c →`
  `  ∃ A : LinerEquiv X X, IsHyperfixed A ∧ Function.Involutive A ∧`
  `    A a = c ∧ A b = b ∧ A c = a`
* `noncomputable def paraFourth (hPlay : IsPlayfair X) {x y z : X} (ht : IsTriangle x y z) : X`
* `paraFourth_spec (hPlay : IsPlayfair X) {x y z : X} (ht : IsTriangle x y z) :`
  `IsParallelogram x y z (paraFourth hPlay ht)`
* `paraFourth_unique (hPlay : IsPlayfair X) {x y z p : X} (ht : IsTriangle x y z)`
  `(hp : IsParallelogram x y z p) : p = paraFourth hPlay ht`
* `LinerEquiv.map_paraFourth (hPlay : IsPlayfair X) {x y z : X} (ht : IsTriangle x y z)`
  `{A : LinerEquiv X X} (hx : A x = z) (hy : A y = y) (hz : A z = x) :`
  `A (paraFourth hPlay ht) = paraFourth hPlay ht` (Lem 12.9.3)
* `IsHyperfixed.eq_of_swap_triangle (hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X)`
  `{a b c : X} (ht : IsTriangle a b c) {A B : LinerEquiv X X}`
  `(hA : IsHyperfixed A) (hB : IsHyperfixed B)`
  `(hAa : A a = c) (hAb : A b = b) (hAc : A c = a)`
  `(hBa : B a = c) (hBb : B b = b) (hBc : B c = a) : A = B` (Lem 12.9.4)
* `IsParallelogram.eq_of_shared_side_and_diag_inter (hHyp : IsHypersymmetric X)`
  `(hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X) {a b c d c' d' : X}`
  `(hp : IsParallelogram a b c d) (hp' : IsParallelogram a b c' d')`
  `(hinter : (line a c ∩ line b d).Nonempty)`
  `(heq : line a c ∩ line b d = line a c' ∩ line b d') : c = c' ∧ d = d'` (Lem 12.9.5)
* `isShearLiner_of_isHypersymmetric_of_isPlayfair_plane (hHyp : IsHypersymmetric X)`
  `(hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X) : IsShearLiner X` (Thm 12.9.2)
-/
