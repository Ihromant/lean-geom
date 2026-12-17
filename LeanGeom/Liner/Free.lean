import LeanGeom.Liner.Free.Closure
import LeanGeom.Liner.Free.Projectivization

/-!
# Free Closures and Free Projectivizations of Liners (Chapter 9, §9.1–9.2)

Barrel module re-exporting `LeanGeom.Liner.Free.*`.
All declarations live in `namespace Liner` with `{X : Type u} [Liner X]` unless noted otherwise.

## `Closure` (§9.1)
- Definitions:
  - `DisjointPair (X : Type u) [Liner X] : Type u :=`
    `{d : Set (Set X) // ∃ A B : Set X, IsLine A ∧ IsLine B ∧ A ∩ B = ∅ ∧ d = {A, B}}`
  - `FreeClosure (X : Type u) [Liner X] : Type u := X ⊕ DisjointPair X` (`abbrev`)
  - `FreeClosure.mkPair {A B : Set X} (hA : IsLine A) (hB : IsLine B) (hdisj : A ∩ B = ∅) :`
    `DisjointPair X`
  - `FreeClosure.extLine (A : Set X) : Set (FreeClosure X) :=`
    `(Sum.inl '' A) ∪ (Sum.inr '' {d : DisjointPair X | A ∈ d.1})`
  - `FreeClosure.lineFamily (X : Type u) [Liner X] : Set (Set (FreeClosure X))`
  - `FreeClosure.instLiner : Liner (FreeClosure X)` (`@[instance_reducible]`, not global)
  - `FreeClosure.inlEquiv (X : Type u) [Liner X] :`
    `LinerEquiv X (Set.range (Sum.inl : X → FreeClosure X))`
  - `IsPreclosed {Y : Type u} [Liner Y] (X : Set Y) : Prop :=`
    `∀ A B : Set X, IsLine A → IsLine B →`
    `(flatHull (Subtype.val '' A : Set Y) ∩ flatHull (Subtype.val '' B : Set Y)).Nonempty`
    (Def 9.1.1)
  - `IsThreeWide (X : Type u) [Liner X] : Prop :=`
    `∀ x : X, ∃ A B C : Set X, IsLine A ∧ IsLine B ∧ IsLine C ∧`
    `A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ x ∈ A ∧ x ∈ B ∧ x ∈ C ∧`
    `(3 : Cardinal.{u}) ≤ #A ∧ (3 : Cardinal.{u}) ≤ #B ∧ (3 : Cardinal.{u}) ≤ #C` (Def 9.1.5)
- Basic `FreeClosure` lemmas (with `FreeClosure.instLiner`):
  - `FreeClosure.mkPair_comm {A B} (hA hB hdisj) : mkPair hA hB hdisj = mkPair hB hA _`
  - `FreeClosure.isLine_of_mem_pair {d : DisjointPair X} {C : Set X} (hC : C ∈ d.1) : IsLine C`
  - `FreeClosure.eq_of_mem_pair_of_mem {d} {C₁ C₂} (h₁ : C₁ ∈ d.1) (h₂ : C₂ ∈ d.1)`
    `{x : X} (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂) : C₁ = C₂`
  - `FreeClosure.eq_of_mem_inter_pairs {d₁ d₂} (hne : d₁ ≠ d₂) {C₁ C₂}`
    `(h₁₁ : C₁ ∈ d₁.1) (h₁₂ : C₁ ∈ d₂.1) (h₂₁ : C₂ ∈ d₁.1) (h₂₂ : C₂ ∈ d₂.1) : C₁ = C₂`
  - `@[simp] FreeClosure.inl_mem_extLine {A : Set X} {x : X} : Sum.inl x ∈ extLine A ↔ x ∈ A`
  - `@[simp] FreeClosure.inr_mem_extLine {A : Set X} {d : DisjointPair X} :`
    `Sum.inr d ∈ extLine A ↔ A ∈ d.1`
  - `FreeClosure.extLine_unique {A₁ A₂} (hA₁ hA₂) {x y : FreeClosure X} (hxy : x ≠ y)`
    `(hx₁ hy₁ hx₂ hy₂) : A₁ = A₂`
  - `FreeClosure.isLine_iff (S : Set (FreeClosure X)) : IsLine S ↔ S ∈ lineFamily X`
  - `FreeClosure.isLine_extLine {A : Set X} (hA : IsLine A) : IsLine (extLine A)`
  - `FreeClosure.line_inl_inl {a b : X} (hab : a ≠ b) :`
    `line (Sum.inl a : FreeClosure X) (Sum.inl b) = extLine (line a b)`
  - `FreeClosure.inl_L_iff (a b c : X) :`
    `L (Sum.inl a : FreeClosure X) (Sum.inl b) (Sum.inl c) ↔ L a b c`
  - `FreeClosure.flatHull_inl_line {A : Set X} (hA : IsLine A) :`
    `flatHull (Sum.inl '' A : Set (FreeClosure X)) = extLine A`
  - `FreeClosure.isEmpty_disjointPair_iff :`
    `IsEmpty (DisjointPair X) ↔ ∀ A B : Set X, IsLine A → IsLine B → (A ∩ B).Nonempty`
  - `FreeClosure.line_eq_pair_of_no_extLine {x y : FreeClosure X} (hxy : x ≠ y)`
    `(hno : ∀ A : Set X, IsLine A → ¬ (x ∈ extLine A ∧ y ∈ extLine A)) : line x y = {x, y}`
  - `isPreclosed_range_inl : IsPreclosed (Set.range (Sum.inl : X → FreeClosure X))`
- Main results:
  - `nonempty_disjointPair_freeClosure (hX : Nonempty (DisjointPair X)) :`
    `Nonempty (DisjointPair (FreeClosure X))` (Prop 9.1.2 (1))
  - `not_isLine_in_double_freeClosure (hX : Nonempty (DisjointPair X)) {L : Set X} (hL : IsLine L) :`
    `¬ @IsLine (FreeClosure (FreeClosure X)) FreeClosure.instLiner (Sum.inl '' (Sum.inl '' L))`
    (Prop 9.1.2 (2))
  - `existsUnique_extLine_map_freeClosure {Y : Type u} [Liner Y] (Φ : X → Y)`
    `(hΦ_inj : Function.Injective Φ) (hΦ_L : ∀ a b c, L (Φ a) (Φ b) (Φ c) ↔ L a b c)`
    `(hpre : IsPreclosed (Set.range Φ)) :`
    `∃! f : FreeClosure X → Y, (∀ x, f (Sum.inl x) = Φ x) ∧`
    `(∀ A, IsLine A → ∀ z ∈ FreeClosure.extLine A, f z ∈ flatHull (Φ '' A : Set Y)) ∧`
    `(∀ x y z, L x y z → f x ≠ f z → L (f x) (f y) (f z))` (Prop 9.1.3b)
  - `linerHom_freeClosure_unique {Y : Type u} [Liner Y] (Φ : X → Y) (hΦ_inj hΦ_L hpre)`
    `{Ψ₁ Ψ₂ : LinerHom (FreeClosure X) Y}`
    `(h₁ : ∀ x, Ψ₁.toFun (Sum.inl x) = Φ x) (h₂ : ∀ x, Ψ₂.toFun (Sum.inl x) = Φ x) : Ψ₁ = Ψ₂`
    (Prop 9.1.3a, uniqueness)
  - `existsUnique_linerHom_freeClosure {Y : Type u} [Liner Y] (Φ : X → Y) (hΦ_inj hΦ_L hpre)`
    `(hnoncoll) : ∃! Ψ : LinerHom (FreeClosure X) Y, ∀ x : X, Ψ.toFun (Sum.inl x) = Φ x`
    (Prop 9.1.3a)
  - `FreeClosure.mapPair {Y : Type u} [Liner Y] (e : LinerEquiv X Y) (d : DisjointPair X) :`
    `DisjointPair Y`
  - `FreeClosure.mem_mapPair_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) (d : DisjointPair X)`
    `(S : Set Y) : S ∈ (FreeClosure.mapPair e d).1 ↔ e.symm '' S ∈ d.1`
  - `FreeClosure.mapEquiv {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :`
    `LinerEquiv (FreeClosure X) (FreeClosure Y)`
  - `existsUnique_linerEquiv_freeClosure {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :`
    `∃! E : LinerEquiv (FreeClosure X) (FreeClosure Y), ∀ x : X, E (Sum.inl x) = Sum.inl (e x)`
    (Cor 9.1.4)
  - `isThreeWide_of_isLong_three_of_three_le_rank (h3 : IsLong X 3)`
    `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) : IsThreeWide X` (Ex 9.1.6)
  - `subset_range_inl_of_isThreeWide {S : Set (FreeClosure X)} (hS : IsThreeWide S) :`
    `S ⊆ Set.range (Sum.inl : X → FreeClosure X)` (Prop 9.1.7)
  - `LinerEquiv.isThreeWide_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :`
    `IsThreeWide X ↔ IsThreeWide Y`
  - `freeClosure_equiv_image_range_inl {Y : Type u} [Liner Y] (hX : IsThreeWide X)`
    `(hY : IsThreeWide Y) (E : LinerEquiv (FreeClosure X) (FreeClosure Y)) :`
    `E '' Set.range (Sum.inl : X → FreeClosure X) = Set.range (Sum.inl : Y → FreeClosure Y)`
    (Cor 9.1.8)
  - `FreeClosure.restrictEquiv {Y : Type u} [Liner Y] (hX : IsThreeWide X) (hY : IsThreeWide Y)`
    `(E : LinerEquiv (FreeClosure X) (FreeClosure Y)) : LinerEquiv X Y` (Cor 9.1.8)
  - `FreeClosure.restrictEquiv_spec {Y : Type u} [Liner Y] (hX : IsThreeWide X)`
    `(hY : IsThreeWide Y) (E : LinerEquiv (FreeClosure X) (FreeClosure Y)) (x : X) :`
    `Sum.inl (FreeClosure.restrictEquiv hX hY E x) = E (Sum.inl x)`
  - `autEquivFreeClosure (hX : IsThreeWide X) :`
    `LinerEquiv X X ≃ LinerEquiv (FreeClosure X) (FreeClosure X)` (Thm 9.1.9)
  - `autEquivFreeClosure_comp (hX : IsThreeWide X) (e₁ e₂ : LinerEquiv X X) (z : FreeClosure X) :`
    `autEquivFreeClosure hX { toEquiv := e₁.toEquiv.trans e₂.toEquiv, ... } z =`
    `autEquivFreeClosure hX e₂ (autEquivFreeClosure hX e₁ z)` (Thm 9.1.9)
  - `isRigid_iff_isRigid_freeClosure (hX : IsThreeWide X) : IsRigid X ↔ IsRigid (FreeClosure X)`
    (Cor 9.1.10)

## `Projectivization` (§9.2)
- Direct system & `FreeProj X`:
  - `FreeStage (X : Type u) [Liner X] (n : ℕ) : Type u` (`abbrev`: `X_0 = X`, `X_{n+1} = X̂_n`)
  - `instLinerFreeStage (X : Type u) [Liner X] (n : ℕ) : Liner (FreeStage X n)` (`instance`)
  - `FreeProj.stageMap {m n : ℕ} (h : m ≤ n) : FreeStage X m → FreeStage X n`
  - `FreeProj.stageMap_refl {n} (x) : stageMap le_rfl x = x`
  - `FreeProj.stageMap_succ {m n} (h : m ≤ n) (x) :`
    `stageMap (Nat.le_succ_of_le h) x = Sum.inl (stageMap h x)`
  - `FreeProj.stageMap_comp {k m n} (h1 : k ≤ m) (h2 : m ≤ n) (x) :`
    `stageMap h2 (stageMap h1 x) = stageMap (h1.trans h2) x`
  - `FreeProj.stageMap_injective {m n} (h : m ≤ n) : Function.Injective (stageMap (X := X) h)`
  - `FreeProj.stageMap_L_iff {m n} (h : m ≤ n) (a b c : FreeStage X m) :`
    `L (stageMap h a) (stageMap h b) (stageMap h c) ↔ L a b c`
  - `FreeProj (X : Type u) [Liner X] : Type u := Quotient (FreeProj.setoid X)`
  - `FreeProj.instLiner : Liner (FreeProj X)` (`instance`)
  - `FreeProj.stageIncl (n : ℕ) (x : FreeStage X n) : FreeProj X`
  - `FreeProj.stageIncl_stageMap {m n} (h : m ≤ n) (x) : stageIncl n (stageMap h x) = stageIncl m x`
  - `FreeProj.stageIncl_injective (n : ℕ) : Function.Injective (stageIncl (X := X) n)`
  - `FreeProj.stageIncl_eq_iff {m n} {x : FreeStage X m} {y : FreeStage X n} :`
    `stageIncl m x = stageIncl n y ↔ ∃ k (hm : m ≤ k) (hn : n ≤ k), stageMap hm x = stageMap hn y`
  - `FreeProj.exists_stage`, `exists_stage_pair`, `exists_stage_triple`, `exists_stage_quad`
  - `FreeProj.stageIncl_L_iff (n : ℕ) (a b c : FreeStage X n) :`
    `L (stageIncl n a) (stageIncl n b) (stageIncl n c) ↔ L a b c`
  - `FreeProj.stageEquiv (n : ℕ) : LinerEquiv (FreeStage X n) (Set.range (stageIncl (X := X) n))`
  - `FreeProj.range_stageIncl_mono {m n} (h : m ≤ n) :`
    `Set.range (stageIncl (X := X) m) ⊆ Set.range (stageIncl (X := X) n)`
  - `FreeProj.exists_stage_of_finite {S : Set (FreeProj X)} (hfin : S.Finite) :`
    `∃ n : ℕ, S ⊆ Set.range (stageIncl (X := X) n)`
- Theorem 9.2.1:
  - `mk_freeProj_le (X : Type u) [Liner X] : #(FreeProj X) ≤ max #X ℵ₀` (Thm 9.2.1 (1))
  - `mk_freeProj_eq_max_of_disjoint (hX : Nonempty (DisjointPair X)) : #(FreeProj X) = max #X ℵ₀`
    (Thm 9.2.1 (1))
  - `freeProjEquivSelfOfIsEmpty [IsEmpty (DisjointPair X)] : LinerEquiv X (FreeProj X)`
    (Thm 9.2.1 (2))
  - `freeProj_lines_inter_nonempty {L₁ L₂ : Set (FreeProj X)} (hL₁ : IsLine L₁)`
    `(hL₂ : IsLine L₂) : (L₁ ∩ L₂).Nonempty`
  - `isProjective_and_rank_le_three_of_lines_inter {Y : Type u} [Liner Y]`
    `(hinter : ∀ L₁ L₂ : Set Y, IsLine L₁ → IsLine L₂ → (L₁ ∩ L₂).Nonempty) :`
    `IsProjective Y ∧ rank (Set.univ : Set Y) ≤ 3`
  - `freeProj_isProjective_plane_aleph0_long (hX : Nonempty (DisjointPair X)) :`
    `IsProjective (FreeProj X) ∧ IsPlaneLiner (FreeProj X) ∧ IsLong (FreeProj X) ℵ₀`
    (Thm 9.2.1 (3))
  - `rank_freeProj : rank (Set.univ : Set (FreeProj X)) = min (rank (Set.univ : Set X)) 3`
    (Thm 9.2.1 (4))
  - `subset_range_stageIncl_zero_of_finite_isThreeWide {S : Set (FreeProj X)} (hfin : S.Finite)`
    `(hS : IsThreeWide S) : S ⊆ Set.range (FreeProj.stageIncl (X := X) 0)` (Thm 9.2.1 (5))
- Functoriality, Automorphisms, Rigidity, and Embedding (Thm 9.2.2–Cor 9.2.13):
  - `FreeProj.stageMapEquiv (e : LinerEquiv X Y) (n : ℕ) :`
    `LinerEquiv (FreeStage X n) (FreeStage Y n)`
  - `FreeProj.stageMapEquiv_stageMap (e : LinerEquiv X Y) {m n} (h : m ≤ n) (x : FreeStage X m) :`
    `stageMapEquiv e n (stageMap h x) = stageMap h (stageMapEquiv e m x)`
  - `FreeProj.stageMapEquiv_symm (e : LinerEquiv X Y) (n : ℕ) (y : FreeStage Y n) :`
    `stageMapEquiv e.symm n y = (stageMapEquiv e n).symm y`
  - `FreeProj.mapEquiv (e : LinerEquiv X Y) : LinerEquiv (FreeProj X) (FreeProj Y)`
  - `existsUnique_linerEquiv_freeProj (e : LinerEquiv X Y) :`
    `∃! E : LinerEquiv (FreeProj X) (FreeProj Y),`
    `∀ x : X, E (FreeProj.stageIncl 0 x) = FreeProj.stageIncl 0 (e x)` (Thm 9.2.2)
  - `freeProj_equiv_image_range_zero [Finite X] [Finite Y] (hX : IsThreeWide X)`
    `(hY : IsThreeWide Y) (E : LinerEquiv (FreeProj X) (FreeProj Y)) :`
    `E '' Set.range (FreeProj.stageIncl (X := X) 0) = Set.range (FreeProj.stageIncl (X := Y) 0)`
    (Thm 9.2.4)
  - `FreeProj.restrictEquiv [Finite X] [Finite Y] (hX : IsThreeWide X) (hY : IsThreeWide Y)`
    `(E : LinerEquiv (FreeProj X) (FreeProj Y)) : LinerEquiv X Y` (Thm 9.2.4)
  - `FreeProj.restrictEquiv_spec [Finite X] [Finite Y] (hX : IsThreeWide X) (hY : IsThreeWide Y)`
    `(E : LinerEquiv (FreeProj X) (FreeProj Y)) (x : X) :`
    `FreeProj.stageIncl 0 (FreeProj.restrictEquiv hX hY E x) = E (FreeProj.stageIncl 0 x)`
  - `nonempty_linerEquiv_iff_freeProj [Finite X] [Finite Y] (hX : IsThreeWide X)`
    `(hY : IsThreeWide Y) :`
    `Nonempty (LinerEquiv X Y) ↔ Nonempty (LinerEquiv (FreeProj X) (FreeProj Y))` (Cor 9.2.5)
  - `autEquivFreeProj [Finite X] (hX : IsThreeWide X) :`
    `LinerEquiv X X ≃ LinerEquiv (FreeProj X) (FreeProj X)` (Thm 9.2.6)
  - `isRigid_free_tfae [Finite X] (hX : IsThreeWide X) : List.TFAE` (Thm 9.2.7):
    1. `IsRigid X`
    2. `@IsRigid (FreeClosure X) FreeClosure.instLiner`
    3. `IsRigid (FreeProj X)`
  - `freeProj_rigid_countable_projective_plane [Finite X] (hX : IsThreeWide X)`
    `(hRigid : IsRigid X) (hDisj : Nonempty (DisjointPair X)) :`
    `IsRigid (FreeProj X) ∧ #(FreeProj X) = ℵ₀ ∧ IsProjective (FreeProj X) ∧`
    `IsPlaneLiner (FreeProj X) ∧ IsLong (FreeProj X) ℵ₀` (Thm 9.2.11, abstract)
  - `exists_aleph0_long_projective_plane_embedding (X : Type u) [Liner X] :`
    `∃ (Y : Type u) (_ : Liner Y) (S₀ : Set Y), Nonempty (LinerEquiv X S₀) ∧`
    `IsProjective Y ∧ IsPlaneLiner Y ∧ IsLong Y ℵ₀ ∧`
    `∀ S : Set Y, S.Finite → IsThreeWide S → S ⊆ S₀` (Cor 9.2.13)
-/
