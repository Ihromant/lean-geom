import LeanGeom.Liner.Proscalars.ProjEquiv
import LeanGeom.Liner.Proscalars.Proportions
import LeanGeom.Liner.Proscalars.Multiplication
import LeanGeom.Liner.Proscalars.VersusScalars
import LeanGeom.Liner.Proscalars.DesarguesianCenter
import LeanGeom.Liner.Proscalars.Addition
import LeanGeom.Liner.Proscalars.Permutations

/-!
# Proportions and Proscalars in Projective Spaces (Chapter 24)

Topic barrel re-exporting Chapter 24 (`§24.1–§24.8`):
- `LeanGeom.Liner.Proscalars.ProjEquiv` (§24.1–§24.2)
- `LeanGeom.Liner.Proscalars.Proportions` (§24.3–§24.4)
- `LeanGeom.Liner.Proscalars.Multiplication` (§24.5)
- `LeanGeom.Liner.Proscalars.VersusScalars` (§24.6)
- `LeanGeom.Liner.Proscalars.DesarguesianCenter` (§24.6)
- `LeanGeom.Liner.Proscalars.Addition` (§24.7)
- `LeanGeom.Liner.Proscalars.Permutations` (§24.8)

All declarations live in `namespace Liner` with `{X : Type u} [Liner X]` unless noted.

## API Index

### `LeanGeom.Liner.Proscalars.ProjEquiv` (§24.1–§24.2)

* `def IsProjQuad (z v u i : X) : Prop := IsCollinearTriple z u i ∧ v ∈ line z u`
  (Def 24.1.1)
* `lemma IsProjQuad.ne_zu {z v u i : X} (h : IsProjQuad z v u i) : z ≠ u`
* `lemma IsProjQuad.ne_zi {z v u i : X} (h : IsProjQuad z v u i) : z ≠ i`
* `lemma IsProjQuad.ne_ui {z v u i : X} (h : IsProjQuad z v u i) : u ≠ i`
* `lemma IsProjQuad.i_mem_line_zu {z v u i : X} (h : IsProjQuad z v u i) : i ∈ line z u`
* `lemma IsProjQuad.line_zi_eq_zu {z v u i : X} (h : IsProjQuad z v u i) : line z i = line z u`
* `lemma IsProjQuad.mem_line_zi {z v u i : X} (h : IsProjQuad z v u i) : v ∈ line z i`
* `lemma IsProjQuad.isLine {z v u i : X} (h : IsProjQuad z v u i) : IsLine (line z u)`
* `lemma IsProjQuad.swap_zu {z v u i : X} (h : IsProjQuad z v u i) : IsProjQuad u v z i`
* `lemma IsProjQuad.swap_vu {z v u i : X} (h : IsProjQuad z v u i) (hvz : v ≠ z) (hvi : v ≠ i) :`
  `IsProjQuad z u v i`
* `def ProjEquiv (z v u i o x e j : X) : Prop :=`
  `∃ P : Set (X × X), IsLineProjectivity P ∧ (z, o) ∈ P ∧ (v, x) ∈ P ∧ (u, e) ∈ P ∧ (i, j) ∈ P`
  (Def 24.1.3)
* `lemma IsLineProjectivity.dom_eq_line {P : Set (X × X)} (hP : IsLineProjectivity P)`
  `{a b x y : X} (hab : a ≠ b) (hax : (a, x) ∈ P) (hby : (b, y) ∈ P) : Prod.fst '' P = line a b`
* `lemma IsLineProjectivity.rng_eq_line {P : Set (X × X)} (hP : IsLineProjectivity P)`
  `{a b x y : X} (hxy : x ≠ y) (hax : (a, x) ∈ P) (hby : (b, y) ∈ P) : Prod.snd '' P = line x y`
* `lemma idRel_isLineProjectivity (hPS : IsProjectiveSpace X) {L : Set X} (hL : IsLine L) :`
  `IsLineProjectivity (idRel L)`
* `theorem ProjEquiv.refl (hPS : IsProjectiveSpace X) {z v u i : X} (h : IsProjQuad z v u i) :`
  `ProjEquiv z v u i z v u i` (Prop 24.1.4(1))
* `theorem ProjEquiv.symm {z v u i o x e j : X} (h : ProjEquiv z v u i o x e j) :`
  `ProjEquiv o x e j z v u i` (Prop 24.1.4(2))
* `theorem ProjEquiv.trans {z v u i o x e j a b c d : X} (hoe : o ≠ e)`
  `(h₁ : ProjEquiv z v u i o x e j) (h₂ : ProjEquiv o x e j a b c d) :`
  `ProjEquiv z v u i a b c d` (Prop 24.1.4(3))
* `theorem exists_projEquiv (hPS : IsProjectiveSpace X) {z v u i o e j : X}`
  `(hq : IsProjQuad z v u i) (ht : IsCollinearTriple o e j) :`
  `∃ x ∈ line o e, ProjEquiv o x e j z v u i` (Cor 24.1.5)
* `theorem existsUnique_projEquiv_of_isPappian (hPS : IsProjectiveSpace X) (hPap : IsPappian X)`
  `{z v u i o e j : X} (hq : IsProjQuad z v u i) (ht : IsCollinearTriple o e j) :`
  `∃! x : X, x ∈ line o e ∧ ProjEquiv o x e j z v u i` (Cor 24.1.5)
* `def IsPappianQuad (z v u i : X) : Prop :=`
  `IsProjQuad z v u i ∧ ∀ o e j : X, IsCollinearTriple o e j →`
  `∃! x : X, x ∈ line o e ∧ ProjEquiv o x e j z v u i` (Def 24.2.1)
* `theorem isPappianQuad_tfae (hPS : IsProjectiveSpace X) {z v u i : X}`
  `(hq : IsProjQuad z v u i) : List.TFAE [` (Prop 24.2.2, 1-based)
  1. `IsPappianQuad z v u i`
  2. `∃! x : X, x ∈ line z u ∧ ProjEquiv z x u i z v u i`
  3. `∀ P : Set (X × X), IsLineProjectivity P → (z, z) ∈ P → (u, u) ∈ P → (i, i) ∈ P → (v, v) ∈ P`
  `]`
* `lemma isPappianQuad_iff_fix (hPS : IsProjectiveSpace X) {z v u i : X}`
  `(hq : IsProjQuad z v u i) : IsPappianQuad z v u i ↔`
  `∀ P : Set (X × X), IsLineProjectivity P → (z, z) ∈ P → (u, u) ∈ P → (i, i) ∈ P → (v, v) ∈ P`
* `theorem isPappianQuad_of_mem_triple (hPS : IsProjectiveSpace X) {z v u i : X}`
  `(ht : IsCollinearTriple z u i) (hv : v = z ∨ v = u ∨ v = i) : IsPappianQuad z v u i`
  (Cor 24.2.3)
* `theorem isPappian_iff_forall_isPappianQuad (hPS : IsProjectiveSpace X) :`
  `IsPappian X ↔ ∀ z v u i : X, IsProjQuad z v u i → IsPappianQuad z v u i` (Cor 24.2.5)
* `theorem IsPappianQuad.of_projEquiv (hPS : IsProjectiveSpace X) {z v u i o x e j : X}`
  `(h : IsPappianQuad z v u i) (heq : ProjEquiv z v u i o x e j) (hq' : IsProjQuad o x e j) :`
  `IsPappianQuad o x e j` (Ex 24.2.6)
* `theorem IsPappianQuad.swap_zu (hPS : IsProjectiveSpace X) {z v u i : X}`
  `(h : IsPappianQuad z v u i) : IsPappianQuad u v z i` (Prop 24.2.7(1))
* `theorem IsPappianQuad.swap_vu (hPS : IsProjectiveSpace X) {z v u i : X}`
  `(h : IsPappianQuad z v u i) (hvz : v ≠ z) (hvi : v ≠ i) : IsPappianQuad z u v i`
  (Prop 24.2.7(2))
* `theorem IsPappianQuad.perm_ref (hPS : IsProjectiveSpace X) {z v u i a c d : X}`
  `(h : IsPappianQuad z v u i) (hq' : IsProjQuad a v c d)`
  `(hset : ({a, c, d} : Set X) = {z, u, i}) : IsPappianQuad a v c d` (Claim 24.2.9)
* `theorem IsPappianQuad.perm_four (hPS : IsProjectiveSpace X) {z v u i a b c d : X}`
  `(h : IsPappianQuad z v u i) (hvz : v ≠ z) (hvu : v ≠ u) (hvi : v ≠ i)`
  `(hq' : IsProjQuad a b c d) (hset : ({a, b, c, d} : Set X) = {z, v, u, i}) :`
  `IsPappianQuad a b c d` (Cor 24.2.8)
* `theorem projEquiv_trans_mid (hPS : IsProjectiveSpace X) {z a b u i o x y e j : X}`
  `(hq1 : IsProjQuad z a b i) (hq2 : IsProjQuad z b u i)`
  `(hq3 : IsProjQuad o x y j) (hq4 : IsProjQuad o y e j)`
  `(heq1 : ProjEquiv z a b i o x y j) (heq2 : ProjEquiv z b u i o y e j)`
  `(hPap : IsPappianQuad z a b i ∨ IsPappianQuad z b u i) :`
  `IsProjQuad z a u i ∧ IsProjQuad o x e j ∧ ProjEquiv z a u i o x e j` (Lem 24.2.10)

### `LeanGeom.Liner.Proscalars.Proportions` (§24.3–§24.4)

* `lemma IsProjectiveSpace.exists_collinearTriple (hPS : IsProjectiveSpace X) :`
  `∃ z u i : X, IsCollinearTriple z u i`
* `def proportion (z v u i : X) : Set (X × X × X × X) :=`
  `{q | IsProjQuad q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ ProjEquiv q.1 q.2.1 q.2.2.1 q.2.2.2 z v u i}`
  (Def 24.3.1)
* `def IsProportion (p : Set (X × X × X × X)) : Prop :=`
  `∃ z v u i : X, IsProjQuad z v u i ∧ p = proportion z v u i`
* `def proportionSet (X : Type u) [Liner X] : Set (Set (X × X × X × X)) := {p | IsProportion p}`
* `def IsProscalar (p : Set (X × X × X × X)) : Prop :=`
  `∃ z v u i : X, IsPappianQuad z v u i ∧ p = proportion z v u i` (Def 24.3.3)
* `def proscalarSet (X : Type u) [Liner X] : Set (Set (X × X × X × X)) := {p | IsProscalar p}`
* `def zeroProscalar (X : Type u) [Liner X] : Set (X × X × X × X) :=`
  `{q | IsProjQuad q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ q.2.1 = q.1}` (Ex 24.3.4)
* `def oneProscalar (X : Type u) [Liner X] : Set (X × X × X × X) :=`
  `{q | IsProjQuad q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ q.2.1 = q.2.2.1}` (Ex 24.3.4)
* `def inftyProscalar (X : Type u) [Liner X] : Set (X × X × X × X) :=`
  `{q | IsProjQuad q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ q.2.1 = q.2.2.2}` (Ex 24.3.4)
* `def finiteProscalarSet (X : Type u) [Liner X] : Set (Set (X × X × X × X)) :=`
  `proscalarSet X \ {inftyProscalar X}`
* `def nonzeroFiniteProscalarSet (X : Type u) [Liner X] : Set (Set (X × X × X × X)) :=`
  `finiteProscalarSet X \ {zeroProscalar X}`
* `def nonzeroFiniteProportionSet (X : Type u) [Liner X] : Set (Set (X × X × X × X)) :=`
  `proportionSet X \ {zeroProscalar X, inftyProscalar X}`
* `lemma mem_proportion_self (hPS : IsProjectiveSpace X) {z v u i : X} (hq : IsProjQuad z v u i) :`
  `(z, v, u, i) ∈ proportion z v u i`
* `lemma proportion_eq_proportion_iff (hPS : IsProjectiveSpace X) {a b c d z v u i : X}`
  `(hq1 : IsProjQuad a b c d) (hq2 : IsProjQuad z v u i) :`
  `proportion a b c d = proportion z v u i ↔ ProjEquiv a b c d z v u i`
* `lemma IsProscalar.isProportion {p : Set (X × X × X × X)} (hp : IsProscalar p) : IsProportion p`
* `lemma IsProportion.isProjQuad_of_mem {p : Set (X × X × X × X)} (hp : IsProportion p)`
  `{a b c d : X} (hmem : (a, b, c, d) ∈ p) : IsProjQuad a b c d`
* `lemma IsProportion.proportion_eq_of_mem (hPS : IsProjectiveSpace X) {p : Set (X × X × X × X)}`
  `(hp : IsProportion p) {a b c d : X} (hmem : (a, b, c, d) ∈ p) : proportion a b c d = p`
* `lemma IsProscalar.isPappianQuad_of_mem (hPS : IsProjectiveSpace X) {p : Set (X × X × X × X)}`
  `(hp : IsProscalar p) {a b c d : X} (hmem : (a, b, c, d) ∈ p) : IsPappianQuad a b c d`
* `theorem exists_mem_proportion (hPS : IsProjectiveSpace X) {z u i : X}`
  `(ht : IsCollinearTriple z u i) {α : Set (X × X × X × X)} (hα : IsProportion α) :`
  `∃ v ∈ line z u, (z, v, u, i) ∈ α` (Cor 24.3.2)
* `theorem existsUnique_mem_proportion_of_isPappian (hPS : IsProjectiveSpace X)`
  `(hPap : IsPappian X) {z u i : X} (ht : IsCollinearTriple z u i)`
  `{α : Set (X × X × X × X)} (hα : IsProportion α) : ∃! v : X, v ∈ line z u ∧ (z, v, u, i) ∈ α`
  (Cor 24.3.2)
* `lemma isPappian_iff_proscalarSet_eq_proportionSet (hPS : IsProjectiveSpace X) :`
  `IsPappian X ↔ proscalarSet X = proportionSet X`
* `lemma zeroProscalar_eq_proportion (hPS : IsProjectiveSpace X) {z u i : X}`
  `(ht : IsCollinearTriple z u i) : zeroProscalar X = proportion z z u i`
* `lemma oneProscalar_eq_proportion (hPS : IsProjectiveSpace X) {z u i : X}`
  `(ht : IsCollinearTriple z u i) : oneProscalar X = proportion z u u i`
* `lemma inftyProscalar_eq_proportion (hPS : IsProjectiveSpace X) {z u i : X}`
  `(ht : IsCollinearTriple z u i) : inftyProscalar X = proportion z i u i`
* `lemma zeroProscalar_isProscalar (hPS : IsProjectiveSpace X) : IsProscalar (zeroProscalar X)`
  (Ex 24.3.4)
* `lemma oneProscalar_isProscalar (hPS : IsProjectiveSpace X) : IsProscalar (oneProscalar X)`
  (Ex 24.3.4)
* `lemma inftyProscalar_isProscalar (hPS : IsProjectiveSpace X) : IsProscalar (inftyProscalar X)`
  (Ex 24.3.4)
* `lemma proportion_eq_zeroProscalar_iff (hPS : IsProjectiveSpace X) {z v u i : X}`
  `(hq : IsProjQuad z v u i) : proportion z v u i = zeroProscalar X ↔ v = z`
* `lemma proportion_eq_oneProscalar_iff (hPS : IsProjectiveSpace X) {z v u i : X}`
  `(hq : IsProjQuad z v u i) : proportion z v u i = oneProscalar X ↔ v = u`
* `lemma proportion_eq_inftyProscalar_iff (hPS : IsProjectiveSpace X) {z v u i : X}`
  `(hq : IsProjQuad z v u i) : proportion z v u i = inftyProscalar X ↔ v = i`
* `lemma zeroProscalar_ne_oneProscalar (hPS : IsProjectiveSpace X) :`
  `zeroProscalar X ≠ oneProscalar X`
* `lemma zeroProscalar_ne_inftyProscalar (hPS : IsProjectiveSpace X) :`
  `zeroProscalar X ≠ inftyProscalar X`
* `lemma oneProscalar_ne_inftyProscalar (hPS : IsProjectiveSpace X) :`
  `oneProscalar X ≠ inftyProscalar X`
* `theorem steiner_proscalarSet_eq (hPS : IsProjectiveSpace X) (hS : IsSteiner X) :`
  `proscalarSet X = {zeroProscalar X, oneProscalar X, inftyProscalar X} ∧`
  `proportionSet X = {zeroProscalar X, oneProscalar X, inftyProscalar X}` (Prop 24.3.5)
* `noncomputable def proportionInv (p : Set (X × X × X × X)) : Set (X × X × X × X) :=`
  `if p = zeroProscalar X then inftyProscalar X else if p = inftyProscalar X then zeroProscalar X`
  `else {q | (q.1, q.2.2.1, q.2.1, q.2.2.2) ∈ p}` (Prop 24.4.1 / Def 24.4.2)
* `lemma proportionInv_zero : proportionInv (zeroProscalar X) = inftyProscalar X`
* `lemma proportionInv_infty (hPS : IsProjectiveSpace X) :`
  `proportionInv (inftyProscalar X) = zeroProscalar X`
* `theorem proportionInv_proportion (hPS : IsProjectiveSpace X) {z v u i : X}`
  `(hq : IsProjQuad z v u i) (hvz : v ≠ z) (hvi : v ≠ i) :`
  `proportionInv (proportion z v u i) = proportion z u v i` (Prop 24.4.1)
* `lemma IsProportion.inv (hPS : IsProjectiveSpace X) {p : Set (X × X × X × X)}`
  `(hp : IsProportion p) : IsProportion (proportionInv p)`
* `theorem proportionInv_inv (hPS : IsProjectiveSpace X) {p : Set (X × X × X × X)}`
  `(hp : IsProportion p) : proportionInv (proportionInv p) = p` (Cor 24.4.3(1))
* `theorem IsProscalar.inv (hPS : IsProjectiveSpace X) {p : Set (X × X × X × X)}`
  `(hp : IsProscalar p) : IsProscalar (proportionInv p)` (Cor 24.4.3(2))
* `lemma proportionInv_mem_nonzeroFiniteProportionSet_iff (hPS : IsProjectiveSpace X)`
  `{p : Set (X × X × X × X)} (hp : IsProportion p) :`
  `proportionInv p ∈ nonzeroFiniteProportionSet X ↔ p ∈ nonzeroFiniteProportionSet X` (Ex 24.4.4)
* `lemma proportionInv_mem_nonzeroFiniteProscalarSet_iff (hPS : IsProjectiveSpace X)`
  `{p : Set (X × X × X × X)} (hp : IsProscalar p) :`
  `proportionInv p ∈ nonzeroFiniteProscalarSet X ↔ p ∈ nonzeroFiniteProscalarSet X` (Ex 24.4.4)
* `def proportionSubOne (p : Set (X × X × X × X)) : Set (X × X × X × X) :=`
  `{q | (q.2.2.1, q.2.1, q.1, q.2.2.2) ∈ p}` (Prop 24.4.5)
* `theorem proportionSubOne_proportion {z v u i : X} :`
  `proportionSubOne (proportion z v u i) = proportion u v z i` (Prop 24.4.5(1))
* `lemma IsProportion.subOne {p : Set (X × X × X × X)} (hp : IsProportion p) :`
  `IsProportion (proportionSubOne p)`
* `theorem proportionSubOne_subOne {X : Type u} (p : Set (X × X × X × X)) :`
  `proportionSubOne (proportionSubOne p) = p` (Prop 24.4.5(2); `omit [Liner X]`)
* `theorem proportionSubOne_zero : proportionSubOne (zeroProscalar X) = oneProscalar X`
  (Prop 24.4.5(3))
* `theorem proportionSubOne_one : proportionSubOne (oneProscalar X) = zeroProscalar X`
  (Prop 24.4.5(3))
* `theorem proportionSubOne_infty : proportionSubOne (inftyProscalar X) = inftyProscalar X`
  (Prop 24.4.5(3))
* `theorem IsProscalar.subOne (hPS : IsProjectiveSpace X) {p : Set (X × X × X × X)}`
  `(hp : IsProscalar p) : IsProscalar (proportionSubOne p)` (Prop 24.4.5(4))

### `LeanGeom.Liner.Proscalars.Multiplication` (§24.5)

* `def proportionMul (α β : Set (X × X × X × X)) : Set (X × X × X × X) :=`
  `{q | ∃ b : X, (q.1, q.2.1, b, q.2.2.2) ∈ α ∧ (q.1, b, q.2.2.1, q.2.2.2) ∈ β}` (Thm 24.5.1)
* `theorem proportionMul_eq_proportion (hPS : IsProjectiveSpace X) {α β : Set (X × X × X × X)}`
  `(hα : α ∈ nonzeroFiniteProportionSet X) (hβ : β ∈ nonzeroFiniteProportionSet X)`
  `(hPro : IsProscalar α ∨ IsProscalar β) {z a b u i : X}`
  `(hab : (z, a, b, i) ∈ α) (hbu : (z, b, u, i) ∈ β) : proportionMul α β = proportion z a u i`
  (Thm 24.5.1(1))
* `theorem proportionMul_mem_nonzeroFiniteProportionSet (hPS : IsProjectiveSpace X)`
  `{α β : Set (X × X × X × X)} (hα : α ∈ nonzeroFiniteProportionSet X)`
  `(hβ : β ∈ nonzeroFiniteProportionSet X) (hPro : IsProscalar α ∨ IsProscalar β) :`
  `proportionMul α β ∈ nonzeroFiniteProportionSet X` (Thm 24.5.1)
* `theorem oneProscalar_proportionMul (hPS : IsProjectiveSpace X) {α : Set (X × X × X × X)}`
  `(hα : α ∈ nonzeroFiniteProportionSet X) : proportionMul (oneProscalar X) α = α`
  (Thm 24.5.1(2))
* `theorem proportionMul_oneProscalar (hPS : IsProjectiveSpace X) {α : Set (X × X × X × X)}`
  `(hα : α ∈ nonzeroFiniteProportionSet X) : proportionMul α (oneProscalar X) = α`
  (Thm 24.5.1(2))
* `theorem proportionMul_comm (hPS : IsProjectiveSpace X) {α β : Set (X × X × X × X)}`
  `(hα : α ∈ nonzeroFiniteProscalarSet X) (hβ : β ∈ nonzeroFiniteProportionSet X) :`
  `proportionMul α β = proportionMul β α` (Thm 24.5.1(3))
* `theorem proportionMul_inv_self (hPS : IsProjectiveSpace X) {α : Set (X × X × X × X)}`
  `(hα : α ∈ nonzeroFiniteProscalarSet X) :`
  `proportionMul α (proportionInv α) = oneProscalar X ∧`
  `proportionMul (proportionInv α) α = oneProscalar X` (Thm 24.5.1(4))
* `theorem proportionMul_mem_nonzeroFiniteProscalarSet (hPS : IsProjectiveSpace X)`
  `{α β : Set (X × X × X × X)} (hα : α ∈ nonzeroFiniteProscalarSet X)`
  `(hβ : β ∈ nonzeroFiniteProscalarSet X) : proportionMul α β ∈ nonzeroFiniteProscalarSet X`
  (Thm 24.5.1(5))
* `theorem proportionMul_assoc (hPS : IsProjectiveSpace X) {α β γ : Set (X × X × X × X)}`
  `(hα : α ∈ nonzeroFiniteProscalarSet X) (hβ : β ∈ nonzeroFiniteProscalarSet X)`
  `(hγ : γ ∈ nonzeroFiniteProportionSet X) :`
  `proportionMul (proportionMul α β) γ = proportionMul α (proportionMul β γ)` (Thm 24.5.1(6))
* `abbrev NonzeroFiniteProscalar (X : Type u) [Liner X] :=`
  `{p : Set (X × X × X × X) // p ∈ nonzeroFiniteProscalarSet X}`
* `abbrev FiniteProscalar (X : Type u) [Liner X] :=`
  `{p : Set (X × X × X × X) // p ∈ finiteProscalarSet X}`
* `abbrev Proscalar (X : Type u) [Liner X] :=`
  `{p : Set (X × X × X × X) // IsProscalar p}`
* `@[instance_reducible] noncomputable def nonzeroFiniteProscalarCommGroup`
  `(hPS : IsProjectiveSpace X) : CommGroup (NonzeroFiniteProscalar X)` (Cor 24.5.2)
  with `mul a b = ⟨proportionMul a.1 b.1, _⟩`, `one = ⟨oneProscalar X, _⟩`,
  `inv a = ⟨proportionInv a.1, _⟩`
* `noncomputable def proscalarMul (α β : Set (X × X × X × X)) : Set (X × X × X × X) :=`
  `if α = inftyProscalar X then (if β = zeroProscalar X then oneProscalar X else inftyProscalar X)`
  `else if β = inftyProscalar X then`
  `(if α = zeroProscalar X then oneProscalar X else inftyProscalar X)`
  `else if α = zeroProscalar X ∨ β = zeroProscalar X then zeroProscalar X else proportionMul α β`
* `lemma proscalarMul_eq_proportionMul {α β : Set (X × X × X × X)}`
  `(hα0 : α ≠ zeroProscalar X) (hαInf : α ≠ inftyProscalar X)`
  `(hβ0 : β ≠ zeroProscalar X) (hβInf : β ≠ inftyProscalar X) :`
  `proscalarMul α β = proportionMul α β`
* `lemma proscalarMul_zero_left {α : Set (X × X × X × X)} (hPS : IsProjectiveSpace X)`
  `(hαInf : α ≠ inftyProscalar X) : proscalarMul (zeroProscalar X) α = zeroProscalar X`
* `lemma proscalarMul_zero_right {α : Set (X × X × X × X)} (hPS : IsProjectiveSpace X)`
  `(hαInf : α ≠ inftyProscalar X) : proscalarMul α (zeroProscalar X) = zeroProscalar X`
* `lemma proscalarMul_mem_finiteProscalarSet (hPS : IsProjectiveSpace X)`
  `{α β : Set (X × X × X × X)} (hα : α ∈ finiteProscalarSet X) (hβ : β ∈ finiteProscalarSet X) :`
  `proscalarMul α β ∈ finiteProscalarSet X`
* `@[instance_reducible] noncomputable def finiteProscalarCommMonoidWithZero`
  `(hPS : IsProjectiveSpace X) : CommMonoidWithZero (FiniteProscalar X)`
  with `mul a b = ⟨proscalarMul a.1 b.1, _⟩`, `one = ⟨oneProscalar X, _⟩`,
  `zero = ⟨zeroProscalar X, _⟩`

### `LeanGeom.Liner.Proscalars.VersusScalars` (§24.6)

* `lemma IsProjectiveCompletion.isProjectiveSpace {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A) : IsProjectiveSpace X`
* `lemma IsProjectiveCompletion.isHyperplane_horizon {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A) :`
  `IsHyperplane (Set.univ \ A) Set.univ`
* `lemma existsUnique_horizon_point {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A) {L : Set A} (hL : IsLine L) :`
  `∃! p : X, p ∈ flatHull (Subtype.val '' L : Set X) \ A`
* `lemma horizon_eq_of_isParallel {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)`
  `{L₁ L₂ : Set A} (hL₁ : IsLine L₁) (hL₂ : IsLine L₂) (hpar : IsParallel L₁ L₂) :`
  `flatHull (Subtype.val '' L₁ : Set X) \ A = flatHull (Subtype.val '' L₂ : Set X) \ A`
* `def extendRel {A : Set X} (P : Set (A × A)) : Set (X × X) :=`
  `(fun p : A × A => (p.1.1, p.2.1)) '' P ∪`
  `((flatHull (Subtype.val '' (Prod.fst '' P) : Set X) \ A) ×ˢ`
  `(flatHull (Subtype.val '' (Prod.snd '' P) : Set X) \ A))`
* `theorem extendRel_isLinePerspectivity {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)`
  `{P : Set (A × A)} (hP : IsLineProj P) : IsLinePerspectivity (extendRel P) ∧`
  `Prod.fst '' extendRel P = flatHull (Subtype.val '' (Prod.fst '' P) : Set X) ∧`
  `Prod.snd '' extendRel P = flatHull (Subtype.val '' (Prod.snd '' P) : Set X)` (Lem 24.6.1)
* `theorem extendRel_isLineProjectivity {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)`
  `{P : Set (A × A)} (hP : IsLineAffinity P) :`
  `IsLineProjectivity (extendRel P) ∧`
  `Prod.fst '' extendRel P = flatHull (Subtype.val '' (Prod.fst '' P) : Set X) ∧`
  `Prod.snd '' extendRel P = flatHull (Subtype.val '' (Prod.snd '' P) : Set X)` (Lem 24.6.2)
* `theorem isDesarguesianTriple_of_isPappianQuad {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A) {z v u : A} {i : X}`
  `(hi : i ∉ A) (hPap : IsPappianQuad z.1 v.1 u.1 i) : IsDesarguesianTriple z v u` (Lem 24.6.3)
* `theorem affEquiv_of_projEquiv_pappian {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)`
  `{z₁ v₁ u₁ z₂ v₂ u₂ : A} {i₁ i₂ : X} (hi₁ : i₁ ∉ A) (hi₂ : i₂ ∉ A)`
  `(hPap₁ : IsPappianQuad z₁.1 v₁.1 u₁.1 i₁) (hPap₂ : IsPappianQuad z₂.1 v₂.1 u₂.1 i₂)`
  `(heq : ProjEquiv z₁.1 v₁.1 u₁.1 i₁ z₂.1 v₂.1 u₂.1 i₂) : AffEquiv z₁ v₁ u₁ z₂ v₂ u₂` (Lem 24.6.3)
* `lemma exists_affine_rep_of_finiteProscalar {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)`
  `{α : Set (X × X × X × X)} (hα : α ∈ finiteProscalarSet X) :`
  `∃ (z v u : A) (i : X), i ∉ A ∧ (z.1, v.1, u.1, i) ∈ α`
* `noncomputable def psiA {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)`
  `(α : FiniteProscalar X) : Scalar A` (Thm 24.6.4; chooses `(z, v, u, i)` via
  `exists_affine_rep_of_finiteProscalar` and returns `⟨portion z v u, _⟩`)
* `lemma psiA_eq_portion {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)`
  `(α : FiniteProscalar X) {z v u : A} {i : X} (hi : i ∉ A) (hmem : (z.1, v.1, u.1, i) ∈ α.1) :`
  `(psiA hPC hAffSp α).1 = portion z v u`
* `theorem psiA_injective {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A) :`
  `Function.Injective (psiA hPC hAffSp)` (Thm 24.6.4(1))
* `theorem psiA_zero {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A) :`
  `(psiA hPC hAffSp ⟨zeroProscalar X, ⟨zeroProscalar_isProscalar (hPC.isProjectiveSpace hAffSp),`
  `zeroProscalar_ne_inftyProscalar (hPC.isProjectiveSpace hAffSp)⟩⟩).1 = zeroScalar A`
  (Thm 24.6.4(2))
* `theorem psiA_one {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A) :`
  `(psiA hPC hAffSp ⟨oneProscalar X, ⟨oneProscalar_isProscalar (hPC.isProjectiveSpace hAffSp),`
  `oneProscalar_ne_inftyProscalar (hPC.isProjectiveSpace hAffSp)⟩⟩).1 = oneScalar A`
  (Thm 24.6.4(2))
* `theorem psiA_mul {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A) (α β : FiniteProscalar X) :`
  `(psiA hPC hAffSp ⟨proscalarMul α.1 β.1,`
  `proscalarMul_mem_finiteProscalarSet (hPC.isProjectiveSpace hAffSp) α.2 β.2⟩).1 =`
  `portionMul (psiA hPC hAffSp α).1 (psiA hPC hAffSp β).1` (Thm 24.6.4(3))
* `theorem psiA_subOne {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A) (α : FiniteProscalar X) :`
  `(psiA hPC hAffSp ⟨proportionSubOne α.1, ⟨α.2.1.subOne (hPC.isProjectiveSpace hAffSp), _⟩⟩).1 =`
  `portionSubOne (psiA hPC hAffSp α).1` (Thm 24.6.4(4))
* `theorem isThalesian_of_exists_finiteProscalar_ne_zero_ne_one {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)`
  `(h : ∃ α : FiniteProscalar X, α.1 ≠ zeroProscalar X ∧ α.1 ≠ oneProscalar X) : IsThalesian A`
  (Cor 24.6.12)

### `LeanGeom.Liner.Proscalars.DesarguesianCenter` (§24.6)

* `lemma affEquiv_of_horizon_center {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)`
  `{z x u y v : A} {c : X} (hc : c ∉ A) (hzu : z ≠ u) (hzv : z ≠ v)`
  `(hx : x ∈ line z u) (hy : y ∈ line z v) (hLne : line z u ≠ line z v)`
  `(hc_xy : c ∈ line x.1 y.1) (hc_uv : c ∈ line u.1 v.1) : AffEquiv z x u z y v`
* `theorem psiA_mem_center_portions {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)`
  `(α : FiniteProscalar X) {β : Set (A × A × A)} (hβ : IsPortion β) :`
  `portionMul (psiA hPC hAffSp α).1 β = portionMul β (psiA hPC hAffSp α).1` (Thm 24.6.4(5))
* `theorem lemma_24_6_6 {A : Type u} [Liner A]`
  `(hAffSp : IsAffineSpace A) (hDes : IsDesarguesian A)`
  `{P : Set A} (hP : IsPlane P) {z u v o p q a b : A} {Λ : Set A}`
  `(hzP : z ∈ P) (huP : u ∈ P) (hvP : v ∈ P) (hoP : o ∈ P) (hpP : p ∈ P) (hqP : q ∈ P)`
  `(hTzuv : IsTriangle z u v) (hTopq : IsTriangle o p q) (hz_pq : z ∈ line p q)`
  `(hzu_op : line z u ∩ line o p = ∅) (hzv_oq : line z v ∩ line o q = ∅)`
  `(hΛ : IsLine Λ) (hΛP : Λ ⊆ P) (hΛ_op : Λ ∩ line o p = {o}) (hΛ_oq : Λ ∩ line o q = {o})`
  `(hpara1 : AreParaconcurrent ({Λ, line p u, line q v} : Set (Set A)))`
  `(ha_zu : a ∈ line z u) (haz : a ≠ z) (hb_zv : b ∈ line z v)`
  `(hpara2 : AreParaconcurrent ({Λ, line p a, line q b} : Set (Set A)))`
  `(hcenter : ∀ β : Set (A × A × A), IsScalar β →`
  `portionMul (portion z a u) β = portionMul β (portion z a u)) : IsParallel (line u v) (line a b)`
  (Lem 24.6.6)
* `theorem range_psiA_eq_center_of_isDesarguesian {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A) (hDes : IsDesarguesian A) :`
  `Set.range (fun α : FiniteProscalar X => (psiA hPC hAffSp α).1) =`
  `{s : Set (A × A × A) | IsScalar s ∧`
  `∀ β : Set (A × A × A), IsScalar β → portionMul s β = portionMul β s}` (Thm 24.6.11)

### `LeanGeom.Liner.Proscalars.Addition` (§24.7)

* `lemma exists_hyperplane_of_isProjectiveSpace (hPS : IsProjectiveSpace X) :`
  `∃ H : Set X, IsHyperplane H Set.univ`
* `lemma isLong_four_of_exists_finiteProscalar_ne_zero_ne_one (hPS : IsProjectiveSpace X)`
  `(h : ∃ α : FiniteProscalar X, α.1 ≠ zeroProscalar X ∧ α.1 ≠ oneProscalar X) : IsLong X 4`
* `lemma isProjectiveCompletion_and_isAffineSpace_sdiff_hyperplane (hPS : IsProjectiveSpace X)`
  `(h4 : IsLong X 4) {H : Set X} (hH : IsHyperplane H Set.univ) :`
  `IsProjectiveCompletion (Set.univ \ H : Set X) ∧ IsAffineSpace (Set.univ \ H : Set X)`
* `lemma psiA_inv {A : Set X} (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)`
  `(hTh : IsThalesian A) (α : FiniteProscalar X) (hα0 : α.1 ≠ zeroProscalar X) :`
  `letI := thalesianScalarDivisionRing hAffSp hTh`
  `psiA hPC hAffSp ⟨proportionInv α.1,`
  `((proportionInv_mem_nonzeroFiniteProscalarSet_iff (hPC.isProjectiveSpace hAffSp)`
  `α.2.1).mpr ⟨α.2, hα0⟩).1⟩ = (psiA hPC hAffSp α)⁻¹`
* `lemma psiA_subOne_eq_one_sub {A : Set X} (hPC : IsProjectiveCompletion A)`
  `(hAffSp : IsAffineSpace A) (hTh : IsThalesian A) (α : FiniteProscalar X) :`
  `letI := thalesianScalarDivisionRing hAffSp hTh`
  `psiA hPC hAffSp ⟨proportionSubOne α.1, ⟨α.2.1.subOne (hPC.isProjectiveSpace hAffSp), _⟩⟩ =`
  `1 - psiA hPC hAffSp α`
* `def finiteProscalarSubOne (hPS : IsProjectiveSpace X) (α : FiniteProscalar X) :`
  `FiniteProscalar X := ⟨proportionSubOne α.1, ⟨α.2.1.subOne hPS, _⟩⟩`
* `noncomputable def finiteProscalarInv (hPS : IsProjectiveSpace X) (α : FiniteProscalar X) :`
  `FiniteProscalar X := if h0 : α.1 = zeroProscalar X then ⟨zeroProscalar X, _⟩`
  `else ⟨proportionInv α.1, _⟩`
* `@[instance_reducible] noncomputable def proscalarField (hPS : IsProjectiveSpace X) :`
  `Field (FiniteProscalar X)` (Thm 24.7.1 / Def 24.7.2; extends
  `finiteProscalarCommMonoidWithZero hPS` with `inv := finiteProscalarInv hPS` and
  `1 - α = finiteProscalarSubOne hPS α`)
* `theorem proscalarField_one_sub (hPS : IsProjectiveSpace X) (α : FiniteProscalar X) :`
  `letI := proscalarField hPS; 1 - α = finiteProscalarSubOne hPS α` (Thm 24.7.1)
* `theorem proscalarField_add_unique (hPS : IsProjectiveSpace X) (F : Field (FiniteProscalar X))`
  `(h0 : F.zero = (proscalarField hPS).zero) (h1 : F.one = (proscalarField hPS).one)`
  `(hmul : F.mul = (proscalarField hPS).mul)`
  `(hsub : ∀ α : FiniteProscalar X,`
  `@HSub.hSub _ _ _ (@instHSub _ F.toSub) F.one α = finiteProscalarSubOne hPS α) :`
  `F.add = (proscalarField hPS).add` (Thm 24.7.1)
* `noncomputable def psiACenterRingEquiv {A : Set X}`
  `(hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A) (hDes : IsDesarguesian A) :`
  `let hTh : IsThalesian A :=`
  `isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)`
  `letI := proscalarField (hPC.isProjectiveSpace hAffSp)`
  `letI := thalesianScalarDivisionRing hAffSp hTh`
  `FiniteProscalar X ≃+* Subring.center (Scalar A)` (Cor 24.7.3; `toFun α = ⟨psiA hPC hAffSp α, _⟩`)
* `noncomputable def proscalarExtAdd (hPS : IsProjectiveSpace X)`
  `(α β : Proscalar X) : Proscalar X :=`
  `if hα : α.1 = inftyProscalar X then`
  `(if β.1 = inftyProscalar X then ⟨zeroProscalar X, _⟩ else ⟨inftyProscalar X, _⟩)`
  `else if hβ : β.1 = inftyProscalar X then ⟨inftyProscalar X, _⟩`
  `else letI := proscalarField hPS;`
  `let s := (⟨α.1, ⟨α.2, hα⟩⟩ : FiniteProscalar X) + ⟨β.1, ⟨β.2, hβ⟩⟩; ⟨s.1, s.2.1⟩`

### `LeanGeom.Liner.Proscalars.Permutations` (§24.8)

* `theorem exists_lineProjectivity_swap_zi_inv (hPS : IsProjectiveSpace X) {z u i : X}`
  `(ht : IsCollinearTriple z u i) :`
  `∃ P : Set (X × X), IsLineProjectivity P ∧ (z, i) ∈ P ∧ (u, u) ∈ P ∧ (i, z) ∈ P ∧`
  `∀ v w : X, v ∈ line z i → IsPappianQuad z v u i → (v, w) ∈ P →`
  `proportion z w u i = proportionInv (proportion z v u i)` (Lem 24.8.2)
* `theorem pappianQuad_transpositions (hPS : IsProjectiveSpace X) {z v u i : X}`
  `(h : IsPappianQuad z v u i) (hvz : v ≠ z) (hvi : v ≠ i) :`
  `letI := proscalarField hPS`
  `IsPappianQuad u v z i ∧ IsPappianQuad z u v i ∧ IsPappianQuad i u v z ∧`
  `proportion u v z i = proportionSubOne (proportion z v u i) ∧`
  `proportion z u v i = proportionInv (proportion z v u i) ∧`
  `proportion i u v z = proportion z v u i` (Thm 24.8.1)
* `lemma field_inv_one_sub_inv {F : Type*} [Field F] {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :`
  `(1 - lam⁻¹)⁻¹ = 1 - (1 - lam)⁻¹` (Lem 24.8.5)
* `theorem pappianQuad_24_permutations (hPS : IsProjectiveSpace X) {a b c d : X}`
  `(h : IsPappianQuad a b c d) (hab : a ≠ b) (hbc : b ≠ c) (hbd : b ≠ d) :`
  `letI := proscalarField hPS`
  `let lam : FiniteProscalar X := ⟨proportion a b c d, _⟩`
  `(proportion a b c d = lam.1 ∧ proportion b a d c = lam.1 ∧`
  ` proportion c d a b = lam.1 ∧ proportion d c b a = lam.1) ∧`
  `(proportion a c b d = (lam⁻¹).1 ∧ proportion b d a c = (lam⁻¹).1 ∧`
  ` proportion c a d b = (lam⁻¹).1 ∧ proportion d b c a = (lam⁻¹).1) ∧`
  `(proportion c b a d = (1 - lam).1 ∧ proportion d a b c = (1 - lam).1 ∧`
  ` proportion a d c b = (1 - lam).1 ∧ proportion b c d a = (1 - lam).1) ∧`
  `(proportion b c a d = (1 - lam⁻¹).1 ∧ proportion a d b c = (1 - lam⁻¹).1 ∧`
  ` proportion d a c b = (1 - lam⁻¹).1 ∧ proportion c b d a = (1 - lam⁻¹).1) ∧`
  `(proportion b a c d = ((1 - lam⁻¹)⁻¹).1 ∧ proportion a b d c = ((1 - lam⁻¹)⁻¹).1 ∧`
  ` proportion d c a b = ((1 - lam⁻¹)⁻¹).1 ∧ proportion c d b a = ((1 - lam⁻¹)⁻¹).1) ∧`
  `(proportion c a b d = ((1 - lam)⁻¹).1 ∧ proportion d b a c = ((1 - lam)⁻¹).1 ∧`
  ` proportion a c d b = ((1 - lam)⁻¹).1 ∧ proportion b d c a = ((1 - lam)⁻¹).1)` (Cor 24.8.6)
-/
