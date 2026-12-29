import LeanGeom.Liner.ProjectiveAutomorphisms.Charts
import LeanGeom.Liner.Proscalars

/-!
# Projectivities, Proportionalities, and Proscalarities (§25.4)

Formalization of Chapter 25, Section 25.4:
- `IsProjectivity`, `IsProportionality`, `IsProscalarity` (Def 25.4.1, Def 25.4.4)
- `IsProjectivity.isProportionality`, `IsProportionality.isProscalarity` (Prop 25.4.2)
- `isProjectivity_tfae_of_isPappian` (Thm 25.4.3)
- `projSubgroup`, `projPSubgroup`, `projSSubgroup` and normality (Cor 25.4.5)
- `ProcorpsEquiv`, `ProcorpsAut`, `LinerEquiv.mapProscalarEquiv`, and `proscalarAutHom`
(Prop 25.4.7)
-/

namespace Liner

section ProcorpsEquiv

/-- An isomorphism of procorps (or profields). -/
structure ProcorpsEquiv (F : Type u) (G : Type v) [Procorps F] [Procorps G] extends F ≃ G where
  map_add' : ∀ x y : F, toFun (x + y) = toFun x + toFun y
  map_mul' : ∀ x y : F, toFun (x * y) = toFun x * toFun y
  map_zero' : toFun 0 = 0
  map_one' : toFun 1 = 1
  map_infty' : toFun Procorps.infty = Procorps.infty

/-- The automorphism group of a procorps (or profield). -/
abbrev ProcorpsAut (F : Type u) [Procorps F] := ProcorpsEquiv F F

namespace ProcorpsEquiv

variable {F : Type u} {G : Type v} {H : Type w} [Procorps F] [Procorps G] [Procorps H]

instance : EquivLike (ProcorpsEquiv F G) F G where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁; cases e₂
    congr
    exact Equiv.ext (congrFun h₁)

@[ext]
lemma ext {e₁ e₂ : ProcorpsEquiv F G} (h : ∀ x : F, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

lemma map_add (e : ProcorpsEquiv F G) (x y : F) : e (x + y) = e x + e y := e.map_add' x y

lemma map_mul (e : ProcorpsEquiv F G) (x y : F) : e (x * y) = e x * e y := e.map_mul' x y

lemma map_zero (e : ProcorpsEquiv F G) : e 0 = 0 := e.map_zero'

lemma map_one (e : ProcorpsEquiv F G) : e 1 = 1 := e.map_one'

lemma map_infty (e : ProcorpsEquiv F G) : e Procorps.infty = Procorps.infty := e.map_infty'

def refl (F : Type u) [Procorps F] : ProcorpsEquiv F F where
  toEquiv := Equiv.refl F
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  map_infty' := rfl

def symm (e : ProcorpsEquiv F G) : ProcorpsEquiv G F :=
  have hinv : ∀ z : G, e (e.toEquiv.symm z) = z := e.toEquiv.apply_symm_apply
  { toEquiv := e.toEquiv.symm
    map_add' := fun x y => e.injective (by
      change e (e.toEquiv.symm (x + y)) = e (e.toEquiv.symm x + e.toEquiv.symm y)
      rw [e.map_add, hinv, hinv, hinv])
    map_mul' := fun x y => e.injective (by
      change e (e.toEquiv.symm (x * y)) = e (e.toEquiv.symm x * e.toEquiv.symm y)
      rw [e.map_mul, hinv, hinv, hinv])
    map_zero' := e.injective (by
      change e (e.toEquiv.symm 0) = e 0
      rw [hinv, e.map_zero])
    map_one' := e.injective (by
      change e (e.toEquiv.symm 1) = e 1
      rw [hinv, e.map_one])
    map_infty' := e.injective (by
      change e (e.toEquiv.symm Procorps.infty) = e Procorps.infty
      rw [hinv, e.map_infty]) }

def trans (e₁ : ProcorpsEquiv F G) (e₂ : ProcorpsEquiv G H) : ProcorpsEquiv F H where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_add' x y := by
    change e₂ (e₁ (x + y)) = e₂ (e₁ x) + e₂ (e₁ y)
    rw [e₁.map_add, e₂.map_add]
  map_mul' x y := by
    change e₂ (e₁ (x * y)) = e₂ (e₁ x) * e₂ (e₁ y)
    rw [e₁.map_mul, e₂.map_mul]
  map_zero' := by change e₂ (e₁ 0) = 0; rw [e₁.map_zero, e₂.map_zero]
  map_one' := by change e₂ (e₁ 1) = 1; rw [e₁.map_one, e₂.map_one]
  map_infty' := by
    change e₂ (e₁ Procorps.infty) = Procorps.infty
    rw [e₁.map_infty, e₂.map_infty]

instance : Group (ProcorpsAut F) where
  one := refl F
  mul e₁ e₂ := e₂.trans e₁
  inv e := e.symm
  mul_assoc _ _ _ := ext fun _ => rfl
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  inv_mul_cancel e := ext fun x => e.toEquiv.symm_apply_apply x

@[simp]
lemma one_apply (x : F) : (1 : ProcorpsAut F) x = x := rfl

@[simp]
lemma mul_apply (e₁ e₂ : ProcorpsAut F) (x : F) : (e₁ * e₂) x = e₁ (e₂ x) := rfl

@[simp]
lemma inv_apply (e : ProcorpsAut F) (x : F) : e⁻¹ x = e.symm x := rfl

end ProcorpsEquiv

end ProcorpsEquiv

section Projectivities

variable {X : Type u} {Y : Type u} [Liner X] [Liner Y]

/-- Conjugation of a central projection by a `LinerEquiv` is a central projection. -/
lemma LinerEquiv.isCentralProjWith_relConj (e : LinerEquiv X Y) {P : Set (X × X)} {o : X}
    (hP : IsCentralProjWith P o) : IsCentralProjWith (relConj e P) (e o) := by
  refine ⟨?_, ?_⟩
  · intro x y₁ y₂ h1 h2
    exact e.symm.injective (hP.1 (e.symm x) (e.symm y₁) (e.symm y₂) h1 h2)
  · ext ⟨x, y⟩
    rw [relConj_fst_image, relConj_snd_image]
    simp only [relConj, centralProjRel, Set.mem_ofPred_eq]
    constructor
    · intro h
      have h' : (e.symm x, e.symm y) ∈ centralProjRel (Prod.fst '' P) (Prod.snd '' P) o :=
        hP.2 ▸ h
      refine ⟨⟨e.symm x, h'.1, e.apply_symm_apply x⟩, ⟨e.symm y, h'.2.1, e.apply_symm_apply y⟩, ?_⟩
      have hline : e.symm y ∈ line o (e.symm x) := h'.2.2
      rw [← e.apply_symm_apply x, ← e.apply_symm_apply y]
      exact e.mem_line_iff.mpr hline
    · rintro ⟨⟨x', hx', rfl⟩, ⟨y', hy', rfl⟩, hline⟩
      rw [e.symm_apply_apply, e.symm_apply_apply]
      have hline' : y' ∈ line o x' := e.mem_line_iff.mp hline
      rw [hP.2]
      exact ⟨hx', hy', hline'⟩

lemma LinerEquiv.isLinePerspectivity_relConj (e : LinerEquiv X Y) {P : Set (X × X)}
    (hP : IsLinePerspectivity P) : IsLinePerspectivity (relConj e P) := by
  obtain ⟨⟨o, ho⟩, hdom, hrng⟩ := hP
  refine ⟨⟨e o, e.isCentralProjWith_relConj ho⟩, ?_, ?_⟩
  · rw [relConj_fst_image]; exact (e.isLine_image_iff _).mpr hdom
  · rw [relConj_snd_image]; exact (e.isLine_image_iff _).mpr hrng

lemma LinerEquiv.inLineProjMonoid_relConj (e : LinerEquiv X Y) {P : Set (X × X)}
    (hP : InLineProjMonoid P) : InLineProjMonoid (relConj e P) := by
  induction hP with
  | id =>
    rw [relConj_idRel, Set.image_univ, e.surjective.range_eq]
    exact InLineProjMonoid.id
  | of_linePersp h => exact InLineProjMonoid.of_linePersp (e.isLinePerspectivity_relConj h)
  | comp _ _ ihF ihG =>
    rw [relConj_relComp]
    exact InLineProjMonoid.comp ihF ihG

lemma LinerEquiv.isLineProjectivity_relConj (e : LinerEquiv X Y) {P : Set (X × X)}
    (hP : IsLineProjectivity P) : IsLineProjectivity (relConj e P) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, e.inLineProjMonoid_relConj hP.2.2.2⟩
  · intro x y₁ y₂ h1 h2
    exact e.symm.injective (hP.1.1 (e.symm x) (e.symm y₁) (e.symm y₂) h1 h2)
  · intro x₁ x₂ y h1 h2
    exact e.symm.injective (hP.1.2 (e.symm x₁) (e.symm x₂) (e.symm y) h1 h2)
  · rw [relConj_fst_image]; exact (e.isLine_image_iff _).mpr hP.2.1
  · rw [relConj_snd_image]; exact (e.isLine_image_iff _).mpr hP.2.2.1

lemma LinerEquiv.isCollinearTriple_map (e : LinerEquiv X Y) {x₁ x₂ x₃ : X}
    (ht : IsCollinearTriple x₁ x₂ x₃) : IsCollinearTriple (e x₁) (e x₂) (e x₃) := by
  rw [isCollinearTriple_iff_mem_line] at ht ⊢
  exact ⟨fun h => ht.1 (e.injective h), fun h => ht.2.1 (e.injective h),
    fun h => ht.2.2.1 (e.injective h), e.mem_line_iff.mpr ht.2.2.2⟩

lemma LinerEquiv.isProjQuad_map (e : LinerEquiv X Y) {z v u i : X}
    (hq : IsProjQuad z v u i) : IsProjQuad (e z) (e v) (e u) (e i) :=
  ⟨e.isCollinearTriple_map hq.1, e.mem_line_iff.mpr hq.2⟩

lemma LinerEquiv.projEquiv_map (e : LinerEquiv X Y) {z v u i o x e' j : X}
    (h : ProjEquiv z v u i o x e' j) :
    ProjEquiv (e z) (e v) (e u) (e i) (e o) (e x) (e e') (e j) := by
  obtain ⟨P, hP, h1, h2, h3, h4⟩ := h
  refine ⟨relConj e P, e.isLineProjectivity_relConj hP, ?_, ?_, ?_, ?_⟩ <;>
    simp only [relConj, Set.mem_ofPred_eq, e.symm_apply_apply] <;> assumption

lemma LinerEquiv.isPappianQuad_map (hPSX : IsProjectiveSpace X) (hPSY : IsProjectiveSpace Y)
    (e : LinerEquiv X Y) {z v u i : X} (h : IsPappianQuad z v u i) :
    IsPappianQuad (e z) (e v) (e u) (e i) := by
  rw [isPappianQuad_iff_fix hPSY (e.isProjQuad_map h.1)]
  intro P hP hPz hPu hPi
  have hQ : IsLineProjectivity (relConj e.symm P) := e.symm.isLineProjectivity_relConj hP
  exact (isPappianQuad_iff_fix hPSX h.1).mp h (relConj e.symm P) hQ hPz hPu hPi

/-- Definition 25.4.1 (1) & 25.4.4: An automorphism `A : LinerEquiv X X` is a projectivity if
its restriction to every line is a line projectivity. -/
def IsProjectivity (A : LinerEquiv X X) : Prop :=
  ∀ L : Set X, IsLine L → IsLineProjectivity (equivRestrict A L)

/-- Definition 25.4.1 (2): An automorphism `A : LinerEquiv X X` is a proportionality if
`A(z, v, u, i)` is projectively equivalent to `(z, v, u, i)` for every projective quadruple. -/
def IsProportionality (A : LinerEquiv X X) : Prop :=
  ∀ z v u i : X, IsProjQuad z v u i → ProjEquiv (A z) (A v) (A u) (A i) z v u i

/-- Definition 25.4.1 (3): An automorphism `A : LinerEquiv X X` is a proscalarity if
`A(z, v, u, i)` is projectively equivalent to `(z, v, u, i)` for every Pappian quadruple. -/
def IsProscalarity (A : LinerEquiv X X) : Prop :=
  ∀ z v u i : X, IsPappianQuad z v u i → ProjEquiv (A z) (A v) (A u) (A i) z v u i

/-- Proposition 25.4.2 (1): Every projectivity is a proportionality. -/
theorem IsProjectivity.isProportionality {A : LinerEquiv X X} (hA : IsProjectivity A) :
    IsProportionality A := by
  intro z v u i hq
  have hP : IsLineProjectivity (equivRestrict A (line z u)) := hA (line z u) hq.isLine
  exact ⟨relInv (equivRestrict A (line z u)), hP.relInv,
    ⟨refl_left z u, rfl⟩, ⟨hq.2, rfl⟩, ⟨refl_right z u, rfl⟩, ⟨hq.i_mem_line_zu, rfl⟩⟩

/-- Proposition 25.4.2 (2): Every proportionality is a proscalarity. -/
theorem IsProportionality.isProscalarity {A : LinerEquiv X X} (hA : IsProportionality A) :
    IsProscalarity A :=
  fun z v u i hq => hA z v u i hq.1

/-- Theorem 25.4.3: In a Pappian projective space, projectivity, proportionality, and
proscalarity are equivalent. -/
theorem isProjectivity_tfae_of_isPappian (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    (A : LinerEquiv X X) :
    List.TFAE [IsProjectivity A, IsProportionality A, IsProscalarity A] := by
  tfae_have 1 → 2 := IsProjectivity.isProportionality
  tfae_have 2 → 3 := IsProportionality.isProscalarity
  tfae_have 3 → 1 := by
    intro hS L hL
    obtain ⟨z, hz, u, hu, hzu⟩ := hL.exists_two_ne
    have hLzu : line z u = L := hL.line_eq hz hu hzu
    obtain ⟨i, hi, hiz, hiu⟩ := hPS.isLong_three.exists_third_point hzu
    have hiL : i ∈ L := hLzu ▸ hi
    have ht_z : IsCollinearTriple z u i :=
      isCollinearTriple_iff_mem_line.mpr ⟨hzu, hiz.symm, hiu.symm, hi⟩
    have ht_o : IsCollinearTriple (A z) (A u) (A i) := A.isCollinearTriple_map ht_z
    obtain ⟨B, hB, hBdom, hBrng, hBz, hBu, hBi, _⟩ :=
      exists_lineProjectivity_collinearTriple hPS ht_z ht_o
    have hBdom' : Prod.fst '' B = L := hBdom.trans hLzu
    have hBrng' : Prod.snd '' B = A '' L :=
      hBrng.trans ((A.image_line z u).symm.trans (by rw [hLzu]))
    suffices heq : equivRestrict A L = B by rwa [heq]
    ext ⟨x, y⟩
    simp only [equivRestrict, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxL, rfl⟩
      have hx_dom : x ∈ Prod.fst '' B := by rw [hBdom']; exact hxL
      obtain ⟨⟨x', b⟩, hxb, hx'⟩ := hx_dom
      dsimp only at hx'
      subst hx'
      have hbAL : b ∈ A '' L := by rw [← hBrng']; exact ⟨(x', b), hxb, rfl⟩
      have hq_z : IsProjQuad z x' u i := ⟨ht_z, hLzu.symm ▸ hxL⟩
      have hPap_z : IsPappianQuad z x' u i :=
        (isPappian_iff_forall_isPappianQuad hPS).mp hPap z x' u i hq_z
      have hpeq_A : ProjEquiv (A z) (A x') (A u) (A i) z x' u i := hS z x' u i hPap_z
      have hpeq_B : ProjEquiv z x' u i (A z) b (A u) (A i) := ⟨B, hB, hBz, hxb, hBu, hBi⟩
      have hpeq_AB : ProjEquiv (A z) (A x') (A u) (A i) (A z) b (A u) (A i) :=
        hpeq_A.trans hzu hpeq_B
      have hq_b : IsProjQuad (A z) b (A u) (A i) :=
        ⟨ht_o, by rw [← A.image_line z u, hLzu]; exact hbAL⟩
      have hPap_b : IsPappianQuad (A z) b (A u) (A i) :=
        (isPappian_iff_forall_isPappianQuad hPS).mp hPap (A z) b (A u) (A i) hq_b
      have huniq := hPap_b.2 (A z) (A u) (A i) ht_o
      have hAx_eq : A x' = b :=
        huniq.unique ⟨A.mem_line_iff.mpr (hLzu.symm ▸ hxL), hpeq_AB⟩
          ⟨hq_b.2, ProjEquiv.refl hPS hq_b⟩
      rwa [hAx_eq]
    · intro hxy
      have hxL : x ∈ L := by rw [← hBdom']; exact ⟨(x, y), hxy, rfl⟩
      have hyAL : y ∈ A '' L := by rw [← hBrng']; exact ⟨(x, y), hxy, rfl⟩
      have hq_z : IsProjQuad z x u i := ⟨ht_z, hLzu.symm ▸ hxL⟩
      have hPap_z : IsPappianQuad z x u i :=
        (isPappian_iff_forall_isPappianQuad hPS).mp hPap z x u i hq_z
      have hpeq_A : ProjEquiv (A z) (A x) (A u) (A i) z x u i := hS z x u i hPap_z
      have hpeq_B : ProjEquiv z x u i (A z) y (A u) (A i) := ⟨B, hB, hBz, hxy, hBu, hBi⟩
      have hpeq_AB : ProjEquiv (A z) (A x) (A u) (A i) (A z) y (A u) (A i) :=
        hpeq_A.trans hzu hpeq_B
      have hq_y : IsProjQuad (A z) y (A u) (A i) :=
        ⟨ht_o, by rw [← A.image_line z u, hLzu]; exact hyAL⟩
      have hPap_y : IsPappianQuad (A z) y (A u) (A i) :=
        (isPappian_iff_forall_isPappianQuad hPS).mp hPap (A z) y (A u) (A i) hq_y
      have huniq := hPap_y.2 (A z) (A u) (A i) ht_o
      have hAx_eq : A x = y :=
        huniq.unique ⟨A.mem_line_iff.mpr (hLzu.symm ▸ hxL), hpeq_AB⟩
          ⟨hq_y.2, ProjEquiv.refl hPS hq_y⟩
      exact ⟨hxL, hAx_eq.symm⟩
  tfae_finish

/-- Corollary 25.4.5: The subgroup `Proj(X)` of projectivities. -/
def projSubgroup (hPS : IsProjectiveSpace X) : Subgroup (LinerEquiv X X) where
  carrier := {A | IsProjectivity A}
  one_mem' L hL := by
    rw [equivRestrict_one]
    exact idRel_isLineProjectivity hPS hL
  mul_mem' {A B} hA hB L hL := by
    rw [equivRestrict_mul]
    have hBL : IsLine (B '' L) := (B.isLine_image_iff L).mpr hL
    have h1 := hA (B '' L) hBL
    have h2 := hB L hL
    exact h1.comp h2 (by rw [equivRestrict_snd_image, equivRestrict_fst_image])
  inv_mem' {A} hA L hL := by
    have hAL : IsLine (A.symm '' L) := (A.symm.isLine_image_iff L).mpr hL
    have h1 := (hA (A.symm '' L) hAL).relInv
    have heq : relInv (equivRestrict A (A.symm '' L)) = equivRestrict A⁻¹ L := by
      ext ⟨x, y⟩
      simp only [relInv, equivRestrict, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨a, haL, rfl⟩, rfl⟩
        rw [A.apply_symm_apply]
        exact ⟨haL, rfl⟩
      · rintro ⟨hxL, rfl⟩
        exact ⟨⟨x, hxL, rfl⟩, (A.apply_symm_apply x).symm⟩
    rwa [heq] at h1

lemma projSubgroup_normal (hPS : IsProjectiveSpace X) : (projSubgroup hPS).Normal where
  conj_mem A hA B L hL := by
    have hBL : IsLine (B.symm '' L) := (B.symm.isLine_image_iff L).mpr hL
    have h1 := B.isLineProjectivity_relConj (hA (B.symm '' L) hBL)
    have heq : relConj B (equivRestrict A (B.symm '' L)) = equivRestrict (B * A * B⁻¹) L := by
      ext ⟨x, y⟩
      simp only [relConj, equivRestrict, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨a, haL, ha⟩, hy⟩
        have hax : a = x := B.symm.injective ha
        subst hax
        refine ⟨haL, ?_⟩
        have := congrArg B hy
        change y = B (A (B.symm a))
        rw [← hy, B.apply_symm_apply]
      · rintro ⟨hxL, rfl⟩
        exact ⟨⟨x, hxL, rfl⟩, B.symm_apply_apply _⟩
    rwa [heq] at h1

/-- Corollary 25.4.5: The subgroup `Proj_P(X)` of proportionalities. -/
def projPSubgroup (hPS : IsProjectiveSpace X) : Subgroup (LinerEquiv X X) where
  carrier := {A | IsProportionality A}
  one_mem' z v u i hq := ProjEquiv.refl hPS hq
  mul_mem' {A B} hA hB z v u i hq :=
    (hA (B z) (B v) (B u) (B i) (B.isProjQuad_map hq)).trans (B.isProjQuad_map hq).ne_zu
      (hB z v u i hq)
  inv_mem' {A} hA z v u i hq := by
    have h1 := hA (A.symm z) (A.symm v) (A.symm u) (A.symm i) (A.symm.isProjQuad_map hq)
    simp only [LinerEquiv.apply_symm_apply] at h1
    exact h1.symm

lemma projPSubgroup_normal (hPS : IsProjectiveSpace X) : (projPSubgroup hPS).Normal where
  conj_mem A hA B z v u i hq := by
    have h1 := hA (B.symm z) (B.symm v) (B.symm u) (B.symm i) (B.symm.isProjQuad_map hq)
    have h2 := B.projEquiv_map h1
    simp only [LinerEquiv.apply_symm_apply] at h2
    exact h2

/-- Corollary 25.4.5: The subgroup `Proj_S(X)` of proscalarities. -/
def projSSubgroup (hPS : IsProjectiveSpace X) : Subgroup (LinerEquiv X X) where
  carrier := {A | IsProscalarity A}
  one_mem' z v u i hq := ProjEquiv.refl hPS hq.1
  mul_mem' {A B} hA hB z v u i hq :=
    (hA (B z) (B v) (B u) (B i) (B.isPappianQuad_map hPS hPS hq)).trans
      (B.isProjQuad_map hq.1).ne_zu (hB z v u i hq)
  inv_mem' {A} hA z v u i hq := by
    have h1 := hA (A.symm z) (A.symm v) (A.symm u) (A.symm i) (A.symm.isPappianQuad_map hPS hPS hq)
    simp only [LinerEquiv.apply_symm_apply] at h1
    exact h1.symm

lemma projSSubgroup_normal (hPS : IsProjectiveSpace X) : (projSSubgroup hPS).Normal where
  conj_mem A hA B z v u i hq := by
    have h1 := hA (B.symm z) (B.symm v) (B.symm u) (B.symm i) (B.symm.isPappianQuad_map hPS hPS hq)
    have h2 := B.projEquiv_map h1
    simp only [LinerEquiv.apply_symm_apply] at h2
    exact h2

/-- Corollary 25.4.5: Inclusions `Proj(X) ≤ Proj_P(X) ≤ Proj_S(X)` and equality for Pappian `X`. -/
theorem projSubgroup_le_and_eq (hPS : IsProjectiveSpace X) :
    projSubgroup hPS ≤ projPSubgroup hPS ∧
    projPSubgroup hPS ≤ projSSubgroup hPS ∧
    (IsPappian X →
      projSubgroup hPS = projPSubgroup hPS ∧ projPSubgroup hPS = projSSubgroup hPS) := by
  refine ⟨fun _ h => h.isProportionality, fun _ h => h.isProscalarity, fun hPap => ?_⟩
  have h1 : projSubgroup hPS = projPSubgroup hPS := by
    ext A
    exact (isProjectivity_tfae_of_isPappian hPS hPap A).out 1 2
  have h2 : projPSubgroup hPS = projSSubgroup hPS := by
    ext A
    exact (isProjectivity_tfae_of_isPappian hPS hPap A).out 2 3
  exact ⟨h1, h2⟩

/-- Image of a set of quadruples under a `LinerEquiv`. -/
def quadConj (e : LinerEquiv X Y) (p : Set (X × X × X × X)) : Set (Y × Y × Y × Y) :=
  {q | (e.symm q.1, e.symm q.2.1, e.symm q.2.2.1, e.symm q.2.2.2) ∈ p}

lemma quadConj_proportion (e : LinerEquiv X Y) {z v u i : X} :
    quadConj e (proportion z v u i) = proportion (e z) (e v) (e u) (e i) := by
  ext ⟨a, b, c, d⟩
  simp only [quadConj, proportion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hq, hpeq⟩
    refine ⟨?_, ?_⟩
    · simpa only [LinerEquiv.apply_symm_apply] using e.isProjQuad_map hq
    · simpa only [LinerEquiv.apply_symm_apply] using e.projEquiv_map hpeq
  · rintro ⟨hq, hpeq⟩
    refine ⟨e.symm.isProjQuad_map hq, ?_⟩
    simpa only [LinerEquiv.symm_apply_apply] using e.symm.projEquiv_map hpeq

/-- Induced `ProcorpsEquiv` between proscalar profields from a `LinerEquiv X Y` (§25.4). -/
noncomputable def LinerEquiv.mapProscalarEquiv (hPSX : IsProjectiveSpace X)
    (hPSY : IsProjectiveSpace Y) (e : LinerEquiv X Y) :
    letI := proscalarProfield hPSX
    letI := proscalarProfield hPSY
    ProcorpsEquiv (Proscalar X) (Proscalar Y) :=
  letI := proscalarProfield hPSX
  letI := proscalarProfield hPSY
  have hmap_pro : ∀ p : Proscalar X, IsProscalar (quadConj e p.1) := fun p => by
    obtain ⟨z, v, u, i, hq, hp⟩ := p.2
    exact ⟨e z, e v, e u, e i, e.isPappianQuad_map hPSX hPSY hq, hp ▸ quadConj_proportion e⟩
  have hmap_pro_symm : ∀ q : Proscalar Y, IsProscalar (quadConj e.symm q.1) := fun q => by
    obtain ⟨z, v, u, i, hq, hq'⟩ := q.2
    exact ⟨e.symm z, e.symm v, e.symm u, e.symm i, e.symm.isPappianQuad_map hPSY hPSX hq,
      hq' ▸ quadConj_proportion e.symm⟩
  let f : Proscalar X ≃ Proscalar Y :=
    { toFun := fun p => ⟨quadConj e p.1, hmap_pro p⟩
      invFun := fun q => ⟨quadConj e.symm q.1, hmap_pro_symm q⟩
      left_inv := fun p => Subtype.ext (by
        ext ⟨a, b, c, d⟩
        simp only [quadConj, Set.mem_ofPred_eq, LinerEquiv.apply_symm_apply])
      right_inv := fun q => Subtype.ext (by
        ext ⟨a, b, c, d⟩
        simp only [quadConj, Set.mem_ofPred_eq, LinerEquiv.symm_apply_apply]) }
  have h0 : f 0 = 0 := Subtype.ext (by
    obtain ⟨z, u, i, ht⟩ := hPSX.exists_collinearTriple
    change quadConj e (zeroProscalar X) = zeroProscalar Y
    rw [zeroProscalar_eq_proportion hPSX ht, quadConj_proportion,
      ← zeroProscalar_eq_proportion hPSY (e.isCollinearTriple_map ht)])
  have h1 : f 1 = 1 := Subtype.ext (by
    obtain ⟨z, u, i, ht⟩ := hPSX.exists_collinearTriple
    change quadConj e (oneProscalar X) = oneProscalar Y
    rw [oneProscalar_eq_proportion hPSX ht, quadConj_proportion,
      ← oneProscalar_eq_proportion hPSY (e.isCollinearTriple_map ht)])
  have hi : f Procorps.infty = Procorps.infty := Subtype.ext (by
    obtain ⟨z, u, i, ht⟩ := hPSX.exists_collinearTriple
    change quadConj e (inftyProscalar X) = inftyProscalar Y
    rw [inftyProscalar_eq_proportion hPSX ht, quadConj_proportion,
      ← inftyProscalar_eq_proportion hPSY (e.isCollinearTriple_map ht)])
  have hmul_nz : ∀ x y : Proscalar X, x ≠ 0 → x ≠ Procorps.infty →
      y ≠ 0 → y ≠ Procorps.infty → f (x * y) = f x * f y := by
    intro x y hx0 hxi hy0 hyi
    have hx0' : x.1 ≠ zeroProscalar X := fun h => hx0 (Subtype.ext h)
    have hxi' : x.1 ≠ inftyProscalar X := fun h => hxi (Subtype.ext h)
    have hy0' : y.1 ≠ zeroProscalar X := fun h => hy0 (Subtype.ext h)
    have hyi' : y.1 ≠ inftyProscalar X := fun h => hyi (Subtype.ext h)
    have hfx0' : (f x).1 ≠ zeroProscalar Y :=
      fun h => hx0 (f.injective ((Subtype.ext h).trans h0.symm))
    have hfxi' : (f x).1 ≠ inftyProscalar Y :=
      fun h => hxi (f.injective ((Subtype.ext h).trans hi.symm))
    have hfy0' : (f y).1 ≠ zeroProscalar Y :=
      fun h => hy0 (f.injective ((Subtype.ext h).trans h0.symm))
    have hfyi' : (f y).1 ≠ inftyProscalar Y :=
      fun h => hyi (f.injective ((Subtype.ext h).trans hi.symm))
    have hxy_val : (x * y).1 = proportionMul x.1 y.1 := by
      let := proscalarField hPSX
      have h1' : (x * y).1 = proscalarMul x.1 y.1 := by
        change ((proscalarEquivProjExt hPSX).symm
          (projExtMul (proscalarEquivProjExt hPSX x) (proscalarEquivProjExt hPSX y))).1 = _
        simp only [proscalarEquivProjExt, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
          hxi', hyi', ↓reduceDIte, projExtMul]
        rfl
      rw [h1', proscalarMul_eq_proportionMul hx0' hxi' hy0' hyi']
    have hfxy_val : (f x * f y).1 = proportionMul (f x).1 (f y).1 := by
      let := proscalarField hPSY
      have h1' : (f x * f y).1 = proscalarMul (f x).1 (f y).1 := by
        change ((proscalarEquivProjExt hPSY).symm
          (projExtMul (proscalarEquivProjExt hPSY (f x)) (proscalarEquivProjExt hPSY (f y)))).1 = _
        simp only [proscalarEquivProjExt, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
          hfxi', hfyi', ↓reduceDIte, projExtMul]
        rfl
      rw [h1', proscalarMul_eq_proportionMul hfx0' hfxi' hfy0' hfyi']
    apply Subtype.ext
    change quadConj e (x * y).1 = (f x * f y).1
    rw [hxy_val, hfxy_val]
    ext ⟨a, b, c, d⟩
    simp only [quadConj, proportionMul, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨m, hm1, hm2⟩
      exact ⟨e m,
        by simpa only [f, Equiv.coe_fn_mk, quadConj, Set.mem_ofPred_eq,
          LinerEquiv.symm_apply_apply] using hm1,
        by simpa only [f, Equiv.coe_fn_mk, quadConj, Set.mem_ofPred_eq,
          LinerEquiv.symm_apply_apply] using hm2⟩
    · rintro ⟨m, hm1, hm2⟩
      exact ⟨e.symm m, hm1, hm2⟩
  have hmul : ∀ x y : Proscalar X, f (x * y) = f x * f y := by
    intro x y
    by_cases hx0 : x = 0
    · subst hx0
      by_cases hyi : y = Procorps.infty
      · subst hyi; rw [Procorps.zero_mul_infty, h1, h0, hi, Procorps.zero_mul_infty]
      · have hfyi : f y ≠ Procorps.infty := fun h => hyi (f.injective (h.trans hi.symm))
        rw [Procorps.zero_mul hyi, h0, Procorps.zero_mul hfyi]
    · by_cases hxi : x = Procorps.infty
      · subst hxi
        by_cases hy0 : y = 0
        · subst hy0; rw [Procorps.infty_mul_zero, h1, hi, h0, Procorps.infty_mul_zero]
        · by_cases hyi : y = Procorps.infty
          · subst hyi; rw [Procorps.infty_mul_infty, hi, Procorps.infty_mul_infty]
          · have hfy0 : f y ≠ 0 := fun h => hy0 (f.injective (h.trans h0.symm))
            have hfyi : f y ≠ Procorps.infty := fun h => hyi (f.injective (h.trans hi.symm))
            rw [Procorps.infty_mul hy0 hyi, hi, Procorps.infty_mul hfy0 hfyi]
      · by_cases hy0 : y = 0
        · subst hy0
          have hfxi : f x ≠ Procorps.infty := fun h => hxi (f.injective (h.trans hi.symm))
          rw [Procorps.mul_zero hxi, h0, Procorps.mul_zero hfxi]
        · by_cases hyi : y = Procorps.infty
          · subst hyi
            have hfx0 : f x ≠ 0 := fun h => hx0 (f.injective (h.trans h0.symm))
            have hfxi : f x ≠ Procorps.infty := fun h => hxi (f.injective (h.trans hi.symm))
            rw [Procorps.mul_infty hx0 hxi, hi, Procorps.mul_infty hfx0 hfxi]
          · exact hmul_nz x y hx0 hxi hy0 hyi
  -- Deduce `map_add'` via `procorps_add_unique` (Thm 25.1.22)
  have hadd : ∀ x y : Proscalar X, f (x + y) = f x + f y := by
    let P₁ : Procorps (Proscalar X) := (proscalarProfield hPSX).toProcorps
    let P₂ : Procorps (Proscalar X) := (Profield.ofEquiv f).toProcorps
    have hP0 : P₁.zero = P₂.zero := f.eq_symm_apply.mpr h0
    have hP1 : P₁.one = P₂.one := f.eq_symm_apply.mpr h1
    have hPi : P₁.infty = P₂.infty := f.eq_symm_apply.mpr hi
    have hPmul : ∀ x y : Proscalar X, x ≠ P₁.zero → x ≠ P₁.infty →
        y ≠ P₁.zero → y ≠ P₁.infty → P₁.mul x y = P₂.mul x y :=
      fun x y _ _ _ _ => f.eq_symm_apply.mpr (hmul x y)
    have hsub : ∀ x y : Proscalar X, x ≠ P₁.infty → y ≠ P₁.infty →
        (P₁.add x y = P₁.one ↔ P₂.add x y = P₂.one) := by
      intro x y hxi hyi
      have hxi' : x.1 ≠ inftyProscalar X := fun h => hxi (Subtype.ext h)
      have hyi' : y.1 ≠ inftyProscalar X := fun h => hyi (Subtype.ext h)
      have hfxi' : (f x).1 ≠ inftyProscalar Y :=
        fun h => hxi (f.injective ((Subtype.ext h).trans hi.symm))
      have hfyi' : (f y).1 ≠ inftyProscalar Y :=
        fun h => hyi (f.injective ((Subtype.ext h).trans hi.symm))
      have h1_iff : P₁.add x y = P₁.one ↔ y.1 = proportionSubOne x.1 := by
        let := proscalarField hPSX
        let fx : FiniteProscalar X := ⟨x.1, ⟨x.2, hxi'⟩⟩
        let fy : FiniteProscalar X := ⟨y.1, ⟨y.2, hyi'⟩⟩
        have hadd_val : (P₁.add x y).1 = (fx + fy).1 := by
          change ((proscalarEquivProjExt hPSX).symm
            (projExtAdd (proscalarEquivProjExt hPSX x) (proscalarEquivProjExt hPSX y))).1 = _
          simp only [proscalarEquivProjExt, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
            hxi', hyi', ↓reduceDIte, projExtAdd]
          rfl
        constructor
        · intro h
          have hfx_fy : fx + fy = 1 := Subtype.ext (hadd_val.symm.trans (congrArg Subtype.val h))
          have hfy : fy = 1 - fx := eq_sub_of_add_eq' hfx_fy
          rw [proscalarField_one_sub hPSX fx] at hfy
          exact congrArg Subtype.val hfy
        · intro h
          have hfy : fy = 1 - fx := by
            rw [proscalarField_one_sub hPSX fx]; exact Subtype.ext h
          have hfx_fy : fx + fy = 1 := by rw [hfy, add_sub_cancel]
          exact Subtype.ext (hadd_val.trans (congrArg Subtype.val hfx_fy))
      have h2_iff : P₂.add x y = P₂.one ↔ (f y).1 = proportionSubOne (f x).1 := by
        let := proscalarField hPSY
        let fx : FiniteProscalar Y := ⟨(f x).1, ⟨(f x).2, hfxi'⟩⟩
        let fy : FiniteProscalar Y := ⟨(f y).1, ⟨(f y).2, hfyi'⟩⟩
        have hadd_val : (f x + f y).1 = (fx + fy).1 := by
          change ((proscalarEquivProjExt hPSY).symm
            (projExtAdd (proscalarEquivProjExt hPSY (f x))
            (proscalarEquivProjExt hPSY (f y)))).1 = _
          simp only [proscalarEquivProjExt, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
            hfxi', hfyi', ↓reduceDIte, projExtAdd]
          rfl
        have hP2_iff : P₂.add x y = P₂.one ↔ f x + f y = 1 := by
          constructor
          · intro h
            have := congrArg f h
            change f (f.symm (f x + f y)) = f (f.symm 1) at this
            rwa [f.apply_symm_apply, f.apply_symm_apply] at this
          · intro h
            change f.symm (f x + f y) = f.symm 1
            rw [h]
        rw [hP2_iff]
        constructor
        · intro h
          have hfx_fy : fx + fy = 1 := Subtype.ext (hadd_val.symm.trans (congrArg Subtype.val h))
          have hfy : fy = 1 - fx := eq_sub_of_add_eq' hfx_fy
          rw [proscalarField_one_sub hPSY fx] at hfy
          exact congrArg Subtype.val hfy
        · intro h
          have hfy : fy = 1 - fx := by
            rw [proscalarField_one_sub hPSY fx]; exact Subtype.ext h
          have hfx_fy : fx + fy = 1 := by rw [hfy, add_sub_cancel]
          exact Subtype.ext (hadd_val.trans (congrArg Subtype.val hfx_fy))
      rw [h1_iff, h2_iff]
      constructor
      · intro h
        change quadConj e y.1 = proportionSubOne (quadConj e x.1)
        rw [h]; rfl
      · intro h
        have h' : quadConj e.symm (f y).1 = quadConj e.symm (proportionSubOne (f x).1) :=
          congrArg (quadConj e.symm) h
        have hL : quadConj e.symm (f y).1 = y.1 := congrArg Subtype.val (f.symm_apply_apply y)
        have hR : quadConj e.symm (proportionSubOne (f x).1) = proportionSubOne x.1 := by
          have : quadConj e.symm (f x).1 = x.1 := congrArg Subtype.val (f.symm_apply_apply x)
          rw [← this]; rfl
        rw [hL, hR] at h'
        exact h'
    have hadd_eq := procorps_add_unique P₁ P₂ hP0 hP1 hPi hPmul hsub
    intro x y
    have hxy := congrFun (congrFun hadd_eq x) y
    have := congrArg f hxy
    exact f.eq_symm_apply.mp (congrFun (congrFun hadd_eq x) y)
  { toEquiv := f
    map_add' := hadd
    map_mul' := hmul
    map_zero' := h0
    map_one' := h1
    map_infty' := hi }

lemma LinerEquiv.mapProscalarEquiv_apply (hPSX : IsProjectiveSpace X)
    (hPSY : IsProjectiveSpace Y) (e : LinerEquiv X Y) (p : Proscalar X) :
    (e.mapProscalarEquiv hPSX hPSY p).1 = quadConj e p.1 := rfl

/-- Proposition 25.4.7: The group homomorphism `Aut(X) → Aut(Proscalar X)`. -/
noncomputable def proscalarAutHom (hPS : IsProjectiveSpace X) :
    letI := proscalarProfield hPS
    LinerEquiv X X →* ProcorpsAut (Proscalar X) :=
  letI := proscalarProfield hPS
  { toFun := fun A => A.mapProscalarEquiv hPS hPS
    map_one' := ProcorpsEquiv.ext fun p => Subtype.ext (by
      change quadConj (1 : LinerEquiv X X) p.1 = p.1
      rfl)
    map_mul' := fun A B => ProcorpsEquiv.ext fun p => Subtype.ext (by
      change quadConj (A * B) p.1 = quadConj A (quadConj B p.1)
      rfl) }

/-- Proposition 25.4.7: The kernel of `proscalarAutHom` is `Proj_S(X)`. -/
theorem proscalarAutHom_ker (hPS : IsProjectiveSpace X) :
    letI := proscalarProfield hPS
    (proscalarAutHom hPS).ker = projSSubgroup hPS := by
  let := proscalarProfield hPS
  ext A
  simp only [MonoidHom.mem_ker]
  constructor
  · intro hA z v u i hq
    let p : Proscalar X := ⟨proportion z v u i, ⟨z, v, u, i, hq, rfl⟩⟩
    have hp : (proscalarAutHom hPS A p).1 = p.1 := congrArg Subtype.val (DFunLike.congr_fun hA p)
    change quadConj A (proportion z v u i) = proportion z v u i at hp
    rw [quadConj_proportion] at hp
    exact (proportion_eq_proportion_iff hPS (A.isProjQuad_map hq.1) hq.1).mp hp
  · intro hA
    apply ProcorpsEquiv.ext
    intro p
    apply Subtype.ext
    obtain ⟨z, v, u, i, hq, hp⟩ := p.2
    change quadConj A p.1 = p.1
    rw [hp, quadConj_proportion]
    exact (proportion_eq_proportion_iff hPS (A.isProjQuad_map hq.1) hq.1).mpr (hA z v u i hq)

end Projectivities

end Liner
