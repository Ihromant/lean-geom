import LeanGeom.Liner.Ternar.Basic

/-!
# Isomorphisms and Isotopisms of Ternars (Chapter 27, §27.3)

Formalizes isomorphisms and isotopisms of ternars, isomorphisms of based affine planes,
and their correspondence via coordinate planes.

## Main definitions
- `Liner.TernarEquiv` (Def 27.3.1)
- `Liner.BasedAffinePlaneEquiv` (Def 27.3.3)
- `Liner.TernarIsotopism` (Def 27.3.6)

## Main results
- `Liner.TernarPlane.baseTernarEquiv` (Prop 27.3.2)
- `Liner.ternarEquiv_iff_basedAffinePlaneEquiv` (Thm 27.3.4)
- `Liner.basedAffinePlaneEquiv_iff_ternarEquiv` (Cor 27.3.5)
- `Liner.TernarIsotopism.map_zero` (Prop 27.3.8)
- `Liner.TernarIsotopism.toLinerEquiv` (Prop 27.3.9)
- `Liner.TernarIsotopism.ofLinerEquiv` (Prop 27.3.10)
- `Liner.AffineBase.isotopism_of_same_axes` (Prop 27.3.11)
-/

universe u

namespace Liner

/-! ### §27.3. Isomorphisms of ternars and based affine planes -/

/-- Definition 27.3.1: An isomorphism of ternars `(R, T)` and `(R', T')`. -/
structure TernarEquiv {R R' : Type u} (M : Ternar R) (M' : Ternar R') extends R ≃ R' where
  map_T : ∀ x a b : R, toFun (M.T x a b) = M'.T (toFun x) (toFun a) (toFun b)

namespace TernarEquiv

variable {R R' R'' : Type u} {M : Ternar R} {M' : Ternar R'} {M'' : Ternar R''}

instance : CoeFun (TernarEquiv M M') (fun _ => R → R') where
  coe e := e.toEquiv

def refl (M : Ternar R) : TernarEquiv M M where
  toEquiv := Equiv.refl R
  map_T _ _ _ := rfl

def symm (e : TernarEquiv M M') : TernarEquiv M' M where
  toEquiv := e.toEquiv.symm
  map_T x a b := by
    apply e.toEquiv.injective
    change e.toEquiv (e.toEquiv.symm (M'.T x a b)) =
      e.toFun (M.T (e.toEquiv.symm x) (e.toEquiv.symm a) (e.toEquiv.symm b))
    rw [e.toEquiv.apply_symm_apply, e.map_T]
    change M'.T x a b =
      M'.T (e.toEquiv (e.toEquiv.symm x)) (e.toEquiv (e.toEquiv.symm a))
        (e.toEquiv (e.toEquiv.symm b))
    rw [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]

def trans (e₁ : TernarEquiv M M') (e₂ : TernarEquiv M' M'') : TernarEquiv M M'' where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_T x a b := by
    change e₂.toFun (e₁.toFun (M.T x a b)) =
      M''.T (e₂.toFun (e₁.toFun x)) (e₂.toFun (e₁.toFun a)) (e₂.toFun (e₁.toFun b))
    rw [e₁.map_T, e₂.map_T]

/-- A ternar isomorphism preserves `0` and `1` (by Proposition 27.2.2). -/
lemma map_zero_one (e : TernarEquiv M M') :
    e M.zero = M'.zero ∧ e M.one = M'.one := by
  apply M'.zero_one_unique
  · intro x b
    have h := e.map_T (e.toEquiv.symm x) M.zero (e.toEquiv.symm b)
    change e.toEquiv (M.T (e.toEquiv.symm x) M.zero (e.toEquiv.symm b)) =
      M'.T (e.toEquiv (e.toEquiv.symm x)) (e.toEquiv M.zero) (e.toEquiv (e.toEquiv.symm b)) at h
    rw [M.t1_zero_right, e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at h
    exact h.symm
  · intro x
    have h := e.map_T (e.toEquiv.symm x) M.one M.zero
    change e.toEquiv (M.T (e.toEquiv.symm x) M.one M.zero) =
      M'.T (e.toEquiv (e.toEquiv.symm x)) (e.toEquiv M.one) (e.toEquiv M.zero) at h
    rw [M.t1_one_right, e.toEquiv.apply_symm_apply] at h
    exact h.symm

lemma map_zero (e : TernarEquiv M M') : e M.zero = M'.zero :=
  e.map_zero_one.1

lemma map_one (e : TernarEquiv M M') : e M.one = M'.one :=
  e.map_zero_one.2

end TernarEquiv

/-- Definition 27.3.3: An isomorphism of based affine planes `(X, B)` and `(Y, B')`. -/
structure BasedAffinePlaneEquiv {X Y : Type u} [Liner X] [Liner Y]
    (B : AffineBase X) (B' : AffineBase Y) extends LinerEquiv X Y where
  map_u : toFun B.u = B'.u
  map_o : toFun B.o = B'.o
  map_w : toFun B.w = B'.w

namespace BasedAffinePlaneEquiv

variable {X Y Z : Type u} [Liner X] [Liner Y] [Liner Z]
variable {B : AffineBase X} {B' : AffineBase Y} {B'' : AffineBase Z}

def symm (I : BasedAffinePlaneEquiv B B') : BasedAffinePlaneEquiv B' B where
  toLinerEquiv := I.toLinerEquiv.symm
  map_u := by rw [← I.map_u]; exact I.toLinerEquiv.toEquiv.symm_apply_apply B.u
  map_o := by rw [← I.map_o]; exact I.toLinerEquiv.toEquiv.symm_apply_apply B.o
  map_w := by rw [← I.map_w]; exact I.toLinerEquiv.toEquiv.symm_apply_apply B.w

def trans (I₁ : BasedAffinePlaneEquiv B B') (I₂ : BasedAffinePlaneEquiv B' B'') :
    BasedAffinePlaneEquiv B B'' where
  toLinerEquiv :=
    { toEquiv := I₁.toLinerEquiv.toEquiv.trans I₂.toLinerEquiv.toEquiv
      map_L_iff := by
        intro x y z
        change L (I₂.toLinerEquiv (I₁.toLinerEquiv x))
          (I₂.toLinerEquiv (I₁.toLinerEquiv y))
          (I₂.toLinerEquiv (I₁.toLinerEquiv z)) ↔ L x y z
        rw [I₂.toLinerEquiv.map_L_iff, I₁.toLinerEquiv.map_L_iff] }
  map_u := by change I₂.toFun (I₁.toFun B.u) = B''.u; rw [I₁.map_u, I₂.map_u]
  map_o := by change I₂.toFun (I₁.toFun B.o) = B''.o; rw [I₁.map_o, I₂.map_o]
  map_w := by change I₂.toFun (I₁.toFun B.w) = B''.w; rw [I₁.map_w, I₂.map_w]

lemma isFlatFun (I : LinerEquiv X Y) : IsFlatFun I.toEquiv :=
  ((isFlatFun_tfae_of_bijective I.toEquiv.bijective).out 2 1).mp (fun _ _ _ => I.map_L_iff)

lemma isParallel_image (I : LinerEquiv X Y) {A C : Set X} (h : IsParallel A C) :
    IsParallel (I.toEquiv '' A) (I.toEquiv '' C) :=
  (isFlatFun I).isParallel_image h

lemma map_parallelThrough (I : LinerEquiv X Y) (hAP : IsAffinePlane X) (hAP' : IsAffinePlane Y)
    {S : Set X} (hS : IsLine S) (p : X) :
    I.toEquiv '' parallelThrough hAP hS p =
      parallelThrough hAP' ((I.isLine_image_iff S).mpr hS) (I.toEquiv p) := by
  have hspec := parallelThrough_spec hAP hS p
  exact parallelThrough_unique hAP' ((I.isLine_image_iff S).mpr hS)
    ((I.isLine_image_iff _).mpr hspec.1) ⟨p, hspec.2.1, rfl⟩ (isParallel_image I hspec.2.2)

lemma map_diunit (I : BasedAffinePlaneEquiv B B') (hAP : IsAffinePlane X)
    (hAP' : IsAffinePlane Y) :
    I.toLinerEquiv (B.diunit hAP) = B'.diunit hAP' := by
  have hpar := B.isParallelogram_diunit hAP
  have hpar' : IsParallelogram B'.u B'.o B'.w (I.toLinerEquiv (B.diunit hAP)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← I.map_u, ← I.map_o, ← I.map_w,
        ← I.toLinerEquiv.image_line, ← I.toLinerEquiv.image_line]
      exact isParallel_image I.toLinerEquiv hpar.1
    · rw [← I.map_u, ← I.map_o, ← I.map_w,
        ← I.toLinerEquiv.image_line, ← I.toLinerEquiv.image_line]
      intro h
      exact hpar.2.1 ((I.toLinerEquiv.toEquiv.image_eq_iff_eq _ _).mp h)
    · rw [← I.map_o, ← I.map_w, ← I.map_u,
        ← I.toLinerEquiv.image_line, ← I.toLinerEquiv.image_line]
      exact isParallel_image I.toLinerEquiv hpar.2.2.1
    · rw [← I.map_o, ← I.map_w, ← I.map_u,
        ← I.toLinerEquiv.image_line, ← I.toLinerEquiv.image_line]
      intro h
      exact hpar.2.2.2 ((I.toLinerEquiv.toEquiv.image_eq_iff_eq _ _).mp h)
  exact (B'.existsUnique_diunit hAP').unique hpar' (B'.isParallelogram_diunit hAP')

lemma map_diag (I : BasedAffinePlaneEquiv B B') (hAP : IsAffinePlane X)
    (hAP' : IsAffinePlane Y) :
    I.toLinerEquiv.toEquiv '' B.diag hAP = B'.diag hAP' := by
  unfold AffineBase.diag
  change I.toFun '' line B.o (B.diunit hAP) = line B'.o (B'.diunit hAP')
  rw [I.toLinerEquiv.image_line, I.map_o]
  exact congrArg (line B'.o) (I.map_diunit hAP hAP')

/-- An isomorphism of based affine planes induces an isomorphism of their ternars. -/
noncomputable def toTernarEquiv (I : BasedAffinePlaneEquiv B B') (hAP : IsAffinePlane X)
    (hAP' : IsAffinePlane Y) : TernarEquiv (B.toTernar hAP) (B'.toTernar hAP') := by
  let f : B.diag hAP ≃ B'.diag hAP' :=
    { toFun := fun x => ⟨I.toLinerEquiv x.1, by
        rw [← I.map_diag hAP hAP']; exact ⟨x.1, x.2, rfl⟩⟩
      invFun := fun ⟨y, hy⟩ => ⟨I.toLinerEquiv.symm y, by
        rw [← I.map_diag hAP hAP'] at hy
        obtain ⟨x, hx, hxy⟩ := hy
        have hx' : I.toLinerEquiv.symm y = x := by
          rw [← hxy]; exact I.toLinerEquiv.toEquiv.symm_apply_apply x
        rwa [hx']⟩
      left_inv := fun x => Subtype.ext (I.toLinerEquiv.toEquiv.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (I.toLinerEquiv.toEquiv.apply_symm_apply y.1) }
  have hvert : ∀ p : X, I.toLinerEquiv.toEquiv '' B.vertLine hAP p =
      B'.vertLine hAP' (I.toLinerEquiv p) := by
    intro p
    unfold AffineBase.vertLine
    have h1 := map_parallelThrough I.toLinerEquiv hAP hAP' B.isLine_vertAxis p
    have h2 : I.toLinerEquiv.toEquiv '' line B.o B.w = line B'.o B'.w := by
      change I.toFun '' line B.o B.w = line B'.o B'.w
      rw [I.toLinerEquiv.image_line, I.map_o, I.map_w]
    rw [h1]
    exact parallelThrough_unique hAP' B'.isLine_vertAxis
      (parallelThrough_spec hAP' _ _).1 (parallelThrough_spec hAP' _ _).2.1
      (h2 ▸ (parallelThrough_spec hAP' _ _).2.2)
  have hhoriz : ∀ p : X, I.toLinerEquiv.toEquiv '' B.horizLine hAP p =
      B'.horizLine hAP' (I.toLinerEquiv p) := by
    intro p
    unfold AffineBase.horizLine
    have h1 := map_parallelThrough I.toLinerEquiv hAP hAP' B.isLine_horizAxis p
    have h2 : I.toLinerEquiv.toEquiv '' line B.o B.u = line B'.o B'.u := by
      change I.toFun '' line B.o B.u = line B'.o B'.u
      rw [I.toLinerEquiv.image_line, I.map_o, I.map_u]
    rw [h1]
    exact parallelThrough_unique hAP' B'.isLine_horizAxis
      (parallelThrough_spec hAP' _ _).1 (parallelThrough_spec hAP' _ _).2.1
      (h2 ▸ (parallelThrough_spec hAP' _ _).2.2)
  have hcoordX : ∀ p : X, B'.coordX hAP' (I.toLinerEquiv p) = f (B.coordX hAP p) := by
    intro p
    rw [B'.coordX_eq_iff, ← hvert p]
    exact ⟨(B.coordX hAP p).1, B.coordX_mem_vertLine hAP p, rfl⟩
  have hcoordY : ∀ p : X, B'.coordY hAP' (I.toLinerEquiv p) = f (B.coordY hAP p) := by
    intro p
    rw [B'.coordY_eq_iff, ← hhoriz p]
    exact ⟨(B.coordY hAP p).1, B.coordY_mem_horizLine hAP p, rfl⟩
  have hfromCoord : ∀ x y : B.diag hAP,
      I.toLinerEquiv ((B.coordChart hAP).symm (x, y)) =
        (B'.coordChart hAP').symm (f x, f y) := by
    intro x y
    apply (B'.coordChart hAP').injective
    rw [(B'.coordChart hAP').apply_symm_apply]
    have h1 : B.coordX hAP ((B.coordChart hAP).symm (x, y)) = x :=
      (Prod.mk.inj ((B.coordChart hAP).apply_symm_apply (x, y))).1
    have h2 : B.coordY hAP ((B.coordChart hAP).symm (x, y)) = y :=
      (Prod.mk.inj ((B.coordChart hAP).apply_symm_apply (x, y))).2
    exact Prod.ext ((hcoordX _).trans (congrArg f h1)) ((hcoordY _).trans (congrArg f h2))
  have hf_o : f (B.oDiag hAP) = B'.oDiag hAP' := Subtype.ext I.map_o
  have hf_e : f (B.eDiag hAP) = B'.eDiag hAP' := Subtype.ext (I.map_diunit hAP hAP')
  have hslope : ∀ a : B.diag hAP,
      I.toLinerEquiv.toEquiv '' B.slopeLine hAP a = B'.slopeLine hAP' (f a) := by
    intro a
    unfold AffineBase.slopeLine
    change I.toFun '' line B.o ((B.coordChart hAP).symm (B.eDiag hAP, a)) = _
    rw [I.toLinerEquiv.image_line, I.map_o]
    exact congrArg (line B'.o) (by rw [← hf_e]; exact hfromCoord (B.eDiag hAP) a)
  have haff : ∀ a b : B.diag hAP,
      I.toLinerEquiv.toEquiv '' B.affineLine hAP a b = B'.affineLine hAP' (f a) (f b) := by
    intro a b
    unfold AffineBase.affineLine
    have h1 := map_parallelThrough I.toLinerEquiv hAP hAP' (B.isLine_slopeLine hAP a)
      ((B.coordChart hAP).symm (B.oDiag hAP, b))
    have hpt : I.toLinerEquiv.toEquiv ((B.coordChart hAP).symm (B.oDiag hAP, b)) =
        (B'.coordChart hAP').symm (B'.oDiag hAP', f b) :=
      (hfromCoord (B.oDiag hAP) b).trans (by rw [hf_o])
    rw [h1, hpt]
    exact parallelThrough_unique hAP' (B'.isLine_slopeLine hAP' (f a))
      (parallelThrough_spec hAP' _ _).1 (parallelThrough_spec hAP' _ _).2.1
      ((hslope a) ▸ (parallelThrough_spec hAP' _ _).2.2)
  refine ⟨f, ?_⟩
  intro x a b
  apply (B'.fromCoord_mem_affineLine_iff hAP' (f x) (f a) (f b)
    (f (B.baseTernarOp hAP x a b))).mp
  rw [← hfromCoord, ← haff]
  exact ⟨(B.coordChart hAP).symm (x, B.baseTernarOp hAP x a b),
    (B.fromCoord_mem_affineLine_iff hAP x a b _).mpr rfl, rfl⟩

end BasedAffinePlaneEquiv

namespace TernarPlane

variable {R : Type u} (M : Ternar R)

/-- The canonical affine base `((1, 0), (0, 0), (0, 1))` of `TernarPlane M`. -/
def canonBase (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) : AffineBase (TernarPlane M) where
  u := canonU M
  o := canonO M
  w := canonW M
  isTriangle := (ternarPlane_isAffinePlane M h3).2

lemma canonBase_diunit (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) :
    (canonBase M h3).diunit (ternarPlane_isAffinePlane M h3).1 =
    ((M.one, M.one) : TernarPlane M) := by
  have hAP := (ternarPlane_isAffinePlane M h3).1
  symm
  apply ((canonBase M h3).existsUnique_diunit hAP).unique _
    ((canonBase M h3).isParallelogram_diunit hAP)
  have h1 : line (X := TernarPlane M) (canonU M) (canonO M) = nonVertLine M M.zero M.zero := by
    rw [line_comm]
    have hO : canonO M = (M.zero, M.T M.zero M.zero M.zero) :=
      Prod.ext rfl (M.t1_zero_right M.zero M.zero).symm
    have hU : canonU M = (M.one, M.T M.one M.zero M.zero) :=
      Prod.ext rfl (M.t1_zero_right M.one M.zero).symm
    rw [hO, hU]
    exact line_eq_nonVertLine M M.zero_ne_one
  have h2 : line (X := TernarPlane M) (canonW M) (M.one, M.one) = nonVertLine M M.zero M.one := by
    have hW : canonW M = (M.zero, M.T M.zero M.zero M.one) :=
      Prod.ext rfl (M.t1_zero_right M.zero M.one).symm
    have hE : ((M.one, M.one) : TernarPlane M) = (M.one, M.T M.one M.zero M.one) :=
      Prod.ext rfl (M.t1_zero_right M.one M.one).symm
    rw [hW, hE]
    exact line_eq_nonVertLine M M.zero_ne_one
  have h3' : line (X := TernarPlane M) (canonO M) (canonW M) = vertLine M M.zero :=
    line_eq_vertLine M M.zero_ne_one
  have h4 : line (X := TernarPlane M) (canonU M) (M.one, M.one) = vertLine M M.one :=
    line_eq_vertLine M M.zero_ne_one
  have hdisj1 : nonVertLine M M.zero M.zero ∩ nonVertLine M M.zero M.one = ∅ := by
    ext p
    simp only [Set.mem_inter_iff, nonVertLine, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨hp1, hp2⟩
    rw [M.t1_zero_right] at hp1 hp2
    exact M.zero_ne_one (hp1.symm.trans hp2)
  have hdisj2 : vertLine M M.zero ∩ vertLine M M.one = ∅ := by
    ext p
    simp only [Set.mem_inter_iff, vertLine, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hp1, hp2⟩
    exact M.zero_ne_one (hp1.symm.trans hp2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change IsParallel (line (X := TernarPlane M) (canonU M) (canonO M))
      (line (X := TernarPlane M) (canonW M) (M.one, M.one))
    rw [h1, h2, hAP.isParallel_iff (isLine_nonVertLine M _ _) (isLine_nonVertLine M _ _)]
    exact Or.inr hdisj1
  · change line (X := TernarPlane M) (canonU M) (canonO M) ≠
      line (X := TernarPlane M) (canonW M) (M.one, M.one)
    rw [h1, h2]
    intro heq
    have hmem : canonO M ∈ nonVertLine M M.zero M.zero := (M.t1_zero_right _ _).symm
    exact not_mem_of_inter_eq_empty hdisj1 hmem (heq ▸ hmem)
  · change IsParallel (line (X := TernarPlane M) (canonO M) (canonW M))
      (line (X := TernarPlane M) (canonU M) (M.one, M.one))
    rw [h3', h4, hAP.isParallel_iff (isLine_vertLine M _) (isLine_vertLine M _)]
    exact Or.inr hdisj2
  · change line (X := TernarPlane M) (canonO M) (canonW M) ≠
      line (X := TernarPlane M) (canonU M) (M.one, M.one)
    rw [h3', h4]
    intro heq
    have hmem : canonO M ∈ vertLine M M.zero := rfl
    exact not_mem_of_inter_eq_empty hdisj2 hmem (heq ▸ hmem)

lemma canonBase_diag (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) :
    (canonBase M h3).diag (ternarPlane_isAffinePlane M h3).1 = nonVertLine M M.one M.zero := by
  unfold AffineBase.diag
  rw [canonBase_diunit M h3]
  have hO : (canonBase M h3).o = (M.zero, M.T M.zero M.one M.zero) :=
    Prod.ext rfl (M.t1_one_right M.zero).symm
  have hE : ((M.one, M.one) : TernarPlane M) = (M.one, M.T M.one M.one M.zero) :=
    Prod.ext rfl (M.t1_one_right M.one).symm
  rw [hO, hE]
  exact line_eq_nonVertLine M M.zero_ne_one

/-- Proposition 27.3.2: The ternar of `TernarPlane M` with its canonical base is isomorphic to `M`
via `x ↦ (x, x)`. -/
noncomputable def baseTernarEquiv (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) :
    TernarEquiv M ((canonBase M h3).toTernar (ternarPlane_isAffinePlane M h3).1) := by
  set hAP := (ternarPlane_isAffinePlane M h3).1
  set B := canonBase M h3
  have hdiag : B.diag hAP = nonVertLine M M.one M.zero := canonBase_diag M h3
  let F : R ≃ B.diag hAP :=
    { toFun := fun x => ⟨(x, x), by
        rw [hdiag]; exact (M.t1_one_right x).symm⟩
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := fun p => by
        apply Subtype.ext
        have hp : p.1 ∈ nonVertLine M M.one M.zero := hdiag ▸ p.2
        have hpy : p.1.2 = p.1.1 := hp.trans (M.t1_one_right p.1.1)
        exact Prod.ext rfl hpy.symm }
  have hvert : ∀ p : TernarPlane M, B.vertLine hAP p = vertLine M p.1 := by
    intro p
    symm
    apply parallelThrough_unique hAP B.isLine_vertAxis (isLine_vertLine M p.1) rfl
    have hvw : line B.o B.w = vertLine M M.zero := line_eq_vertLine M M.zero_ne_one
    rw [hvw, hAP.isParallel_iff (isLine_vertLine M _) (isLine_vertLine M _)]
    by_cases hp : p.1 = M.zero
    · exact Or.inl (by rw [hp])
    · right
      ext q
      simp only [Set.mem_inter_iff, vertLine, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      exact hp (h1.symm.trans h2)
  have hhoriz : ∀ p : TernarPlane M, B.horizLine hAP p = nonVertLine M M.zero p.2 := by
    intro p
    symm
    apply parallelThrough_unique hAP B.isLine_horizAxis (isLine_nonVertLine M M.zero p.2)
      (M.t1_zero_right p.1 p.2).symm
    have hhu : line B.o B.u = nonVertLine M M.zero M.zero := by
      have hO : B.o = (M.zero, M.T M.zero M.zero M.zero) :=
        Prod.ext rfl (M.t1_zero_right M.zero M.zero).symm
      have hU : B.u = (M.one, M.T M.one M.zero M.zero) :=
        Prod.ext rfl (M.t1_zero_right M.one M.zero).symm
      rw [hO, hU]
      exact line_eq_nonVertLine M M.zero_ne_one
    rw [hhu, hAP.isParallel_iff (isLine_nonVertLine M _ _) (isLine_nonVertLine M _ _)]
    by_cases hp : p.2 = M.zero
    · exact Or.inl (by rw [hp])
    · right
      ext q
      simp only [Set.mem_inter_iff, nonVertLine, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      rw [M.t1_zero_right] at h1 h2
      exact hp (h1.symm.trans h2)
  have hcoord : ∀ x y : R, (B.coordChart hAP).symm (F x, F y) = ((x, y) : TernarPlane M) := by
    intro x y
    let p : TernarPlane M := (x, y)
    apply (B.coordChart hAP).injective
    rw [(B.coordChart hAP).apply_symm_apply]
    apply Prod.ext
    · symm
      exact (B.coordX_eq_iff hAP p (F x)).mpr (by rw [hvert p]; rfl)
    · symm
      exact (B.coordY_eq_iff hAP p (F y)).mpr (by rw [hhoriz p]; exact (M.t1_zero_right y y).symm)
  have hF0 : F M.zero = B.oDiag hAP := rfl
  have hF1 : F M.one = B.eDiag hAP := Subtype.ext (canonBase_diunit M h3).symm
  have hslope : ∀ a : R, B.slopeLine hAP (F a) = nonVertLine M a M.zero := by
    intro a
    unfold AffineBase.slopeLine
    rw [← hF1, hcoord]
    have hO : B.o = (M.zero, M.T M.zero a M.zero) :=
      Prod.ext rfl (M.t1_zero_left a M.zero).symm
    have hA : ((M.one, a) : TernarPlane M) = (M.one, M.T M.one a M.zero) :=
      Prod.ext rfl (M.t1_one_left a).symm
    rw [hO, hA]
    exact line_eq_nonVertLine M M.zero_ne_one
  have haff : ∀ a b : R, B.affineLine hAP (F a) (F b) = nonVertLine M a b := by
    intro a b
    symm
    unfold AffineBase.affineLine
    rw [← hF0, hcoord]
    apply parallelThrough_unique hAP (B.isLine_slopeLine hAP (F a))
      (isLine_nonVertLine M a b) (M.t1_zero_left a b).symm
    rw [hslope a, hAP.isParallel_iff (isLine_nonVertLine M _ _) (isLine_nonVertLine M _ _)]
    by_cases hb : b = M.zero
    · exact Or.inl (by rw [hb])
    · right
      ext q
      simp only [Set.mem_inter_iff, nonVertLine, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      exact hb ((M.t2 a q.1 q.2).unique h1.symm h2.symm)
  refine ⟨F, ?_⟩
  intro x a b
  apply (B.fromCoord_mem_affineLine_iff hAP (F x) (F a) (F b) (F (M.T x a b))).mp
  rw [hcoord, haff]
  rfl

end TernarPlane

/-- Forward direction of Theorem 27.3.4: isomorphic ternars have isomorphic coordinate planes. -/
def TernarEquiv.toBasedAffinePlaneEquiv {R₁ R₂ : Type u} {M₁ : Ternar R₁} {M₂ : Ternar R₂}
    (h3₁ : ∃ c : R₁, c ≠ M₁.zero ∧ c ≠ M₁.one)
    (h3₂ : ∃ c : R₂, c ≠ M₂.zero ∧ c ≠ M₂.one)
    (F : TernarEquiv M₁ M₂) :
    BasedAffinePlaneEquiv (TernarPlane.canonBase M₁ h3₁) (TernarPlane.canonBase M₂ h3₂) := by
  let e : TernarPlane M₁ ≃ TernarPlane M₂ := Equiv.prodCongr F.toEquiv F.toEquiv
  have hlines : ∀ S : Set (TernarPlane M₁), IsLine S → IsLine (e '' S) := by
    intro S hS
    rw [TernarPlane.isLine_iff] at hS ⊢
    rcases hS with ⟨c, rfl⟩ | ⟨a, b, rfl⟩
    · left
      refine ⟨F c, ?_⟩
      ext p
      simp only [Set.mem_image, TernarPlane.vertLine, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact congrArg F hq
      · intro hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        apply F.toEquiv.injective
        change F (F.toEquiv.symm p.1) = F c
        rw [F.toEquiv.apply_symm_apply]
        exact hp
    · right
      refine ⟨F a, F b, ?_⟩
      ext p
      simp only [Set.mem_image, TernarPlane.nonVertLine, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact (congrArg F hq).trans (F.map_T q.1 a b)
      · intro hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        apply F.toEquiv.injective
        calc F.toEquiv (F.toEquiv.symm p.2)
            = p.2 := F.toEquiv.apply_symm_apply p.2
          _ = M₂.T p.1 (F a) (F b) := hp
          _ = M₂.T (F.toEquiv (F.toEquiv.symm p.1)) (F a) (F b) := by
              rw [F.toEquiv.apply_symm_apply]
          _ = F.toFun (M₁.T (F.toEquiv.symm p.1) a b) := (F.map_T _ a b).symm
  have hmap := ((isFlatFun_tfae_of_bijective e.bijective).out 3 2).mp hlines
  exact
    { toLinerEquiv := { e with map_L_iff := hmap _ _ _ }
      map_u := Prod.ext F.map_one F.map_zero
      map_o := Prod.ext F.map_zero F.map_zero
      map_w := Prod.ext F.map_zero F.map_one }

/-- Theorem 27.3.4: Two ternars (with at least 3 elements) are isomorphic iff their coordinate
planes are isomorphic as based affine planes. -/
theorem ternarEquiv_iff_basedAffinePlaneEquiv {R₁ R₂ : Type u} {M₁ : Ternar R₁} {M₂ : Ternar R₂}
    (h3₁ : ∃ c : R₁, c ≠ M₁.zero ∧ c ≠ M₁.one)
    (h3₂ : ∃ c : R₂, c ≠ M₂.zero ∧ c ≠ M₂.one) :
    Nonempty (TernarEquiv M₁ M₂) ↔
      Nonempty (BasedAffinePlaneEquiv
        (TernarPlane.canonBase M₁ h3₁) (TernarPlane.canonBase M₂ h3₂)) := by
  constructor
  · rintro ⟨F⟩
    exact ⟨F.toBasedAffinePlaneEquiv h3₁ h3₂⟩
  · rintro ⟨I⟩
    have h1 := TernarPlane.baseTernarEquiv M₁ h3₁
    have h2 := I.toTernarEquiv (TernarPlane.ternarPlane_isAffinePlane M₁ h3₁).1
      (TernarPlane.ternarPlane_isAffinePlane M₂ h3₂).1
    have h3 := (TernarPlane.baseTernarEquiv M₂ h3₂).symm
    exact ⟨(h1.trans h2).trans h3⟩

/-- Corollary 27.3.5: Two based affine planes are isomorphic iff their ternars are isomorphic. -/
theorem basedAffinePlaneEquiv_iff_ternarEquiv {X Y : Type u} [Liner X] [Liner Y]
    (hAP₁ : IsAffinePlane X) (hAP₂ : IsAffinePlane Y)
    (B₁ : AffineBase X) (B₂ : AffineBase Y) :
    Nonempty (BasedAffinePlaneEquiv B₁ B₂) ↔
      Nonempty (TernarEquiv (B₁.toTernar hAP₁) (B₂.toTernar hAP₂)) := by
  constructor
  · rintro ⟨I⟩
    exact ⟨I.toTernarEquiv hAP₁ hAP₂⟩
  · rintro ⟨F⟩
    have h3₁ : ∃ c : B₁.diag hAP₁, c ≠ (B₁.toTernar hAP₁).zero ∧ c ≠ (B₁.toTernar hAP₁).one := by
      obtain ⟨c, hc, hco, hce⟩ := hAP₁.isLong_three.exists_third_point (B₁.o_ne_diunit hAP₁)
      exact ⟨⟨c, hc⟩, fun h => hco (congrArg Subtype.val h),
        fun h => hce (congrArg Subtype.val h)⟩
    have h3₂ : ∃ c : B₂.diag hAP₂, c ≠ (B₂.toTernar hAP₂).zero ∧ c ≠ (B₂.toTernar hAP₂).one := by
      obtain ⟨c, hc, hco, hce⟩ := hAP₂.isLong_three.exists_third_point (B₂.o_ne_diunit hAP₂)
      exact ⟨⟨c, hc⟩, fun h => hco (congrArg Subtype.val h),
        fun h => hce (congrArg Subtype.val h)⟩
    let I₁ : BasedAffinePlaneEquiv B₁ (TernarPlane.canonBase (B₁.toTernar hAP₁) h3₁) :=
      { toLinerEquiv := B₁.coordChartEquiv hAP₁
        map_u := B₁.coordChart_u hAP₁
        map_o := B₁.coordChart_o hAP₁
        map_w := B₁.coordChart_w hAP₁ }
    let I₂ : BasedAffinePlaneEquiv B₂ (TernarPlane.canonBase (B₂.toTernar hAP₂) h3₂) :=
      { toLinerEquiv := B₂.coordChartEquiv hAP₂
        map_u := B₂.coordChart_u hAP₂
        map_o := B₂.coordChart_o hAP₂
        map_w := B₂.coordChart_w hAP₂ }
    exact ⟨(I₁.trans (F.toBasedAffinePlaneEquiv h3₁ h3₂)).trans I₂.symm⟩

/-! ### Isotopisms of ternars -/

/-- Definition 27.3.6: An isotopism `(F, G, H)` of ternars `M` and `M'`. -/
structure TernarIsotopism {R R' : Type u} (M : Ternar R) (M' : Ternar R') where
  F : R ≃ R'
  G : R ≃ R'
  H : R ≃ R'
  map_T : ∀ x a b : R, H (M.T x a b) = M'.T (F x) (G a) (H b)

namespace TernarIsotopism

variable {R R' : Type u} {M : Ternar R} {M' : Ternar R'}

/-- Proposition 27.3.8: If `(F, G, H)` is an isotopism of ternars, then `F 0 = 0` and `G 0 = 0`. -/
theorem map_zero (iso : TernarIsotopism M M') :
    iso.F M.zero = M'.zero ∧ iso.G M.zero = M'.zero := by
  have hG01 : iso.G M.zero ≠ iso.G M.one := fun h => M.zero_ne_one (iso.G.injective h)
  have hF0 : iso.F M.zero = M'.zero := by
    have huniq := M'.t3 (iso.G M.zero) (iso.H M.zero) (iso.G M.one) (iso.H M.zero) hG01
    have h1 : M'.T (iso.F M.zero) (iso.G M.zero) (iso.H M.zero) =
        M'.T (iso.F M.zero) (iso.G M.one) (iso.H M.zero) := by
      rw [← iso.map_T, ← iso.map_T, M.t1_zero_left, M.t1_zero_left]
    have h2 : M'.T M'.zero (iso.G M.zero) (iso.H M.zero) =
        M'.T M'.zero (iso.G M.one) (iso.H M.zero) := by
      rw [M'.t1_zero_left, M'.t1_zero_left]
    exact huniq.unique h1 h2
  refine ⟨hF0, ?_⟩
  by_contra hG0
  have hF01 : iso.F M.zero ≠ iso.F M.one := fun h => M.zero_ne_one (iso.F.injective h)
  have huniq := M'.t3 (iso.G M.zero) (iso.H M.zero) M'.zero (iso.H M.zero) hG0
  have h1 : M'.T (iso.F M.zero) (iso.G M.zero) (iso.H M.zero) =
      M'.T (iso.F M.zero) M'.zero (iso.H M.zero) := by
    rw [← iso.map_T, M.t1_zero_right, M'.t1_zero_right]
  have h2 : M'.T (iso.F M.one) (iso.G M.zero) (iso.H M.zero) =
      M'.T (iso.F M.one) M'.zero (iso.H M.zero) := by
    rw [← iso.map_T, M.t1_zero_right, M'.t1_zero_right]
  exact hF01 (huniq.unique h1 h2)

/-- Proposition 27.3.9: An isotopism `(F, G, H)` induces an isomorphism `(x, y) ↦ (F x, H y)`
of coordinate planes. -/
def toLinerEquiv (iso : TernarIsotopism M M') :
    LinerEquiv (TernarPlane M) (TernarPlane M') := by
  let e : TernarPlane M ≃ TernarPlane M' := Equiv.prodCongr iso.F iso.H
  have hlines : ∀ S : Set (TernarPlane M), IsLine S → IsLine (e '' S) := by
    intro S hS
    rw [TernarPlane.isLine_iff] at hS ⊢
    rcases hS with ⟨c, rfl⟩ | ⟨a, b, rfl⟩
    · left
      refine ⟨iso.F c, ?_⟩
      ext p
      simp only [Set.mem_image, TernarPlane.vertLine, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact congrArg iso.F hq
      · intro hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        apply iso.F.injective
        change iso.F (iso.F.symm p.1) = iso.F c
        rw [iso.F.apply_symm_apply]
        exact hp
    · right
      refine ⟨iso.G a, iso.H b, ?_⟩
      ext p
      simp only [Set.mem_image, TernarPlane.nonVertLine, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨q, hq, rfl⟩
        change iso.H q.2 = M'.T (iso.F q.1) (iso.G a) (iso.H b)
        rw [hq, iso.map_T]
      · intro hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        apply iso.H.injective
        change iso.H (iso.H.symm p.2) = iso.H (M.T (iso.F.symm p.1) a b)
        rw [iso.H.apply_symm_apply, iso.map_T, iso.F.apply_symm_apply]
        exact hp
  have hmap := ((isFlatFun_tfae_of_bijective e.bijective).out 3 2).mp hlines
  exact { e with map_L_iff := hmap _ _ _ }

/-- Proposition 27.3.10: If `F 0 = 0` and `(x, y) ↦ (F x, H y)` is a liner isomorphism of
coordinate planes, there exists a unique bijection `G` such that `(F, G, H)` is an isotopism. -/
theorem ofLinerEquiv (F H : R ≃ R') (hF0 : F M.zero = M'.zero)
    (Ψ : LinerEquiv (TernarPlane M) (TernarPlane M'))
    (hΨ : ∀ p : TernarPlane M, Ψ p = (F p.1, H p.2)) :
    ∃! G : R ≃ R', ∀ x a b : R, H (M.T x a b) = M'.T (F x) (G a) (H b) := by
  have himg_nonVert : ∀ a b : R, ∃ a' b' : R',
      Ψ.toEquiv '' TernarPlane.nonVertLine M a b = TernarPlane.nonVertLine M' a' b' := by
    intro a b
    have hL : IsLine (Ψ.toEquiv '' TernarPlane.nonVertLine M a b) :=
      (Ψ.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M a b)
    rw [TernarPlane.isLine_iff] at hL
    rcases hL with ⟨c, hc⟩ | ⟨a', b', hab'⟩
    · exfalso
      let p0 : TernarPlane M := (M.zero, M.T M.zero a b)
      let p1 : TernarPlane M := (M.one, M.T M.one a b)
      have h0 : Ψ p0 ∈ TernarPlane.vertLine M' c := hc ▸ ⟨p0, rfl, rfl⟩
      have h1 : Ψ p1 ∈ TernarPlane.vertLine M' c := hc ▸ ⟨p1, rfl, rfl⟩
      rw [hΨ p0] at h0
      rw [hΨ p1] at h1
      exact M.zero_ne_one (F.injective (h0.trans h1.symm))
    · exact ⟨a', b', hab'⟩
  have hslope_eq : ∀ a b a₁ b₁ a₂ b₂,
      Ψ.toEquiv '' TernarPlane.nonVertLine M a b = TernarPlane.nonVertLine M' a₁ b₁ →
      Ψ.toEquiv '' TernarPlane.nonVertLine M a M.zero = TernarPlane.nonVertLine M' a₂ b₂ →
      a₁ = a₂ := by
    intro a b a₁ b₁ a₂ b₂ h1 h2
    by_cases hb : b = M.zero
    · subst hb
      have heq : TernarPlane.nonVertLine M' a₁ b₁ = TernarPlane.nonVertLine M' a₂ b₂ :=
        h1.symm.trans h2
      have h0 : M'.T M'.zero a₁ b₁ = M'.T M'.zero a₂ b₂ := by
        have hm : ((M'.zero, M'.T M'.zero a₁ b₁) : TernarPlane M') ∈
            TernarPlane.nonVertLine M' a₂ b₂ := heq ▸ rfl
        exact hm
      have h1' : M'.T M'.one a₁ b₁ = M'.T M'.one a₂ b₂ := by
        have hm : ((M'.one, M'.T M'.one a₁ b₁) : TernarPlane M') ∈
            TernarPlane.nonVertLine M' a₂ b₂ := heq ▸ rfl
        exact hm
      by_contra hne
      exact M'.zero_ne_one ((M'.t3 a₁ b₁ a₂ b₂ hne).unique h0 h1')
    · by_contra hne
      obtain ⟨x', hx', _⟩ := M'.t3 a₁ b₁ a₂ b₂ hne
      have hm1 : ((x', M'.T x' a₁ b₁) : TernarPlane M') ∈
          Ψ.toEquiv '' TernarPlane.nonVertLine M a b := h1.symm ▸ rfl
      have hm2 : ((x', M'.T x' a₁ b₁) : TernarPlane M') ∈
          Ψ.toEquiv '' TernarPlane.nonVertLine M a M.zero := h2.symm ▸ hx'
      obtain ⟨p₁, hp₁, hp₁eq⟩ := hm1
      obtain ⟨p₂, hp₂, hp₂eq⟩ := hm2
      have hp : p₁ = p₂ := Ψ.injective (hp₁eq.trans hp₂eq.symm)
      subst hp
      exact hb ((M.t2 a p₁.1 p₁.2).unique hp₁.symm hp₂.symm)
  let gFun : R → R' := fun a => Classical.choose (himg_nonVert a M.zero)
  have hg_spec : ∀ a : R, ∃ b' : R',
      Ψ.toEquiv '' TernarPlane.nonVertLine M a M.zero = TernarPlane.nonVertLine M' (gFun a) b' :=
    fun a => Classical.choose_spec (himg_nonVert a M.zero)
  have hg_eq : ∀ x a b : R, H (M.T x a b) = M'.T (F x) (gFun a) (H b) := by
    intro x a b
    obtain ⟨a', b', h1⟩ := himg_nonVert a b
    obtain ⟨b₂, h2⟩ := hg_spec a
    have ha' : a' = gFun a := hslope_eq a b a' b' (gFun a) b₂ h1 h2
    subst ha'
    have hall : ∀ t : R, H (M.T t a b) = M'.T (F t) (gFun a) b' := by
      intro t
      let pt : TernarPlane M := (t, M.T t a b)
      have hm : Ψ pt ∈ TernarPlane.nonVertLine M' (gFun a) b' :=
        h1 ▸ ⟨pt, rfl, rfl⟩
      rw [hΨ pt] at hm
      exact hm
    have hb' : H b = b' := by
      have h0 := hall M.zero
      rw [M.t1_zero_left, hF0, M'.t1_zero_left] at h0
      exact h0
    rw [hb']
    exact hall x
  have hg_inj : Function.Injective gFun := by
    intro a₁ a₂ heq
    by_contra hne
    have h1 := hg_eq M.one a₁ M.zero
    have h2 := hg_eq M.one a₂ M.zero
    rw [M.t1_one_left, heq] at h1
    rw [M.t1_one_left] at h2
    exact hne (H.injective (h1.trans h2.symm))
  have hg_surj : Function.Surjective gFun := by
    intro a'
    have hL : IsLine (Ψ.symm.toEquiv '' TernarPlane.nonVertLine M' a' M'.zero) :=
      (Ψ.symm.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M' a' M'.zero)
    rw [TernarPlane.isLine_iff] at hL
    rcases hL with ⟨c, hc⟩ | ⟨a, b, hab⟩
    · exfalso
      have h0 : Ψ.symm (M'.zero, M'.T M'.zero a' M'.zero) ∈ TernarPlane.vertLine M c :=
        hc ▸ ⟨(M'.zero, M'.T M'.zero a' M'.zero), rfl, rfl⟩
      have h1 : Ψ.symm (M'.one, M'.T M'.one a' M'.zero) ∈ TernarPlane.vertLine M c :=
        hc ▸ ⟨(M'.one, M'.T M'.one a' M'.zero), rfl, rfl⟩
      have h0' : F (Ψ.symm (M'.zero, M'.T M'.zero a' M'.zero)).1 = M'.zero :=
        congrArg Prod.fst
          ((hΨ _).symm.trans (Ψ.toEquiv.apply_symm_apply
          ((M'.zero, M'.T M'.zero a' M'.zero) : TernarPlane M')))
      have h1' : F (Ψ.symm (M'.one, M'.T M'.one a' M'.zero)).1 = M'.one :=
        congrArg Prod.fst
          ((hΨ _).symm.trans (Ψ.toEquiv.apply_symm_apply
          ((M'.one, M'.T M'.one a' M'.zero) : TernarPlane M')))
      rw [h0] at h0'
      rw [h1] at h1'
      exact M'.zero_ne_one (h0'.symm.trans h1')
    · refine ⟨a, ?_⟩
      have h1 : Ψ.toEquiv '' TernarPlane.nonVertLine M a b =
          TernarPlane.nonVertLine M' a' M'.zero := by
        rw [← hab]
        exact Ψ.image_symm_image _
      obtain ⟨b₂, h2⟩ := hg_spec a
      exact (hslope_eq a b a' M'.zero (gFun a) b₂ h1 h2).symm
  let G : R ≃ R' := Equiv.ofBijective gFun ⟨hg_inj, hg_surj⟩
  refine ⟨G, hg_eq, ?_⟩
  intro G' hG'
  ext a
  have h1 := hG' M.one a M.zero
  have h2 := hg_eq M.one a M.zero
  have heq : M'.T (F M.one) (G' a) (H M.zero) = M'.T (F M.one) (G a) (H M.zero) :=
    h1.symm.trans h2
  have h0 : M'.T M'.zero (G' a) (H M.zero) = M'.T M'.zero (G a) (H M.zero) := by
    rw [M'.t1_zero_left, M'.t1_zero_left]
  have hF1 : F M.one ≠ M'.zero := by
    rw [← hF0]
    exact fun h => M.zero_ne_one (F.injective h).symm
  have huniq := M'.t4 (F M.one) (M'.T (F M.one) (G a) (H M.zero)) M'.zero (H M.zero) hF1
  have hp : (G' a, H M.zero) = (G a, H M.zero) :=
    huniq.unique ⟨heq, M'.t1_zero_left _ _⟩ ⟨rfl, M'.t1_zero_left _ _⟩
  exact (Prod.mk.inj hp).1

end TernarIsotopism

/-! ### Proposition 27.3.11 -/

/-- Proposition 27.3.11: Two affine bases in an affine plane with the same horizontal and
vertical axes have isotopic ternars. -/
theorem AffineBase.isotopism_of_same_axes {X : Type u} [Liner X] (hAP : IsAffinePlane X)
    (B B' : AffineBase X)
    (hH : line B.o B.u = line B'.o B'.u) (hV : line B.o B.w = line B'.o B'.w) :
    Nonempty (TernarIsotopism (B.toTernar hAP) (B'.toTernar hAP)) := by
  have ho : B.o = B'.o := by
    have h1 : B.o ∈ line B'.o B'.u ∩ line B'.o B'.w :=
      ⟨hH ▸ refl_left B.o B.u, hV ▸ refl_left B.o B.w⟩
    have h2 : B'.o ∈ line B'.o B'.u ∩ line B'.o B'.w :=
      ⟨refl_left B'.o B'.u, refl_left B'.o B'.w⟩
    exact (hAP.existsUnique_inter_of_not_isParallel B'.isLine_horizAxis B'.isLine_vertAxis
      B'.not_isParallel_horizAxis_vertAxis).unique h1 h2
  have hvert : ∀ p : X, B.vertLine hAP p = B'.vertLine hAP p := fun p => by
    unfold AffineBase.vertLine
    exact parallelThrough_unique hAP B'.isLine_vertAxis
      (B.vertLine_spec hAP p).1 (B.vertLine_spec hAP p).2.1
      (hV ▸ (B.vertLine_spec hAP p).2.2)
  have hhoriz : ∀ p : X, B.horizLine hAP p = B'.horizLine hAP p := fun p => by
    unfold AffineBase.horizLine
    exact parallelThrough_unique hAP B'.isLine_horizAxis
      (B.horizLine_spec hAP p).1 (B.horizLine_spec hAP p).2.1
      (hH ▸ (B.horizLine_spec hAP p).2.2)
  let F : B.diag hAP ≃ B'.diag hAP :=
    { toFun := fun x => B'.coordX hAP x.1
      invFun := fun x' => B.coordX hAP x'.1
      left_inv := fun x => by
        rw [B.coordX_eq_iff, hvert, B'.vertLine_eq_of_mem hAP (B'.coordX_mem_vertLine hAP x.1)]
        exact (B'.vertLine_spec hAP x.1).2.1
      right_inv := fun x' => by
        rw [B'.coordX_eq_iff, ← hvert, B.vertLine_eq_of_mem hAP (B.coordX_mem_vertLine hAP x'.1)]
        exact (B.vertLine_spec hAP x'.1).2.1 }
  let H : B.diag hAP ≃ B'.diag hAP :=
    { toFun := fun y => B'.coordY hAP y.1
      invFun := fun y' => B.coordY hAP y'.1
      left_inv := fun y => by
        rw [B.coordY_eq_iff, hhoriz, B'.horizLine_eq_of_mem hAP (B'.coordY_mem_horizLine hAP y.1)]
        exact (B'.horizLine_spec hAP y.1).2.1
      right_inv := fun y' => by
        rw [B'.coordY_eq_iff, ← hhoriz, B.horizLine_eq_of_mem hAP (B.coordY_mem_horizLine hAP y'.1)]
        exact (B.horizLine_spec hAP y'.1).2.1 }
  have hF0 : F (B.oDiag hAP) = B'.oDiag hAP := by
    change B'.coordX hAP B.o = B'.oDiag hAP
    rw [ho]
    exact (Prod.mk.inj (B'.coordChart_o hAP)).1
  let Ψ : LinerEquiv (TernarPlane (B.toTernar hAP)) (TernarPlane (B'.toTernar hAP)) :=
    { toEquiv := (B.coordChartEquiv hAP).toEquiv.symm.trans (B'.coordChartEquiv hAP).toEquiv
      map_L_iff := by
        intro x y z
        change L ((B'.coordChartEquiv hAP) ((B.coordChartEquiv hAP).symm x))
          ((B'.coordChartEquiv hAP) ((B.coordChartEquiv hAP).symm y))
          ((B'.coordChartEquiv hAP) ((B.coordChartEquiv hAP).symm z)) ↔ L x y z
        rw [(B'.coordChartEquiv hAP).map_L_iff, (B.coordChartEquiv hAP).symm.map_L_iff] }
  have hΨ : ∀ p : TernarPlane (B.toTernar hAP), Ψ p = (F p.1, H p.2) := by
    intro p
    change B'.coordChart hAP ((B.coordChart hAP).symm p) = (F p.1, H p.2)
    have hspec := B.fromCoord_spec hAP p
    apply Prod.ext
    · change B'.coordX hAP (B.fromCoord hAP p) = B'.coordX hAP p.1.1
      rw [B'.coordX_eq_iff, ← hvert, B.vertLine_eq_of_mem hAP hspec.1, hvert]
      exact B'.coordX_mem_vertLine hAP p.1.1
    · change B'.coordY hAP (B.fromCoord hAP p) = B'.coordY hAP p.2.1
      rw [B'.coordY_eq_iff, ← hhoriz, B.horizLine_eq_of_mem hAP hspec.2, hhoriz]
      exact B'.coordY_mem_horizLine hAP p.2.1
  obtain ⟨G, hG, _⟩ := TernarIsotopism.ofLinerEquiv F H hF0 Ψ hΨ
  exact ⟨⟨F, G, H, hG⟩⟩

end Liner
