import LeanGeom.Liner.Foundations.Flat
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Data.List.TFAE

/-!
# Flat Relations, Liner Morphisms, and the Category of Liners (§1.6–1.7)

Flat relations and functions (`IsFlatRel`, `IsFlatFun`), liner homomorphisms and isomorphisms
(`LinerHom`, `LinerEquiv`), line and trivial bijections (`IsLineBijection`, `IsTrivialBijection`,
`InLineBijectionMonoid`), the category `LinerObj`, and rigidity (`IsRigid`).
-/

open Set

universe u v

namespace Liner

/-! ## 1.6. Flat relations and functions -/

section Morphisms

variable {X : Type u} [Liner X] {Y : Type v} [Liner Y]

/-- Definition 1.6.1: A relation `R ⊆ X × Y` is flat if images and preimages of flats are flat. -/
def IsFlatRel (R : Set (X × Y)) : Prop :=
  (∀ A : Set X, IsFlat A → IsFlat {y : Y | ∃ x ∈ A, (x, y) ∈ R}) ∧
  (∀ B : Set Y, IsFlat B → IsFlat {x : X | ∃ y ∈ B, (x, y) ∈ R})

/-- A function `f : X → Y` is flat if its graph is a flat relation. -/
def IsFlatFun (f : X → Y) : Prop :=
  (∀ A : Set X, IsFlat A → IsFlat (f '' A)) ∧
  (∀ B : Set Y, IsFlat B → IsFlat (f ⁻¹' B))

/-- Proposition 1.6.2: A partial injection `F ⊆ X × Y` is flat iff its domain `Prod.fst '' F`
    is flat in `X` and for every line `L ⊆ Prod.fst '' F`, its image `{y | ∃ x ∈ L, (x, y) ∈ F}`
    is a line in `Y`. -/
theorem isFlatRel_iff_of_injective_rel {F : Set (X × Y)}
    (hfun : ∀ x y₁ y₂, (x, y₁) ∈ F → (x, y₂) ∈ F → y₁ = y₂)
    (hinj : ∀ x₁ x₂ y, (x₁, y) ∈ F → (x₂, y) ∈ F → x₁ = x₂) :
    IsFlatRel F ↔
      IsFlat (Prod.fst '' F) ∧
      ∀ L : Set X, IsLine L → L ⊆ Prod.fst '' F → IsLine {y : Y | ∃ x ∈ L, (x, y) ∈ F} := by
  have hdom_eq : Prod.fst '' F = {x : X | ∃ y ∈ (Set.univ : Set Y), (x, y) ∈ F} := by
    ext x; simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_ofPred_eq,
      mem_univ, true_and]
  constructor
  · intro hF
    refine ⟨?_, ?_⟩
    · rw [hdom_eq]
      exact hF.2 Set.univ (fun _ _ _ _ _ _ => trivial)
    · rintro L ⟨x, y, hxy, rfl⟩ hLdom
      rcases hLdom (refl_left x y) with ⟨⟨x', a⟩, hxa, rfl⟩
      rcases hLdom (refl_right _ y) with ⟨⟨y', b⟩, hyb, rfl⟩
      have hab : a ≠ b := fun h => hxy (hinj x' y' a hxa (h ▸ hyb))
      refine ⟨a, b, hab, Subset.antisymm ?_ ?_⟩
      · rintro c ⟨w, hw, hwc⟩
        have hP : IsFlat {u : X | ∃ v ∈ line a b, (u, v) ∈ F} :=
          hF.2 (line a b) (isFlat_of_isLine ⟨a, b, hab, rfl⟩)
        rcases hP x' ⟨a, refl_left a b, hxa⟩ y' ⟨b, refl_right a b, hyb⟩ hw with ⟨v, hv, hwv⟩
        exact (hfun w c v hwc hwv) ▸ hv
      · exact hF.1 (line x' y') (isFlat_of_isLine ⟨x', y', hxy, rfl⟩)
          a ⟨x', refl_left x' y', hxa⟩ b ⟨y', refl_right x' y', hyb⟩
  · rintro ⟨hdom, hlines⟩
    refine ⟨?_, ?_⟩
    · intro A hA a ⟨x, hxA, hxa⟩ b ⟨y, hyA, hyb⟩
      by_cases hab : a = b
      · subst hab; rw [line_self]; exact singleton_subset_iff.mpr ⟨x, hxA, hxa⟩
      · have hxy : x ≠ y := fun h => hab (hfun x a b hxa (h ▸ hyb))
        have hLdom : line x y ⊆ Prod.fst '' F :=
          hdom x ⟨(x, a), hxa, rfl⟩ y ⟨(y, b), hyb, rfl⟩
        rcases hlines (line x y) ⟨x, y, hxy, rfl⟩ hLdom with ⟨u, v, _, hEq⟩
        have haS : a ∈ line u v := hEq ▸ ⟨x, refl_left x y, hxa⟩
        have hbS : b ∈ line u v := hEq ▸ ⟨y, refl_right x y, hyb⟩
        rw [line_eq_of_mem haS hbS hab, ← hEq]
        rintro z ⟨w, hw, hwz⟩
        exact ⟨w, hA x hxA y hyA hw, hwz⟩
    · intro B hB x ⟨a, haB, hxa⟩ y ⟨b, hbB, hyb⟩
      by_cases hxy : x = y
      · subst hxy; rw [line_self]; exact singleton_subset_iff.mpr ⟨a, haB, hxa⟩
      · have hab : a ≠ b := fun h => hxy (hinj x y a hxa (h ▸ hyb))
        have hLdom : line x y ⊆ Prod.fst '' F :=
          hdom x ⟨(x, a), hxa, rfl⟩ y ⟨(y, b), hyb, rfl⟩
        rcases hlines (line x y) ⟨x, y, hxy, rfl⟩ hLdom with ⟨u, v, _, hEq⟩
        have haS : a ∈ line u v := hEq ▸ ⟨x, refl_left x y, hxa⟩
        have hbS : b ∈ line u v := hEq ▸ ⟨y, refl_right x y, hyb⟩
        have hSsub : {z : Y | ∃ w ∈ line x y, (w, z) ∈ F} ⊆ B := by
          rw [hEq, ← line_eq_of_mem haS hbS hab]
          exact hB a haB b hbB
        intro w hw
        rcases hLdom hw with ⟨⟨w', z⟩, hwz, rfl⟩
        exact ⟨z, hSsub ⟨w', hw, hwz⟩, hwz⟩

/-- Corollary 1.6.3: Any bijection between two lines `L₁ ⊆ X` and `L₂ ⊆ Y` is a flat relation. -/
theorem isFlatRel_of_line_bijection {F : Set (X × Y)}
    (hfun : ∀ x y₁ y₂, (x, y₁) ∈ F → (x, y₂) ∈ F → y₁ = y₂)
    (hinj : ∀ x₁ x₂ y, (x₁, y) ∈ F → (x₂, y) ∈ F → x₁ = x₂)
    (hdom : IsLine (Prod.fst '' F)) (hrng : IsLine (Prod.snd '' F)) :
    IsFlatRel F := by
  rw [isFlatRel_iff_of_injective_rel hfun hinj]
  refine ⟨isFlat_of_isLine hdom, ?_⟩
  rintro L ⟨a, b, hab, rfl⟩ hLdom
  rcases hdom with ⟨u, v, _, hdom_eq⟩
  have hLeq : line a b = Prod.fst '' F := by
    rw [hdom_eq]
    exact line_eq_of_mem (hdom_eq ▸ hLdom (refl_left a b)) (hdom_eq ▸ hLdom (refl_right a b)) hab
  have hImg : {y : Y | ∃ x ∈ line a b, (x, y) ∈ F} = Prod.snd '' F := by
    rw [hLeq]
    ext y
    constructor
    · rintro ⟨x, _, hxy⟩; exact ⟨(x, y), hxy, rfl⟩
    · rintro ⟨⟨x, y'⟩, hxy, rfl⟩; exact ⟨x, ⟨(x, y'), hxy, rfl⟩, hxy⟩
  rwa [hImg]

/-- Theorem 1.6.4: For a bijective function `f : X → Y`, the following are equivalent:
    (1) `f` is a flat function;
    (2) `f` is a liner isomorphism (`∀ x y z, L (f x) (f y) (f z) ↔ L x y z`);
    (3) for every line `S` in `X`, `f '' S` is a line in `Y`;
    (4) for every line `T` in `Y`, `f ⁻¹' T` is a line in `X`. -/
theorem isFlatFun_tfae_of_bijective {f : X → Y} (hf : Function.Bijective f) :
    List.TFAE [
      IsFlatFun f,
      ∀ x y z : X, L (f x) (f y) (f z) ↔ L x y z,
      ∀ S : Set X, IsLine S → IsLine (f '' S),
      ∀ T : Set Y, IsLine T → IsLine (f ⁻¹' T)
    ] := by
  tfae_have 1 → 3 := by
    rintro hflat S ⟨x, y, hxy, rfl⟩
    have hfxy : f x ≠ f y := fun h => hxy (hf.1 h)
    refine ⟨f x, f y, hfxy, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact hflat.2 (line (f x) (f y)) (isFlat_of_isLine ⟨f x, f y, hfxy, rfl⟩)
        x (refl_left (f x) (f y)) y (refl_right (f x) (f y)) hw
    · exact hflat.1 (line x y) (isFlat_of_isLine ⟨x, y, hxy, rfl⟩)
        (f x) ⟨x, refl_left x y, rfl⟩ (f y) ⟨y, refl_right x y, rfl⟩
  tfae_have 3 → 2 := by
    intro h3 x y z
    by_cases hxz : x = z
    · subst hxz
      exact ⟨fun h => (hf.1 (identity h)) ▸ refl_left x x,
        fun h => (identity h) ▸ refl_left (f x) (f x)⟩
    · rcases h3 (line x z) ⟨x, z, hxz, rfl⟩ with ⟨u, v, _, hEq⟩
      have hfxz : f x ≠ f z := fun h => hxz (hf.1 h)
      have hline : line (f x) (f z) = f '' line x z := by
        rw [hEq]
        exact line_eq_of_mem (hEq ▸ ⟨x, refl_left x z, rfl⟩) (hEq ▸ ⟨z, refl_right x z, rfl⟩) hfxz
      change f y ∈ line (f x) (f z) ↔ y ∈ line x z
      rw [hline, hf.1.mem_set_image]
  tfae_have 2 → 4 := by
    rintro h2 T ⟨u, v, huv, rfl⟩
    rcases hf.2 u with ⟨x, rfl⟩
    rcases hf.2 v with ⟨y, rfl⟩
    have hxy : x ≠ y := fun h => huv (h ▸ rfl)
    refine ⟨x, y, hxy, ?_⟩
    ext z
    exact h2 x z y
  tfae_have 4 → 1 := by
    intro h4
    refine ⟨?_, ?_⟩
    · intro A hA a ⟨x, hxA, hxa⟩ b ⟨y, hyA, hyb⟩
      by_cases hab : a = b
      · subst hab; rw [line_self]; exact singleton_subset_iff.mpr ⟨x, hxA, hxa⟩
      · have hxy : x ≠ y := fun h => hab (hxa.symm.trans (h ▸ hyb))
        rcases h4 (line a b) ⟨a, b, hab, rfl⟩ with ⟨u, v, _, hEq⟩
        have hpre : f ⁻¹' line a b = line x y := by
          rw [hEq]
          exact (line_eq_of_mem (hEq ▸ hxa.symm ▸ refl_left a b)
            (hEq ▸ hyb.symm ▸ refl_right a b) hxy).symm
        intro z hz
        rcases hf.2 z with ⟨w, rfl⟩
        exact ⟨w, hA x hxA y hyA (hpre ▸ hz), rfl⟩
    · intro B hB x hx y hy
      by_cases hxy : x = y
      · subst hxy; rw [line_self]; exact singleton_subset_iff.mpr hx
      · have hfxy : f x ≠ f y := fun h => hxy (hf.1 h)
        rcases h4 (line (f x) (f y)) ⟨f x, f y, hfxy, rfl⟩ with ⟨u, v, _, hEq⟩
        have hpre : f ⁻¹' line (f x) (f y) = line x y := by
          rw [hEq]
          exact (line_eq_of_mem (hEq ▸ refl_left (f x) (f y))
            (hEq ▸ refl_right (f x) (f y)) hxy).symm
        rw [← hpre]
        exact preimage_mono (hB (f x) hx (f y) hy)
  tfae_finish

/-- A liner morphism preserves the line relation `L`. -/
structure LinerHom (X : Type u) (Y : Type v) [Liner X] [Liner Y] where
  toFun : X → Y
  map_L : ∀ {x y z : X}, L x y z → L (toFun x) (toFun y) (toFun z)

/-- A liner isomorphism (collineation) is a bijection preserving and reflecting `L`. -/
structure LinerEquiv (X : Type u) (Y : Type v) [Liner X] [Liner Y] extends X ≃ Y where
  map_L_iff : ∀ {x y z : X}, L (toFun x) (toFun y) (toFun z) ↔ L x y z

instance : CoeFun (LinerEquiv X Y) (fun _ => X → Y) :=
  ⟨fun e => e.toFun⟩

/-- Inverse of a liner isomorphism. -/
def LinerEquiv.symm (e : LinerEquiv X Y) : LinerEquiv Y X where
  toEquiv := e.toEquiv.symm
  map_L_iff {x y z} := by
    rw [← e.map_L_iff]
    change L (e.toEquiv (e.toEquiv.symm x)) (e.toEquiv (e.toEquiv.symm y))
        (e.toEquiv (e.toEquiv.symm z)) ↔ L x y z
    simp [e.toEquiv.apply_symm_apply]

lemma LinerEquiv.injective (e : LinerEquiv X Y) : Function.Injective e :=
  e.toEquiv.injective

lemma LinerEquiv.surjective (e : LinerEquiv X Y) : Function.Surjective e :=
  e.toEquiv.surjective

lemma LinerEquiv.apply_symm_apply (e : LinerEquiv X Y) (y : Y) :
    e (e.symm y) = y := e.toEquiv.apply_symm_apply y

lemma LinerEquiv.image_symm_image (e : LinerEquiv X Y) (A : Set Y) :
    e '' (e.symm '' A) = A := by
  rw [← Set.image_comp, show (⇑e ∘ ⇑e.symm) = id from funext e.apply_symm_apply, Set.image_id]

lemma LinerEquiv.forall_pt (e : LinerEquiv X Y) {P : Y → Prop} :
    (∀ y : Y, P y) ↔ ∀ x : X, P (e x) := e.surjective.forall

lemma LinerEquiv.exists_pt (e : LinerEquiv X Y) {P : Y → Prop} :
    (∃ y : Y, P y) ↔ ∃ x : X, P (e x) := e.surjective.exists

lemma LinerEquiv.forall_set (e : LinerEquiv X Y) {P : Set Y → Prop} :
    (∀ A : Set Y, P A) ↔ ∀ A : Set X, P (e '' A) :=
  ⟨fun h _ => h _, fun h A => e.image_symm_image A ▸ h (e.symm '' A)⟩

lemma LinerEquiv.exists_set (e : LinerEquiv X Y) {P : Set Y → Prop} :
    (∃ A : Set Y, P A) ↔ ∃ A : Set X, P (e '' A) :=
  ⟨fun ⟨A, hA⟩ => ⟨e.symm '' A, by rw [e.image_symm_image]; exact hA⟩,
    fun ⟨A, hA⟩ => ⟨e '' A, hA⟩⟩

lemma LinerEquiv.mem_line_iff (e : LinerEquiv X Y) {a b z : X} :
    e z ∈ line (e a) (e b) ↔ z ∈ line a b := e.map_L_iff

lemma LinerEquiv.image_line (e : LinerEquiv X Y) (a b : X) :
    e '' line a b = line (e a) (e b) := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  simp only [e.injective.mem_set_image, e.mem_line_iff]

lemma LinerEquiv.image_lineUnion (e : LinerEquiv X Y) (A B : Set X) :
    e '' lineUnion A B = lineUnion (e '' A) (e '' B) := by
  ext z; obtain ⟨w, rfl⟩ := e.surjective z
  simp only [e.injective.mem_set_image, lineUnion, mem_iUnion, exists_prop]
  simp_rw [e.exists_pt]
  simp only [e.injective.mem_set_image, e.mem_line_iff]

lemma LinerEquiv.isFlat_image_iff (e : LinerEquiv X Y) (A : Set X) :
    IsFlat (e '' A) ↔ IsFlat A := by
  unfold IsFlat; simp_rw [e.forall_pt]
  simp only [e.injective.mem_set_image, ← e.image_line,
    Set.image_subset_image_iff e.injective]

lemma LinerEquiv.isLine_image_iff (e : LinerEquiv X Y) (S : Set X) :
    IsLine (e '' S) ↔ IsLine S := by
  unfold IsLine; simp_rw [e.exists_pt]
  simp only [ne_eq, e.injective.eq_iff, ← e.image_line,
    (Set.image_injective.mpr e.injective).eq_iff]

lemma LinerEquiv.inter_line_eq_empty_iff (e : LinerEquiv X Y) (a b c d : X) :
    line (e a) (e b) ∩ line (e c) (e d) = ∅ ↔ line a b ∩ line c d = ∅ := by
  rw [← e.image_line, ← e.image_line, ← Set.image_inter e.injective, Set.image_eq_empty]

lemma LinerEquiv.inter_line_nonempty_iff (e : LinerEquiv X Y) (a b c d : X) :
    (line (e a) (e b) ∩ line (e c) (e d)).Nonempty ↔ (line a b ∩ line c d).Nonempty := by
  rw [← e.image_line, ← e.image_line, ← Set.image_inter e.injective, Set.image_nonempty]

/-- Proposition 1.6.5: Liner isomorphisms commute with flat hulls. -/
lemma image_flatHull (e : LinerEquiv X Y) (A : Set X) :
    e '' flatHull A = flatHull (e '' A) := by
  have hmap_line : ∀ x y : X, e '' line x y = line (e x) (e y) := by
    intro x y
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact e.map_L_iff.mpr hw
    · intro hz
      refine ⟨e.invFun z, ?_, e.right_inv z⟩
      apply e.map_L_iff.mp
      have h : e.toFun (e.invFun z) = z := e.right_inv z
      rw [h]
      exact hz
  have hflat_img : ∀ F : Set X, IsFlat F → IsFlat (e '' F) := by
    rintro F hF _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← hmap_line x y]
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hF x hx y hy hw, rfl⟩
  have hflat_pre : ∀ G : Set Y, IsFlat G → IsFlat (e ⁻¹' G) := by
    intro G hG x hx y hy z hz
    have : e z ∈ line (e x) (e y) := e.map_L_iff.mpr hz
    exact hG (e x) hx (e y) hy this
  apply Subset.antisymm
  · rw [image_subset_iff]
    exact flatHull_minimal (hflat_pre _ (isFlat_flatHull _))
      (fun a ha => subset_flatHull _ ⟨a, ha, rfl⟩)
  · refine flatHull_minimal (hflat_img _ (isFlat_flatHull A)) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, subset_flatHull A ha, rfl⟩

/-- Definition 1.6.6: A line bijection in `X` is a partial bijection between two lines in `X`. -/
def IsLineBijection (R : Set (X × X)) : Prop :=
  (∀ x y₁ y₂, (x, y₁) ∈ R → (x, y₂) ∈ R → y₁ = y₂) ∧
  (∀ x₁ x₂ y, (x₁, y) ∈ R → (x₂, y) ∈ R → x₁ = x₂) ∧
  IsLine (Prod.fst '' R) ∧ IsLine (Prod.snd '' R)

/-- Definition 1.6.7: A trivial bijection in `X` is a partial bijection between subsets of size
    `≤ 1`. -/
def IsTrivialBijection (R : Set (X × X)) : Prop :=
  (∀ x y₁ y₂, (x, y₁) ∈ R → (x, y₂) ∈ R → y₁ = y₂) ∧
  (∀ x₁ x₂ y, (x₁, y) ∈ R → (x₂, y) ∈ R → x₁ = x₂) ∧
  (Prod.fst '' R).Subsingleton ∧ (Prod.snd '' R).Subsingleton

/-- Elements of `ℐ_X^l`: line bijections, trivial bijections, or the identity relation. -/
def InLineBijectionMonoid (R : Set (X × X)) : Prop :=
  IsLineBijection R ∨ IsTrivialBijection R ∨ R = {p : X × X | p.1 = p.2}

/-- Exercise 1.6.8: `ℐ_X^l` is closed under relational inverse. -/
theorem inLineBijectionMonoid_inv {R : Set (X × X)} (hR : InLineBijectionMonoid R) :
    InLineBijectionMonoid {p : X × X | (p.2, p.1) ∈ R} := by
  have hfst : Prod.fst '' {p : X × X | (p.2, p.1) ∈ R} = Prod.snd '' R := by
    ext y; simp
  have hsnd : Prod.snd '' {p : X × X | (p.2, p.1) ∈ R} = Prod.fst '' R := by
    ext x; simp
  rcases hR with ⟨hfun, hinj, hdom, hrng⟩ | ⟨hfun, hinj, hdom, hrng⟩ | rfl
  · exact Or.inl ⟨fun x y₁ y₂ h₁ h₂ => hinj y₁ y₂ x h₁ h₂,
      fun x₁ x₂ y h₁ h₂ => hfun y x₁ x₂ h₁ h₂, hfst ▸ hrng, hsnd ▸ hdom⟩
  · exact Or.inr (Or.inl ⟨fun x y₁ y₂ h₁ h₂ => hinj y₁ y₂ x h₁ h₂,
      fun x₁ x₂ y h₁ h₂ => hfun y x₁ x₂ h₁ h₂, hfst ▸ hrng, hsnd ▸ hdom⟩)
  · refine Or.inr (Or.inr ?_)
    ext ⟨x, y⟩; simp [eq_comm]

end Morphisms

/-! ## 1.7. The category of liners -/

/-- Bundled liner object for the category `Liners`. -/
structure LinerObj where
  carrier : Type u
  [str : Liner carrier]

instance (X : LinerObj) : Liner X.carrier := X.str

/-- The category `Liners` whose objects are liners and whose morphisms are liner isomorphisms. -/
instance instCategoryLinerObj : CategoryTheory.Category LinerObj.{u} where
  Hom X Y := LinerEquiv X.carrier Y.carrier
  id X :=
    { toEquiv := Equiv.refl X.carrier
      map_L_iff := Iff.rfl }
  comp f g :=
    { toEquiv := f.toEquiv.trans g.toEquiv
      map_L_iff := g.map_L_iff.trans f.map_L_iff }
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc f g h := by cases f; cases g; cases h; rfl

/-- Definition 1.7.1: A liner is rigid if its automorphism group is trivial. -/
def IsRigid (X : Type u) [Liner X] : Prop :=
  Subsingleton (LinerEquiv X X)
end Liner
