import LeanGeom.Liner.Foundations
import LeanGeom.Liner.Axioms

/-!
# Projective Spaces and Central Projection Relations (§23.1)

Formalizes Section 23.1 of *Liner Geometry*:
- Definition 23.1.1 (`IsProjectiveSpace`)
- Theorem 23.1.2 (`exists_projectiveSpace_iff`)
- Proposition 23.1.3 (`centralProjRel_isPartialInj`, `centralProjRel_isFlatRel`,
  `centralProjRel_props`)
-/

universe u

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-- Definition 23.1.1. A projective space is any 3-long projective liner `X` of rank `≥ 3`. -/
def IsProjectiveSpace (X : Type u) [Liner X] : Prop :=
  IsLong X 3 ∧ IsProjective X ∧ (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)

lemma IsProjectiveSpace.isLong_three (h : IsProjectiveSpace X) : IsLong X 3 := h.1

lemma IsProjectiveSpace.isProjective (h : IsProjectiveSpace X) : IsProjective X := h.2.1

lemma IsProjectiveSpace.three_le_rank (h : IsProjectiveSpace X) :
    (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := h.2.2

lemma IsProjectiveSpace.isStronglyRegular (h : IsProjectiveSpace X) : IsStronglyRegular X :=
  isStronglyRegular_of_isProjective h.isProjective

lemma IsProjectiveSpace.isRanked (h : IsProjectiveSpace X) : IsRanked X :=
  (isRanked_and_hasExchange_of_isProjective h.isProjective).1

lemma IsProjectiveSpace.hasExchange (h : IsProjectiveSpace X) : HasExchange X :=
  (isRanked_and_hasExchange_of_isProjective h.isProjective).2

lemma IsProjectiveSpace.isKRanked_three (h : IsProjectiveSpace X) : IsKRanked X 3 :=
  h.isRanked.isKRanked 3

/-- Theorem 23.1.2. First-order axiomatization of projective spaces via (L), (R), (E), (V), (D). -/
theorem exists_projectiveSpace_iff {Y : Type u} (R : Y → Y → Y → Prop) :
    (∃ inst : Liner Y, inst.L = R ∧ @IsProjectiveSpace Y inst) ↔
      (∀ x z : Y, x ≠ z ↔ ∃ y : Y, R x y z ∧ x ≠ y ∧ y ≠ z) ∧
      (∀ x y : Y, R x x y ∧ R x y y) ∧
      (∀ {a b x y : Y}, R a x b → R a y b → x ≠ y → R x a y ∧ R x b y) ∧
      (∀ o x y p u : Y, R x p y → R y u o → p ≠ u → ∃ v : Y, R o v x ∧ R u v p) ∧
      (∃ x y z : Y, x ≠ z ∧ ¬ R x y z) := by
  constructor
  · rintro ⟨inst, rfl, h3long, hProj, hrk3⟩
    have hproj_ax := (exists_projective_liner_iff inst.L).mp ⟨inst, rfl, hProj⟩
    rcases hproj_ax with ⟨hI, hR, hE, hV⟩
    refine ⟨?_, hR, hE, hV, ?_⟩
    · intro x z
      constructor
      · intro hxz
        obtain ⟨y, hy, hyx, hyz⟩ := IsLong.exists_third_point h3long hxz
        exact ⟨y, hy, hyx.symm, hyz⟩
      · rintro ⟨y, hxyz, hxy, _⟩ hxz
        subst hxz
        exact hxy (hI hxyz)
    · obtain ⟨Λ, hΛ, -, y, -, hyΛ⟩ :=
        exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hrk3
      rcases hΛ with ⟨x, z, hxz, rfl⟩
      exact ⟨x, y, z, hxz, hyΛ⟩
  · rintro ⟨hL, hR, hE, hV, ⟨x, y, z, hxz, hnotR⟩⟩
    have hI : ∀ {a b : Y}, R a b a → a = b := by
      intro a b hab
      by_contra hne
      exact (hL a a).mpr ⟨b, hab, hne, (Ne.symm hne)⟩ rfl
    obtain ⟨inst, hinst, hProj⟩ :=
      (exists_projective_liner_iff R).mpr ⟨hI, hR, hE, hV⟩
    refine ⟨inst, hinst, ?_, hProj, ?_⟩
    · intro S hS
      rcases hS with ⟨a, b, hab, rfl⟩
      obtain ⟨c, hcab, hac, hcb⟩ := (hL a b).mp hab
      have hsub : ({a, b, c} : Set Y) ⊆ @line Y inst a b := by
        intro p hp
        rcases hp with rfl | rfl | rfl
        · exact @refl_left Y inst p b
        · exact @refl_right Y inst a p
        · change inst.L a p b
          rw [hinst]
          exact hcab
      have hmk : #({a, b, c} : Set Y) = 3 := mk_triple_eq_three hab hac hcb.symm
      exact hmk ▸ Cardinal.mk_le_mk_of_subset hsub
    · have hline : @IsLine Y inst (@line Y inst x z) := ⟨x, z, hxz, rfl⟩
      have hy : y ∉ @line Y inst x z := by
        intro hy
        exact hnotR (hinst ▸ hy)
      have hP : @IsPlane Y inst (@flatHull Y inst (insert y (@line Y inst x z))) :=
        @isPlane_flatHull_insert Y inst _ hline y hy
      calc
        (3 : Cardinal.{u}) = @rank Y inst (@flatHull Y inst (insert y (@line Y inst x z))) :=
          hP.2.symm
        _ ≤ @rank Y inst (Set.univ : Set Y) := @rank_mono Y inst _ _ (Set.subset_univ _)

/-- The central projection relation from `A` to `B` with center `o` (Proposition 23.1.3). -/
def centralProjRel (A B : Set X) (o : X) : Set (X × X) :=
  {p : X × X | p.1 ∈ A ∧ p.2 ∈ B ∧ p.2 ∈ line o p.1}

lemma relInv_centralProjRel {A B : Set X} {o : X} (hoA : o ∉ A) (hoB : o ∉ B) :
    relInv (centralProjRel A B o) = centralProjRel B A o := by
  ext ⟨y, x⟩
  simp only [relInv, centralProjRel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hxA, hyB, hy⟩
    refine ⟨hyB, hxA, mem_line_right_of_mem hy ?_⟩
    intro h
    exact hoB (h ▸ hyB)
  · rintro ⟨hyB, hxA, hx⟩
    refine ⟨hxA, hyB, mem_line_right_of_mem hx ?_⟩
    intro h
    exact hoA (h ▸ hxA)

lemma centralProjRel_isPartialFun {A B : Set X} (hB : IsFlat B) {o : X} (hoB : o ∉ B) :
    IsPartialFun (centralProjRel A B o) := by
  intro x y z ⟨_, hyB, hy⟩ ⟨_, hzB, hz⟩
  by_contra hyz
  have hline : line y z = line o x := line_eq_of_mem hy hz hyz
  have ho_mem : o ∈ line y z := hline ▸ refl_left o x
  exact hoB (hB y hyB z hzB ho_mem)

/-- Proposition 23.1.3(0a). `centralProjRel A B o` is a partial injective function. -/
theorem centralProjRel_isPartialInj {A B : Set X} (hA : IsFlat A) (hB : IsFlat B)
    {o : X} (hoA : o ∉ A) (hoB : o ∉ B) :
    IsPartialInj (centralProjRel A B o) := by
  refine ⟨centralProjRel_isPartialFun hB hoB, ?_⟩
  intro x₁ x₂ y h₁ h₂
  have hinv : IsPartialFun (centralProjRel B A o) := centralProjRel_isPartialFun hA hoA
  have h₁' : (y, x₁) ∈ centralProjRel B A o := by
    rw [← relInv_centralProjRel hoA hoB]
    exact h₁
  have h₂' : (y, x₂) ∈ centralProjRel B A o := by
    rw [← relInv_centralProjRel hoA hoB]
    exact h₂
  exact hinv y x₁ x₂ h₁' h₂'

private lemma centralProjRel_relImage_isFlat (hProj : IsProjective X)
    {A B : Set X} (hA : IsFlat A) (hB : IsFlat B) {o : X} (hoA : o ∉ A) (hoB : o ∉ B)
    {C : Set X} (hC : IsFlat C) :
    IsFlat (relImage (centralProjRel A B o) C) := by
  intro x hx y hy z hz
  by_cases hxy : x = y
  · subst hxy
    rw [line_self] at hz
    exact hz ▸ hx
  · rcases hx with ⟨a, haC, haA, hxB, hxa⟩
    rcases hy with ⟨b, hbC, hbA, hyB, hyb⟩
    have hab : a ≠ b := by
      intro h
      subst h
      exact hxy (centralProjRel_isPartialFun hB hoB a x y ⟨haA, hxB, hxa⟩ ⟨hbA, hyB, hyb⟩)
    have hLab : IsLine (line a b) := ⟨a, b, hab, rfl⟩
    have ho_ab : o ∉ line a b := fun ho => hoA (hA a haA b hbA ho)
    set P := flatHull (insert o (line a b))
    have hP : IsPlane P := isPlane_flatHull_insert hLab ho_ab
    have hP_flat : IsFlat P := hP.1
    have hoP : o ∈ P := subset_flatHull _ (Set.mem_insert o _)
    have habP : line a b ⊆ P :=
      (Set.subset_insert o (line a b)).trans (subset_flatHull _)
    have haP : a ∈ P := habP (refl_left a b)
    have hbP : b ∈ P := habP (refl_right a b)
    have hxP : x ∈ P := hP_flat o hoP a haP hxa
    have hyP : y ∈ P := hP_flat o hoP b hbP hyb
    have hzP : z ∈ P := hP_flat x hxP y hyP hz
    have hzB : z ∈ B := hB x hxB y hyB hz
    have hoz : o ≠ z := fun h => hoB (h ▸ hzB)
    have hLoz : IsLine (line o z) := ⟨o, z, hoz, rfl⟩
    have hozP : line o z ⊆ P := hP_flat o hoP z hzP
    obtain ⟨c, hcoz, hcab⟩ :=
      hProj.inter_nonempty_of_subset_plane hP hLoz hLab hozP habP
    have hcC : c ∈ C := hC a haC b hbC hcab
    have hcA : c ∈ A := hA a haA b hbA hcab
    have hoc : o ≠ c := fun h => hoA (h ▸ hcA)
    have hzc : z ∈ line o c := mem_line_right_of_mem hcoz hoc
    exact ⟨c, hcC, hcA, hzB, hzc⟩

/-- Proposition 23.1.3(0b). `centralProjRel A B o` is a flat relation. -/
theorem centralProjRel_isFlatRel (hProj : IsProjective X)
    {A B : Set X} (hA : IsFlat A) (hB : IsFlat B) {o : X} (hoA : o ∉ A) (hoB : o ∉ B) :
    IsFlatRel (centralProjRel A B o) := by
  refine ⟨fun C hC => centralProjRel_relImage_isFlat hProj hA hB hoA hoB hC, fun C hC => ?_⟩
  have hEq : {x : X | ∃ y ∈ C, (x, y) ∈ centralProjRel A B o} =
      relImage (centralProjRel B A o) C := by
    ext x
    simp only [relImage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hyC, hxy⟩
      refine ⟨y, hyC, ?_⟩
      rw [← relInv_centralProjRel hoA hoB]
      exact hxy
    · rintro ⟨y, hyC, hyx⟩
      refine ⟨y, hyC, ?_⟩
      rw [← relInv_centralProjRel hoA hoB] at hyx
      exact hyx
  rw [hEq]
  exact centralProjRel_relImage_isFlat hProj hB hA hoB hoA hC

/-- Proposition 23.1.3(1). `centralProjRel A B o` fixes every point of `A ∩ B`. -/
lemma centralProjRel_self_of_mem_inter {A B : Set X} {o x : X} (hx : x ∈ A ∩ B) :
    (x, x) ∈ centralProjRel A B o :=
  ⟨hx.1, hx.2, refl_right o x⟩

/-- Proposition 23.1.3(2). `dom[F] = A ↔ A ⊆ flatHull (insert o B)`. -/
theorem centralProjRel_dom_eq_iff (hProj : IsProjective X)
    {A B : Set X} (hB : IsFlat B) {o : X} (hoA : o ∉ A) (hoB : o ∉ B) :
    Prod.fst '' centralProjRel A B o = A ↔ A ⊆ flatHull (insert o B) := by
  constructor
  · intro hdom a haA
    rw [← hdom] at haA
    rcases haA with ⟨⟨a', b⟩, ⟨_, hbB, hba'⟩, rfl⟩
    have hob : o ≠ b := fun h => hoB (h ▸ hbB)
    have ha_ob : a' ∈ line o b := mem_line_right_of_mem hba' hob
    have ho_fh : o ∈ flatHull (insert o B) := subset_flatHull _ (Set.mem_insert o B)
    have hb_fh : b ∈ flatHull (insert o B) := subset_flatHull _ (Set.mem_insert_of_mem o hbB)
    exact isFlat_flatHull _ o ho_fh b hb_fh ha_ob
  · intro hsub
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨a, b⟩, ⟨haA, _, _⟩, rfl⟩
      exact haA
    · intro a haA
      have ha_fh : a ∈ flatHull (insert o B) := hsub haA
      have hBne : B.Nonempty := by
        by_contra hBempty
        rw [Set.not_nonempty_iff_eq_empty] at hBempty
        rw [hBempty] at ha_fh
        rw [show insert o (∅ : Set X) = {o} by ext; simp, flatHull_singleton] at ha_fh
        exact hoA (Set.mem_singleton_iff.mp ha_fh ▸ haA)
      have hSR := isStronglyRegular_of_isProjective hProj B hB hBne o hoB
      rw [hSR, mem_lineUnion] at ha_fh
      rcases ha_fh with ⟨b, hbB, t, ht, ha_bt⟩
      rw [Set.mem_singleton_iff] at ht
      subst ht
      rw [line_comm] at ha_bt
      have hoa : t ≠ a := fun h => hoA (h ▸ haA)
      have hb_oa : b ∈ line t a := mem_line_right_of_mem ha_bt hoa
      exact ⟨(a, b), ⟨haA, hbB, hb_oa⟩, rfl⟩

/-- Proposition 23.1.3(3). `rng[F] = B ↔ B ⊆ flatHull (insert o A)`. -/
theorem centralProjRel_rng_eq_iff (hProj : IsProjective X)
    {A B : Set X} (hA : IsFlat A) {o : X} (hoA : o ∉ A) (hoB : o ∉ B) :
    Prod.snd '' centralProjRel A B o = B ↔ B ⊆ flatHull (insert o A) := by
  have hEq : Prod.snd '' centralProjRel A B o = Prod.fst '' centralProjRel B A o := by
    rw [← relInv_centralProjRel hoA hoB]
    ext y
    simp only [Set.mem_image, relInv, Prod.exists]
    constructor
    · rintro ⟨x, y', h, rfl⟩
      exact ⟨y', x, h, rfl⟩
    · rintro ⟨y', x, h, rfl⟩
      exact ⟨x, y', h, rfl⟩
  rw [hEq]
  exact centralProjRel_dom_eq_iff hProj hA hoB hoA

/-- Proposition 23.1.3(4). If `A, B` are coplanar lines and `o ∈ flatHull (A ∪ B) \ (A ∪ B)`,
then `dom[F] = A` and `rng[F] = B`. -/
theorem centralProjRel_dom_rng_of_coplanar (hProj : IsProjective X)
    {A B : Set X} (hcop : Coplanar A B) {o : X}
    (hoAB : o ∈ flatHull (A ∪ B)) (hoA : o ∉ A) (hoB : o ∉ B) :
    Prod.fst '' centralProjRel A B o = A ∧ Prod.snd '' centralProjRel A B o = B := by
  rcases hcop with ⟨hA, hB, hrk⟩
  have hRk : IsRanked X := (isRanked_and_hasExchange_of_isProjective hProj).1
  have hPA : IsPlane (flatHull (insert o A)) := isPlane_flatHull_insert hA hoA
  have hPB : IsPlane (flatHull (insert o B)) := isPlane_flatHull_insert hB hoB
  have hPA_sub : flatHull (insert o A) ⊆ flatHull (A ∪ B) := by
    apply flatHull_minimal (isFlat_flatHull _)
    intro x hx
    rcases hx with rfl | hxA
    · exact hoAB
    · exact subset_flatHull _ (Or.inl hxA)
  have hPB_sub : flatHull (insert o B) ⊆ flatHull (A ∪ B) := by
    apply flatHull_minimal (isFlat_flatHull _)
    intro x hx
    rcases hx with rfl | hxB
    · exact hoAB
    · exact subset_flatHull _ (Or.inr hxB)
  have hrk_eq : rank (flatHull (A ∪ B)) = 3 := by
    apply le_antisymm
    · rw [rank_flatHull]
      exact hrk
    · calc
        (3 : Cardinal.{u}) = rank (flatHull (insert o A)) := hPA.2.symm
        _ ≤ rank (flatHull (A ∪ B)) := rank_mono hPA_sub
  have hEqA : flatHull (insert o A) = flatHull (A ∪ B) :=
    hRk _ _ hPA.1 (isFlat_flatHull _) hPA_sub (hPA.2.trans hrk_eq.symm)
      (by rw [hPA.2]; exact Cardinal.natCast_lt_aleph0)
  have hEqB : flatHull (insert o B) = flatHull (A ∪ B) :=
    hRk _ _ hPB.1 (isFlat_flatHull _) hPB_sub (hPB.2.trans hrk_eq.symm)
      (by rw [hPB.2]; exact Cardinal.natCast_lt_aleph0)
  have hA_sub : A ⊆ flatHull (insert o B) := by
    rw [hEqB]
    exact Set.subset_union_left.trans (subset_flatHull _)
  have hB_sub : B ⊆ flatHull (insert o A) := by
    rw [hEqA]
    exact Set.subset_union_right.trans (subset_flatHull _)
  exact ⟨(centralProjRel_dom_eq_iff hProj (isFlat_of_isLine hB) hoA hoB).mpr hA_sub,
    (centralProjRel_rng_eq_iff hProj (isFlat_of_isLine hA) hoA hoB).mpr hB_sub⟩

end Liner
