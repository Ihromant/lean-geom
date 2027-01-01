import Mathlib.Data.Fin.VecNotation
import LeanGeom.Liner.Isomorphisms
import LeanGeom.Liner.Pappian
import LeanGeom.Liner.Completion

/-!
# Duality in Projective Planes (Chapter 34, §34.1)

Formalizes projective planes (Definition 34.1.1), the dual projective plane `DualPlane P`,
the Duality Principle / double duality, self-dual and self-polar projective planes
(Definition 34.1.2), and Theorem 34.1.3 (every Pappian projective plane is self-polar
and hence self-dual).
-/

namespace Liner

open scoped Cardinal

universe u

section ProjectivePlane

/-- Definition 34.1.1: A projective plane is a 3-long projective liner of rank 3. -/
def IsProjectivePlane (P : Type u) [Liner P] : Prop :=
  IsLong P 3 ∧ IsProjective P ∧ IsPlaneLiner P

lemma IsProjectivePlane.isLong_three {P : Type u} [Liner P] (hPP : IsProjectivePlane P) :
    IsLong P 3 := hPP.1

lemma IsProjectivePlane.isProjective {P : Type u} [Liner P] (hPP : IsProjectivePlane P) :
    IsProjective P := hPP.2.1

lemma IsProjectivePlane.isPlaneLiner {P : Type u} [Liner P] (hPP : IsProjectivePlane P) :
    IsPlaneLiner P := hPP.2.2

lemma IsProjectivePlane.isPlane_univ {P : Type u} [Liner P] (hPP : IsProjectivePlane P) :
    IsPlane (Set.univ : Set P) := ⟨isFlat_univ, hPP.2.2⟩

lemma IsProjectivePlane.isRanked {P : Type u} [Liner P] (hPP : IsProjectivePlane P) :
    IsRanked P := (isRanked_and_hasExchange_of_isProjective hPP.isProjective).1

lemma IsProjectivePlane.hasExchange {P : Type u} [Liner P] (hPP : IsProjectivePlane P) :
    HasExchange P := (isRanked_and_hasExchange_of_isProjective hPP.isProjective).2

lemma IsProjectivePlane.isKRanked_three {P : Type u} [Liner P] (hPP : IsProjectivePlane P) :
    IsKRanked P 3 := hPP.isRanked.isKRanked 3

lemma LinerEquiv.isProjectivePlane_iff {P Q : Type u} [Liner P] [Liner Q]
    (e : LinerEquiv P Q) : IsProjectivePlane P ↔ IsProjectivePlane Q := by
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => ⟨?_, ?_, ?_⟩⟩
  · intro S hS
    have hpre : IsLine (e.symm '' S) := (e.symm.isLine_image_iff S).mpr hS
    have h3 := h.1 _ hpre
    have heq : #(e.symm '' S) = #S := Cardinal.mk_image_eq e.symm.injective
    rwa [heq] at h3
  · exact (parallelity_invariance e 0).1.mp h.2.1
  · unfold IsPlaneLiner at h ⊢
    have heq : e '' (Set.univ : Set P) = Set.univ := Set.image_univ_of_surjective e.surjective
    rw [← heq, e.rank_image]; exact h.2.2
  · intro S hS
    have himg : IsLine (e '' S) := (e.isLine_image_iff S).mpr hS
    have h3 := h.1 _ himg
    have heq : #(e '' S) = #S := Cardinal.mk_image_eq e.injective
    rwa [heq] at h3
  · exact (parallelity_invariance e 0).1.mpr h.2.1
  · have h2 := h.2.2
    unfold IsPlaneLiner at h2 ⊢
    have heq : e '' (Set.univ : Set P) = Set.univ := Set.image_univ_of_surjective e.surjective
    rw [← heq, e.rank_image] at h2
    exact h2

/-- Any two distinct lines in a projective plane intersect in a unique point. -/
lemma IsProjectivePlane.existsUnique_inter {P : Type u} [Liner P] (hPP : IsProjectivePlane P)
    {L₁ L₂ : Set P} (hL₁ : IsLine L₁) (hL₂ : IsLine L₂) (hne : L₁ ≠ L₂) :
    ∃! p : P, p ∈ L₁ ∩ L₂ := by
  obtain ⟨t, ht⟩ := projective_inter_unique_of_subset_plane hPP.isProjective hPP.isPlane_univ
    hL₁ hL₂ (Set.subset_univ _) (Set.subset_univ _) hne
  refine ⟨t, by rw [ht]; exact Set.mem_singleton t, fun x hx => ?_⟩
  rw [ht] at hx; exact Set.mem_singleton_iff.mp hx

/-- No line in a projective plane contains all points. -/
lemma IsProjectivePlane.exists_not_mem_line {P : Type u} [Liner P] (hPP : IsProjectivePlane P)
    {L : Set P} (hL : IsLine L) : ∃ p : P, p ∉ L := by
  by_contra h
  push Not at h
  have hLu : L = Set.univ := Set.eq_univ_iff_forall.mpr h
  have hrk2 : rank L = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
  rw [hLu, hPP.isPlaneLiner] at hrk2
  norm_num at hrk2

/-- No point in a projective plane belongs to all lines. -/
lemma IsProjectivePlane.exists_line_not_mem {P : Type u} [Liner P] (hPP : IsProjectivePlane P)
    (p : P) : ∃ L : Set P, IsLine L ∧ p ∉ L := by
  obtain ⟨Λ, hΛ, -, x, -, hxΛ⟩ := exists_line_and_point_not_mem_of_isPlane hPP.isPlane_univ
  by_cases hp : p ∈ Λ
  · obtain ⟨y, hyΛ, hyp⟩ := hΛ.exists_ne p
    have hxy : x ≠ y := fun h => hxΛ (h ▸ hyΛ)
    refine ⟨line x y, ⟨x, y, hxy, rfl⟩, fun hp_xy => ?_⟩
    have hline : line y p = Λ := hΛ.line_eq hyΛ hp hyp
    have hx_yp : x ∈ line y p := mem_line_left_of_mem hp_xy hyp
    rw [hline] at hx_yp
    exact hxΛ hx_yp
  · exact ⟨Λ, hΛ, hp⟩

/-- Every line in a projective plane is a hyperplane of `Set.univ`. -/
lemma IsProjectivePlane.isHyperplane_iff_isLine {P : Type u} [Liner P]
    (hPP : IsProjectivePlane P) (L : Set P) :
    IsHyperplane L Set.univ ↔ IsLine L := by
  constructor
  · intro hH
    have hrel : relRank L Set.univ = 1 := relRank_eq_one_of_isHyperplane hH
    have hsub : flatHull L ⊆ flatHull (Set.univ : Set P) := by
      rw [flatHull_eq_self hH.1, flatHull_eq_self isFlat_univ]
      exact Set.subset_univ _
    have hadd : rank (Set.univ : Set P) = rank L + relRank L Set.univ :=
      rank_eq_add_relRank hsub (hasKExchange_of_hasExchange hPP.hasExchange _)
    rw [hPP.isPlaneLiner, hrel] at hadd
    have hrk2 : rank L = 2 := by
      have h21 : (3 : Cardinal.{u}) = 2 + 1 := by norm_num
      rw [h21] at hadd
      exact (cardinal_add_right_cancel hadd (Or.inl (by simp))).symm
    exact (isLine_iff_isFlat_and_rank_eq_two L).mpr ⟨hH.1, hrk2⟩
  · intro hL
    have hF : IsFlat L := isFlat_of_isLine hL
    rw [isHyperplane_iff_relRank_eq_one isFlat_univ hF (Set.subset_univ _)
      (hPP.isRanked.isKRanked _)]
    have hsub : flatHull L ⊆ flatHull (Set.univ : Set P) := by
      rw [flatHull_eq_self hF, flatHull_eq_self isFlat_univ]
      exact Set.subset_univ _
    have hadd : rank (Set.univ : Set P) = rank L + relRank L Set.univ :=
      rank_eq_add_relRank hsub (hasKExchange_of_hasExchange hPP.hasExchange _)
    rw [hPP.isPlaneLiner, ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2] at hadd
    have h21 : (3 : Cardinal.{u}) = 2 + 1 := by norm_num
    rw [h21] at hadd
    exact (cardinal_add_left_cancel hadd (Or.inl (by simp))).symm

/-- A projective plane is nonempty. -/
lemma IsProjectivePlane.nonempty {P : Type u} [Liner P] (hPP : IsProjectivePlane P) :
    Nonempty P := by
  obtain ⟨L, hL, -, x, -, -⟩ := exists_line_and_point_not_mem_of_isPlane hPP.isPlane_univ
  exact ⟨x⟩

end ProjectivePlane

section DualPlane

/-- The carrier of the dual projective plane: the set of all lines of `P`. -/
abbrev DualPlane (P : Type u) [Liner P] : Type u := {L : Set P // IsLine L}

/-- The pencil of lines through `p` viewed as a subset of `DualPlane P`. -/
def dualPencil {P : Type u} [Liner P] (p : P) : Set (DualPlane P) :=
  {L : DualPlane P | p ∈ L.1}

lemma mem_dualPencil_iff {P : Type u} [Liner P] {p : P} {L : DualPlane P} :
    L ∈ dualPencil p ↔ p ∈ L.1 := Iff.rfl

/-- The family of lines of the dual projective plane. -/
def dualLineFamily (P : Type u) [Liner P] : Set (Set (DualPlane P)) :=
  Set.range (dualPencil (P := P))

lemma dualPencil_injective {P : Type u} [Liner P] (hPP : IsProjectivePlane P) :
    Function.Injective (dualPencil (P := P)) := by
  intro p q hpq
  by_contra hne
  obtain ⟨x, hx⟩ := hPP.exists_not_mem_line (L := line p q) ⟨p, q, hne, rfl⟩
  have hpx : p ≠ x := fun h => hx (h ▸ (refl_left p q))
  have hL : (⟨line p x, ⟨p, x, hpx, rfl⟩⟩ : DualPlane P) ∈ dualPencil p := refl_left p x
  rw [hpq] at hL
  exact hx (mem_line_right_of_mem hL hne)

lemma dualLineFamily_hL1 {P : Type u} [Liner P] (hPP : IsProjectivePlane P)
    (L₁ L₂ : DualPlane P) (hne : L₁ ≠ L₂) :
    ∃! S : Set (DualPlane P), S ∈ dualLineFamily P ∧ L₁ ∈ S ∧ L₂ ∈ S := by
  have hne' : L₁.1 ≠ L₂.1 := fun h => hne (Subtype.ext h)
  obtain ⟨p, ⟨hp₁, hp₂⟩, hp_uniq⟩ := hPP.existsUnique_inter L₁.2 L₂.2 hne'
  refine ⟨dualPencil p, ⟨⟨p, rfl⟩, hp₁, hp₂⟩, ?_⟩
  rintro S ⟨⟨q, rfl⟩, hq₁, hq₂⟩
  have hqp : q = p := hp_uniq q ⟨hq₁, hq₂⟩
  rw [hqp]

lemma dualLineFamily_hL2 {P : Type u} [Liner P] (hPP : IsProjectivePlane P)
    (S : Set (DualPlane P)) (hS : S ∈ dualLineFamily P) :
    ∃ L₁ L₂ : DualPlane P, L₁ ≠ L₂ ∧ L₁ ∈ S ∧ L₂ ∈ S := by
  obtain ⟨p, rfl⟩ := hS
  obtain ⟨M, hM, hpM⟩ := hPP.exists_line_not_mem p
  obtain ⟨a, haM, b, hbM, hab⟩ := hM.exists_two_ne
  have hpa : p ≠ a := fun h => hpM (h ▸ haM)
  have hpb : p ≠ b := fun h => hpM (h ▸ hbM)
  refine ⟨⟨line p a, ⟨p, a, hpa, rfl⟩⟩, ⟨line p b, ⟨p, b, hpb, rfl⟩⟩, ?_,
    refl_left p a, refl_left p b⟩
  intro heq
  have hline : line p a = line p b := congrArg Subtype.val heq
  have hb_pa : b ∈ line p a := hline ▸ refl_right p b
  have hp_ab : p ∈ line a b := mem_line_left_of_mem hb_pa hab
  rw [hM.line_eq haM hbM hab] at hp_ab
  exact hpM hp_ab

/-- The liner structure on the dual projective plane `DualPlane P`. -/
@[instance_reducible]
def dualLiner {P : Type u} [Liner P] (hPP : IsProjectivePlane P) : Liner (DualPlane P) :=
  ofLineFamily (dualLineFamily P) (dualLineFamily_hL1 hPP) (dualLineFamily_hL2 hPP)

lemma dualLiner_isLine_iff {P : Type u} [Liner P] (hPP : IsProjectivePlane P)
    (S : Set (DualPlane P)) :
    letI := dualLiner hPP
    IsLine S ↔ ∃ p : P, S = dualPencil p := by
  let := dualLiner hPP
  rw [dualLiner, ofLineFamily_isLine_iff]
  exact ⟨fun ⟨p, hp⟩ => ⟨p, hp.symm⟩, fun ⟨p, hp⟩ => ⟨p, hp.symm⟩⟩

lemma dualLiner_isLine_dualPencil {P : Type u} [Liner P] (hPP : IsProjectivePlane P) (p : P) :
    letI := dualLiner hPP
    IsLine (dualPencil p) :=
  (dualLiner_isLine_iff hPP _).mpr ⟨p, rfl⟩

lemma dualLiner_line_eq {P : Type u} [Liner P] (hPP : IsProjectivePlane P)
    {L₁ L₂ : DualPlane P} {p : P} (h1 : p ∈ L₁.1) (h2 : p ∈ L₂.1) (hne : L₁ ≠ L₂) :
    letI := dualLiner hPP
    line L₁ L₂ = dualPencil p :=
  ofLineFamily_line_eq (dualLineFamily P) (dualLineFamily_hL1 hPP) (dualLineFamily_hL2 hPP)
    ⟨p, rfl⟩ h1 h2 hne

/-- The dual of a projective plane is a projective plane. -/
theorem dualLiner_isProjectivePlane {P : Type u} [Liner P] (hPP : IsProjectivePlane P) :
    letI := dualLiner hPP
    IsProjectivePlane (DualPlane P) := by
  let := dualLiner hPP
  refine ⟨?_, ?_, ?_⟩
  · -- 3-long
    intro S hS
    obtain ⟨p, rfl⟩ := (dualLiner_isLine_iff hPP S).mp hS
    obtain ⟨M, hM, hpM⟩ := hPP.exists_line_not_mem p
    have hM3 : (3 : Cardinal.{u}) ≤ #M := hPP.isLong_three M hM
    let f : M → dualPencil p := fun x =>
      ⟨⟨line p x.1, ⟨p, x.1, fun h => hpM (h ▸ x.2), rfl⟩⟩, refl_left p x.1⟩
    have hf : Function.Injective f := by
      intro x y hxy
      have hline : line p x.1 = line p y.1 := congrArg (fun z => z.1.1) hxy
      by_contra hne
      have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
      have hy_px : y.1 ∈ line p x.1 := hline ▸ refl_right p y.1
      have hp_xy : p ∈ line x.1 y.1 := mem_line_left_of_mem hy_px hne'
      rw [hM.line_eq x.2 y.2 hne'] at hp_xy
      exact hpM hp_xy
    exact le_trans hM3 (Cardinal.mk_le_of_injective hf)
  · -- Projective
    intro O X Y Q hQ V hV
    by_cases hV_eq : V = O
    · exact ⟨O, by rw [hV_eq]; exact refl_left O Q, refl_left O X⟩
    by_cases hQ_eq : Q = X
    · exact ⟨X, by rw [hQ_eq]; exact refl_right V X, refl_right O X⟩
    by_cases hOX : O = X
    · have hQ' : Q ∈ line O Y := by rwa [hOX]
      have hline : line V Q = line O Y := line_eq_of_mem hV.1 hQ' hV.2
      exact ⟨O, hline ▸ refl_left O Y, refl_left O X⟩
    -- Now `line V Q` and `line O X` are two lines in `DualPlane P`, hence pencils `dualPencil a`,
    -- `dualPencil b`. If `a = b`, `V ∈ line O X`; if `a ≠ b`, `line a b` lies in both!
    have hVQ_ne : V ≠ Q := fun h => hV.2 h
    obtain ⟨a, ha⟩ := (dualLiner_isLine_iff hPP (line V Q)).mp ⟨V, Q, hVQ_ne, rfl⟩
    obtain ⟨b, hb⟩ := (dualLiner_isLine_iff hPP (line O X)).mp ⟨O, X, hOX, rfl⟩
    by_cases hab : a = b
    · refine ⟨V, refl_left V Q, ?_⟩
      rw [hb, ← hab, ← ha]; exact refl_left V Q
    · refine ⟨⟨line a b, ⟨a, b, hab, rfl⟩⟩, ?_, ?_⟩
      · rw [ha]; exact refl_left a b
      · rw [hb]; exact refl_right a b
  · -- Rank 3 (`IsPlaneLiner`)
    obtain ⟨p₀⟩ := hPP.nonempty
    obtain ⟨M, hM, hp₀M⟩ := hPP.exists_line_not_mem p₀
    obtain ⟨a, haM, b, hbM, hab⟩ := hM.exists_two_ne
    have hpa : p₀ ≠ a := fun h => hp₀M (h ▸ haM)
    have hpb : p₀ ≠ b := fun h => hp₀M (h ▸ hbM)
    let L₁ : DualPlane P := ⟨M, hM⟩
    let L₂ : DualPlane P := ⟨line p₀ a, ⟨p₀, a, hpa, rfl⟩⟩
    let L₃ : DualPlane P := ⟨line p₀ b, ⟨p₀, b, hpb, rfl⟩⟩
    have hL₁₂ : L₁ ≠ L₂ := fun h => by
      have hval : M = line p₀ a := congrArg Subtype.val h
      exact hp₀M (hval ▸ refl_left p₀ a)
    have hL₃_not : L₃ ∉ line L₁ L₂ := by
      have hline : line L₁ L₂ = dualPencil a := dualLiner_line_eq hPP haM (refl_right p₀ a) hL₁₂
      rw [hline]; intro ha3
      have hline_eq : line p₀ b = line a b := by
        have h1 : a ∈ line p₀ b := ha3
        exact (line_eq_of_mem h1 (refl_right p₀ b) hab).symm
      rw [hM.line_eq haM hbM hab] at hline_eq
      exact hp₀M (hline_eq ▸ refl_left p₀ b)
    have hspan : flatHull ({L₁, L₂, L₃} : Set (DualPlane P)) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr (fun L => ?_)
      by_cases hL1 : L = L₁
      · exact hL1 ▸ subset_flatHull _ (by simp)
      obtain ⟨x, ⟨hxL, hxM⟩, -⟩ := hPP.existsUnique_inter L.2 hM (fun h => hL1 (Subtype.ext h))
      by_cases hxp : x = p₀
      · exact absurd (hxp ▸ hxM) hp₀M
      let L' : DualPlane P := ⟨line p₀ x, ⟨p₀, x, Ne.symm hxp, rfl⟩⟩
      have hL'23 : L' ∈ line L₂ L₃ := by
        have h23 : L₂ ≠ L₃ := fun h => hL₃_not (h ▸ refl_right L₁ L₂)
        rw [dualLiner_line_eq hPP (refl_left p₀ a) (refl_left p₀ b) h23]
        exact refl_left p₀ x
      have hL'_mem : L' ∈ flatHull ({L₁, L₂, L₃} : Set (DualPlane P)) :=
        isFlat_flatHull _ _ (subset_flatHull _ (by simp)) _ (subset_flatHull _ (by simp)) hL'23
      by_cases hLL' : L = L'
      · exact hLL' ▸ hL'_mem
      have hL₁L' : L₁ ≠ L' := fun h => by
        have hval : M = line p₀ x := congrArg Subtype.val h
        exact hp₀M (hval ▸ refl_left p₀ x)
      have hL_in : L ∈ line L₁ L' := by
        rw [dualLiner_line_eq hPP hxM (refl_right p₀ x) hL₁L']
        exact hxL
      exact isFlat_flatHull _ _ (subset_flatHull _ (by simp)) _ hL'_mem hL_in
    have hplane : IsPlane (flatHull (insert L₃ (line L₁ L₂))) :=
      isPlane_flatHull_insert ⟨L₁, L₂, hL₁₂, rfl⟩ hL₃_not
    have heq : flatHull (insert L₃ (line L₁ L₂)) = Set.univ := by
      rw [← flatHull_pair L₁ L₂, flatHull_insert_flatHull]
      convert hspan using 2; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [heq] at hplane
    exact hplane.2

/-- Double duality: `P` is canonically isomorphic to `DualPlane (DualPlane P)`. -/
noncomputable def doubleDualEquiv {P : Type u} [Liner P] (hPP : IsProjectivePlane P) :
    letI := dualLiner hPP
    letI := dualLiner (dualLiner_isProjectivePlane hPP)
    LinerEquiv P (DualPlane (DualPlane P)) := by
  letI := dualLiner hPP
  letI := dualLiner (dualLiner_isProjectivePlane hPP)
  let f : P → DualPlane (DualPlane P) := fun p => ⟨dualPencil p, dualLiner_isLine_dualPencil hPP p⟩
  have hf_inj : Function.Injective f := fun p q hpq =>
    dualPencil_injective hPP (congrArg Subtype.val hpq)
  have hf_surj : Function.Surjective f := by
    intro S
    obtain ⟨p, hp⟩ := (dualLiner_isLine_iff hPP S.1).mp S.2
    exact ⟨p, Subtype.ext hp.symm⟩
  have hf_bij : Function.Bijective f := ⟨hf_inj, hf_surj⟩
  have hf_lines : ∀ L : Set P, IsLine L → IsLine (f '' L) := by
    intro L hL
    have himg : f '' L = dualPencil (⟨L, hL⟩ : DualPlane P) := by
      ext S
      simp only [Set.mem_image, mem_dualPencil_iff]
      constructor
      · rintro ⟨p, hpL, rfl⟩; exact hpL
      · intro hLS
        obtain ⟨p, hp⟩ := (dualLiner_isLine_iff hPP S.1).mp S.2
        refine ⟨p, ?_, Subtype.ext hp.symm⟩
        rw [hp] at hLS; exact hLS
    rw [himg]
    exact dualLiner_isLine_dualPencil (dualLiner_isProjectivePlane hPP) ⟨L, hL⟩
  have hf_L : ∀ x y z : P, L (f x) (f y) (f z) ↔ L x y z :=
    ((isFlatFun_tfae_of_bijective hf_bij).out 3 2).mp hf_lines
  exact { Equiv.ofBijective f hf_bij with map_L_iff := fun {x y z} => hf_L x y z }

end DualPlane

section SelfDualSelfPolar

/-- Definition 34.1.2 (1): A projective plane is self-dual if it is isomorphic to its dual. -/
def IsSelfDual (P : Type u) [Liner P] (hPP : IsProjectivePlane P) : Prop :=
  letI := dualLiner hPP
  Nonempty (LinerEquiv P (DualPlane P))

/-- Definition 34.1.2 (2): A projective plane is self-polar if there exists an isomorphism
`F : P ≃ DualPlane P` such that `x ∈ F y ↔ y ∈ F x` for all `x, y : P`. -/
def IsSelfPolar (P : Type u) [Liner P] (hPP : IsProjectivePlane P) : Prop :=
  letI := dualLiner hPP
  ∃ F : LinerEquiv P (DualPlane P), ∀ x y : P, x ∈ (F y).1 ↔ y ∈ (F x).1

lemma IsSelfPolar.isSelfDual {P : Type u} [Liner P] {hPP : IsProjectivePlane P}
    (h : IsSelfPolar P hPP) : IsSelfDual P hPP :=
  let ⟨F, _⟩ := h; ⟨F⟩

/-- Transfer `IsSelfPolar` across a `LinerEquiv`. -/
lemma isSelfPolar_of_linerEquiv {P Q : Type u} [Liner P] [Liner Q]
    (hPP : IsProjectivePlane P) (hPQ : IsProjectivePlane Q)
    (e : LinerEquiv P Q) (hQ : IsSelfPolar Q hPQ) : IsSelfPolar P hPP := by
  let := dualLiner hPP
  let := dualLiner hPQ
  obtain ⟨F, hF⟩ := hQ
  let Gfun : P → DualPlane P := fun x =>
    ⟨e.symm '' (F (e x)).1, (e.symm.isLine_image_iff _).mpr (F (e x)).2⟩
  have hG_bij : Function.Bijective Gfun := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have h1 : e.symm '' (F (e x)).1 = e.symm '' (F (e y)).1 := congrArg Subtype.val hxy
      have h2 : (F (e x)).1 = (F (e y)).1 := Set.image_injective.mpr e.symm.injective h1
      exact e.injective (F.injective (Subtype.ext h2))
    · intro L
      let L' : DualPlane Q := ⟨e '' L.1, (e.isLine_image_iff L.1).mpr L.2⟩
      refine ⟨e.symm (F.symm L'), Subtype.ext ?_⟩
      change e.symm '' (F (e (e.symm (F.symm L')))).1 = L.1
      rw [e.apply_symm_apply, F.apply_symm_apply]
      exact e.symm.image_symm_image L.1
  have hG_lines : ∀ L : Set P, IsLine L → IsLine (Gfun '' L) := by
    intro L hL
    have hL' : IsLine (e '' L) := (e.isLine_image_iff L).mpr hL
    have hFL' : IsLine (F '' (e '' L)) := (F.isLine_image_iff _).mpr hL'
    obtain ⟨q, hq⟩ := (dualLiner_isLine_iff hPQ _).mp hFL'
    have himg : Gfun '' L = dualPencil (e.symm q) := by
      ext M
      simp only [Set.mem_image, mem_dualPencil_iff]
      constructor
      · rintro ⟨x, hxL, rfl⟩
        have hFex : F (e x) ∈ dualPencil q := hq ▸ ⟨e x, ⟨x, hxL, rfl⟩, rfl⟩
        exact ⟨q, hFex, rfl⟩
      · intro hqM
        let M' : DualPlane Q := ⟨e '' M.1, (e.isLine_image_iff M.1).mpr M.2⟩
        have hM' : M' ∈ dualPencil q := ⟨e.symm q, hqM, e.apply_symm_apply q⟩
        rw [← hq] at hM'
        obtain ⟨y, ⟨x, hxL, rfl⟩, hy⟩ := hM'
        refine ⟨x, hxL, Subtype.ext ?_⟩
        change e.symm '' (F (e x)).1 = M.1
        rw [hy]
        exact e.symm.image_symm_image M.1
    rw [himg]
    exact dualLiner_isLine_dualPencil hPP (e.symm q)
  have hG_L : ∀ x y z : P, L (Gfun x) (Gfun y) (Gfun z) ↔ L x y z :=
    ((isFlatFun_tfae_of_bijective hG_bij).out 3 2).mp hG_lines
  refine ⟨{ Equiv.ofBijective Gfun hG_bij with map_L_iff := fun {x y z} => hG_L x y z },
    fun x y => ?_⟩
  change x ∈ e.symm '' (F (e y)).1 ↔ y ∈ e.symm '' (F (e x)).1
  have hmem : ∀ (a : P) (S : Set Q), a ∈ e.symm '' S ↔ e a ∈ S := by
    intro a S
    constructor
    · rintro ⟨b, hb, rfl⟩; rwa [e.apply_symm_apply]
    · intro ha; exact ⟨e a, ha, e.symm_apply_apply a⟩
  rw [hmem, hmem]
  exact hF (e x) (e y)

end SelfDualSelfPolar

section PappianSelfPolar

private def dot3 {R : Type u} [Field R] (a x : Fin 3 → R) : R :=
  a 0 * x 0 + a 1 * x 1 + a 2 * x 2

private lemma dot3_comm {R : Type u} [Field R] (a x : Fin 3 → R) : dot3 a x = dot3 x a := by
  unfold dot3; ring

private lemma dot3_smul_right {R : Type u} [Field R] (a x : Fin 3 → R) (r : R) :
    dot3 a (r • x) = r * dot3 a x := by
  unfold dot3; simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma dot3_add_right {R : Type u} [Field R] (a x y : Fin 3 → R) :
    dot3 a (x + y) = dot3 a x + dot3 a y := by
  unfold dot3; simp only [Pi.add_apply]; ring

private def perpSubmodule {R : Type u} [Field R] (v : Fin 3 → R) : Submodule R (Fin 3 → R) where
  carrier := {x | dot3 v x = 0}
  add_mem' := fun hx hy => by
    change dot3 v (_ + _) = 0; rw [dot3_add_right, hx, hy, add_zero]
  zero_mem' := by change dot3 v 0 = 0; unfold dot3; simp
  smul_mem' := fun r _ hx => by
    change dot3 v (r • _) = 0; rw [dot3_smul_right, hx, mul_zero]

private lemma perpSubmodule_eq_span_pair {R : Type u} [Field R] {v : Fin 3 → R} (hv : v ≠ 0) :
    ∃ (u₁ u₂ : Fin 3 → R) (_ : u₁ ≠ 0) (_ : u₂ ≠ 0),
      Submodule.span R {u₁} ≠ Submodule.span R {u₂} ∧
      perpSubmodule v = Submodule.span R {u₁} ⊔ Submodule.span R {u₂} := by
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h; push Not at h; apply hv; ext i; fin_cases i <;> simp [h]
  rcases hne with h0 | h1 | h2
  · let u₁ : Fin 3 → R := ![-v 1, v 0, 0]
    let u₂ : Fin 3 → R := ![-v 2, 0, v 0]
    have hu₁ : u₁ ≠ 0 := fun h => h0 (by simpa [u₁] using congrFun h 1)
    have hu₂ : u₂ ≠ 0 := fun h => h0 (by simpa [u₂] using congrFun h 2)
    have hsp : Submodule.span R {u₁} ≠ Submodule.span R {u₂} := by
      intro heq
      have hmem : u₁ ∈ Submodule.span R {u₂} := heq ▸ Submodule.subset_span rfl
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨r, hr⟩ := hmem
      have h1' : r * 0 = v 0 := by simpa [u₁, u₂] using congrFun hr 1
      rw [mul_zero] at h1'; exact h0 h1'.symm
    refine ⟨u₁, u₂, hu₁, hu₂, hsp, le_antisymm ?_ ?_⟩
    · intro x hx
      rw [Submodule.mem_sup]
      refine ⟨(x 1 * (v 0)⁻¹) • u₁, Submodule.smul_mem _ _ (Submodule.subset_span rfl),
        (x 2 * (v 0)⁻¹) • u₂, Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
      ext i; fin_cases i
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₁, u₂]
        have hx' : v 0 * x 0 + v 1 * x 1 + v 2 * x 2 = 0 := hx
        have h0x : v 0 * x 0 = -(v 1 * x 1 + v 2 * x 2) := by
          linear_combination hx'
        calc x 1 * (v 0)⁻¹ * -v 1 + x 2 * (v 0)⁻¹ * -v 2
            = (-(v 1 * x 1 + v 2 * x 2)) * (v 0)⁻¹ := by ring
          _ = (v 0 * x 0) * (v 0)⁻¹ := by rw [h0x]
          _ = x 0 := by field_simp
      · simp [u₁, u₂, mul_assoc, inv_mul_cancel₀ h0]
      · simp [u₁, u₂, mul_assoc, inv_mul_cancel₀ h0]
    · refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ rfl; change dot3 v u₁ = 0; unfold dot3; simp [u₁]; ring
      · rintro _ rfl; change dot3 v u₂ = 0; unfold dot3; simp [u₂]; ring
  · let u₁ : Fin 3 → R := ![v 1, -v 0, 0]
    let u₂ : Fin 3 → R := ![0, -v 2, v 1]
    have hu₁ : u₁ ≠ 0 := fun h => h1 (by simpa [u₁] using congrFun h 0)
    have hu₂ : u₂ ≠ 0 := fun h => h1 (by simpa [u₂] using congrFun h 2)
    have hsp : Submodule.span R {u₁} ≠ Submodule.span R {u₂} := by
      intro heq
      have hmem : u₁ ∈ Submodule.span R {u₂} := heq ▸ Submodule.subset_span rfl
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨r, hr⟩ := hmem
      have h0' : r * 0 = v 1 := by simpa [u₁, u₂] using congrFun hr 0
      rw [mul_zero] at h0'; exact h1 h0'.symm
    refine ⟨u₁, u₂, hu₁, hu₂, hsp, le_antisymm ?_ ?_⟩
    · intro x hx
      rw [Submodule.mem_sup]
      refine ⟨(x 0 * (v 1)⁻¹) • u₁, Submodule.smul_mem _ _ (Submodule.subset_span rfl),
        (x 2 * (v 1)⁻¹) • u₂, Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
      ext i; fin_cases i
      · simp [u₁, u₂, mul_assoc, inv_mul_cancel₀ h1]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₁, u₂]
        have hx' : v 0 * x 0 + v 1 * x 1 + v 2 * x 2 = 0 := hx
        have h1x : v 1 * x 1 = -(v 0 * x 0 + v 2 * x 2) := by linear_combination hx'
        calc x 0 * (v 1)⁻¹ * -v 0 + x 2 * (v 1)⁻¹ * -v 2
            = (-(v 0 * x 0 + v 2 * x 2)) * (v 1)⁻¹ := by ring
          _ = (v 1 * x 1) * (v 1)⁻¹ := by rw [h1x]
          _ = x 1 := by field_simp
      · simp [u₁, u₂, mul_assoc, inv_mul_cancel₀ h1]
    · refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ rfl; change dot3 v u₁ = 0; unfold dot3; simp [u₁]; ring
      · rintro _ rfl; change dot3 v u₂ = 0; unfold dot3; simp [u₂]; ring
  · let u₁ : Fin 3 → R := ![v 2, 0, -v 0]
    let u₂ : Fin 3 → R := ![0, v 2, -v 1]
    have hu₁ : u₁ ≠ 0 := fun h => h2 (by simpa [u₁] using congrFun h 0)
    have hu₂ : u₂ ≠ 0 := fun h => h2 (by simpa [u₂] using congrFun h 1)
    have hsp : Submodule.span R {u₁} ≠ Submodule.span R {u₂} := by
      intro heq
      have hmem : u₁ ∈ Submodule.span R {u₂} := heq ▸ Submodule.subset_span rfl
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨r, hr⟩ := hmem
      have h0' : r * 0 = v 2 := by simpa [u₁, u₂] using congrFun hr 0
      rw [mul_zero] at h0'; exact h2 h0'.symm
    refine ⟨u₁, u₂, hu₁, hu₂, hsp, le_antisymm ?_ ?_⟩
    · intro x hx
      rw [Submodule.mem_sup]
      refine ⟨(x 0 * (v 2)⁻¹) • u₁, Submodule.smul_mem _ _ (Submodule.subset_span rfl),
        (x 1 * (v 2)⁻¹) • u₂, Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
      ext i; fin_cases i
      · simp [u₁, u₂, mul_assoc, inv_mul_cancel₀ h2]
      · simp [u₁, u₂, mul_assoc, inv_mul_cancel₀ h2]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₁, u₂]
        have hx' : v 0 * x 0 + v 1 * x 1 + v 2 * x 2 = 0 := hx
        have h2x : v 2 * x 2 = -(v 0 * x 0 + v 1 * x 1) := by linear_combination hx'
        calc x 0 * (v 2)⁻¹ * -v 0 + x 1 * (v 2)⁻¹ * -v 1
            = (-(v 0 * x 0 + v 1 * x 1)) * (v 2)⁻¹ := by ring
          _ = (v 2 * x 2) * (v 2)⁻¹ := by rw [h2x]
          _ = x 2 := by field_simp
    · refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ rfl; change dot3 v u₁ = 0; unfold dot3; simp [u₁]; ring
      · rintro _ rfl; change dot3 v u₂ = 0; unfold dot3; simp [u₂]; ring

private lemma projSpace_fin3_isProjectivePlane (R : Type u) [Field R] :
    letI := projSpaceLiner R (Fin 3 → R)
    IsProjectivePlane (ProjSpace R (Fin 3 → R)) := by
  let := projSpaceLiner R (Fin 3 → R)
  refine ⟨projSpaceLiner_isLong_three R (Fin 3 → R), projSpaceLiner_isProjective R (Fin 3 → R), ?_⟩
  unfold IsPlaneLiner
  let e : Fin 3 → (Fin 3 → R) := fun i => Pi.single i 1
  have hinj : Function.Injective e := by
    intro i j hij; by_contra hne
    have := congrFun hij i; simp [e, Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
  have hB : IsRBase (R := R) (Set.range e) := by
    classical
    intro x
    let : Fintype (Set.range e) := Set.fintypeRange e
    let f : Set.range e →₀ R :=
      Finsupp.onFinset Finset.univ
        (fun b => x (Classical.choose (show ∃ j, e j = b.1 from b.2)))
        (fun _ _ => Finset.mem_univ _)
    refine ⟨f, ?_, ?_⟩
    · ext i
      rw [Finsupp.sum_fintype f _ (fun b => zero_smul R (b : Fin 3 → R))]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (⟨e i, i, rfl⟩ : Set.range e)]
      · have hch : Classical.choose (show ∃ j, e j = e i from ⟨i, rfl⟩) = i :=
          hinj (Classical.choose_spec (show ∃ j, e j = e i from ⟨i, rfl⟩))
        change x (Classical.choose (show ∃ j, e j = e i from ⟨i, rfl⟩)) * e i i = x i
        rw [hch]; simp [e]
      · intro b _ hne
        obtain ⟨j, hj⟩ := b.2
        have hji : j ≠ i := fun h => hne (Subtype.ext (by rw [← hj, h]))
        simp [← hj, e, Pi.single_eq_of_ne (Ne.symm hji)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro g hg
      ext b
      obtain ⟨i, hi⟩ := b.2
      have hgi := congrFun hg i
      rw [Finsupp.sum_fintype g _ (fun b => zero_smul R (b : Fin 3 → R))] at hgi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hgi
      rw [Finset.sum_eq_single b] at hgi
      · have hch : Classical.choose (show ∃ j, e j = b.1 from b.2) = i :=
          hinj ((Classical.choose_spec (show ∃ j, e j = b.1 from b.2)).trans hi.symm)
        change g b = x (Classical.choose (show ∃ j, e j = b.1 from b.2))
        rw [hch]
        rw [← hi] at hgi
        simpa [e] using hgi
      · intro c _ hcb
        obtain ⟨j, hj⟩ := c.2
        have hji : j ≠ i := fun h => hcb (Subtype.ext (by rw [← hj, h, hi]))
        simp [← hj, e, Pi.single_eq_of_ne (Ne.symm hji)]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [← mk_eq_rank_projSpace_of_isRBase hB]
  have hcard : #(Set.range e) = #(ULift.{u} (Fin 3)) :=
    Cardinal.mk_congr ((Equiv.ofInjective e hinj).symm.trans Equiv.ulift.symm)
  rw [hcard]; simp

private theorem projSpace_fin3_isSelfPolar (R : Type u) [Field R] :
    letI := projSpaceLiner R (Fin 3 → R)
    IsSelfPolar (ProjSpace R (Fin 3 → R)) (projSpace_fin3_isProjectivePlane R) := by
  let := projSpaceLiner R (Fin 3 → R)
  let hPP := projSpace_fin3_isProjectivePlane R
  let := dualLiner hPP
  let Fset : ProjSpace R (Fin 3 → R) → Set (ProjSpace R (Fin 3 → R)) :=
    fun V => {W | ∀ a ∈ V.1, ∀ x ∈ W.1, dot3 a x = 0}
  have hFset_eq : ∀ (v : Fin 3 → R) (hv : v ≠ 0),
      Fset (projLine (R := R) v hv) = projSubmodule (perpSubmodule v) := by
    intro v hv
    ext W
    simp only [Fset, projSubmodule, Set.mem_ofPred_eq, perpSubmodule]
    constructor
    · intro h x hx
      exact h v (Submodule.subset_span rfl) x hx
    · intro h a ha x hx
      rw [mem_projLine_iff hv] at ha
      obtain ⟨r, rfl⟩ := ha
      rw [dot3_comm, dot3_smul_right, dot3_comm, h hx, mul_zero]
  have hFset_line : ∀ V : ProjSpace R (Fin 3 → R), IsLine (Fset V) := by
    intro V
    obtain ⟨v, hv, hV⟩ := V.2
    have hVeq : V = projLine (R := R) v hv := Subtype.ext hV
    rw [hVeq, hFset_eq v hv]
    obtain ⟨u₁, u₂, hu₁, hu₂, hsp, hperp⟩ := perpSubmodule_eq_span_pair hv
    refine ⟨projLine (R := R) u₁ hu₁, projLine (R := R) u₂ hu₂,
      fun h => hsp (congrArg Subtype.val h), ?_⟩
    ext W
    rw [mem_line_projSpace_iff]
    simp only [projSubmodule, Set.mem_ofPred_eq, projLine_eq_span, hperp]
  let Ffun : ProjSpace R (Fin 3 → R) → DualPlane (ProjSpace R (Fin 3 → R)) :=
    fun V => ⟨Fset V, hFset_line V⟩
  have hsymm : ∀ V W : ProjSpace R (Fin 3 → R), W ∈ (Ffun V).1 ↔ V ∈ (Ffun W).1 := by
    intro V W
    simp only [Ffun, Fset, Set.mem_ofPred_eq]
    constructor
    · intro h a ha x hx; rw [dot3_comm]; exact h x hx a ha
    · intro h a ha x hx; rw [dot3_comm]; exact h x hx a ha
  have hF_inj : Function.Injective Ffun := by
    intro V W hVW
    have heq : Fset V = Fset W := congrArg Subtype.val hVW
    obtain ⟨v, hv, hV⟩ := V.2
    obtain ⟨w, hw, hW⟩ := W.2
    have hVeq : V = projLine (R := R) v hv := Subtype.ext hV
    have hWeq : W = projLine (R := R) w hw := Subtype.ext hW
    rw [hVeq, hWeq, hFset_eq v hv, hFset_eq w hw] at heq
    have hperp_eq : perpSubmodule v = perpSubmodule w := by
      ext x
      by_cases hx0 : x = 0
      · simp [hx0]
      · have h1 : projLine (R := R) x hx0 ∈ projSubmodule (perpSubmodule v) ↔
            projLine (R := R) x hx0 ∈ projSubmodule (perpSubmodule w) := by rw [heq]
        simpa [projSubmodule, projLine_eq_span, Submodule.span_singleton_le_iff_mem] using h1
    rw [hVeq, hWeq, projLine_eq_iff hv hw]
    have hne : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
      by_contra h; push Not at h; apply hw; ext i; fin_cases i <;> simp [h]
    rcases hne with h0 | h1 | h2
    · refine ⟨v 0 * (w 0)⁻¹, ?_⟩
      have hu₁ : (![-w 1, w 0, 0] : Fin 3 → R) ∈ perpSubmodule v := by
        rw [hperp_eq]; change dot3 w ![-w 1, w 0, 0] = 0; unfold dot3; simp; ring
      have hu₂ : (![-w 2, 0, w 0] : Fin 3 → R) ∈ perpSubmodule v := by
        rw [hperp_eq]; change dot3 w ![-w 2, 0, w 0] = 0; unfold dot3; simp; ring
      have h1' : v 0 * -w 1 + v 1 * w 0 + v 2 * 0 = 0 := hu₁
      have h2' : v 0 * -w 2 + v 1 * 0 + v 2 * w 0 = 0 := hu₂
      ext i; fin_cases i
      · simp [mul_assoc, inv_mul_cancel₀ h0]
      · change v 0 * (w 0)⁻¹ * w 1 = v 1
        have : v 1 * w 0 = v 0 * w 1 := by linear_combination h1'
        field_simp; linear_combination -this
      · change v 0 * (w 0)⁻¹ * w 2 = v 2
        have : v 2 * w 0 = v 0 * w 2 := by linear_combination h2'
        field_simp; linear_combination -this
    · refine ⟨v 1 * (w 1)⁻¹, ?_⟩
      have hu₁ : (![w 1, -w 0, 0] : Fin 3 → R) ∈ perpSubmodule v := by
        rw [hperp_eq]; change dot3 w ![w 1, -w 0, 0] = 0; unfold dot3; simp; ring
      have hu₂ : (![0, -w 2, w 1] : Fin 3 → R) ∈ perpSubmodule v := by
        rw [hperp_eq]; change dot3 w ![0, -w 2, w 1] = 0; unfold dot3; simp; ring
      have h1' : v 0 * w 1 + v 1 * -w 0 + v 2 * 0 = 0 := hu₁
      have h2' : v 0 * 0 + v 1 * -w 2 + v 2 * w 1 = 0 := hu₂
      ext i; fin_cases i
      · change v 1 * (w 1)⁻¹ * w 0 = v 0
        have : v 0 * w 1 = v 1 * w 0 := by linear_combination h1'
        field_simp; rw [mul_comm (w 1) (v 0)]; exact this.symm
      · simp [mul_assoc, inv_mul_cancel₀ h1]
      · change v 1 * (w 1)⁻¹ * w 2 = v 2
        have : v 2 * w 1 = v 1 * w 2 := by linear_combination h2'
        field_simp; linear_combination -this
    · refine ⟨v 2 * (w 2)⁻¹, ?_⟩
      have hu₁ : (![w 2, 0, -w 0] : Fin 3 → R) ∈ perpSubmodule v := by
        rw [hperp_eq]; change dot3 w ![w 2, 0, -w 0] = 0; unfold dot3; simp; ring
      have hu₂ : (![0, w 2, -w 1] : Fin 3 → R) ∈ perpSubmodule v := by
        rw [hperp_eq]; change dot3 w ![0, w 2, -w 1] = 0; unfold dot3; simp; ring
      have h1' : v 0 * w 2 + v 1 * 0 + v 2 * -w 0 = 0 := hu₁
      have h2' : v 0 * 0 + v 1 * w 2 + v 2 * -w 1 = 0 := hu₂
      ext i; fin_cases i
      · change v 2 * (w 2)⁻¹ * w 0 = v 0
        have : v 0 * w 2 = v 2 * w 0 := by linear_combination h1'
        field_simp; linear_combination -this
      · change v 2 * (w 2)⁻¹ * w 1 = v 1
        have : v 1 * w 2 = v 2 * w 1 := by linear_combination h2'
        field_simp; linear_combination -this
      · simp [mul_assoc, inv_mul_cancel₀ h2]
  have hF_surj : Function.Surjective Ffun := by
    intro L
    obtain ⟨A, B, hAB, hL⟩ := L.2
    obtain ⟨a, ha, hA⟩ := A.2
    obtain ⟨b, hb, hB⟩ := B.2
    let v : Fin 3 → R :=
      ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
    have hv : v ≠ 0 := by
      intro hv0
      have hv0_0 : a 1 * b 2 = a 2 * b 1 := sub_eq_zero.mp (by simpa [v] using congrFun hv0 0)
      have hv0_1 : a 2 * b 0 = a 0 * b 2 := sub_eq_zero.mp (by simpa [v] using congrFun hv0 1)
      have hv0_2 : a 0 * b 1 = a 1 * b 0 := sub_eq_zero.mp (by simpa [v] using congrFun hv0 2)
      have hne : b 0 ≠ 0 ∨ b 1 ≠ 0 ∨ b 2 ≠ 0 := by
        by_contra h; push Not at h; apply hb; ext i; fin_cases i <;> simp [h]
      apply hAB
      have hAeq : A = projLine (R := R) a ha := Subtype.ext hA
      have hBeq : B = projLine (R := R) b hb := Subtype.ext hB
      rw [hAeq, hBeq, projLine_eq_iff ha hb]
      rcases hne with h0 | h1 | h2
      · refine ⟨a 0 * (b 0)⁻¹, ?_⟩; ext i; fin_cases i
        · simp [mul_assoc, inv_mul_cancel₀ h0]
        · change a 0 * (b 0)⁻¹ * b 1 = a 1; field_simp; linear_combination hv0_2
        · change a 0 * (b 0)⁻¹ * b 2 = a 2; field_simp; linear_combination -hv0_1
      · refine ⟨a 1 * (b 1)⁻¹, ?_⟩; ext i; fin_cases i
        · change a 1 * (b 1)⁻¹ * b 0 = a 0; field_simp; linear_combination -hv0_2
        · simp [mul_assoc, inv_mul_cancel₀ h1]
        · change a 1 * (b 1)⁻¹ * b 2 = a 2; field_simp; linear_combination hv0_0
      · refine ⟨a 2 * (b 2)⁻¹, ?_⟩; ext i; fin_cases i
        · change a 2 * (b 2)⁻¹ * b 0 = a 0; field_simp; linear_combination hv0_1
        · change a 2 * (b 2)⁻¹ * b 1 = a 1; field_simp; linear_combination -hv0_0
        · simp [mul_assoc, inv_mul_cancel₀ h2]
    refine ⟨projLine (R := R) v hv, Subtype.ext ?_⟩
    have hA_mem : A ∈ (Ffun (projLine (R := R) v hv)).1 := by
      change A ∈ Fset (projLine (R := R) v hv)
      rw [hFset_eq v hv, projSubmodule, Set.mem_ofPred_eq, hA, Submodule.span_singleton_le_iff_mem]
      change dot3 v a = 0; unfold dot3; simp [v]; ring
    have hB_mem : B ∈ (Ffun (projLine (R := R) v hv)).1 := by
      change B ∈ Fset (projLine (R := R) v hv)
      rw [hFset_eq v hv, projSubmodule, Set.mem_ofPred_eq, hB, Submodule.span_singleton_le_iff_mem]
      change dot3 v b = 0; unfold dot3; simp [v]; ring
    have hline_eq := (Ffun (projLine (R := R) v hv)).2.line_eq hA_mem hB_mem hAB
    rw [hL, ← hline_eq]
  have hF_bij : Function.Bijective Ffun := ⟨hF_inj, hF_surj⟩
  have hF_lines : ∀ Λ : Set (ProjSpace R (Fin 3 → R)), IsLine Λ → IsLine (Ffun '' Λ) := by
    intro Λ hΛ
    obtain ⟨U, hU⟩ := hF_surj ⟨Λ, hΛ⟩
    have himg : Ffun '' Λ = dualPencil U := by
      ext M
      simp only [Set.mem_image, mem_dualPencil_iff]
      constructor
      · rintro ⟨W, hWΛ, rfl⟩
        have hW' : W ∈ (Ffun U).1 := by rwa [hU]
        exact (hsymm U W).mp hW'
      · intro hUM
        obtain ⟨W, rfl⟩ := hF_surj M
        refine ⟨W, ?_, rfl⟩
        have hW' : W ∈ (Ffun U).1 := (hsymm U W).mpr hUM
        rwa [hU] at hW'
    rw [himg]
    exact dualLiner_isLine_dualPencil hPP U
  have hF_L : ∀ x y z, L (Ffun x) (Ffun y) (Ffun z) ↔ L x y z :=
    ((isFlatFun_tfae_of_bijective hF_bij).out 3 2).mp hF_lines
  exact ⟨{ Equiv.ofBijective Ffun hF_bij with map_L_iff := fun {x y z} => hF_L x y z },
    fun x y => hsymm y x⟩

/-- Theorem 34.1.3: Every Pappian projective plane is self-polar and hence self-dual. -/
theorem isSelfPolar_of_isPappian {P : Type u} [Liner P] (hPP : IsProjectivePlane P)
    (hPap : IsPappian P) : IsSelfPolar P hPP ∧ IsSelfDual P hPP := by
  have hSelfPolar : IsSelfPolar P hPP := by
    -- First show `P` is Desarguesian and `ProjScalar P` is commutative.
    obtain ⟨p₀⟩ := hPP.nonempty
    obtain ⟨H, hH_line, -⟩ := hPP.exists_line_not_mem p₀
    have hH_hyp : IsHyperplane H Set.univ := (hPP.isHyperplane_iff_isLine H).mpr hH_line
    have hAffReg := isAffine_and_isRegular_sdiff_of_isHyperplane hPP.isProjective hH_hyp
    have hPapH : IsPappian (Set.univ \ H : Set P) :=
      isPappian_sdiff_of_isProjective hPP.isProjective hPap (isFlat_of_isLine hH_line)
    have hDesH : IsDesarguesian (Set.univ \ H : Set P) :=
      isDesarguesian_of_isAffine_hasAffinePappus hAffReg.1
        (hasAffinePappus_of_isPappian hPapH)
    have : Nonempty P := ⟨p₀⟩
    have hDes : IsDesarguesian P :=
      ((isDesarguesian_projective_threeLong_tfae hPP.isProjective hPP.isLong_three).out 4 1).mp
        (Exists.intro H (And.intro hH_hyp hDesH))
    let : DivisionRing (ProjScalar P) := projScalarDivisionRing P
    have hcomm : ∀ a b : ProjScalar P, a * b = b * a := by
      by_cases hTh : HasThalesianComplement P
      · let H₀ := Classical.choose hTh
        have hH₀ := Classical.choose_spec hTh
        have hPap₀ : IsPappian (Set.univ \ H₀ : Set P) :=
          isPappian_sdiff_of_isProjective hPP.isProjective hPap hH₀.1.1
        have hsc_comm :=
          ((isPappian_iff_isDesarguesian_and_scalar_comm hH₀.2.1).mp hPap₀).2
        let : DivisionRing (Scalar (Set.univ \ H₀ : Set P)) :=
          thalesianScalarDivisionRing hH₀.2.1 hH₀.2.2
        let eS : ProjScalar P ≃+* Scalar (Set.univ \ H₀ : Set P) := projScalarEquivPos hTh
        intro a b
        apply eS.injective
        rw [map_mul, map_mul]
        exact Subtype.ext (hsc_comm (eS a).1 (eS b).1 (eS a).2 (eS b).2)
      · let eS : ProjScalar P ≃+* F2.{u} := projScalarEquivNeg hTh
        intro a b
        apply eS.injective
        rw [map_mul, map_mul, mul_comm]
    let : Field (ProjScalar P) :=
      { projScalarDivisionRing P with mul_comm := hcomm }
    obtain ⟨B, hBcard, ⟨e₁⟩⟩ := exists_equiv_projSpace_finsupp_of_isDesarguesian
      hPP.isLong_three hPP.isProjective hPP.isPlaneLiner.ge hDes
    rw [hPP.isPlaneLiner] at hBcard
    have hB_fin3 : Nonempty (B ≃ ULift.{u} (Fin 3)) := by
      rw [← Cardinal.eq, hBcard]; simp
    obtain ⟨eB⟩ := hB_fin3
    let := projSpaceLiner (ProjScalar P) (B →₀ ProjScalar P)
    let := projSpaceLiner (ProjScalar P) (ULift.{u} (Fin 3) →₀ ProjScalar P)
    let := projSpaceLiner (ProjScalar P) (Fin 3 → ProjScalar P)
    let e₂ : LinerEquiv (ProjSpace (ProjScalar P) (B →₀ ProjScalar P))
        (ProjSpace (ProjScalar P) (ULift.{u} (Fin 3) →₀ ProjScalar P)) :=
      projSpaceFinsuppEquiv (RingEquiv.refl (ProjScalar P)) eB
    let linEquiv : (ULift.{u} (Fin 3) →₀ ProjScalar P) ≃ₗ[ProjScalar P] (Fin 3 → ProjScalar P) :=
      (Finsupp.linearEquivFunOnFinite (ProjScalar P) (ProjScalar P) (ULift.{u} (Fin 3))).trans
        { toFun := fun f i => f (ULift.up i)
          invFun := fun f i => f i.down
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    let mapSub : ProjSpace (ProjScalar P) (ULift.{u} (Fin 3) →₀ ProjScalar P) →
        ProjSpace (ProjScalar P) (Fin 3 → ProjScalar P) := fun V =>
      ⟨V.1.map linEquiv.toLinearMap, by
        obtain ⟨b, hb, hV⟩ := V.2
        refine ⟨linEquiv b, fun h => hb (linEquiv.injective (h.trans (map_zero linEquiv).symm)), ?_⟩
        rw [hV, Submodule.map_span, Set.image_singleton]; rfl⟩
    let invSub : ProjSpace (ProjScalar P) (Fin 3 → ProjScalar P) →
        ProjSpace (ProjScalar P) (ULift.{u} (Fin 3) →₀ ProjScalar P) := fun V =>
      ⟨V.1.map linEquiv.symm.toLinearMap, by
        obtain ⟨b, hb, hV⟩ := V.2
        refine ⟨linEquiv.symm b,
          fun h => hb (linEquiv.symm.injective (h.trans (map_zero linEquiv.symm).symm)), ?_⟩
        rw [hV, Submodule.map_span, Set.image_singleton]; rfl⟩
    let e₃ : LinerEquiv (ProjSpace (ProjScalar P) (ULift.{u} (Fin 3) →₀ ProjScalar P))
        (ProjSpace (ProjScalar P) (Fin 3 → ProjScalar P)) :=
      { toFun := mapSub
        invFun := invSub
        left_inv := fun V => Subtype.ext (by
          change (V.1.map linEquiv.toLinearMap).map linEquiv.symm.toLinearMap = V.1
          ext x; simp)
        right_inv := fun V => Subtype.ext (by
          change (V.1.map linEquiv.symm.toLinearMap).map linEquiv.toLinearMap = V.1
          ext x; simp)
        map_L_iff := fun {A B C} => by
          change B.1.map linEquiv.toLinearMap ≤
              A.1.map linEquiv.toLinearMap ⊔ C.1.map linEquiv.toLinearMap ↔ B.1 ≤ A.1 ⊔ C.1
          rw [← Submodule.map_sup]
          constructor
          · intro h x hx
            have hx' := h (Submodule.mem_map_of_mem hx)
            rcases hx' with ⟨y, hy, hyx⟩
            exact linEquiv.injective hyx ▸ hy
          · intro h; exact Submodule.map_mono h }
    let e : LinerEquiv P (ProjSpace (ProjScalar P) (Fin 3 → ProjScalar P)) :=
      { toEquiv := (e₁.toEquiv.trans e₂.toEquiv).trans e₃.toEquiv
        map_L_iff := fun {x y z} => by
          change L (e₃ (e₂ (e₁ x))) (e₃ (e₂ (e₁ y))) (e₃ (e₂ (e₁ z))) ↔ L x y z
          rw [e₃.map_L_iff, e₂.map_L_iff, e₁.map_L_iff] }
    exact isSelfPolar_of_linerEquiv hPP (projSpace_fin3_isProjectivePlane (ProjScalar P)) e
      (projSpace_fin3_isSelfPolar (ProjScalar P))
  exact ⟨hSelfPolar, hSelfPolar.isSelfDual⟩

end PappianSelfPolar

end Liner
