import LeanGeom.Liner.Scalars
import LeanGeom.Liner.VectorAlgebra.VectorSpace
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.FieldTheory.Finite.Basic

universe u

namespace Liner

section Step1_NoElementaryAbelian

/-- If a finite group `G` acts freely by additive automorphisms on a finite nontrivial
`AddCommGroup V` with `gcd(|G|, |V|) = 1`, then `G` has no subgroup isomorphic to
`ZMod r × ZMod r` for any prime `r`. -/
theorem no_zmod_prod_zmod_of_free_action
    {G : Type*} [Group G] [Fintype G]
    {V : Type*} [AddCommGroup V] [Fintype V] [Nontrivial V]
    (act : G → V → V)
    (act_one : ∀ v : V, act 1 v = v)
    (act_mul : ∀ g h : G, ∀ v : V, act (g * h) v = act g (act h v))
    (act_add : ∀ g : G, ∀ v w : V, act g (v + w) = act g v + act g w)
    (hfree : ∀ g : G, ∀ v : V, v ≠ 0 → act g v = v → g = 1)
    (hcop : Nat.Coprime (Fintype.card G) (Fintype.card V))
    {r : ℕ} (hr : Nat.Prime r)
    (f : Multiplicative (ZMod r × ZMod r) →* G)
    (hf : Function.Injective f) : False := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have act_zero : ∀ g : G, act g 0 = 0 := fun g => by
    have h := act_add g 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have act_sum : ∀ (g : G) (s : Finset G) (F : G → V),
      act g (∑ i ∈ s, F i) = ∑ i ∈ s, act g (F i) := by
    intro g s F
    classical
    induction s using Finset.induction_on with
    | empty => simp [act_zero]
    | @insert a s ha ih => rw [Finset.sum_insert ha, act_add, ih, Finset.sum_insert ha]
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hsum_zero : ∀ (S : Finset G), (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
      (∃ g ∈ S, g ≠ 1) → ∑ h ∈ S, act h v = 0 := by
    intro S hmul ⟨g, hgS, hg1⟩
    have hfix : act g (∑ h ∈ S, act h v) = ∑ h ∈ S, act h v := by
      rw [act_sum]
      refine Finset.sum_bij (fun h _ => g * h) (fun h hh => hmul g hgS h hh)
        (fun _ _ _ _ h => mul_left_cancel h) ?_ (fun h _ => (act_mul g h v).symm)
      intro y hy
      have hinj : Function.Injective (fun x : S => (⟨g * x.1, hmul g hgS x.1 x.2⟩ : S)) := by
        intro x₁ x₂ h
        exact Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
      obtain ⟨⟨x, hx⟩, hgx⟩ := Finite.surjective_of_injective hinj ⟨y, hy⟩
      exact ⟨x, hx, congrArg Subtype.val hgx⟩
    by_contra hne
    exact hg1 (hfree g _ hne hfix)
  let H : Finset G := Finset.univ.image f
  have hH_sum : ∑ h ∈ H, act h v = 0 := by
    apply hsum_zero H
    · intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨y, _, rfl⟩
      exact Finset.mem_image.mpr ⟨x * y, Finset.mem_univ _, map_mul f x y⟩
    · refine ⟨f (Multiplicative.ofAdd (1, 0)), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
      intro h
      have h0 : (Multiplicative.ofAdd (1, 0) : Multiplicative (ZMod r × ZMod r)) = 1 :=
        hf (h.trans (map_one f).symm)
      have : ((1 : ZMod r), (0 : ZMod r)) = (0, 0) := congrArg Multiplicative.toAdd h0
      exact one_ne_zero (congrArg Prod.fst this)
  let K_fin (m : ZMod r) : Finset G :=
    Finset.univ.image (fun t : ZMod r => f (Multiplicative.ofAdd (t, m * t)))
  let K_inf : Finset G :=
    Finset.univ.image (fun t : ZMod r => f (Multiplicative.ofAdd (0, t)))
  have hK_fin_sum : ∀ m : ZMod r, ∑ h ∈ K_fin m, act h v = 0 := by
    intro m
    apply hsum_zero (K_fin m)
    · intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨t₂, _, rfl⟩
      refine Finset.mem_image.mpr ⟨t₁ + t₂, Finset.mem_univ _, ?_⟩
      rw [← map_mul]; congr 1
      apply Multiplicative.toAdd.injective
      ext <;> simp [mul_add]
    · refine ⟨f (Multiplicative.ofAdd (1, m)),
        Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩, ?_⟩
      intro h
      have h0 := hf (h.trans (map_one f).symm)
      have : ((1 : ZMod r), m) = (0, 0) := congrArg Multiplicative.toAdd h0
      exact one_ne_zero (congrArg Prod.fst this)
  have hK_inf_sum : ∑ h ∈ K_inf, act h v = 0 := by
    apply hsum_zero K_inf
    · intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨t₂, _, rfl⟩
      refine Finset.mem_image.mpr ⟨t₁ + t₂, Finset.mem_univ _, ?_⟩
      rw [← map_mul]; congr 1
      apply Multiplicative.toAdd.injective
      ext <;> simp
    · refine ⟨f (Multiplicative.ofAdd (0, 1)),
        Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩, ?_⟩
      intro h
      have h0 := hf (h.trans (map_one f).symm)
      have : ((0 : ZMod r), (1 : ZMod r)) = (0, 0) := congrArg Multiplicative.toAdd h0
      exact one_ne_zero (congrArg Prod.snd this)
  have htotal : (∑ m : ZMod r, ∑ h ∈ K_fin m, act h v) + ∑ h ∈ K_inf, act h v =
      r • v + ∑ h ∈ H, act h v := by
    have h1 : ∀ m : ZMod r, ∑ h ∈ K_fin m, act h v =
        ∑ t : ZMod r, act (f (Multiplicative.ofAdd (t, m * t))) v := by
      intro m
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact congrArg Prod.fst (congrArg Multiplicative.toAdd (hf hab))
    have h2 : ∑ h ∈ K_inf, act h v =
        ∑ t : ZMod r, act (f (Multiplicative.ofAdd (0, t))) v := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact congrArg Prod.snd (congrArg Multiplicative.toAdd (hf hab))
    have h3 : ∑ h ∈ H, act h v =
        ∑ p : ZMod r × ZMod r, act (f (Multiplicative.ofAdd p)) v := by
      rw [Finset.sum_image (fun _ _ _ _ hab => hf hab)]
      exact Fintype.sum_equiv Multiplicative.toAdd _ _ (fun _ => rfl)
    simp_rw [h1, h2, h3]
    have hsplit_fin : ∀ m : ZMod r,
        ∑ t : ZMod r, act (f (Multiplicative.ofAdd (t, m * t))) v =
        v + ∑ t ∈ Finset.univ.erase (0 : ZMod r),
          act (f (Multiplicative.ofAdd (t, m * t))) v := by
      intro m
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod r)), mul_zero]
      have h0 : f (Multiplicative.ofAdd ((0 : ZMod r), (0 : ZMod r))) = 1 := map_one f
      rw [h0, act_one]
    simp_rw [hsplit_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card]
    rw [add_assoc]
    congr 1
    rw [Fintype.sum_prod_type]
    symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod r)), add_comm]
    congr 1
    symm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    have ht0 : t ≠ 0 := Finset.ne_of_mem_erase ht
    refine Fintype.sum_equiv (Equiv.mulRight₀ t ht0) _ _ (fun m => ?_)
    simp
  have hrv : r • v = 0 := by
    simp only [hK_fin_sum, Finset.sum_const_zero, hK_inf_sum, hH_sum, add_zero] at htotal
    exact htotal.symm
  have hr_dvd_G : r ∣ Fintype.card G := by
    have hcard_H : Fintype.card (Multiplicative (ZMod r × ZMod r)) ∣ Fintype.card G := by
      have h := Subgroup.card_subgroup_dvd_card f.range
      have e : Multiplicative (ZMod r × ZMod r) ≃ f.range :=
        Equiv.ofBijective f.rangeRestrict
          ⟨fun _ _ hab => hf (congrArg Subtype.val hab), f.rangeRestrict_surjective⟩
      rwa [← Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    have : r ∣ Fintype.card (Multiplicative (ZMod r × ZMod r)) := by
      simp [ZMod.card, dvd_mul_right]
    exact dvd_trans this hcard_H
  have hr_dvd_V : r ∣ Fintype.card V := by
    have hord_dvd_r : addOrderOf v ∣ r := addOrderOf_dvd_of_nsmul_eq_zero hrv
    have hord_ne1 : addOrderOf v ≠ 1 := by
      intro h1
      have h0 := addOrderOf_nsmul_eq_zero v
      rw [h1, one_nsmul] at h0
      exact hv h0
    have hord_eq_r : addOrderOf v = r :=
      (hr.eq_one_or_self_of_dvd _ hord_dvd_r).resolve_left hord_ne1
    rw [← hord_eq_r]
    exact addOrderOf_dvd_card
  exact hr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hr_dvd_G hr_dvd_V)

end Step1_NoElementaryAbelian

section Step2_NoQ8

/-- In `Scalar X` of a finite Thalesian affine space, there are no `i, j` satisfying the
quaternion relations `i^2 = j^2 = -1` and `i * j = - (j * i)` (where `-1` is the additive
inverse of `1`). -/
theorem no_quaternion_scalars
    {X : Type u} [Liner X] [Finite X]
    (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {i j negOne : Set (X × X × X)}
    (hi : IsScalar i) (hj : IsScalar j) (hneg1 : IsScalar negOne)
    (hneg1_add : thalesianScalarAdd (oneScalar X) negOne = zeroScalar X)
    (hi2 : portionMul i i = negOne)
    (hj2 : portionMul j j = negOne)
    (hij : portionMul i j = portionMul negOne (portionMul j i))
    (hcomm_ne : portionMul i j ≠ portionMul j i) : False := by
  classical
  -- Basic shorthand for zero/one/add/mul on Scalar X
  let S := Scalar X
  let zeroS : S := ⟨zeroScalar X, zeroScalar_isScalar hAffSp⟩
  let oneS : S := ⟨oneScalar X, oneScalar_isScalar hAffSp⟩
  let negOneS : S := ⟨negOne, hneg1⟩
  let addS : S → S → S := fun a b => ⟨thalesianScalarAdd a.1 b.1, a.2.thalesianAdd hAffSp hTh b.2⟩
  let mulS : S → S → S := fun a b => ⟨portionMul a.1 b.1, a.2.mul hAffSp b.2⟩
  have addS_assoc : ∀ a b c : S, addS (addS a b) c = addS a (addS b c) := fun a b c =>
    Subtype.ext (thalesianScalarAdd_assoc hAffSp hTh a.2 b.2 c.2)
  have addS_comm : ∀ a b : S, addS a b = addS b a := fun a b =>
    Subtype.ext (thalesianScalarAdd_comm hAffSp hTh a.2 b.2)
  have addS_zero : ∀ a : S, addS a zeroS = a := fun a =>
    Subtype.ext (thalesianScalarAdd_zero hAffSp hTh a.2)
  have zero_addS : ∀ a : S, addS zeroS a = a := fun a => by rw [addS_comm, addS_zero]
  have mulS_assoc : ∀ a b c : S, mulS (mulS a b) c = mulS a (mulS b c) := fun a b c =>
    Subtype.ext (portionMul_assoc_left hAffSp a.2 b.2 c.2.isPortion)
  have mulS_zero : ∀ a : S, mulS a zeroS = zeroS := fun a =>
    Subtype.ext (portionMul_zero_and_zero_mul hAffSp a.2.isPortion).1
  have zero_mulS : ∀ a : S, mulS zeroS a = zeroS := fun a =>
    Subtype.ext (portionMul_zero_and_zero_mul hAffSp a.2.isPortion).2
  have mulS_one : ∀ a : S, mulS a oneS = a := fun a =>
    Subtype.ext (portionMul_one_and_one_mul hAffSp a.2.isPortion).1
  have one_mulS : ∀ a : S, mulS oneS a = a := fun a =>
    Subtype.ext (portionMul_one_and_one_mul hAffSp a.2.isPortion).2
  have addS_mulS : ∀ a b c : S, mulS (addS a b) c = addS (mulS a c) (mulS b c) := fun a b c =>
    Subtype.ext (thalesianScalarAdd_mul hAffSp hTh a.2 b.2 c.2)
  have mulS_addS : ∀ a b c : S, mulS a (addS b c) = addS (mulS a b) (mulS a c) := fun a b c =>
    Subtype.ext (mul_thalesianScalarAdd hAffSp hTh a.2 b.2 c.2)
  have mulS_eq_zero : ∀ a b : S, mulS a b = zeroS → a = zeroS ∨ b = zeroS := by
    intro a b hab
    by_cases ha : a = zeroS
    · exact Or.inl ha
    · right
      have ha0 : a.1 ≠ zeroScalar X := fun h => ha (Subtype.ext h)
      let ainv : S := ⟨portionInv a.1, (a.2.inv hAffSp ha0).1⟩
      have h1 : mulS ainv a = oneS := Subtype.ext (portionMul_inv_self hAffSp a.2 ha0).2
      calc b = mulS oneS b := (one_mulS b).symm
        _ = mulS (mulS ainv a) b := by rw [h1]
        _ = mulS ainv (mulS a b) := mulS_assoc ainv a b
        _ = mulS ainv zeroS := by rw [hab]
        _ = zeroS := mulS_zero ainv
  -- Additive inverse via negOneS
  have hneg1_add' : addS oneS negOneS = zeroS := Subtype.ext hneg1_add
  have addS_neg : ∀ a : S, addS a (mulS negOneS a) = zeroS := fun a => by
    calc addS a (mulS negOneS a)
        = addS (mulS oneS a) (mulS negOneS a) := by rw [one_mulS]
      _ = mulS (addS oneS negOneS) a := (addS_mulS oneS negOneS a).symm
      _ = zeroS := by rw [hneg1_add', zero_mulS]
  have addS_right_cancel : ∀ {a b c : S}, addS a c = addS b c → a = b := by
    intro a b c h
    calc a = addS a zeroS := (addS_zero a).symm
      _ = addS a (addS c (mulS negOneS c)) := by rw [addS_neg]
      _ = addS (addS a c) (mulS negOneS c) := (addS_assoc _ _ _).symm
      _ = addS (addS b c) (mulS negOneS c) := by rw [h]
      _ = addS b (addS c (mulS negOneS c)) := addS_assoc _ _ _
      _ = addS b zeroS := by rw [addS_neg]
      _ = b := addS_zero b
  have negOneS_comm : ∀ a : S, mulS negOneS a = mulS a negOneS := by
    intro a
    apply addS_right_cancel (c := a)
    rw [addS_comm (mulS negOneS a), addS_neg, addS_comm (mulS a negOneS)]
    calc zeroS = mulS a zeroS := (mulS_zero a).symm
      _ = mulS a (addS oneS negOneS) := by rw [hneg1_add']
      _ = addS (mulS a oneS) (mulS a negOneS) := mulS_addS a oneS negOneS
      _ = addS a (mulS a negOneS) := by rw [mulS_one]
  have negOneS_sq : mulS negOneS negOneS = oneS := by
    apply addS_right_cancel (c := negOneS)
    rw [addS_comm, addS_neg, hneg1_add']
  have hneg1_ne_one : negOneS ≠ oneS := by
    intro h
    have h1 : negOne = oneScalar X := congrArg Subtype.val h
    rw [h1, (portionMul_one_and_one_mul hAffSp (hj.mul hAffSp hi).isPortion).2] at hij
    exact hcomm_ne hij
  have two_ne_zero : addS oneS oneS ≠ zeroS := by
    intro h
    apply hneg1_ne_one
    apply addS_right_cancel (c := oneS)
    rw [addS_comm, hneg1_add', h]
  -- Finiteness of Scalar X (injects into a line)
  have : Finite S := by
    obtain ⟨o, e, hoe⟩ := hAffSp.exists_two_ne
    refine Finite.of_injective (fun s : S => scalarHomothetyFun s.2 o e) ?_
    intro s₁ s₂ hval
    apply Subtype.ext
    have h1 := scalarHomothetyFun_mem s₁.2 hoe
    have h2 := scalarHomothetyFun_mem s₂.2 hoe
    dsimp only at hval
    rw [hval] at h1
    exact (s₁.2.isPortion.portion_eq_of_mem hAffSp h1).symm.trans
      (s₂.2.isPortion.portion_eq_of_mem hAffSp h2)
  -- Center Z₀ of S
  let Z₀ := {s : S // ∀ t : S, mulS s t = mulS t s}
  have : Fintype Z₀ := Fintype.ofFinite Z₀
  let zeroZ : Z₀ := ⟨zeroS, fun t => by rw [zero_mulS, mulS_zero]⟩
  let negOneZ : Z₀ := ⟨negOneS, negOneS_comm⟩
  let addZ : Z₀ → Z₀ → Z₀ := fun a b =>
    ⟨addS a.1 b.1, fun t => by rw [addS_mulS, mulS_addS, a.2 t, b.2 t]⟩
  let mulZ : Z₀ → Z₀ → Z₀ := fun a b =>
    ⟨mulS a.1 b.1, fun t => by rw [mulS_assoc, b.2 t, ← mulS_assoc, a.2 t, mulS_assoc]⟩
  -- Pigeonhole in Z₀: ∃ u v : Z₀, u^2 + v^2 + 1 = 0
  let sqZ : Z₀ → Z₀ := fun u => mulZ u u
  let shiftZ : Z₀ → Z₀ := fun y => addZ negOneZ (mulZ negOneZ y)
  have hsqZ_eq : ∀ u u' : Z₀, sqZ u = sqZ u' ↔ u = u' ∨ u = mulZ negOneZ u' := by
    intro u u'
    constructor
    · intro h
      have h0 : mulS (addS u.1 u'.1) (addS u.1 (mulS negOneS u'.1)) = zeroS := by
        have hsq : mulS u.1 u.1 = mulS u'.1 u'.1 := congrArg Subtype.val h
        have hu : mulS u'.1 u.1 = mulS u.1 u'.1 := (u.2 u'.1).symm
        have hneg_pull : ∀ a b : S, mulS a (mulS negOneS b) = mulS negOneS (mulS a b) :=
          fun a b => by rw [← mulS_assoc, ← negOneS_comm a, mulS_assoc]
        rw [addS_mulS, mulS_addS, mulS_addS, hneg_pull, hneg_pull, hsq, hu]
        calc addS (addS (mulS u'.1 u'.1) (mulS negOneS (mulS u.1 u'.1)))
              (addS (mulS u.1 u'.1) (mulS negOneS (mulS u'.1 u'.1)))
            = addS (addS (mulS u'.1 u'.1) (mulS negOneS (mulS u'.1 u'.1)))
                (addS (mulS u.1 u'.1) (mulS negOneS (mulS u.1 u'.1))) := by
              rw [addS_assoc, addS_comm (mulS u.1 u'.1), ← addS_assoc
                (mulS negOneS (mulS u.1 u'.1)),
                addS_comm (mulS negOneS (mulS u.1 u'.1)), addS_assoc, ← addS_assoc,
                addS_comm (mulS negOneS (mulS u.1 u'.1))]
          _ = zeroS := by rw [addS_neg, addS_neg, addS_zero]
      rcases mulS_eq_zero _ _ h0 with h1 | h2
      · right; apply Subtype.ext
        apply addS_right_cancel (c := u'.1)
        rw [h1, addS_comm, addS_neg]
      · left; apply Subtype.ext
        apply addS_right_cancel (c := mulS negOneS u'.1)
        rw [h2, addS_neg]
    · rintro (rfl | rfl)
      · rfl
      · apply Subtype.ext
        change mulS (mulS negOneS u'.1) (mulS negOneS u'.1) = mulS u'.1 u'.1
        rw [mulS_assoc, ← mulS_assoc u'.1 negOneS, ← negOneS_comm u'.1,
          mulS_assoc negOneS u'.1 u'.1, ← mulS_assoc, negOneS_sq, one_mulS]
  have hsqZ_card : Fintype.card Z₀ + 1 ≤ 2 * (Finset.univ.image sqZ).card := by
    have hsum : Fintype.card Z₀ =
        ∑ y ∈ Finset.univ.image sqZ, (Finset.univ.filter (fun u : Z₀ => sqZ u = y)).card := by
      rw [← Finset.card_biUnion]
      · rw [← Finset.card_univ]; congr 1; ext u; simp
      · intro y₁ _ y₂ _ hne
        exact Finset.disjoint_left.mpr fun u hu₁ hu₂ =>
          hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
    have h0_mem : zeroZ ∈ Finset.univ.image sqZ :=
      Finset.mem_image.mpr ⟨zeroZ, Finset.mem_univ _, Subtype.ext (zero_mulS zeroS)⟩
    have h0_card : (Finset.univ.filter (fun u : Z₀ => sqZ u = zeroZ)).card = 1 := by
      have hfilt : Finset.univ.filter (fun u : Z₀ => sqZ u = zeroZ) = {zeroZ} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hu
          rcases mulS_eq_zero u.1 u.1 (congrArg Subtype.val hu) with h | h <;> exact Subtype.ext h
        · rintro rfl; exact Subtype.ext (zero_mulS zeroS)
      rw [hfilt, Finset.card_singleton]
    have hle2 : ∀ y ∈ Finset.univ.image sqZ,
        (Finset.univ.filter (fun u : Z₀ => sqZ u = y)).card ≤ 2 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨u₀, _, rfl⟩
      have hsub : Finset.univ.filter (fun u : Z₀ => sqZ u = sqZ u₀) ⊆
          {u₀, mulZ negOneZ u₀} := by
        intro u hu
        have h := (hsqZ_eq u u₀).mp (Finset.mem_filter.mp hu).2
        simp [h]
      exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    rw [hsum, ← Finset.add_sum_erase _ _ h0_mem, h0_card]
    have hbound := Finset.sum_le_card_nsmul ((Finset.univ.image sqZ).erase zeroZ)
      (fun y => (Finset.univ.filter (fun u : Z₀ => sqZ u = y)).card) 2
      (fun y hy => hle2 y (Finset.mem_of_mem_erase hy))
    rw [Finset.card_erase_of_mem h0_mem, smul_eq_mul] at hbound
    have hpos : 1 ≤ (Finset.univ.image sqZ).card :=
      Finset.card_pos.mpr ⟨zeroZ, h0_mem⟩
    omega
  have hshift_inj : Function.Injective shiftZ := by
    intro y₁ y₂ h
    have h1 : addS negOneS (mulS negOneS y₁.1) = addS negOneS (mulS negOneS y₂.1) :=
      congrArg Subtype.val h
    rw [addS_comm negOneS, addS_comm negOneS] at h1
    have h2 := addS_right_cancel h1
    have h3 : mulS negOneS (mulS negOneS y₁.1) = mulS negOneS (mulS negOneS y₂.1) :=
      congrArg (mulS negOneS) h2
    rw [← mulS_assoc, ← mulS_assoc, negOneS_sq, one_mulS, one_mulS] at h3
    exact Subtype.ext h3
  let A := Finset.univ.image sqZ
  let B := Finset.univ.image (fun v : Z₀ => shiftZ (sqZ v))
  have hB_card : B.card = A.card := by
    have hBeq : B = A.image shiftZ := by
      ext y; simp [A, B]
    rw [hBeq, Finset.card_image_of_injective _ hshift_inj]
  have hinter : (A ∩ B).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hle := Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hempty),
      hB_card] at hle
    dsimp only [A] at hle
    omega
  obtain ⟨y, hy⟩ := hinter
  rcases Finset.mem_image.mp (Finset.mem_inter.mp hy).1 with ⟨u, _, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_inter.mp hy).2 with ⟨v, _, hv⟩
  -- Now u^2 + v^2 + 1 = 0
  have huv : addS (addS (mulS u.1 u.1) (mulS v.1 v.1)) oneS = zeroS := by
    have h1 : mulS u.1 u.1 = addS negOneS (mulS negOneS (mulS v.1 v.1)) :=
      (congrArg Subtype.val hv).symm
    rw [h1, addS_assoc negOneS, addS_comm (mulS negOneS (mulS v.1 v.1)), addS_neg, addS_zero,
      addS_comm, hneg1_add']
  -- Expand (u + v*i + j) * (u - v*i - j) = u^2 + v^2 + 1 = 0
  let iS : S := ⟨i, hi⟩
  let jS : S := ⟨j, hj⟩
  have hi2' : mulS iS iS = negOneS := Subtype.ext hi2
  have hj2' : mulS jS jS = negOneS := Subtype.ext hj2
  have hij' : mulS iS jS = mulS negOneS (mulS jS iS) := Subtype.ext hij
  let vi : S := mulS v.1 iS
  let nvi : S := mulS negOneS vi
  let nj : S := mulS negOneS jS
  let lhs : S := addS (addS u.1 vi) jS
  let rhs : S := addS (addS u.1 nvi) nj
  have hprod : mulS lhs rhs = zeroS := by
    have hvi_u : mulS vi u.1 = mulS u.1 vi := (u.2 vi).symm
    have hj_u : mulS jS u.1 = mulS u.1 jS := (u.2 jS).symm
    have hvi_nvi : mulS vi nvi = mulS v.1 v.1 := by
      have hneg_pull : ∀ a b : S, mulS a (mulS negOneS b) = mulS negOneS (mulS a b) := fun a b => by
        rw [← mulS_assoc, ← negOneS_comm a, mulS_assoc]
      calc mulS vi nvi
          = mulS negOneS (mulS (mulS v.1 iS) (mulS v.1 iS)) := hneg_pull vi vi
        _ = mulS negOneS (mulS v.1 (mulS (mulS iS v.1) iS)) := by
            rw [mulS_assoc v.1 iS, ← mulS_assoc iS v.1]
        _ = mulS negOneS (mulS v.1 (mulS (mulS v.1 iS) iS)) := by
            rw [← v.2 iS]
        _ = mulS negOneS (mulS v.1 (mulS v.1 negOneS)) := by
            rw [mulS_assoc v.1 iS iS, hi2']
        _ = mulS negOneS (mulS (mulS v.1 v.1) negOneS) := by
            rw [← mulS_assoc v.1 v.1 negOneS]
        _ = mulS negOneS (mulS negOneS (mulS v.1 v.1)) := by
            rw [← negOneS_comm (mulS v.1 v.1)]
        _ = mulS v.1 v.1 := by
            rw [← mulS_assoc, negOneS_sq, one_mulS]
    have hj_nj : mulS jS nj = oneS := by
      change mulS jS (mulS negOneS jS) = oneS
      rw [← mulS_assoc, ← negOneS_comm jS, mulS_assoc, hj2', negOneS_sq]
    have hvi_nj_plus_j_nvi : addS (mulS vi nj) (mulS jS nvi) = zeroS := by
      have h1 : mulS vi nj = mulS v.1 (mulS jS iS) := by
        change mulS (mulS v.1 iS) (mulS negOneS jS) = _
        rw [mulS_assoc v.1 iS, ← mulS_assoc iS negOneS, ← negOneS_comm iS, mulS_assoc negOneS,
          hij', ← mulS_assoc negOneS negOneS, negOneS_sq, one_mulS]
      have h2 : mulS jS nvi = mulS negOneS (mulS v.1 (mulS jS iS)) := by
        change mulS jS (mulS negOneS (mulS v.1 iS)) = _
        rw [← mulS_assoc, ← negOneS_comm jS, mulS_assoc, ← mulS_assoc jS v.1,
          ← v.2 jS, mulS_assoc v.1 jS]
      rw [h1, h2, addS_neg]
    have hu_nvi_plus_vi_u : addS (mulS u.1 nvi) (mulS vi u.1) = zeroS := by
      change addS (mulS u.1 (mulS negOneS vi)) (mulS vi u.1) = zeroS
      rw [← mulS_assoc, ← negOneS_comm u.1, mulS_assoc, hvi_u, addS_comm, addS_neg]
    have hu_nj_plus_j_u : addS (mulS u.1 nj) (mulS jS u.1) = zeroS := by
      change addS (mulS u.1 (mulS negOneS jS)) (mulS jS u.1) = zeroS
      rw [← mulS_assoc, ← negOneS_comm u.1, mulS_assoc, hj_u, addS_comm, addS_neg]
    -- Expand lhs * rhs
    change mulS (addS (addS u.1 vi) jS) (addS (addS u.1 nvi) nj) = zeroS
    rw [addS_mulS, addS_mulS, mulS_addS, mulS_addS, mulS_addS, mulS_addS, mulS_addS, mulS_addS]
    -- Group matching terms:
    -- (u*u + u*nvi) + u*nj + ((vi*u + vi*nvi) + vi*nj) + ((j*u + j*nvi) + j*nj)
    -- Reorder to (u*u + vi*nvi + j*nj) + (u*nvi + vi*u) + (u*nj + j*u) + (vi*nj + j*nvi)
    have hreord : ∀ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : S,
        addS (addS (addS (addS a₁ a₂) a₃) (addS (addS b₁ b₂) b₃)) (addS (addS c₁ c₂) c₃) =
        addS (addS (addS (addS a₁ b₂) c₃) (addS a₂ b₁)) (addS (addS a₃ c₁) (addS b₃ c₂)) := by
      intro a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃
      have : Std.Associative addS := ⟨addS_assoc⟩
      have : Std.Commutative addS := ⟨addS_comm⟩
      ac_rfl
    rw [hreord, hvi_nvi, hj_nj, huv, hu_nvi_plus_vi_u, hu_nj_plus_j_u, hvi_nj_plus_j_nvi,
      addS_zero, addS_zero]
  -- Since S has no zero divisors, lhs = 0 or rhs = 0, so jS commutes with iS
  have hi_comm_j : mulS iS jS = mulS jS iS := by
    rcases mulS_eq_zero lhs rhs hprod with hl | hr
    · -- jS = -(u + v*i)
      dsimp only [lhs] at hl
      have hj_eq : jS = mulS negOneS (addS u.1 vi) := by
        apply addS_right_cancel (c := addS u.1 vi)
        rw [addS_comm jS, hl, addS_comm, addS_neg]
      rw [hj_eq, ← mulS_assoc iS negOneS, ← negOneS_comm iS, mulS_assoc negOneS,
        mulS_assoc negOneS]
      congr 1
      rw [mulS_addS, addS_mulS, u.2 iS]
      congr 1
      change mulS iS (mulS v.1 iS) = mulS (mulS v.1 iS) iS
      rw [← mulS_assoc, ← v.2 iS, mulS_assoc]
    · -- jS = u - v*i
      dsimp only [rhs] at hr
      have hj_eq : jS = addS u.1 nvi := by
        apply addS_right_cancel (c := nj)
        rw [addS_neg, hr]
      rw [hj_eq, mulS_addS, addS_mulS, u.2 iS]
      congr 1
      change mulS iS (mulS negOneS (mulS v.1 iS)) = mulS (mulS negOneS (mulS v.1 iS)) iS
      rw [← mulS_assoc, ← negOneS_comm iS, mulS_assoc, mulS_assoc negOneS]
      congr 1
      rw [← mulS_assoc, ← v.2 iS, mulS_assoc]
  exact hcomm_ne (congrArg Subtype.val hi_comm_j)

end Step2_NoQ8

section Step3_1_Bridge

/-- `Scalar X` is finite whenever `X` is a finite affine space. -/
private lemma finite_scalar {X : Type u} [Liner X] [Finite X] (hAffSp : IsAffineSpace X) :
    Finite (Scalar X) := by
  obtain ⟨o, e, hoe⟩ := hAffSp.exists_two_ne
  refine Finite.of_injective (fun s : Scalar X => scalarHomothetyFun s.2 o e) ?_
  intro s₁ s₂ hval
  dsimp only at hval
  apply Subtype.ext
  have h1 := scalarHomothetyFun_mem s₁.2 hoe
  have h2 := scalarHomothetyFun_mem s₂.2 hoe
  rw [hval] at h1
  exact (s₁.2.isPortion.portion_eq_of_mem hAffSp h1).symm.trans
    (s₂.2.isPortion.portion_eq_of_mem hAffSp h2)

/-- `NonzeroScalar X` has no subgroup isomorphic to `ZMod r × ZMod r` for any prime `r`. -/
theorem nonzeroScalar_no_zmod_prod_zmod
    {X : Type u} [Liner X] [Finite X]
    (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {negOne : Set (X × X × X)} (hneg1 : IsScalar negOne)
    (hneg1_add : thalesianScalarAdd (oneScalar X) negOne = zeroScalar X)
    {r : ℕ} (hr : Nat.Prime r)
    (f : letI := nonzeroScalarGroup hAffSp
      Multiplicative (ZMod r × ZMod r) →* NonzeroScalar X)
    (hf : Function.Injective f) : False := by
  classical
  let : Group (NonzeroScalar X) := nonzeroScalarGroup hAffSp
  have : Finite (Scalar X) := finite_scalar hAffSp
  have : Fintype (Scalar X) := Fintype.ofFinite (Scalar X)
  have : Finite (NonzeroScalar X) :=
    Finite.of_injective (fun g : NonzeroScalar X => (⟨g.1, g.2.1⟩ : Scalar X))
      (fun _ _ h => Subtype.ext (congrArg (Subtype.val : Scalar X → _) h))
  have : Fintype (NonzeroScalar X) := Fintype.ofFinite (NonzeroScalar X)
  let zeroS : Scalar X := ⟨zeroScalar X, zeroScalar_isScalar hAffSp⟩
  let oneS : Scalar X := ⟨oneScalar X, oneScalar_isScalar hAffSp⟩
  let negOneS : Scalar X := ⟨negOne, hneg1⟩
  let addS : Scalar X → Scalar X → Scalar X :=
    fun a b => ⟨thalesianScalarAdd a.1 b.1, a.2.thalesianAdd hAffSp hTh b.2⟩
  let mulS : Scalar X → Scalar X → Scalar X :=
    fun a b => ⟨portionMul a.1 b.1, a.2.mul hAffSp b.2⟩
  have addS_zero : ∀ a, addS a zeroS = a := fun a =>
    Subtype.ext (thalesianScalarAdd_zero hAffSp hTh a.2)
  have addS_comm : ∀ a b, addS a b = addS b a := fun a b =>
    Subtype.ext (thalesianScalarAdd_comm hAffSp hTh a.2 b.2)
  have addS_neg : ∀ a, addS (mulS negOneS a) a = zeroS := fun a => by
    rw [addS_comm]
    have h1 : mulS oneS a = a :=
      Subtype.ext (portionMul_one_and_one_mul hAffSp a.2.isPortion).2
    have h2 : mulS (addS oneS negOneS) a = addS (mulS oneS a) (mulS negOneS a) :=
      Subtype.ext (thalesianScalarAdd_mul hAffSp hTh oneS.2 negOneS.2 a.2)
    calc addS a (mulS negOneS a)
        = addS (mulS oneS a) (mulS negOneS a) := by rw [h1]
      _ = mulS (addS oneS negOneS) a := h2.symm
      _ = zeroS := by
          have h0 : addS oneS negOneS = zeroS := Subtype.ext hneg1_add
          rw [h0]
          exact Subtype.ext (portionMul_zero_and_zero_mul hAffSp a.2.isPortion).2
  let : Zero (Scalar X) := ⟨zeroS⟩
  let : Add (Scalar X) := ⟨addS⟩
  let : Neg (Scalar X) := ⟨fun a => mulS negOneS a⟩
  let : AddCommGroup (Scalar X) :=
    { add := addS
      add_assoc := fun a b c => Subtype.ext (thalesianScalarAdd_assoc hAffSp hTh a.2 b.2 c.2)
      zero := zeroS
      zero_add := fun a => (addS_comm zeroS a).trans (addS_zero a)
      add_zero := addS_zero
      add_comm := addS_comm
      neg := fun a => mulS negOneS a
      neg_add_cancel := addS_neg
      nsmul := nsmulRec
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := zsmulRec
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      sub := fun a b => addS a (mulS negOneS b)
      sub_eq_add_neg := fun _ _ => rfl }
  have : Nontrivial (Scalar X) :=
    ⟨⟨zeroS, oneS, fun h => zeroScalar_ne_oneScalar hAffSp (congrArg Subtype.val h)⟩⟩
  have hcard : Fintype.card (Scalar X) = Fintype.card (NonzeroScalar X) + 1 := by
    let e : NonzeroScalar X ≃ {s : Scalar X // s ≠ zeroS} :=
      { toFun := fun g => ⟨⟨g.1, g.2.1⟩, fun h => g.2.2 (congrArg Subtype.val h)⟩
        invFun := fun s => ⟨s.1.1, s.1.2, fun h => s.2 (Subtype.ext h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e]
    have h1 : Fintype.card {s : Scalar X // s ≠ zeroS} =
        (Finset.univ.erase zeroS).card := by
      rw [Fintype.card_subtype]
      congr 1; ext s; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ zeroS), Finset.card_univ]
    have hpos : 0 < Fintype.card (Scalar X) := Fintype.card_pos
    omega
  have hcop : (Fintype.card (NonzeroScalar X)).Coprime (Fintype.card (Scalar X)) := by
    rw [hcard]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  let act : NonzeroScalar X → Scalar X → Scalar X :=
    fun g v => ⟨portionMul g.1 v.1, g.2.1.mul hAffSp v.2⟩
  refine no_zmod_prod_zmod_of_free_action (G := NonzeroScalar X) (V := Scalar X) act
    (fun v => Subtype.ext (portionMul_one_and_one_mul hAffSp v.2.isPortion).2)
    (fun g h v => Subtype.ext (portionMul_assoc_left hAffSp g.2.1 h.2.1 v.2.isPortion))
    (fun g v w => Subtype.ext (mul_thalesianScalarAdd hAffSp hTh g.2.1 v.2 w.2))
    ?_ hcop hr f hf
  intro g v hv hgv
  apply Subtype.ext
  have hv0 : v.1 ≠ zeroScalar X := fun h => hv (Subtype.ext h)
  have h1 := portionMul_assoc_left hAffSp g.2.1 v.2 (v.2.inv hAffSp hv0).1.isPortion
  have hgv' : portionMul g.1 v.1 = v.1 := congrArg Subtype.val hgv
  rw [hgv', (portionMul_inv_self hAffSp v.2 hv0).1,
    (portionMul_one_and_one_mul hAffSp g.2.1.isPortion).1] at h1
  exact h1.symm

/-- `NonzeroScalar X` has no `Q₈` subgroup: no `i, j` with `i^2 = j^2` of order 2 and
`i * j * i⁻¹ = j⁻¹`. -/
theorem nonzeroScalar_no_q8
    {X : Type u} [Liner X] [Finite X]
    (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {negOne : Set (X × X × X)} (hneg1 : IsScalar negOne)
    (hneg1_add : thalesianScalarAdd (oneScalar X) negOne = zeroScalar X)
    (i j : NonzeroScalar X)
    (hi2_eq_j2 : @HMul.hMul _ _ _ (@instHMul _ (nonzeroScalarGroup hAffSp).toMul) i i =
                 @HMul.hMul _ _ _ (@instHMul _ (nonzeroScalarGroup hAffSp).toMul) j j)
    (hi2_ne1 : @HMul.hMul _ _ _ (@instHMul _ (nonzeroScalarGroup hAffSp).toMul) i i ≠
               (nonzeroScalarGroup hAffSp).one)
    (hi4 : letI := nonzeroScalarGroup hAffSp; (i * i) * (i * i) = 1)
    (hconj : letI := nonzeroScalarGroup hAffSp; i * j * i⁻¹ = j⁻¹) : False := by
  let : Group (NonzeroScalar X) := nonzeroScalarGroup hAffSp
  -- Show any element of order 2 in NonzeroScalar X equals negOne
  have hinv_eq : ∀ g : NonzeroScalar X, g * g = 1 → g ≠ 1 → g.1 = negOne := by
    intro g hg2 hg1
    let zeroS : Scalar X := ⟨zeroScalar X, zeroScalar_isScalar hAffSp⟩
    let oneS : Scalar X := ⟨oneScalar X, oneScalar_isScalar hAffSp⟩
    let negOneS : Scalar X := ⟨negOne, hneg1⟩
    let gS : Scalar X := ⟨g.1, g.2.1⟩
    let addS : Scalar X → Scalar X → Scalar X :=
      fun a b => ⟨thalesianScalarAdd a.1 b.1, a.2.thalesianAdd hAffSp hTh b.2⟩
    let mulS : Scalar X → Scalar X → Scalar X :=
      fun a b => ⟨portionMul a.1 b.1, a.2.mul hAffSp b.2⟩
    have hneg1_add' : addS oneS negOneS = zeroS := Subtype.ext hneg1_add
    have hadd_comm : ∀ a b, addS a b = addS b a := fun a b =>
      Subtype.ext (thalesianScalarAdd_comm hAffSp hTh a.2 b.2)
    have hadd_assoc : ∀ a b c, addS (addS a b) c = addS a (addS b c) := fun a b c =>
      Subtype.ext (thalesianScalarAdd_assoc hAffSp hTh a.2 b.2 c.2)
    have hadd_zero : ∀ a, addS a zeroS = a := fun a =>
      Subtype.ext (thalesianScalarAdd_zero hAffSp hTh a.2)
    have hmul_one : ∀ a, mulS a oneS = a := fun a =>
      Subtype.ext (portionMul_one_and_one_mul hAffSp a.2.isPortion).1
    have hone_mul : ∀ a, mulS oneS a = a := fun a =>
      Subtype.ext (portionMul_one_and_one_mul hAffSp a.2.isPortion).2
    have hadd_mul : ∀ a b c, mulS (addS a b) c = addS (mulS a c) (mulS b c) := fun a b c =>
      Subtype.ext (thalesianScalarAdd_mul hAffSp hTh a.2 b.2 c.2)
    have hmul_add : ∀ a b c, mulS a (addS b c) = addS (mulS a b) (mulS a c) := fun a b c =>
      Subtype.ext (mul_thalesianScalarAdd hAffSp hTh a.2 b.2 c.2)
    have hadd_neg : ∀ a, addS a (mulS negOneS a) = zeroS := fun a => by
      calc addS a (mulS negOneS a)
          = addS (mulS oneS a) (mulS negOneS a) := by rw [hone_mul]
        _ = mulS (addS oneS negOneS) a := (hadd_mul oneS negOneS a).symm
        _ = zeroS := by
            rw [hneg1_add']
            exact Subtype.ext (portionMul_zero_and_zero_mul hAffSp a.2.isPortion).2
    have hadd_right_cancel : ∀ {a b c : Scalar X}, addS a c = addS b c → a = b := by
      intro a b c h
      calc a = addS a zeroS := (hadd_zero a).symm
        _ = addS a (addS c (mulS negOneS c)) := by rw [hadd_neg]
        _ = addS (addS a c) (mulS negOneS c) := (hadd_assoc _ _ _).symm
        _ = addS (addS b c) (mulS negOneS c) := by rw [h]
        _ = addS b (addS c (mulS negOneS c)) := hadd_assoc _ _ _
        _ = addS b zeroS := by rw [hadd_neg]
        _ = b := hadd_zero b
    have hneg_comm : ∀ a, mulS negOneS a = mulS a negOneS := by
      intro a
      apply hadd_right_cancel (c := a)
      rw [hadd_comm (mulS negOneS a), hadd_neg, hadd_comm (mulS a negOneS)]
      calc zeroS = mulS a zeroS :=
            (Subtype.ext (portionMul_zero_and_zero_mul hAffSp a.2.isPortion).1).symm
        _ = mulS a (addS oneS negOneS) := by rw [hneg1_add']
        _ = addS (mulS a oneS) (mulS a negOneS) := hmul_add a oneS negOneS
        _ = addS a (mulS a negOneS) := by rw [hmul_one]
    -- (g + 1) * (g + (-1)) = g^2 - 1 = 0
    have hprod0 : mulS (addS gS oneS) (addS gS negOneS) = zeroS := by
      have hg2' : mulS gS gS = oneS :=
        Subtype.ext (congrArg (Subtype.val : NonzeroScalar X → _) hg2)
      rw [hadd_mul, hmul_add, hmul_add, hg2', hone_mul, hone_mul, ← hneg_comm gS]
      calc addS (addS oneS (mulS negOneS gS)) (addS gS negOneS)
          = addS (addS oneS negOneS) (addS gS (mulS negOneS gS)) := by
            have : Std.Associative addS := ⟨hadd_assoc⟩
            have : Std.Commutative addS := ⟨hadd_comm⟩
            ac_rfl
        _ = zeroS := by rw [hneg1_add', hadd_neg, hadd_zero]
    have hg_sub_ne : (addS gS negOneS).1 ≠ zeroScalar X := by
      intro h0
      apply hg1
      apply Subtype.ext
      have h1 : addS gS negOneS = zeroS := Subtype.ext h0
      have h2 : gS = oneS := by
        apply hadd_right_cancel (c := negOneS)
        rw [h1, hneg1_add']
      exact congrArg (Subtype.val : Scalar X → _) h2
    have hgp1 : addS gS oneS = zeroS := by
      let d := addS gS negOneS
      let dinv : Scalar X := ⟨portionInv d.1, (d.2.inv hAffSp hg_sub_ne).1⟩
      have hd1 : mulS d dinv = oneS := Subtype.ext (portionMul_inv_self hAffSp d.2 hg_sub_ne).1
      calc addS gS oneS = mulS (addS gS oneS) oneS := (hmul_one _).symm
        _ = mulS (addS gS oneS) (mulS d dinv) := by rw [hd1]
        _ = mulS (mulS (addS gS oneS) d) dinv :=
            (Subtype.ext (portionMul_assoc_left hAffSp (addS gS oneS).2 d.2 dinv.2.isPortion)).symm
        _ = mulS zeroS dinv := by rw [hprod0]
        _ = zeroS := Subtype.ext (portionMul_zero_and_zero_mul hAffSp dinv.2.isPortion).2
    have hg_eq : gS = negOneS := by
      apply hadd_right_cancel (c := oneS)
      rw [hgp1, hadd_comm, hneg1_add']
    exact congrArg Subtype.val hg_eq
  have hi2_neg : (i * i).1 = negOne := hinv_eq (i * i) hi4 hi2_ne1
  have hj2_neg : (j * j).1 = negOne := by rw [← hi2_eq_j2]; exact hi2_neg
  have hneg1_ne0 : negOne ≠ zeroScalar X := by
    rw [← hi2_neg]; exact (i * i).2.2
  have hneg1_G : (⟨negOne, hneg1, hneg1_ne0⟩ : NonzeroScalar X) = i * i :=
    Subtype.ext hi2_neg.symm
  have hij_eq : i * j = (i * i) * (j * i) := by
    have h1 : i * j = j⁻¹ * i := by
      calc i * j = (i * j * i⁻¹) * i := by rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = j⁻¹ * i := by rw [hconj]
    have hj_inv : j⁻¹ = (j * j) * j := by
      have hj4 : (j * j) * (j * j) = 1 := by rw [← hi2_eq_j2]; exact hi4
      symm
      apply eq_inv_of_mul_eq_one_left
      calc (j * j) * j * j = (j * j) * (j * j) := mul_assoc _ _ _
        _ = 1 := hj4
    rw [h1, hj_inv, ← hi2_eq_j2, mul_assoc]
  have hcomm_ne : portionMul i.1 j.1 ≠ portionMul j.1 i.1 := by
    intro h
    have hG : i * j = j * i := Subtype.ext h
    have h1 : (i * i) * (j * i) = 1 * (j * i) := by rw [← hij_eq, hG, one_mul]
    exact hi2_ne1 (mul_right_cancel h1)
  have hij_val : portionMul i.1 j.1 = portionMul negOne (portionMul j.1 i.1) := by
    have h := congrArg (Subtype.val : NonzeroScalar X → _) hij_eq
    change portionMul i.1 j.1 = portionMul (i * i).1 (portionMul j.1 i.1) at h
    rwa [hi2_neg] at h
  exact no_quaternion_scalars hAffSp hTh i.2.1 j.2.1 hneg1 hneg1_add
    hi2_neg hj2_neg hij_val hcomm_ne

end Step3_1_Bridge

section Step3_2_CyclicSylow

/-- In a finite `p`-group with no `ZMod p × ZMod p` subgroup, any two commuting elements of
order `p` generate the same cyclic subgroup. -/
private lemma mem_zpowers_of_comm_of_orderOf_eq_prime
    {P : Type*} [Group P] {p : ℕ} (hp : Nat.Prime p)
    (hno_ab : ∀ f : Multiplicative (ZMod p × ZMod p) →* P, ¬ Function.Injective f)
    {a b : P} (ha : orderOf a = p) (hb : orderOf b = p) (hcomm : a * b = b * a) :
    b ∈ Subgroup.zpowers a := by
  by_contra hnot
  have : NeZero p := ⟨hp.ne_zero⟩
  have hap : a ^ p = 1 := by rw [← ha, pow_orderOf_eq_one]
  have hbp : b ^ p = 1 := by rw [← hb, pow_orderOf_eq_one]
  let f : Multiplicative (ZMod p × ZMod p) →* P :=
    { toFun := fun x =>
        a ^ (Multiplicative.toAdd x).1.val * b ^ (Multiplicative.toAdd x).2.val
      map_one' := by simp
      map_mul' := fun x y => by
        have h1 : (Multiplicative.toAdd (x * y)).1.val =
            ((Multiplicative.toAdd x).1.val + (Multiplicative.toAdd y).1.val) % p := by
          rw [toAdd_mul, Prod.fst_add, ZMod.val_add]
        have h2 : (Multiplicative.toAdd (x * y)).2.val =
            ((Multiplicative.toAdd x).2.val + (Multiplicative.toAdd y).2.val) % p := by
          rw [toAdd_mul, Prod.snd_add, ZMod.val_add]
        rw [h1, h2]
        have hmod : ∀ (g : P) (n : ℕ), g ^ p = 1 → g ^ (n % p) = g ^ n := fun g n hg => by
          conv_rhs => rw [← Nat.div_add_mod n p]
          rw [pow_add, pow_mul, hg, one_pow, one_mul]
        rw [hmod a _ hap, hmod b _ hbp, pow_add, pow_add]
        have hcomm_pow : ∀ m n : ℕ, b ^ m * a ^ n = a ^ n * b ^ m := fun m n =>
          (Commute.pow_pow hcomm.symm m n).eq
        calc a ^ (Multiplicative.toAdd x).1.val * a ^ (Multiplicative.toAdd y).1.val *
              (b ^ (Multiplicative.toAdd x).2.val * b ^ (Multiplicative.toAdd y).2.val)
            = a ^ (Multiplicative.toAdd x).1.val *
              (a ^ (Multiplicative.toAdd y).1.val * b ^ (Multiplicative.toAdd x).2.val) *
              b ^ (Multiplicative.toAdd y).2.val := by simp [mul_assoc]
          _ = a ^ (Multiplicative.toAdd x).1.val *
              (b ^ (Multiplicative.toAdd x).2.val * a ^ (Multiplicative.toAdd y).1.val) *
              b ^ (Multiplicative.toAdd y).2.val := by rw [hcomm_pow]
          _ = a ^ (Multiplicative.toAdd x).1.val * b ^ (Multiplicative.toAdd x).2.val *
              (a ^ (Multiplicative.toAdd y).1.val * b ^ (Multiplicative.toAdd y).2.val) := by
              simp [mul_assoc] }
  apply hno_ab f
  rw [injective_iff_map_eq_one]
  intro x hx
  have hval : a ^ (Multiplicative.toAdd x).1.val * b ^ (Multiplicative.toAdd x).2.val = 1 := hx
  have hbj : b ^ (Multiplicative.toAdd x).2.val ∈ Subgroup.zpowers a := by
    have h1 : b ^ (Multiplicative.toAdd x).2.val = (a ^ (Multiplicative.toAdd x).1.val)⁻¹ :=
      eq_inv_of_mul_eq_one_right hval
    rw [h1]
    exact Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _)
  have hj0 : (Multiplicative.toAdd x).2 = 0 := by
    by_contra hjne
    have hj_pos : 0 < (Multiplicative.toAdd x).2.val :=
      Nat.pos_of_ne_zero (fun h => hjne ((ZMod.val_eq_zero _).mp h))
    have hj_lt : (Multiplicative.toAdd x).2.val < p := ZMod.val_lt _
    have hcop : Nat.Coprime (Multiplicative.toAdd x).2.val p :=
      ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hj_pos hj_lt)).symm
    let u := Nat.gcdA (Multiplicative.toAdd x).2.val p
    let v := Nat.gcdB (Multiplicative.toAdd x).2.val p
    have huv : (1 : ℤ) = ((Multiplicative.toAdd x).2.val : ℤ) * u + (p : ℤ) * v := by
      have h := Nat.gcd_eq_gcd_ab (Multiplicative.toAdd x).2.val p
      rwa [hcop.gcd_eq_one, Nat.cast_one] at h
    have hb_in : b ∈ Subgroup.zpowers a := by
      have h1 : b ^ ((Multiplicative.toAdd x).2.val : ℤ) ∈ Subgroup.zpowers a := by
        rw [zpow_natCast]; exact hbj
      have h2 : b ^ (1 : ℤ) =
        (b ^ ((Multiplicative.toAdd x).2.val : ℤ)) ^ u * (b ^ (p : ℤ)) ^ v := by
        rw [← zpow_mul, ← zpow_mul, ← zpow_add]
        congr 1
      have hbpz : b ^ (p : ℤ) = 1 := by simpa [zpow_natCast] using hbp
      rw [hbpz, one_zpow, mul_one, zpow_one] at h2
      rw [h2]
      exact Subgroup.zpow_mem _ h1 u
    exact hnot hb_in
  have hi0 : (Multiplicative.toAdd x).1 = 0 := by
    rw [hj0, ZMod.val_zero, pow_zero, mul_one] at hval
    have hdvd : p ∣ (Multiplicative.toAdd x).1.val := by
      have h := orderOf_dvd_of_pow_eq_one hval
      rwa [ha] at h
    have hlt : (Multiplicative.toAdd x).1.val < p := ZMod.val_lt _
    have h0 : (Multiplicative.toAdd x).1.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact (ZMod.val_eq_zero _).mp h0
  apply Multiplicative.toAdd.injective
  ext
  · exact hi0
  · exact hj0

/-- Every nontrivial finite `p`-group has a normal subgroup of index `p`. -/
private lemma exists_normal_index_prime {P : Type*} [Group P] [Fintype P]
    {p : ℕ} (hp : Nat.Prime p) (hP : IsPGroup p P) (hnt : 1 < Fintype.card P) :
    ∃ M : Subgroup P, M.Normal ∧ M.index = p := by
  classical
  induction hn : Fintype.card P using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    have : Fact p.Prime := ⟨hp⟩
    have : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (hn ▸ hnt)
    have hZ_nt : Nontrivial (Subgroup.center P) := hP.center_nontrivial
    have hZ_p : IsPGroup p (Subgroup.center P) := hP.to_subgroup (Subgroup.center P)
    obtain ⟨z, hz_ne1⟩ := exists_ne (1 : Subgroup.center P)
    obtain ⟨k, hk⟩ := hZ_p z
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · exact absurd (by simpa using hk) hz_ne1
      · exact hpos
    -- Pick an element of order p in center P
    have hz_ord : ∃ c : Subgroup.center P, orderOf c = p := by
      have hdvd : p ∣ Fintype.card (Subgroup.center P) := by
        obtain ⟨m, hm⟩ := hZ_p.exists_card_eq
        rw [Nat.card_eq_fintype_card] at hm
        have hm_pos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · rw [pow_zero] at hm
            have := Fintype.one_lt_card_iff_nontrivial.mpr hZ_nt
            omega
          · exact hpos
        rw [hm]; exact dvd_pow_self p hm_pos.ne'
      exact exists_prime_orderOf_dvd_card p hdvd
    obtain ⟨c, hc_ord⟩ := hz_ord
    let N : Subgroup P := Subgroup.zpowers c.1
    have hN_norm : N.Normal := by
      constructor
      intro x hx g
      rw [Subgroup.mem_zpowers_iff] at hx ⊢
      obtain ⟨m, rfl⟩ := hx
      refine ⟨m, ?_⟩
      have hcomm : g * c.1 = c.1 * g := Subgroup.mem_center_iff.mp c.2 g
      symm
      calc g * c.1 ^ m * g⁻¹ = c.1 ^ m * g * g⁻¹ := by
            rw [(Commute.zpow_right hcomm m).eq]
        _ = c.1 ^ m := mul_inv_cancel_right _ _
    have hN_card : Fintype.card N = p := by
      rw [Fintype.card_zpowers, Subgroup.orderOf_coe, hc_ord]
    by_cases hcard_eq : Fintype.card P = p
    · refine ⟨⊥, inferInstance, ?_⟩
      rw [Subgroup.index_bot, Nat.card_eq_fintype_card, hcard_eq]
    · have hQ_card_lt : Fintype.card (P ⧸ N) < n := by
        rw [← hn]
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
        simp only [Nat.card_eq_fintype_card] at hmul
        rw [hN_card] at hmul
        have hpos : 0 < Fintype.card (P ⧸ N) := Fintype.card_pos
        have hp_gt : 1 < p := hp.one_lt
        nlinarith
      have hQ_gt1 : 1 < Fintype.card (P ⧸ N) := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
        simp only [Nat.card_eq_fintype_card] at hmul
        rw [hN_card] at hmul
        by_contra hle
        have h1 : Fintype.card (P ⧸ N) = 1 := by
          have := Fintype.card_pos (α := P ⧸ N); omega
        rw [h1, one_mul] at hmul
        exact hcard_eq hmul
      have hQ_p : IsPGroup p (P ⧸ N) := hP.to_quotient N
      obtain ⟨M', hM'_norm, hM'_idx⟩ := ih (Fintype.card (P ⧸ N)) hQ_card_lt hQ_p hQ_gt1 rfl
      refine ⟨M'.comap (QuotientGroup.mk' N), hM'_norm.comap _, ?_⟩
      rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N), hM'_idx]

/-- An abelian finite `p`-group with a unique subgroup of order `p` is cyclic. -/
private lemma isCyclic_of_abelian_of_unique_order_p
    {P : Type*} [Group P] [Finite P] {p : ℕ} (hp : Nat.Prime p) (hP : IsPGroup p P)
    (hcomm : ∀ x y : P, x * y = y * x)
    (huniq : ∃ z : P, orderOf z = p ∧ ∀ x : P, x ^ p = 1 → x ∈ Subgroup.zpowers z) :
    IsCyclic P := by
  have := Fintype.ofFinite P
  classical
  -- Pick g of maximal order
  have hne : (Finset.univ : Finset P).Nonempty := Finset.univ_nonempty
  obtain ⟨g, _, hg_max⟩ := Finset.exists_max_image (Finset.univ : Finset P) orderOf hne
  refine ⟨g, fun x => ?_⟩
  by_contra hnot
  let H := Subgroup.zpowers g
  have hH_norm : H.Normal := ⟨fun a ha b => by rw [hcomm b a, mul_inv_cancel_right]; exact ha⟩
  have hQ_nt : Nontrivial (P ⧸ H) := by
    refine ⟨⟨QuotientGroup.mk x, 1, fun h => hnot ?_⟩⟩
    rwa [QuotientGroup.eq_one_iff] at h
  have hQ_p : IsPGroup p (P ⧸ H) := hP.to_quotient H
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : p ∣ Fintype.card (P ⧸ H) := by
    obtain ⟨m, hm⟩ := hQ_p.exists_card_eq
    rw [Nat.card_eq_fintype_card] at hm
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · rw [pow_zero] at hm
        have := Fintype.one_lt_card_iff_nontrivial.mpr hQ_nt
        omega
      · exact hpos
    rw [hm]; exact dvd_pow_self p hm_pos.ne'
  obtain ⟨q, hq_ord⟩ := exists_prime_orderOf_dvd_card p hdvd
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  have hy_not : y ∉ H := by
    intro hy
    have : (QuotientGroup.mk y : P ⧸ H) = 1 := (QuotientGroup.eq_one_iff y).mpr hy
    rw [this, orderOf_one] at hq_ord
    exact hp.ne_one hq_ord.symm
  have hyp_mem : y ^ p ∈ H := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hq_ord, pow_orderOf_eq_one]
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hyp_mem
  -- orderOf g = p ^ k with k ≥ 1
  obtain ⟨m, hm⟩ := hP g
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hm)
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [pow_zero] at hk
      obtain ⟨z, hz_ord, _⟩ := huniq
      have hle := hg_max z (Finset.mem_univ z)
      rw [hk, hz_ord] at hle
      exact absurd hle (not_le.mpr hp.one_lt)
    · exact hpos
  -- y ^ (p^k) = 1 since orderOf y ≤ orderOf g = p^k and both are powers of p
  have hy_pk : y ^ (p ^ k) = 1 := by
    obtain ⟨m', hm'⟩ := hP y
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hm')
    have hle : p ^ j ≤ p ^ k := by
      rw [← hj, ← hk]; exact hg_max y (Finset.mem_univ y)
    have hjk : j ≤ k := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    have hdvd_y : orderOf y ∣ p ^ k := by rw [hj]; exact Nat.pow_dvd_pow p hjk
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd_y
  -- Hence g ^ (r * p^(k-1)) = 1, so p ∣ r
  have hp_dvd_r : (p : ℤ) ∣ r := by
    have h1 : g ^ (r * (p ^ (k - 1) : ℕ)) = 1 := by
      rw [zpow_mul, zpow_natCast, hr, ← pow_mul, ← pow_succ']
      rwa [Nat.sub_add_cancel hk_pos]
    have hdvd_g : (orderOf g : ℤ) ∣ r * (p ^ (k - 1) : ℕ) :=
      orderOf_dvd_iff_zpow_eq_one.mpr h1
    rw [hk] at hdvd_g
    have hpk : ((p ^ k : ℕ) : ℤ) = (p : ℤ) * (p ^ (k - 1) : ℕ) := by
      norm_cast; rw [← pow_succ', Nat.sub_add_cancel hk_pos]
    rw [hpk] at hdvd_g
    have hpos_pk : ((p ^ (k - 1) : ℕ) : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    exact (mul_dvd_mul_iff_right hpos_pk).mp (by simpa [mul_comm] using hdvd_g)
  obtain ⟨s, rfl⟩ := hp_dvd_r
  -- (y * g ^ (-s)) ^ p = 1
  have hprod_p : (y * g ^ (-s)) ^ p = 1 := by
    have hc : Commute y (g ^ (-s)) := hcomm y (g ^ (-s))
    rw [hc.mul_pow, ← zpow_natCast (g ^ (-s)) p, ← zpow_mul]
    have hmul : -s * (p : ℤ) = -(p * s) := by ring
    rw [hmul, zpow_neg, hr, mul_inv_cancel]
  -- So y * g ^ (-s) ∈ ⟨z⟩ ⊆ H
  obtain ⟨z, hz_ord, hz_all⟩ := huniq
  have hz_mem_H : z ∈ H := by
    have hgp : (g ^ (p ^ (k - 1))) ^ p = 1 := by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hk_pos, ← hk, pow_orderOf_eq_one]
    have hgp_ne1 : g ^ (p ^ (k - 1)) ≠ 1 := by
      intro h1
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      rw [hk] at hdvd
      have hle := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
      have := Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hk_pos Nat.one_pos)
      omega
    have hgp_in_z : g ^ (p ^ (k - 1)) ∈ Subgroup.zpowers z := hz_all _ hgp
    have hgp_ord : orderOf (g ^ (p ^ (k - 1))) = p := by
      have hdvd := orderOf_dvd_of_pow_eq_one hgp
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
      · exact absurd (orderOf_eq_one_iff.mp h1) hgp_ne1
      · exact hp'
    have hcard_eq : Fintype.card (Subgroup.zpowers (g ^ (p ^ (k - 1)))) =
        Fintype.card (Subgroup.zpowers z) := by
      rw [Fintype.card_zpowers, Fintype.card_zpowers, hgp_ord, hz_ord]
    have hsub_le : Subgroup.zpowers (g ^ (p ^ (k - 1))) ≤ Subgroup.zpowers z :=
      Subgroup.zpowers_le.mpr hgp_in_z
    have hsub_eq : Subgroup.zpowers (g ^ (p ^ (k - 1))) = Subgroup.zpowers z :=
      Subgroup.eq_of_le_of_card_ge hsub_le (by simpa [Nat.card_eq_fintype_card] using hcard_eq.ge)
    have hz_in : z ∈ Subgroup.zpowers (g ^ (p ^ (k - 1))) := by
      rw [hsub_eq]; exact Subgroup.mem_zpowers z
    exact Subgroup.zpowers_le.mpr (Subgroup.pow_mem H (Subgroup.mem_zpowers g) _) hz_in
  have hys_in_H : y * g ^ (-s) ∈ H :=
    Subgroup.zpowers_le.mpr hz_mem_H (hz_all _ hprod_p)
  have hy_in_H : y ∈ H := by
    have : y = (y * g ^ (-s)) * g ^ s :=
      by rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    rw [this]
    exact H.mul_mem hys_in_H (Subgroup.zpow_mem H (Subgroup.mem_zpowers g) s)
  exact hy_not hy_in_H

/-- A finite `p`-group with no `ZMod p × ZMod p` subgroup and no `Q₈` subgroup is cyclic. -/
theorem isCyclic_of_isPGroup_of_no_elem_ab_of_no_q8
    {P : Type*} [Group P] [Finite P] {p : ℕ} (hp : Nat.Prime p) (hP : IsPGroup p P)
    (hno_ab : ∀ f : Multiplicative (ZMod p × ZMod p) →* P, ¬ Function.Injective f)
    (hno_q8 : ∀ i j : P, i * i = j * j → i * i ≠ 1 → (i * i) * (i * i) = 1 →
      i * j * i⁻¹ = j⁻¹ → False) :
    IsCyclic P := by
  have := Fintype.ofFinite P
  classical
  induction hn : Fintype.card P using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases hle1 : Fintype.card P ≤ 1
    · have : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp hle1
      exact ⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
    have hgt1 : 1 < Fintype.card P := by omega
    have : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp hgt1
    have : Fact p.Prime := ⟨hp⟩
    -- Unique subgroup of order p, generated by a central element z
    have huniq : ∃ z : P, orderOf z = p ∧ ∀ x : P, x ^ p = 1 → x ∈ Subgroup.zpowers z := by
      have hZ_nt : Nontrivial (Subgroup.center P) := hP.center_nontrivial
      have hZ_p : IsPGroup p (Subgroup.center P) := hP.to_subgroup (Subgroup.center P)
      have hdvd : p ∣ Fintype.card (Subgroup.center P) := by
        obtain ⟨m, hm⟩ := hZ_p.exists_card_eq
        rw [Nat.card_eq_fintype_card] at hm
        have hm_pos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · rw [pow_zero] at hm
            have := Fintype.one_lt_card_iff_nontrivial.mpr hZ_nt
            omega
          · exact hpos
        rw [hm]; exact dvd_pow_self p hm_pos.ne'
      obtain ⟨c, hc_ord⟩ := exists_prime_orderOf_dvd_card p hdvd
      have hc1_ord : orderOf c.1 = p := by rw [Subgroup.orderOf_coe, hc_ord]
      refine ⟨c.1, hc1_ord, fun x hx => ?_⟩
      by_cases hx1 : x = 1
      · rw [hx1]; exact Subgroup.one_mem _
      · have hx_ord : orderOf x = p := by
          rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hx) with h1 | hp'
          · exact absurd (orderOf_eq_one_iff.mp h1) hx1
          · exact hp'
        exact mem_zpowers_of_comm_of_orderOf_eq_prime hp hno_ab hc1_ord hx_ord
          (Subgroup.mem_center_iff.mp c.2 x).symm
    by_cases hcomm : ∀ x y : P, x * y = y * x
    · exact isCyclic_of_abelian_of_unique_order_p hp hP hcomm huniq
    · -- P is non-abelian: take a normal maximal subgroup M of index p
      obtain ⟨M, hM_norm, hM_idx⟩ := exists_normal_index_prime hp hP hgt1
      have hM_card_lt : Fintype.card M < n := by
        rw [← hn]
        have hmul := Subgroup.card_mul_index M
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hM_idx] at hmul
        have hpos : 0 < Fintype.card M := Fintype.card_pos
        have hp_gt : 1 < p := hp.one_lt
        nlinarith
      have hM_cyc : IsCyclic M :=
        ih (Fintype.card M) hM_card_lt (hP.to_subgroup M)
          (fun f hf => hno_ab (M.subtype.comp f) (M.subtype_injective.comp hf))
          (fun i j h1 h2 h3 h4 => hno_q8 i.1 j.1 (congrArg Subtype.val h1)
            (fun h => h2 (Subtype.ext h)) (congrArg Subtype.val h3) (congrArg Subtype.val h4))
          inferInstance rfl
      obtain ⟨aM, haM_gen⟩ := hM_cyc
      let a : P := aM.1
      have ha_mem : a ∈ M := aM.2
      have hM_eq : M = Subgroup.zpowers a := by
        ext x
        constructor
        · intro hx
          obtain ⟨m, hm⟩ := haM_gen ⟨x, hx⟩
          exact ⟨m, congrArg Subtype.val hm⟩
        · intro hx
          obtain ⟨m, rfl⟩ := hx
          exact M.zpow_mem ha_mem m
      obtain ⟨ma, hma⟩ := hP a
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hma)
      have ha_ord : orderOf a = p ^ k := hk
      have hM_card : Fintype.card M = p ^ k := by
        rw [hM_eq, Fintype.card_zpowers, ha_ord]
      -- Pick b ∉ M
      have hM_ne_top : M ≠ ⊤ := by
        intro htop
        rw [htop, Subgroup.index_top] at hM_idx
        exact hp.ne_one hM_idx.symm
      obtain ⟨b, hb_not⟩ : ∃ b : P, b ∉ M := by
        by_contra hall
        push Not at hall
        exact hM_ne_top (eq_top_iff.mpr fun x _ => hall x)
      -- Conjugation by b preserves M = ⟨a⟩
      have hconj_mem : b * a * b⁻¹ ∈ Subgroup.zpowers a := by
        rw [← hM_eq]; exact hM_norm.conj_mem a ha_mem b
      obtain ⟨r₀, hr₀⟩ := Subgroup.mem_zpowers_iff.mp hconj_mem
      -- Replace r₀ with a natural number r = (r₀ % p^k).toNat
      have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
      let r : ℕ := (r₀ % (p ^ k : ℤ)).toNat
      have hr : b * a * b⁻¹ = a ^ r := by
        rw [← hr₀]
        have hmod_nn : 0 ≤ r₀ % (p ^ k : ℤ) :=
          Int.emod_nonneg r₀ (by exact_mod_cast hpk_pos.ne')
        have h1 : (r : ℤ) = r₀ % (p ^ k : ℤ) := Int.toNat_of_nonneg hmod_nn
        rw [← zpow_natCast, h1]
        have hdiv := Int.mul_ediv_add_emod r₀ (p ^ k : ℤ)
        conv_lhs => rw [← hdiv]
        rw [zpow_add, zpow_mul, ← Nat.cast_pow, zpow_natCast, ← ha_ord, pow_orderOf_eq_one, one_zpow, one_mul]
      -- b does not commute with a (otherwise P = ⟨a, b⟩ is abelian)
      have hba_ne : b * a * b⁻¹ ≠ a := by
        intro hba
        have hcomm_ab : b * a = a * b := eq_mul_of_mul_inv_eq hba
        -- Every element of P is of the form b^i * a^j since [P : M] = p
        have hP_gen : ∀ x : P, ∃ (i : ℕ) (m : ℤ), x = b ^ i * a ^ m := by
          intro x
          have hQ_card : Fintype.card (P ⧸ M) = p := by
            rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hM_idx]
          have hqb_ne1 : (QuotientGroup.mk b : P ⧸ M) ≠ 1 := by
            rw [ne_eq, QuotientGroup.eq_one_iff]; exact hb_not
          have hqb_ord : orderOf (QuotientGroup.mk b : P ⧸ M) = p := by
            have hdvd := orderOf_dvd_card (x := (QuotientGroup.mk b : P ⧸ M))
            rw [hQ_card] at hdvd
            rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
            · exact absurd (orderOf_eq_one_iff.mp h1) hqb_ne1
            · exact hp'
          have hQ_cyc : Subgroup.zpowers (QuotientGroup.mk b : P ⧸ M) = ⊤ := by
            apply Subgroup.eq_top_of_card_eq
            simp only [Nat.card_eq_fintype_card, Fintype.card_zpowers, hqb_ord, hQ_card]
          have hqx : (QuotientGroup.mk x : P ⧸ M) ∈ Subgroup.zpowers (QuotientGroup.mk b : P ⧸ M) := by
            rw [hQ_cyc]; trivial
          obtain ⟨i₀, hi₀⟩ := Subgroup.mem_zpowers_iff.mp hqx
          let i : ℕ := (i₀ % (p : ℤ)).toNat
          have hi : (QuotientGroup.mk b : P ⧸ M) ^ i = QuotientGroup.mk x := by
            rw [← hi₀, ← zpow_natCast]
            have h1 : (i : ℤ) = i₀ % (p : ℤ) :=
              Int.toNat_of_nonneg (Int.emod_nonneg i₀ (by exact_mod_cast hp.ne_zero))
            rw [h1]
            conv_rhs => rw [← Int.mul_ediv_add_emod i₀ (p : ℤ)]
            rw [zpow_add, zpow_mul, zpow_natCast, ← hqb_ord, pow_orderOf_eq_one, one_zpow, one_mul]
          have hmem : (b ^ i)⁻¹ * x ∈ M := by
            rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
              QuotientGroup.mk_pow, hi, inv_mul_cancel]
          rw [hM_eq] at hmem
          obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
          exact ⟨i, m, by rw [hm, mul_inv_cancel_left]⟩
        apply hcomm
        intro x y
        obtain ⟨i, m, rfl⟩ := hP_gen x
        obtain ⟨j, l, rfl⟩ := hP_gen y
        have h1 : Commute (a ^ m) (b ^ j) := (Commute.zpow_left hcomm_ab.symm m).pow_right j
        have h2 : Commute (a ^ l) (b ^ i) := (Commute.zpow_left hcomm_ab.symm l).pow_right i
        calc b ^ i * a ^ m * (b ^ j * a ^ l)
            = b ^ i * (a ^ m * b ^ j) * a ^ l := by simp [mul_assoc]
          _ = b ^ i * (b ^ j * a ^ m) * a ^ l := by rw [h1.eq]
          _ = (b ^ i * b ^ j) * (a ^ m * a ^ l) := by simp [mul_assoc]
          _ = (b ^ j * b ^ i) * (a ^ l * a ^ m) := by rw [← pow_add, add_comm i j, pow_add, ← zpow_add, add_comm m l, zpow_add]
          _ = b ^ j * (b ^ i * a ^ l) * a ^ m := by simp [mul_assoc]
          _ = b ^ j * (a ^ l * b ^ i) * a ^ m := by rw [h2.eq]
          _ = b ^ j * a ^ l * (b ^ i * a ^ m) := by simp [mul_assoc]
      -- k ≥ 2 (if k = 0 then a = 1; if k = 1 then r ≡ 1 mod p since r^p ≡ 1 mod p)
      have hk_ge1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · rw [pow_zero] at ha_ord
          have ha1 : a = 1 := orderOf_eq_one_iff.mp ha_ord
          exact absurd (by simp [ha1]) hba_ne
        · exact hpos
      -- b^p ∈ M = ⟨a⟩
      have hbp_mem : b ^ p ∈ Subgroup.zpowers a := by
        rw [← hM_eq, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
        have hQ_card : Fintype.card (P ⧸ M) = p := by
          rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hM_idx]
        rw [← hQ_card]; exact pow_card_eq_one
      -- General conjugation: b^n * a * b^(-n) = a^(r^n)
      have hconj_pow : ∀ n : ℕ, b ^ n * a * (b ^ n)⁻¹ = a ^ (r ^ n) := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          have hre : b ^ (n + 1) * a * (b ^ (n + 1))⁻¹ = b * (b ^ n * a * (b ^ n)⁻¹) * b⁻¹ := by
            rw [pow_succ', mul_inv_rev]; simp only [mul_assoc]
          rw [hre, ihn, pow_succ']
          calc b * a ^ (r ^ n) * b⁻¹ = (b * a * b⁻¹) ^ (r ^ n) := conj_pow.symm
            _ = (a ^ r) ^ (r ^ n) := by rw [hr]
            _ = a ^ (r * r ^ n) := (pow_mul a r (r ^ n)).symm
      -- b^p commutes with a, so p^k ∣ r^p - 1
      have hrp_dvd : p ^ k ∣ r ^ p - 1 := by
        have hcomm_bp : b ^ p * a * (b ^ p)⁻¹ = a := by
          obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hbp_mem
          rw [← hm, ← zpow_neg, ← zpow_add_one, add_comm, zpow_one_add, mul_assoc,
            ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
        rw [hconj_pow p] at hcomm_bp
        have hpos_r : 1 ≤ r ^ p := by
          rcases Nat.eq_zero_or_pos r with hr0 | hrpos
          · rw [hr0, pow_zero] at hr
            have ha1 : a = 1 := by
              have := congrArg (fun x => b⁻¹ * x * b) hr
              simpa [mul_assoc] using this
            exact absurd (by simp [ha1]) hba_ne
          · exact Nat.one_le_pow p r hrpos
        have h1 : a ^ (r ^ p - 1) = 1 := by
          apply mul_right_cancel (b := a)
          rw [← pow_succ, Nat.sub_add_cancel hpos_r, one_mul, hcomm_bp]
        rw [← ha_ord]; exact orderOf_dvd_of_pow_eq_one h1
      -- Helper: every element of order p in P lies in M
      have hord_p_mem_M : ∀ x : P, x ^ p = 1 → x ∈ M := by
        intro x hx
        obtain ⟨z, hz_ord, hz_all⟩ := huniq
        have hgp : (a ^ (p ^ (k - 1))) ^ p = 1 := by
          rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hk_ge1, ← ha_ord, pow_orderOf_eq_one]
        have hgp_ne1 : a ^ (p ^ (k - 1)) ≠ 1 := by
          intro h1
          have hdvd := orderOf_dvd_of_pow_eq_one h1
          rw [ha_ord] at hdvd
          have hle := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
          have := Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hk_ge1 Nat.one_pos)
          omega
        have hgp_ord : orderOf (a ^ (p ^ (k - 1))) = p := by
          rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hgp) with h1 | hp'
          · exact absurd (orderOf_eq_one_iff.mp h1) hgp_ne1
          · exact hp'
        have hsub_eq : Subgroup.zpowers (a ^ (p ^ (k - 1))) = Subgroup.zpowers z := by
          apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (hz_all _ hgp))
          simp only [Nat.card_eq_fintype_card, Fintype.card_zpowers, hgp_ord, hz_ord, le_refl]
        have hx_in : x ∈ Subgroup.zpowers (a ^ (p ^ (k - 1))) := by
          rw [hsub_eq]; exact hz_all x hx
        exact Subgroup.zpowers_le.mpr (M.pow_mem ha_mem _) hx_in
      -- Formula: (b * a^v)^p = b^p * a^(v * ∑ i ∈ range p, r^i)
      have hba_pow' : ∀ (v n : ℕ),
          (a ^ v * b) ^ n = a ^ (v * ∑ i ∈ Finset.range n, r ^ i) * b ^ n := by
        intro v n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ, ihn, Finset.sum_range_succ, mul_add, pow_add]
          have hconj_v : b ^ n * a ^ v = a ^ (v * r ^ n) * b ^ n := by
            have h1 : b ^ n * a ^ v * (b ^ n)⁻¹ = a ^ (v * r ^ n) := by
              calc b ^ n * a ^ v * (b ^ n)⁻¹ = (b ^ n * a * (b ^ n)⁻¹) ^ v := conj_pow.symm
                _ = (a ^ (r ^ n)) ^ v := by rw [hconj_pow n]
                _ = a ^ (v * r ^ n) := by rw [← pow_mul, mul_comm]
            exact eq_mul_of_mul_inv_eq h1
          calc a ^ (v * ∑ i ∈ Finset.range n, r ^ i) * b ^ n * (a ^ v * b)
              = a ^ (v * ∑ i ∈ Finset.range n, r ^ i) * (b ^ n * a ^ v) * b := by simp [mul_assoc]
            _ = a ^ (v * ∑ i ∈ Finset.range n, r ^ i) * (a ^ (v * r ^ n) * b ^ n) * b := by rw [hconj_v]
            _ = a ^ (v * ∑ i ∈ Finset.range n, r ^ i) * a ^ (v * r ^ n) * (b ^ n * b) := by simp [mul_assoc]
            _ = a ^ (v * ∑ i ∈ Finset.range n, r ^ i) * a ^ (v * r ^ n) * b ^ (n + 1) := by rw [pow_succ]
      -- Write b^p = a^s with 0 ≤ s < p^k
      obtain ⟨s₀, hs₀⟩ := Subgroup.mem_zpowers_iff.mp hbp_mem
      let s : ℕ := (s₀ % (p ^ k : ℤ)).toNat
      have hs : b ^ p = a ^ s := by
        rw [← hs₀]
        have h1 : (s : ℤ) = s₀ % (p ^ k : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg s₀ (by exact_mod_cast hpk_pos.ne'))
        rw [← zpow_natCast, h1]
        conv_lhs => rw [← Int.mul_ediv_add_emod s₀ (p ^ k : ℤ)]
        rw [zpow_add, zpow_mul, ← Nat.cast_pow, zpow_natCast, ← ha_ord, pow_orderOf_eq_one, one_zpow, one_mul]
      -- Since b^p commutes with b, a^s = b * a^s * b⁻¹ = a^(s * r), so p^k ∣ s * (r - 1)
      -- Since r ≢ 1 (mod p^k), p ∣ s!
      have hr_ge1 : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with hr0 | hrpos
        · rw [hr0, pow_zero] at hr
          have ha1 : a = 1 := by
            have := congrArg (fun x => b⁻¹ * x * b) hr
            simpa [mul_assoc] using this
          exact absurd (by simp [ha1]) hba_ne
        · exact hrpos
      have hr_ne1 : ¬ (p ^ k ∣ r - 1) := by
        intro hdvd
        apply hba_ne
        rw [hr]
        have h1 : a ^ (r - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp (ha_ord ▸ hdvd)
        calc a ^ r = a ^ (r - 1 + 1) := by rw [Nat.sub_add_cancel hr_ge1]
          _ = a ^ (r - 1) * a := pow_succ a (r - 1)
          _ = a := by rw [h1, one_mul]
      have hp_dvd_s : p ∣ s := by
        have hfix : a ^ (s * (r - 1)) = 1 := by
          have h1 : a ^ (s * r) = a ^ s := by
            calc a ^ (s * r) = (a ^ r) ^ s := by rw [← pow_mul, mul_comm]
              _ = (b * a * b⁻¹) ^ s := by rw [← hr]
              _ = b * a ^ s * b⁻¹ := conj_pow
              _ = b * b ^ p * b⁻¹ := by rw [← hs]
              _ = b ^ p := by rw [← pow_succ', pow_succ, mul_inv_cancel_right]
              _ = a ^ s := hs
          apply mul_right_cancel (b := a ^ s)
          rw [← pow_add, one_mul]
          have : s * (r - 1) + s = s * r := by
            calc s * (r - 1) + s = s * (r - 1) + s * 1 := by rw [mul_one]
              _ = s * (r - 1 + 1) := (mul_add _ _ _).symm
              _ = s * r := by rw [Nat.sub_add_cancel hr_ge1]
          rw [this, h1]
        have hdvd_sr : p ^ k ∣ s * (r - 1) := by rw [← ha_ord]; exact orderOf_dvd_of_pow_eq_one hfix
        by_contra hndvd
        have hcop : Nat.Coprime (p ^ k) s := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
        exact hr_ne1 (hcop.dvd_of_dvd_mul_left hdvd_sr)
      -- Helper: if S = ∑ i ∈ range p, r^i satisfies p ∣ S and ¬(p^2 ∣ S), we get a contradiction
      have hcontra_of_S : ∀ S : ℕ, S = ∑ i ∈ Finset.range p, r ^ i →
          p ∣ S → ¬ (p ^ 2 ∣ S) → False := by
        intro S hS_eq hpS hnp2S
        obtain ⟨u, hu⟩ := hpS
        have hpu : ¬ (p ∣ u) := by
          intro hdu; apply hnp2S
          obtain ⟨w, rfl⟩ := hdu
          exact ⟨w, by rw [hu, pow_two, mul_assoc]⟩
        obtain ⟨t, ht⟩ := hp_dvd_s
        -- Solve u * v ≡ -t (mod p^(k-1))
        have hcop : Nat.Coprime u (p ^ (k - 1)) :=
          (hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right (k - 1)
        obtain ⟨v, hv⟩ : ∃ v : ℕ, (u * v + t) % p ^ (k - 1) = 0 := by
          have : NeZero (p ^ (k - 1)) := ⟨(pow_pos hp.pos _).ne'⟩
          let uZ : ZMod (p ^ (k - 1)) := u
          have hu_unit : IsUnit uZ := (ZMod.isUnit_iff_coprime u (p ^ (k - 1))).mpr hcop
          obtain ⟨uinv, huinv⟩ := hu_unit
          let vZ : ZMod (p ^ (k - 1)) := -(t : ZMod (p ^ (k - 1))) * (uinv⁻¹ : (ZMod (p ^ (k - 1)))ˣ)
          refine ⟨vZ.val, ?_⟩
          rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
          push_cast
          rw [ZMod.natCast_zmod_val]
          have : (u : ZMod (p ^ (k - 1))) * vZ + (t : ZMod (p ^ (k - 1))) = 0 := by
            dsimp only [vZ]
            dsimp only [uZ] at huinv
            rw [← huinv]
            simp [mul_comm]
          exact this
        have hdvd_pk : p ^ k ∣ v * S + s := by
          have h1 : p ^ (k - 1) ∣ u * v + t := Nat.dvd_of_mod_eq_zero hv
          obtain ⟨w, hw⟩ := h1
          refine ⟨w, ?_⟩
          have hpk : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk_ge1]
          rw [hu, ht, hpk]
          calc v * (p * u) + p * t = p * (u * v + t) := by ring
            _ = p * (p ^ (k - 1) * w) := by rw [hw]
            _ = p * p ^ (k - 1) * w := by ring
        have hpow1 : (a ^ v * b) ^ p = 1 := by
          rw [hba_pow' v p, ← hS_eq, hs, ← pow_add]
          exact orderOf_dvd_iff_pow_eq_one.mp (ha_ord ▸ hdvd_pk)
        have hmem_M : a ^ v * b ∈ M := hord_p_mem_M _ hpow1
        have hb_in_M : b ∈ M := by
          have : b = (a ^ v)⁻¹ * (a ^ v * b) := by rw [inv_mul_cancel_left]
          rw [this]
          exact M.mul_mem (M.inv_mem (M.pow_mem ha_mem v)) hmem_M
        exact hb_not hb_in_M
      -- Now split into p odd vs p = 2
      rcases hp.eq_two_or_odd with rfl | hp_odd
      · -- Case p = 2: r^2 ≡ 1 (mod 2^k), r ≢ 1 (mod 2^k)
        have hk_ge2 : 2 ≤ k := by
          by_contra hlt
          have hk1 : k = 1 := by omega
          rw [hk1, pow_one] at hrp_dvd hr_ne1
          have hr_odd : r % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one r with h | h
            · have h2r2 : 2 ∣ r ^ 2 := dvd_pow (Nat.dvd_of_mod_eq_zero h) (by norm_num)
              obtain ⟨x, hx⟩ := h2r2
              obtain ⟨y, hy⟩ := hrp_dvd
              have : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r hr_ge1
              omega
            · exact h
          exact hr_ne1 (by omega)
        -- S = 1 + r
        have hS2 : ∑ i ∈ Finset.range 2, r ^ i = 1 + r := by
          simp [Finset.sum_range_succ]
        have hr_odd : r % 2 = 1 := by
          have h2dvd : 2 ∣ r ^ 2 - 1 := dvd_trans (dvd_pow_self 2 (by omega)) hrp_dvd
          have : (r ^ 2 - 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
          rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
          · have h2r2 : 2 ∣ r ^ 2 := ⟨2 * m * m, by rw [hm]; ring⟩
            obtain ⟨x, hx⟩ := h2r2
            obtain ⟨y, hy⟩ := h2dvd
            have : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r hr_ge1
            omega
          · omega
        by_cases h4 : 4 ∣ 1 + r
        · -- 4 ∣ r + 1, so 2^(k-1) ∣ r + 1 (since r - 1 ≡ 2 mod 4, so gcd(r-1, 2^k) = 2)
          have h2k1_dvd_rp1 : 2 ^ (k - 1) ∣ r + 1 := by
            have hfac : r ^ 2 - 1 = (r - 1) * (r + 1) := by
              zify [hr_ge1, Nat.one_le_pow 2 r hr_ge1]; ring
            rw [hfac] at hrp_dvd
            have hrm1_ndvd4 : ¬ (4 ∣ r - 1) := by omega
            have hrm1_eq : ∃ q, r - 1 = 2 * q ∧ Odd q := by
              obtain ⟨q, hq⟩ : 2 ∣ r - 1 := by omega
              refine ⟨q, hq, ?_⟩
              by_contra hne
              rw [Nat.not_odd_iff_even] at hne
              obtain ⟨w, hw⟩ := hne
              exact hrm1_ndvd4 ⟨w, by omega⟩
            obtain ⟨q, hq, hq_odd⟩ := hrm1_eq
            rw [hq, mul_assoc] at hrp_dvd
            have hpk : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk_ge1]
            rw [hpk] at hrp_dvd
            have hdvd' : 2 ^ (k - 1) ∣ q * (r + 1) := (Nat.mul_dvd_mul_iff_left (by norm_num)).mp hrp_dvd
            have hcop : Nat.Coprime (2 ^ (k - 1)) q :=
              (Nat.coprime_two_left.mpr hq_odd).pow_left (k - 1)
            exact hcop.dvd_of_dvd_mul_left hdvd'
          -- Also 2^(k-1) ∣ s since b^2 = a^s is fixed by b: a^(s*(r-1)) = 1
          -- Actually, check if 2^k ∣ r + 1 (Q8 case) or not (r ≡ -1 + 2^(k-1) mod 2^k)
          have h2k1_dvd_s : 2 ^ (k - 1) ∣ s := by
            have hfix : a ^ (s * (r - 1)) = 1 := by
              have h1 : a ^ (s * r) = a ^ s := by
                calc a ^ (s * r) = (a ^ r) ^ s := by rw [← pow_mul, mul_comm]
                  _ = (b * a * b⁻¹) ^ s := by rw [← hr]
                  _ = b * a ^ s * b⁻¹ := conj_pow
                  _ = b * b ^ 2 * b⁻¹ := by rw [← hs]
                  _ = b ^ 2 := by rw [← pow_succ', pow_succ, mul_inv_cancel_right]
                  _ = a ^ s := hs
              apply mul_right_cancel (b := a ^ s)
              rw [← pow_add, one_mul]
              have : s * (r - 1) + s = s * r := by
                calc s * (r - 1) + s = s * (r - 1) + s * 1 := by rw [mul_one]
                  _ = s * (r - 1 + 1) := (mul_add _ _ _).symm
                  _ = s * r := by rw [Nat.sub_add_cancel hr_ge1]
              rw [this, h1]
            have hdvd_sr : 2 ^ k ∣ s * (r - 1) := by rw [← ha_ord]; exact orderOf_dvd_of_pow_eq_one hfix
            obtain ⟨q, hq, hq_odd⟩ : ∃ q, r - 1 = 2 * q ∧ Odd q := by
              obtain ⟨q, hq⟩ : 2 ∣ r - 1 := by omega
              refine ⟨q, hq, ?_⟩
              by_contra hne
              rw [Nat.not_odd_iff_even] at hne
              obtain ⟨w, hw⟩ := hne
              omega
            rw [hq, ← mul_assoc, mul_comm s 2, mul_assoc] at hdvd_sr
            have hpk : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk_ge1]
            rw [hpk] at hdvd_sr
            have hdvd' : 2 ^ (k - 1) ∣ s * q := (Nat.mul_dvd_mul_iff_left (by norm_num)).mp hdvd_sr
            have hcop : Nat.Coprime (2 ^ (k - 1)) q :=
              (Nat.coprime_two_left.mpr hq_odd).pow_left (k - 1)
            exact hcop.dvd_of_dvd_mul_right hdvd'
          -- Since b^2 ≠ 1 (otherwise b ∈ M), s ≡ 2^(k-1) (mod 2^k), so b^2 = a^(2^(k-1))
          have hb2_eq : b ^ 2 = a ^ (2 ^ (k - 1)) := by
            obtain ⟨w, hw⟩ := h2k1_dvd_s
            have hb2_ne1 : b ^ 2 ≠ 1 := fun h1 => hb_not (hord_p_mem_M b h1)
            have hw_odd : Odd w := by
              by_contra hne
              rw [Nat.not_odd_iff_even] at hne
              obtain ⟨m, hm⟩ := hne
              apply hb2_ne1
              rw [hs, hw, hm]
              have : 2 ^ (k - 1) * (m + m) = 2 ^ k * m := by
                have hpk : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk_ge1]
                rw [hpk]; ring
              rw [this, pow_mul, ← ha_ord, pow_orderOf_eq_one, one_pow]
            obtain ⟨m, rfl⟩ := hw_odd
            rw [hs, hw]
            have : 2 ^ (k - 1) * (2 * m + 1) = 2 ^ k * m + 2 ^ (k - 1) := by
              have hpk : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk_ge1]
              rw [hpk]; ring
            rw [this, pow_add, pow_mul, ← ha_ord, pow_orderOf_eq_one, one_pow, one_mul]
          by_cases h2k_rp1 : 2 ^ k ∣ r + 1
          · -- Q₈ case! i = b, j = a^(2^(k-2))
            let i : P := b
            let j : P := a ^ (2 ^ (k - 2))
            have hj2 : j * j = a ^ (2 ^ (k - 1)) := by
              dsimp only [j]
              rw [← pow_add, ← two_mul, ← pow_succ']
              congr 2; omega
            have hi2 : i * i = a ^ (2 ^ (k - 1)) := by
              dsimp only [i]; rw [← pow_two, hb2_eq]
            have hi2_ne1 : i * i ≠ 1 := by
              rw [hi2]
              intro h1
              have hdvd := orderOf_dvd_of_pow_eq_one h1
              rw [ha_ord] at hdvd
              have hle := Nat.le_of_dvd (pow_pos (by norm_num) _) hdvd
              have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.sub_lt hk_ge1 Nat.one_pos)
              omega
            have hi4 : (i * i) * (i * i) = 1 := by
              rw [hi2, ← pow_add, ← two_mul, ← pow_succ', Nat.sub_add_cancel hk_ge1,
                ← ha_ord, pow_orderOf_eq_one]
            have hconj_ij : i * j * i⁻¹ = j⁻¹ := by
              have hba_inv : b * a * b⁻¹ = a⁻¹ := by
                rw [hr]
                apply eq_inv_of_mul_eq_one_left
                rw [← pow_succ]
                exact orderOf_dvd_iff_pow_eq_one.mp (ha_ord ▸ h2k_rp1)
              dsimp only [i, j]
              rw [← conj_pow, hba_inv, inv_pow]
            exact (hno_q8 i j (hi2.trans hj2.symm) hi2_ne1 hi4 hconj_ij).elim
          · -- r + 1 ≡ 2^(k-1) (mod 2^k), so (a * b)^2 = 1, contradicting b ∉ M
            obtain ⟨w, hw⟩ := h2k1_dvd_rp1
            have hw_odd : Odd w := by
              by_contra hne
              rw [Nat.not_odd_iff_even] at hne
              obtain ⟨m, hm⟩ := hne
              apply h2k_rp1
              refine ⟨m, ?_⟩
              have hpk : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk_ge1]
              rw [hw, hm, hpk]; ring
            obtain ⟨m, rfl⟩ := hw_odd
            have hab2 : (a * b) ^ 2 = 1 := by
              have h1 := hba_pow' 1 2
              simp only [pow_one, one_mul, hS2] at h1
              rw [h1, hb2_eq, ← pow_add, add_comm 1 r, hw]
              have : 2 ^ (k - 1) * (2 * m + 1) + 2 ^ (k - 1) = 2 ^ k * (m + 1) := by
                have hpk : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk_ge1]
                rw [hpk]; ring
              rw [this, pow_mul, ← ha_ord, pow_orderOf_eq_one, one_pow]
            have hab_mem : a * b ∈ M := hord_p_mem_M _ hab2
            exact (hb_not (by simpa [inv_mul_cancel_left] using M.mul_mem (M.inv_mem ha_mem) hab_mem)).elim
        · -- ¬(4 ∣ 1 + r), while 2 ∣ 1 + r: apply hcontra_of_S directly!
          exact (hcontra_of_S (1 + r) hS2.symm (by omega) (by simpa [pow_two] using h4)).elim
      · -- Case p odd: r ≡ 1 (mod p), so S = ∑_{i < p} r^i ≡ p (mod p^2), apply hcontra_of_S!
        have hp_dvd_rm1 : p ∣ r - 1 := by
          -- Fermat's little theorem: r^p ≡ r (mod p), and r^p ≡ 1 (mod p)
          have h1 : (r : ZMod p) ^ p = 1 := by
            have hdp : p ∣ r ^ p - 1 := dvd_trans (dvd_pow_self p (by omega)) hrp_dvd
            have hpos_r : 1 ≤ r ^ p := Nat.one_le_pow p r hr_ge1
            have := (ZMod.natCast_eq_zero_iff (r ^ p - 1) p).mpr hdp
            rw [Nat.cast_sub hpos_r, Nat.cast_pow, Nat.cast_one] at this
            exact sub_eq_zero.mp this
          have h2 : (r : ZMod p) ^ p = (r : ZMod p) := ZMod.pow_card (r : ZMod p)
          rw [h2] at h1
          have h3 : ((r - 1 : ℕ) : ZMod p) = 0 := by
            rw [Nat.cast_sub hr_ge1, Nat.cast_one, h1, sub_self]
          exact (ZMod.natCast_eq_zero_iff (r - 1) p).mp h3
        obtain ⟨m, hm⟩ := hp_dvd_rm1
        have hr_eq : r = 1 + p * m := by omega
        -- Compute ∑_{i < p} (1 + p*m)^i mod p^2 = p + p*m * (p*(p-1)/2) ≡ p (mod p^2)
        have hS_mod : (∑ i ∈ Finset.range p, r ^ i : ℕ) % (p ^ 2) = p := by
          -- Work in ZMod (p^2)
          have hZ : ((∑ i ∈ Finset.range p, r ^ i : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
            push_cast
            have hterm : ∀ i ∈ Finset.range p, (r : ZMod (p ^ 2)) ^ i = 1 + (i : ZMod (p ^ 2)) * (p * m : ZMod (p ^ 2)) := by
              intro i _
              induction i with
              | zero => simp
              | succ i ihi =>
                have hi : i ∈ Finset.range p := by simp only [Finset.mem_range] at *; omega
                calc (r : ZMod (p ^ 2)) ^ (i + 1)
                    = (r : ZMod (p ^ 2)) ^ i * (r : ZMod (p ^ 2)) := pow_succ _ _
                  _ = (1 + (i : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)))) *
                        (1 + (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2))) := by
                      rw [ihi hi, hr_eq]; push_cast; rfl
                  _ = 1 + ((i + 1 : ℕ) : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2))) := by
                      have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
                        norm_cast; exact ZMod.natCast_self (p ^ 2)
                      push_cast
                      linear_combination (i : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) ^ 2 * hp2
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.sum_mul]
            -- ∑_{i < p} i = p * (p - 1) / 2, and since p is odd, 2 ∣ p - 1, so p ∣ ∑_{i < p} i
            have hsum_dvd : p ∣ ∑ i ∈ Finset.range p, i := by
              rw [Finset.sum_range_id]
              obtain ⟨q, hq⟩ : 2 ∣ p - 1 := ⟨(p - 1) / 2, by omega⟩
              refine ⟨q, ?_⟩
              rw [hq, Nat.mul_div_assoc p (dvd_mul_right 2 q)]
              simp [Nat.mul_div_cancel_left q (by norm_num : 0 < 2)]
            obtain ⟨q, hq⟩ := hsum_dvd
            have hzero : (∑ i ∈ Finset.range p, (i : ZMod (p ^ 2))) * (p * m : ZMod (p ^ 2)) = 0 := by
              have hcast : (∑ i ∈ Finset.range p, (i : ZMod (p ^ 2))) = ((∑ i ∈ Finset.range p, i : ℕ) : ZMod (p ^ 2)) := by
                push_cast; rfl
              rw [hcast, hq]
              push_cast
              have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
                have : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
                simpa [pow_two] using this
              linear_combination (q : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) * hp2
            rw [hzero, add_zero]
          have hlt : p < p ^ 2 := by nlinarith [hp.one_lt]
          have h1 := congrArg ZMod.val hZ
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at h1
          exact h1
        have hp_dvd_S : p ∣ ∑ i ∈ Finset.range p, r ^ i := by
          have h1 := Nat.div_add_mod (∑ i ∈ Finset.range p, r ^ i) (p ^ 2)
          rw [hS_mod] at h1
          rw [← h1]
          exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self p (by norm_num)) _) (dvd_refl p)
        have hnp2_dvd_S : ¬ (p ^ 2 ∣ ∑ i ∈ Finset.range p, r ^ i) := by
          intro hdvd
          have := Nat.mod_eq_zero_of_dvd hdvd
          rw [hS_mod] at this
          exact hp.ne_zero this
        exact (hcontra_of_S _ rfl hp_dvd_S hnp2_dvd_S).elim

end Step3_2_CyclicSylow

end Liner
