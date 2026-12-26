import Mathlib.FieldTheory.Finite.Basic
import LeanGeom.Liner.AffineAutomorphisms.DesarguesianAut
import LeanGeom.Liner.AffineAutomorphisms.FiniteFieldAut

/-!
# Automorphisms of Finite Desarguesian Affine Spaces (Chapter 19, §19.5)

This file formalizes §19.5 of *Liner Geometry*:
- Theorem 19.5.1 (`card_affSubgroup_finite_desarguesian`)
- Theorem 19.5.2 (`card_aut_finite_desarguesian`)
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- Helper: in a finite Desarguesian affine space, `Scalar X` is finite and every line has
cardinality `Nat.card (Scalar X)`. -/
lemma finite_scalar_and_isKBalancedWith_two [Finite X] (hAffSp : IsAffineSpace X)
    (hDes : IsDesarguesian X) :
    Finite (Scalar X) ∧ IsKBalancedWith X 2 (Nat.card (Scalar X) : Cardinal.{u}) := by
  obtain ⟨a, b, hab⟩ := hAffSp.exists_two_ne
  have hL : IsLine (line a b) := ⟨a, b, hab, rfl⟩
  let φ := coordChart hAffSp hDes hL (refl_left a b) (refl_right a b) hab
  have hfin : Finite (Scalar X) := Finite.of_equiv (line a b : Set X) φ
  refine ⟨hfin, (isKBalancedWith_two_iff _).mpr fun L hL' => ?_⟩
  obtain ⟨z, hz, u, hu, hzu⟩ := hL'.exists_two_ne
  let ψ := coordChart hAffSp hDes hL' hz hu hzu
  have : Fintype (Scalar X) := Fintype.ofFinite (Scalar X)
  rw [Cardinal.mk_congr ψ, Cardinal.mk_fintype, Nat.card_eq_fintype_card]

/-- Helper: in a finite Desarguesian affine space, every flat of rank `k` (`1 ≤ k`) has
cardinality `(Nat.card (Scalar X)) ^ (k - 1)`. -/
lemma isKBalancedWith_pow_of_finite_desarguesian [Finite X] (hAffSp : IsAffineSpace X)
    (hDes : IsDesarguesian X) {k : ℕ} (hk : 1 ≤ k) :
    IsKBalancedWith X (k : Cardinal.{u})
      (((Nat.card (Scalar X)) ^ (k - 1) : ℕ) : Cardinal.{u}) := by
  have ⟨hfinS, h2⟩ := finite_scalar_and_isKBalancedWith_two hAffSp hDes
  set r := Nat.card (Scalar X)
  have h3le : (3 : Cardinal.{u}) ≤ (r : Cardinal.{u}) := by
    obtain ⟨a, b, hab⟩ := hAffSp.exists_two_ne
    have hL : IsLine (line a b) := ⟨a, b, hab, rfl⟩
    rw [← h2.mk_line hL]
    exact hAffSp.isLong_three (line a b) hL
  have hr3 : 3 ≤ r := Nat.cast_le.mp h3le
  by_cases hk1 : k = 1
  · subst hk1
    simpa only [Nat.cast_one, Nat.sub_self, pow_zero] using isKBalancedWith_one (X := X)
  · have hk2 : 2 ≤ k := by omega
    have hW : IsWeaklyRegular X :=
      (isProregular_and_isWeaklyRegular_of_isRegular hAffSp.isRegular).2
    have h3rk : IsKRanked X 3 :=
      (isRanked_and_hasExchange_of_isProregular
        (isProregular_and_isWeaklyRegular_of_isRegular hAffSp.isRegular).1).1.isKRanked 3
    have hcard2 : (2 : Cardinal.{u}) < #X := by
      have h3rkX : (3 : Cardinal.{u}) ≤ #X := by
        simpa only [Cardinal.mk_univ] using hAffSp.three_le_rank.trans (rank_le_mk Set.univ)
      have h23 : (2 : Cardinal.{u}) < 3 := by norm_num
      exact h23.trans_le h3rkX
    have hPlay : IsPlayfair X :=
      ((playfair_tfae hcard2).out 2 1).mp
        (And.intro hAffSp.isAffine
          (And.intro (isRegular_iff_forall_isKRegular.mp hAffSp.isRegular 3) hAffSp.isLong_three))
    have hPar : IsKParallel X 1 := isPlayfair_iff_isKParallel_one.mp hPlay
    have hbal := (isBalanced_of_isWeaklyRegular_isKRanked_three_isKBalanced_two_isKParallel
      hW h3rk h2 hPar).2 k hk2
    have hgeom : (1 : Cardinal.{u}) + cardSubOne (r : Cardinal.{u}) *
        ∑ j ∈ Finset.range (k - 1), (1 + cardSubOne (r : Cardinal.{u})) ^ j =
        ((r ^ (k - 1) : ℕ) : Cardinal.{u}) := by
      rw [cardSubOne_nat]
      have h1r : (1 : Cardinal.{u}) + ((r - 1 : ℕ) : Cardinal.{u}) = (r : Cardinal.{u}) := by
        exact_mod_cast Nat.add_sub_cancel' (by omega : 1 ≤ r)
      simp only [h1r]
      have hnat : 1 + (r - 1) * ∑ j ∈ Finset.range (k - 1), r ^ j = r ^ (k - 1) := by
        have hmul := geom_sum_mul (r : ℤ) (k - 1)
        have hmul' : (r - 1) * ∑ j ∈ Finset.range (k - 1), r ^ j = r ^ (k - 1) - 1 := by
          zify [show 1 ≤ r by omega, show 1 ≤ r ^ (k - 1) from Nat.one_le_pow _ _ (by omega)]
          linarith
        rw [hmul', Nat.add_sub_cancel' (Nat.one_le_pow _ _ (by omega))]
      exact_mod_cast hnat
    rwa [hgeom] at hbal

/-- An injective `m`-tuple of points in `X` whose range is independent. -/
private abbrev IndepTuple (X : Type u) [Liner X] (m : ℕ) :=
  {f : Fin m → X // Function.Injective f ∧ IsIndependent (Set.range f)}

/-- Helper: an injective independent `m`-tuple has `rank (Set.range f) = m`. -/
private lemma rank_range_indepTuple (hEx : HasExchange X) {m : ℕ} (f : IndepTuple X m) :
    rank (Set.range f.1) = (m : Cardinal.{u}) := by
  have hmk : #(Set.range f.1) = (m : Cardinal.{u}) := by
    let e : Fin m ≃ Set.range f.1 := Equiv.ofInjective f.1 f.2.1
    have : Fintype (Set.range f.1) := Fintype.ofEquiv _ e
    rw [Cardinal.mk_fintype, Fintype.card_congr e.symm, Fintype.card_fin]
  have hle : rank (Set.range f.1) ≤ (m : Cardinal.{u}) := hmk ▸ rank_le_mk (Set.range f.1)
  obtain ⟨A', hA'sub, hA'mk, hA'hull⟩ :=
    exists_subset_mk_eq_rank (hasKExchange_of_hasExchange hEx (rank (Set.range f.1))) le_rfl
  have hA'eq : A' = Set.range f.1 := by
    apply Set.Subset.antisymm hA'sub
    intro x hx
    by_contra hx'
    have hsub : A' ⊆ Set.range f.1 \ {x} := fun y hy => ⟨hA'sub hy, fun hyx => hx' (hyx ▸ hy)⟩
    exact f.2.2 x hx (flatHull_mono hsub (hA'hull hx))
  rw [← hA'mk, hA'eq, hmk]

/-- Helper: cardinality of `IndepTuple X m` in a finite Desarguesian affine space. -/
private lemma card_indepTuple [Finite X] (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {d : ℕ} (hrank : rank (Set.univ : Set X) = ((d + 1 : ℕ) : Cardinal.{u}))
    (m : ℕ) (hm : m ≤ d + 1) :
    Nat.card (IndepTuple X m) =
      match m with
      | 0 => 1
      | k + 1 =>
        (Nat.card (Scalar X)) ^ d *
          ∏ j ∈ Finset.range k, ((Nat.card (Scalar X)) ^ d - (Nat.card (Scalar X)) ^ j) := by
  have ⟨_, h2⟩ := finite_scalar_and_isKBalancedWith_two hAffSp hDes
  have hEx : HasExchange X :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hAffSp.isRegular).1).2
  have hRk : IsRanked X :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hAffSp.isRegular).1).1
  set r := Nat.card (Scalar X)
  have hcardX : Nat.card X = r ^ d := by
    have hbal := isKBalancedWith_pow_of_finite_desarguesian hAffSp hDes (Nat.succ_pos d)
    have hmkX : #(Set.univ : Set X) = ((r ^ d : ℕ) : Cardinal.{u}) := by
      simpa only [Nat.succ_sub_one] using hbal Set.univ isFlat_univ hrank
    have : Fintype X := Fintype.ofFinite X
    rw [Cardinal.mk_univ, Cardinal.mk_fintype, ← Nat.card_eq_fintype_card] at hmkX
    exact Nat.cast_injective hmkX
  induction m with
  | zero =>
    have : Unique (IndepTuple X 0) :=
      { default := ⟨Fin.elim0, fun i => i.elim0, fun _ ⟨i, _⟩ => i.elim0⟩
        uniq := fun ⟨f, _, _⟩ => Subtype.ext (funext fun i => i.elim0) }
    exact Nat.card_unique
  | succ k ih =>
    have hk : k ≤ d := Nat.le_of_succ_le_succ hm
    have ihk := ih (Nat.le_succ_of_le hk)
    let e : IndepTuple X (k + 1) ≃
        Σ f : IndepTuple X k, {x : X // x ∉ flatHull (Set.range f.1)} :=
      { toFun := fun g =>
          ⟨⟨fun i => g.1 i.castSucc,
            fun i j h => Fin.castSucc_injective k (g.2.1 h),
            (isIndependent_iff_relIndependent_empty _).mpr
              (isRelIndependent_subset ((isIndependent_iff_relIndependent_empty _).mp g.2.2)
                (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩))⟩,
           ⟨g.1 (Fin.last k), fun hmem => by
            have hsub : Set.range (fun i : Fin k => g.1 i.castSucc) ⊆
                Set.range g.1 \ {g.1 (Fin.last k)} := by
              rintro _ ⟨i, rfl⟩
              refine ⟨⟨i.castSucc, rfl⟩, fun h => ?_⟩
              exact (Fin.castSucc_lt_last i).ne (g.2.1 h)
            exact g.2.2 (g.1 (Fin.last k)) ⟨Fin.last k, rfl⟩ (flatHull_mono hsub hmem)⟩⟩
        invFun := fun ⟨f, x⟩ =>
          ⟨Fin.snoc f.1 x.1, by
            constructor
            · intro i j
              refine Fin.lastCases ?_ (fun i' => ?_) i
              · refine Fin.lastCases (fun _ => rfl) (fun j' hij => ?_) j
                rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
                exact absurd (subset_flatHull (Set.range f.1) ⟨j', hij.symm⟩) x.2
              · refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j
                · rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
                  exact absurd (subset_flatHull (Set.range f.1) ⟨i', hij⟩) x.2
                · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
                  exact congrArg Fin.castSucc (f.2.1 hij)
            · have hrng : Set.range (Fin.snoc f.1 x.1) = insert x.1 (Set.range f.1) := by
                ext y
                simp only [Set.mem_range, Set.mem_insert_iff]
                constructor
                · rintro ⟨i, rfl⟩
                  refine Fin.lastCases (Or.inl (Fin.snoc_last _ _)) (fun i' => Or.inr ?_) i
                  exact ⟨i', by simp⟩
                · rintro (rfl | ⟨i, rfl⟩)
                  · exact ⟨Fin.last k, Fin.snoc_last _ _⟩
                  · exact ⟨i.castSucc, Fin.snoc_castSucc _ _ _⟩
              rw [hrng, isIndependent_iff_relIndependent_empty]
              have hI := (isIndependent_iff_relIndependent_empty _).mp f.2.2
              have hx' : x.1 ∉ flatHull (∅ ∪ Set.range f.1) := by
                rw [Set.empty_union]
                exact x.2
              exact isRelIndependent_insert hI (hRk.isKRanked _) hx'⟩
        left_inv := fun g => Subtype.ext (funext fun i => Fin.lastCases (by simp) (by simp) i)
        right_inv := fun ⟨f, x⟩ => by
          refine Sigma.ext (Subtype.ext (funext fun i => by simp)) ?_
          exact (Subtype.heq_iff_coe_eq fun _ => by simp).mpr (by simp) }
    rw [Nat.card_congr e]
    have : Fintype X := Fintype.ofFinite X
    have : Fintype (IndepTuple X k) := Fintype.ofFinite _
    have : ∀ f : IndepTuple X k, Fintype {x : X // x ∉ flatHull (Set.range f.1)} :=
      fun _ => Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    let c : ℕ := match k with | 0 => r ^ d | j + 1 => r ^ d - r ^ j
    have hfiber : ∀ f : IndepTuple X k,
        Fintype.card {x : X // x ∉ flatHull (Set.range f.1)} = c := by
      intro f
      classical
      have hcompl : Fintype.card {x : X // x ∉ flatHull (Set.range f.1)} +
          Fintype.card (flatHull (Set.range f.1) : Set X) = Fintype.card X := by
        rw [Fintype.card_subtype_compl (fun x : X => x ∈ flatHull (Set.range f.1)),
          Nat.sub_add_cancel (Fintype.card_subtype_le _)]
      have hX_eq : Fintype.card X = r ^ d := by rw [← Nat.card_eq_fintype_card, hcardX]
      cases k with
      | zero =>
        have hempty : flatHull (Set.range f.1) = ∅ := by
          have hr : Set.range f.1 = ∅ := Set.range_eq_empty f.1
          rw [hr, flatHull_empty]
        have h0 : Fintype.card (flatHull (Set.range f.1) : Set X) = 0 :=
          Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, hx⟩ => by rw [hempty] at hx; exact hx⟩
        dsimp only [c]
        omega
      | succ j =>
        have hrk_f : rank (flatHull (Set.range f.1)) = ((j + 1 : ℕ) : Cardinal.{u}) := by
          rw [rank_flatHull, rank_range_indepTuple hEx f]
        have hbal := isKBalancedWith_pow_of_finite_desarguesian hAffSp hDes (Nat.succ_pos j)
        have hmk_f : #(flatHull (Set.range f.1) : Set X) = ((r ^ j : ℕ) : Cardinal.{u}) := by
          simpa only [Nat.succ_sub_one] using hbal _ (isFlat_flatHull _) hrk_f
        rw [Cardinal.mk_fintype] at hmk_f
        have hcard_f : Fintype.card (flatHull (Set.range f.1) : Set X) = r ^ j :=
          Nat.cast_injective hmk_f
        dsimp only [c]
        omega
    simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, ihk]
    cases k with
    | zero => simp [c]
    | succ j =>
      dsimp only [c]
      rw [Finset.prod_range_succ, mul_assoc]

/-- Theorem 19.5.1: For every finite Desarguesian affine space `X` of rank `d + 1` (dimension `d`),
the group `Aff(X)` of affine automorphisms has cardinality
`|Aff(X)| = r ^ d * ∏ k ∈ Finset.range d, (r ^ d - r ^ k)`, where `r = Nat.card (Scalar X)`. -/
theorem card_affSubgroup_finite_desarguesian [Finite X] (hAffSp : IsAffineSpace X)
    (hDes : IsDesarguesian X) {d : ℕ}
    (hrank : rank (Set.univ : Set X) = ((d + 1 : ℕ) : Cardinal.{u})) :
    Nat.card (affSubgroup hAffSp) =
      (Nat.card (Scalar X)) ^ d *
        ∏ k ∈ Finset.range d, ((Nat.card (Scalar X)) ^ d - (Nat.card (Scalar X)) ^ k) := by
  have hEx : HasExchange X :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hAffSp.isRegular).1).2
  have hRk : IsRanked X :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hAffSp.isRegular).1).1
  obtain ⟨M, _, hM⟩ := exists_maximal_relIndependent (∅ : Set X) (Set.univ : Set X)
    (Set.empty_subset _) (fun _ h => h.elim)
  have hM_mk : #M = ((d + 1 : ℕ) : Cardinal.{u}) := by
    rw [mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hEx _) hM, hrank]
  have : Fintype M := Fintype.ofFinite M
  have hM_card : Fintype.card M = d + 1 := by
    have h1 := hM_mk
    rw [Cardinal.mk_fintype] at h1
    exact Nat.cast_injective h1
  let eM : Fin (d + 1) ≃ M := (Fintype.equivFinOfCardEq hM_card).symm
  have hmax_of_indep : ∀ f : IndepTuple X (d + 1),
      IsMaximalRelIndependent ∅ (Set.univ : Set X) (Set.range f.1) := by
    intro f
    refine ⟨Set.subset_univ _, (isIndependent_iff_relIndependent_empty _).mp f.2.2, ?_⟩
    intro J hsub _ hJ
    have hflat_eq : flatHull (Set.range f.1) = Set.univ := by
      apply hRk (flatHull (Set.range f.1)) Set.univ (isFlat_flatHull _) isFlat_univ
        (Set.subset_univ _)
      · rw [rank_flatHull, rank_range_indepTuple hEx f, hrank]
      · rw [rank_flatHull, rank_range_indepTuple hEx f]; exact Cardinal.natCast_lt_aleph0
    apply Set.Subset.antisymm hsub
    intro x hxJ
    by_contra hx
    have hsub' : Set.range f.1 ⊆ J \ {x} := fun y hy => ⟨hsub hy, fun hyx => hx (hyx ▸ hy)⟩
    have hx_mem : x ∈ flatHull (∅ ∪ (J \ {x})) := by
      rw [Set.empty_union]
      exact flatHull_mono hsub' (hflat_eq.symm ▸ Set.mem_univ x)
    exact hJ x hxJ hx_mem
  let toTuple : affSubgroup hAffSp → IndepTuple X (d + 1) := fun A =>
    ⟨fun i => A.1 (eM i).1,
     fun i j h => eM.injective (Subtype.ext (A.1.injective h)),
     by
       have hrng : Set.range (fun i : Fin (d + 1) => A.1 (eM i).1) = A.1 '' M := by
         ext y
         simp only [Set.mem_range, Set.mem_image]
         constructor
         · rintro ⟨i, rfl⟩; exact ⟨(eM i).1, (eM i).2, rfl⟩
         · rintro ⟨x, hxM, rfl⟩; exact ⟨eM.symm ⟨x, hxM⟩, by simp⟩
       rw [hrng]
       rintro _ ⟨a, haM, rfl⟩ hmem
       have h1 : A.1 '' (M \ {a}) = (A.1 '' M) \ {A.1 a} := by
         ext y
         simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
         constructor
         · rintro ⟨x, ⟨hxM, hxa⟩, rfl⟩
           exact ⟨⟨x, hxM, rfl⟩, fun h => hxa (A.1.injective h)⟩
         · rintro ⟨⟨x, hxM, rfl⟩, hxa⟩
           exact ⟨x, ⟨hxM, fun h => hxa (congrArg A.1 h)⟩, rfl⟩
       rw [← h1, ← image_flatHull A.1] at hmem
       obtain ⟨x, hx, hAx⟩ := hmem
       exact hM.2.1 a haM (by rw [Set.empty_union]; exact A.1.injective hAx ▸ hx)⟩
  have hbij : Function.Bijective toTuple := by
    constructor
    · intro A B hAB
      have huniq := existsUnique_affine_linerEquiv_of_maximalIndependent_equiv
        hAffSp hDes hM hM (Equiv.refl M)
      have hBA : ∀ x : M, (B.1⁻¹ * A.1) x.1 = x.1 := by
        intro x
        rw [LinerEquiv.mul_apply, LinerEquiv.inv_apply]
        have h1 : A.1 (eM (eM.symm x)).1 = B.1 (eM (eM.symm x)).1 :=
          congrFun (congrArg Subtype.val hAB) (eM.symm x)
        rw [eM.apply_symm_apply] at h1
        rw [h1, B.1.symm_apply_apply]
      have h1 : B.1⁻¹ * A.1 = 1 :=
        huniq.unique ⟨(affSubgroup hAffSp).mul_mem ((affSubgroup hAffSp).inv_mem B.2) A.2, hBA⟩
          ⟨(affSubgroup hAffSp).one_mem, fun _ => rfl⟩
      exact Subtype.ext (eq_of_inv_mul_eq_one h1).symm
    · intro f
      let B : M ≃ (Set.range f.1 : Set X) :=
        eM.symm.trans (Equiv.ofInjective f.1 f.2.1)
      obtain ⟨A, ⟨hAAff, hAB⟩, _⟩ :=
        existsUnique_affine_linerEquiv_of_maximalIndependent_equiv
          hAffSp hDes hM (hmax_of_indep f) B
      refine ⟨⟨A, hAAff⟩, Subtype.ext (funext fun i => ?_)⟩
      simpa [toTuple, B] using hAB (eM i)
  rw [Nat.card_congr (Equiv.ofBijective toTuple hbij)]
  exact card_indepTuple hAffSp hDes hrank (d + 1) le_rfl

/-- Theorem 19.5.2: For every finite Desarguesian affine space `X` of rank `d + 1` (dimension `d`),
there exist a prime `p` and `n : ℕ` such that `Nat.card (Scalar X) = p ^ n` and
`|Aut(X)| = n * r ^ d * ∏ k ∈ Finset.range d, (r ^ d - r ^ k)`, where `r = Nat.card (Scalar X)`. -/
theorem card_aut_finite_desarguesian [Finite X] (hAffSp : IsAffineSpace X)
    (hDes : IsDesarguesian X) {d : ℕ}
    (hrank : rank (Set.univ : Set X) = ((d + 1 : ℕ) : Cardinal.{u})) :
    ∃ p n : ℕ, p.Prime ∧ Nat.card (Scalar X) = p ^ n ∧
      Nat.card (LinerEquiv X X) =
        n * ((Nat.card (Scalar X)) ^ d *
          ∏ k ∈ Finset.range d, ((Nat.card (Scalar X)) ^ d - (Nat.card (Scalar X)) ^ k)) := by
  have ⟨hfinS, _⟩ := finite_scalar_and_isKBalancedWith_two hAffSp hDes
  have : Finite (Scalar X) := hfinS
  let instDR : DivisionRing (Scalar X) := scalarDivisionRing hAffSp
  let instF : Field (Scalar X) :=
    { instDR with
      mul_comm := fun a b => finite_divisionRing_mul_comm a b }
  have : Fintype (Scalar X) := Fintype.ofFinite (Scalar X)
  let p := ringChar (Scalar X)
  have hchar : CharP (Scalar X) p := ringChar.charP (Scalar X)
  have hp_ne : p ≠ 0 := by
    intro h0
    have : CharP (Scalar X) 0 := h0 ▸ hchar
    have : CharZero (Scalar X) := CharP.charP_to_charZero (Scalar X)
    have : Infinite (Scalar X) :=
      Infinite.of_injective (Nat.cast : ℕ → Scalar X) Nat.cast_injective
    exact not_finite (Scalar X)
  have hp : p.Prime := (CharP.char_is_prime_or_zero (Scalar X) p).resolve_right hp_ne
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hcardS⟩ := FiniteField.card (Scalar X) p
  have hcardS' : Nat.card (Scalar X) = p ^ (n : ℕ) := by
    simpa only [Nat.card_eq_fintype_card] using hcardS.2
  have hAutS : Nat.card (RingAut (Scalar X)) = (n : ℕ) :=
    (finiteField_ringAut_cyclic (Scalar X) p n hcardS').1
  have hEx : HasExchange X :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hAffSp.isRegular).1).2
  obtain ⟨M, _, hM⟩ := exists_maximal_relIndependent (∅ : Set X) (Set.univ : Set X)
    (Set.empty_subset _) (fun _ h => h.elim)
  let eSD := autEquivSemidirectProduct hAffSp hDes hM
  let eProd : SemidirectProduct (affSubgroup hAffSp) (RingAut (Scalar X))
      (autConjAction hAffSp hDes hM) ≃ affSubgroup hAffSp × RingAut (Scalar X) :=
    { toFun := fun x => (x.left, x.right)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard_aut : Nat.card (LinerEquiv X X) =
      Nat.card (affSubgroup hAffSp) * Nat.card (RingAut (Scalar X)) := by
    rw [← Nat.card_congr eSD.toEquiv, Nat.card_congr eProd, Nat.card_prod]
  refine ⟨p, n, hp, hcardS', ?_⟩
  rw [hcard_aut, hAutS, card_affSubgroup_finite_desarguesian hAffSp hDes hrank, mul_comm]

end Liner
