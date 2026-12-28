import LeanGeom.Liner.Proscalars.DesarguesianCenter

/-!
# Addition of Proscalars and the Proscalar Field (Chapter 24, §24.7)

Formalizes the existence and uniqueness of addition on `FiniteProscalar X` (`𝔽_X`),
making `𝔽_X` into a field (Theorem 24.7.1, Definition 24.7.2), the field isomorphism
`Ψ_A : 𝔽_X ≃+* Z(ℝ_A)` for Desarguesian affine spaces (Corollary 24.7.3),
and the extended addition on `Proscalar X` (`𝔽̄_X`).
-/

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-! ### Helper: existence of a hyperplane and affine complement in a 4-long projective space -/

/-- Every projective space contains a hyperplane. -/
lemma exists_hyperplane_of_isProjectiveSpace (hPS : IsProjectiveSpace X) :
    ∃ H : Set X, IsHyperplane H Set.univ := by
  obtain ⟨z, _, _, _⟩ := hPS.exists_collinearTriple
  have hsing : IsRelIndependent (∅ : Set X) ({z} : Set X) := by
    intro a ha
    rw [Set.mem_singleton_iff.mp ha, Set.sdiff_self, Set.union_empty, flatHull_empty]
    exact Set.notMem_empty z
  obtain ⟨M, hzM, hM⟩ := exists_maximal_relIndependent ∅ Set.univ (Set.subset_univ {z}) hsing
  have hz_mem : z ∈ M := hzM rfl
  set H : Set X := flatHull (M \ {z})
  have hH_flat : IsFlat H := isFlat_flatHull _
  have hz_not_H : z ∉ H := by
    have h1 := hM.2.1 z hz_mem
    rwa [Set.empty_union] at h1
  have hcov : (Set.univ : Set X) ⊆ flatHull (H ∪ {z}) := by
    have hsub := subset_flatHull_union_of_isMaximalRelIndependent
      (hasKExchange_of_hasExchange hPS.hasExchange _) hM
    rw [Set.empty_union] at hsub
    refine hsub.trans (flatHull_minimal (isFlat_flatHull _) ?_)
    intro x hxM
    by_cases hxz : x = z
    · exact subset_flatHull _ (Or.inr hxz)
    · exact subset_flatHull _ (Or.inl (subset_flatHull _ ⟨hxM, hxz⟩))
  have hrel_le : relRank H Set.univ ≤ 1 := by
    calc relRank H Set.univ ≤ #({z} : Set X) := relRank_le_mk_of_subset hcov
      _ = 1 := Cardinal.mk_singleton z
  have hrel_ne0 : relRank H Set.univ ≠ 0 := by
    intro h0
    obtain ⟨C, hCsub, hCmk⟩ := exists_set_mk_eq_relRank H Set.univ
    rw [h0, Cardinal.mk_eq_zero_iff] at hCmk
    have hCempty : C = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hCmk.false ⟨x, hx⟩)
    rw [hCempty, Set.union_empty, flatHull_eq_self hH_flat] at hCsub
    exact hz_not_H (hCsub trivial)
  have hrel1 : relRank H Set.univ = 1 :=
    le_antisymm hrel_le (Cardinal.one_le_iff_ne_zero.mpr hrel_ne0)
  exact ⟨H, isHyperplane_of_relRank_eq_one isFlat_univ hH_flat (Set.subset_univ H)
    (hPS.isRanked.isKRanked _) hrel1⟩

/-- If `𝔽_X ≠ {0, 1}`, then `X` is 4-long. -/
lemma isLong_four_of_exists_finiteProscalar_ne_zero_ne_one (hPS : IsProjectiveSpace X)
    (h : ∃ α : FiniteProscalar X, α.1 ≠ zeroProscalar X ∧ α.1 ≠ oneProscalar X) :
    IsLong X 4 := by
  rcases h with ⟨α, hα0, hα1⟩
  obtain ⟨z, u, i, ht⟩ := hPS.exists_collinearTriple
  obtain ⟨v, hv_zu, hv_mem⟩ := exists_mem_proportion hPS ht α.2.1.isProportion
  have hq : IsProjQuad z v u i := ⟨ht, hv_zu⟩
  have hα_eq : proportion z v u i = α.1 := α.2.1.isProportion.proportion_eq_of_mem hPS hv_mem
  have hvz : v ≠ z :=
    fun hEq => hα0 (hα_eq.symm.trans ((proportion_eq_zeroProscalar_iff hPS hq).mpr hEq))
  have hvu : v ≠ u :=
    fun hEq => hα1 (hα_eq.symm.trans ((proportion_eq_oneProscalar_iff hPS hq).mpr hEq))
  have hvi : v ≠ i :=
    fun hEq => α.2.2 (hα_eq.symm.trans ((proportion_eq_inftyProscalar_iff hPS hq).mpr hEq))
  have h4_zu : (4 : Cardinal.{u}) ≤ #(line z u) := by
    have hsub : ({z, v, u, i} : Set X) ⊆ line z u := by
      rintro x (rfl | rfl | rfl | rfl)
      · exact refl_left x u
      · exact hv_zu
      · exact refl_right z x
      · exact hq.i_mem_line_zu
    calc (4 : Cardinal.{u}) = #({z, v, u, i} : Set X) :=
          (mk_quad_eq_four hvz.symm hq.ne_zu hq.ne_zi hvu hvi hq.ne_ui).symm
      _ ≤ #(line z u) := Cardinal.mk_le_mk_of_subset hsub
  obtain ⟨μ, hμ⟩ :=
    isKBalanced_two_of_isLong_three_and_isProjective hPS.isLong_three hPS.isProjective
  intro L hL
  rw [hμ.mk_line hL, ← hμ.mk_line hq.isLine]
  exact h4_zu

/-- For any hyperplane `H` of a 4-long projective space `X`, `A = Set.univ \ H` is an affine space
with `IsProjectiveCompletion A`. -/
lemma isProjectiveCompletion_and_isAffineSpace_sdiff_hyperplane (hPS : IsProjectiveSpace X)
    (h4 : IsLong X 4) {H : Set X} (hH : IsHyperplane H Set.univ) :
    IsProjectiveCompletion (Set.univ \ H : Set X) ∧ IsAffineSpace (Set.univ \ H : Set X) := by
  set A : Set X := Set.univ \ H
  have hSdiff : (Set.univ : Set X) \ A = H := by
    ext x; simp [A]
  have hPC : IsProjectiveCompletion A := by
    refine ⟨⟨hPS.isLong_three, ?_⟩, hPS.isProjective, ?_⟩
    · rw [hSdiff, flatHull_eq_self hH.1]
      exact ne_of_lt hH.2.2.1
    · intro _
      rw [hSdiff]
      obtain ⟨z, u, _, ht⟩ := hPS.exists_collinearTriple
      obtain ⟨p, _, hpH⟩ := line_inter_hyperplane_nonempty hPS.isProjective ⟨z, u, ht.1, rfl⟩ hH
      exact ⟨p, hpH⟩
  have hAffReg := isAffine_and_isRegular_sdiff_of_isHyperplane hPS.isProjective hH
  have hLongA3 : IsLong A 3 := by
    intro L hL
    have hL_amb := ambient_line_of_subliner_line hL
    obtain ⟨p, hpL, hpH⟩ := line_inter_hyperplane_nonempty hPS.isProjective hL_amb.1 hH
    have hL_eq : Subtype.val '' L = flatHull (Subtype.val '' L : Set X) \ {p} := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨subset_flatHull _ ⟨a, ha, rfl⟩, fun h => a.2.2 (h ▸ hpH)⟩
      · rintro ⟨hxL, hxp⟩
        have hxH : x ∉ H := by
          intro hxH
          obtain ⟨a, ha, b, hb, hab⟩ := hL.exists_two_ne
          have hline_eq : line a.1 b.1 = flatHull (Subtype.val '' L : Set X) :=
            hL_amb.1.line_eq (subset_flatHull _ ⟨a, ha, rfl⟩) (subset_flatHull _ ⟨b, hb, rfl⟩)
              (Subtype.coe_ne_coe.mpr hab)
          have hsub := inter_subsingleton_of_isProflat (isProflat_of_isFlat hH.1)
            a.2.2 b.2.2
          exact hxp (hsub ⟨hline_eq.symm ▸ hxL, hxH⟩ ⟨hline_eq.symm ▸ hpL, hpH⟩)
        have hxA : (⟨x, ⟨trivial, hxH⟩⟩ : A) ∈ L := hL_amb.2 ▸ hxL
        exact ⟨⟨x, ⟨trivial, hxH⟩⟩, hxA, rfl⟩
    have hmk : #L = cardSubOne #(flatHull (Subtype.val '' L : Set X)) := by
      calc #L = #(Subtype.val '' L : Set X) :=
            (Cardinal.mk_image_eq Subtype.val_injective (s := L)).symm
        _ = #(flatHull (Subtype.val '' L : Set X) \ {p} : Set X) :=
            congrArg (fun S : Set X => #S) hL_eq
        _ = cardSubOne #(flatHull (Subtype.val '' L : Set X)) :=
            mk_sdiff_singleton_eq_sub_one hpL
    have h4L : (4 : Cardinal.{u}) ≤ #(flatHull (Subtype.val '' L : Set X)) := h4 _ hL_amb.1
    rw [hmk]
    by_cases hinf : ℵ₀ ≤ #(flatHull (Subtype.val '' L : Set X))
    · rw [cardSubOne_of_aleph0_le hinf]; exact le_trans (by norm_num) h4L
    · push Not at hinf
      obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hinf
      rw [hn, cardSubOne_nat]
      rw [hn] at h4L
      have h4n : 4 ≤ n := by exact_mod_cast h4L
      exact_mod_cast (show 3 ≤ n - 1 by omega)
  have hrkA : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set A) := by
    rw [rank_eq_of_isProjectiveCompletion hPC hLongA3]
    exact hPS.three_le_rank
  exact ⟨hPC, ⟨hLongA3, hAffReg.1, hAffReg.2, hrkA⟩⟩

/-! ### Helper: `Ψ_A` preserves `proportionInv` and `1 - ·` in `Scalar A` -/

lemma psiA_inv {A : Set X} (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)
    (hTh : IsThalesian A) (α : FiniteProscalar X) (hα0 : α.1 ≠ zeroProscalar X) :
    letI := thalesianScalarDivisionRing hAffSp hTh
    psiA hPC hAffSp ⟨proportionInv α.1,
      ((proportionInv_mem_nonzeroFiniteProscalarSet_iff (hPC.isProjectiveSpace hAffSp)
        α.2.1).mpr ⟨α.2, hα0⟩).1⟩ = (psiA hPC hAffSp α)⁻¹ := by
  let := thalesianScalarDivisionRing hAffSp hTh
  have hPS := hPC.isProjectiveSpace hAffSp
  set α_inv : FiniteProscalar X := ⟨proportionInv α.1,
    ((proportionInv_mem_nonzeroFiniteProscalarSet_iff hPS α.2.1).mpr ⟨α.2, hα0⟩).1⟩
  have hmul : psiA hPC hAffSp α * psiA hPC hAffSp α_inv = 1 := by
    apply Subtype.ext
    change portionMul (psiA hPC hAffSp α).1 (psiA hPC hAffSp α_inv).1 = oneScalar A
    rw [← psiA_mul hPC hAffSp α α_inv]
    have h1 : proscalarMul α.1 α_inv.1 = oneProscalar X := by
      have hα_inv_0 : α_inv.1 ≠ zeroProscalar X :=
        ((proportionInv_mem_nonzeroFiniteProscalarSet_iff hPS α.2.1).mpr ⟨α.2, hα0⟩).2
      rw [proscalarMul_eq_proportionMul hα0 α.2.2 hα_inv_0 α_inv.2.2]
      exact (proportionMul_inv_self hPS ⟨α.2, hα0⟩).1
    have hsub : (⟨proscalarMul α.1 α_inv.1,
        proscalarMul_mem_finiteProscalarSet hPS α.2 α_inv.2⟩ : FiniteProscalar X) =
        ⟨oneProscalar X, ⟨oneProscalar_isProscalar hPS, oneProscalar_ne_inftyProscalar hPS⟩⟩ :=
      Subtype.ext h1
    rw [hsub, psiA_one hPC hAffSp]
  exact eq_inv_of_mul_eq_one_right hmul

lemma psiA_subOne_eq_one_sub {A : Set X} (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)
    (hTh : IsThalesian A) (α : FiniteProscalar X) :
    letI := thalesianScalarDivisionRing hAffSp hTh
    psiA hPC hAffSp ⟨proportionSubOne α.1,
      ⟨α.2.1.subOne (hPC.isProjectiveSpace hAffSp), fun h => by
        rw [Set.mem_singleton_iff] at h
        exact α.2.2 (by rw [← proportionSubOne_subOne α.1, h, proportionSubOne_infty]; rfl)⟩⟩ =
    1 - psiA hPC hAffSp α := by
  let := thalesianScalarDivisionRing hAffSp hTh
  apply eq_sub_of_add_eq'
  apply Subtype.ext
  change thalesianScalarAdd (psiA hPC hAffSp α).1 (psiA hPC hAffSp _).1 = oneScalar A
  rw [psiA_subOne hPC hAffSp α]
  exact thalesianScalarAdd_subOne hAffSp hTh (psiA hPC hAffSp α).2

/-! ### Theorem 24.7.1 & Definition 24.7.2: The proscalar field `𝔽_X` -/

/-- Auxiliary `01`-involution on `FiniteProscalar X`. -/
def finiteProscalarSubOne (hPS : IsProjectiveSpace X) (α : FiniteProscalar X) :
    FiniteProscalar X :=
  ⟨proportionSubOne α.1, ⟨α.2.1.subOne hPS, fun h => by
    rw [Set.mem_singleton_iff] at h
    exact α.2.2 (by rw [← proportionSubOne_subOne α.1, h, proportionSubOne_infty]; rfl)⟩⟩

/-- Auxiliary multiplicative inverse on `FiniteProscalar X` (with `0⁻¹ = 0`). -/
noncomputable def finiteProscalarInv (hPS : IsProjectiveSpace X) (α : FiniteProscalar X) :
    FiniteProscalar X := by
  classical
  exact if h0 : α.1 = zeroProscalar X then
      ⟨zeroProscalar X, ⟨zeroProscalar_isProscalar hPS, zeroProscalar_ne_inftyProscalar hPS⟩⟩
    else
      ⟨proportionInv α.1,
        ((proportionInv_mem_nonzeroFiniteProscalarSet_iff hPS α.2.1).mpr ⟨α.2, h0⟩).1⟩

private lemma exists_proscalarField_add (hPS : IsProjectiveSpace X) :
    letI := finiteProscalarCommMonoidWithZero hPS
    ∃ (addF : FiniteProscalar X → FiniteProscalar X → FiniteProscalar X)
      (negF : FiniteProscalar X → FiniteProscalar X),
      (∀ a b c, addF (addF a b) c = addF a (addF b c)) ∧
      (∀ a, addF 0 a = a) ∧ (∀ a, addF a 0 = a) ∧
      (∀ a, addF (negF a) a = 0) ∧ (∀ a b, addF a b = addF b a) ∧
      (∀ a b c, a * addF b c = addF (a * b) (a * c)) ∧
      (∀ a b c, addF a b * c = addF (a * c) (b * c)) ∧
      (∀ a, addF 1 (negF a) = finiteProscalarSubOne hPS a) := by
  let := finiteProscalarCommMonoidWithZero hPS
  have h01 : (0 : FiniteProscalar X) ≠ 1 :=
    fun h => zeroProscalar_ne_oneProscalar hPS (congrArg Subtype.val h)
  have hinv_zero : finiteProscalarInv hPS 0 = 0 := by
    unfold finiteProscalarInv
    split_ifs with h0
    · rfl
    · exact absurd rfl h0
  classical
  by_cases hex : ∃ α : FiniteProscalar X, α.1 ≠ zeroProscalar X ∧ α.1 ≠ oneProscalar X
  · have h4 : IsLong X 4 := isLong_four_of_exists_finiteProscalar_ne_zero_ne_one hPS hex
    have hH_ex := exists_hyperplane_of_isProjectiveSpace hPS
    set H : Set X := Classical.choose hH_ex
    have hH : IsHyperplane H Set.univ := Classical.choose_spec hH_ex
    set A : Set X := Set.univ \ H
    have ⟨hPC, hAffSp⟩ := isProjectiveCompletion_and_isAffineSpace_sdiff_hyperplane hPS h4 hH
    have hTh : IsThalesian A :=
      isThalesian_of_exists_finiteProscalar_ne_zero_ne_one hPC hAffSp hex
    let := thalesianScalarDivisionRing hAffSp hTh
    set ψ : FiniteProscalar X → Scalar A := psiA hPC hAffSp
    have hψ_inj : Function.Injective ψ := psiA_injective hPC hAffSp
    have hψ_zero : ψ 0 = 0 := Subtype.ext (psiA_zero hPC hAffSp)
    have hψ_one : ψ 1 = 1 := Subtype.ext (psiA_one hPC hAffSp)
    have hψ_mul : ∀ α β : FiniteProscalar X, ψ (α * β) = ψ α * ψ β := fun α β =>
      Subtype.ext (psiA_mul hPC hAffSp α β)
    have hψ_subOne : ∀ α : FiniteProscalar X, ψ (finiteProscalarSubOne hPS α) = 1 - ψ α :=
      fun α => psiA_subOne_eq_one_sub hPC hAffSp hTh α
    have hψ_inv : ∀ α : FiniteProscalar X, ψ (finiteProscalarInv hPS α) = (ψ α)⁻¹ := by
      intro α
      by_cases hα0 : α = 0
      · rw [hα0, hinv_zero, hψ_zero, inv_zero]
      · have hα0' : α.1 ≠ zeroProscalar X := fun h => hα0 (Subtype.ext h)
        simpa only [finiteProscalarInv, dite_eq_right hα0'] using psiA_inv hPC hAffSp hTh α hα0'
    set α₀ : FiniteProscalar X := Classical.choose hex
    have hα₀ : α₀.1 ≠ zeroProscalar X ∧ α₀.1 ≠ oneProscalar X := Classical.choose_spec hex
    let negF : FiniteProscalar X → FiniteProscalar X := fun α =>
      if α = 1 then
        finiteProscalarInv hPS α₀ *
          (finiteProscalarSubOne hPS α₀ *
            finiteProscalarSubOne hPS (finiteProscalarInv hPS (finiteProscalarSubOne hPS α₀)))
      else
        finiteProscalarSubOne hPS α *
          finiteProscalarSubOne hPS (finiteProscalarInv hPS (finiteProscalarSubOne hPS α))
    have hψ_neg : ∀ α : FiniteProscalar X, ψ (negF α) = -(ψ α) := by
      intro α
      by_cases hα1 : α = 1
      · simp only [negF, ite_eq_left hα1, hψ_mul, hψ_inv, hψ_subOne]
        rw [hα1, hψ_one]
        have hψα₀_ne0 : ψ α₀ ≠ 0 := fun h =>
          hα₀.1 (congrArg Subtype.val (hψ_inj (h.trans hψ_zero.symm)))
        have hψα₀_ne1 : ψ α₀ ≠ 1 := fun h =>
          hα₀.2 (congrArg Subtype.val (hψ_inj (h.trans hψ_one.symm)))
        rw [← (divisionRing_neg_and_add_from_mul_subOne (R := Scalar A)).1 (ψ α₀) hψα₀_ne1,
            mul_neg, inv_mul_cancel₀ hψα₀_ne0]
      · simp only [negF, ite_eq_right hα1, hψ_mul, hψ_inv, hψ_subOne]
        have hψα_ne1 : ψ α ≠ 1 := fun h => hα1 (hψ_inj (h.trans hψ_one.symm))
        exact ((divisionRing_neg_and_add_from_mul_subOne (R := Scalar A)).1 (ψ α) hψα_ne1).symm
    let addF : FiniteProscalar X → FiniteProscalar X → FiniteProscalar X := fun α β =>
      if α = 0 then β
      else α * finiteProscalarSubOne hPS (finiteProscalarInv hPS α * negF β)
    have hψ_add : ∀ α β : FiniteProscalar X, ψ (addF α β) = ψ α + ψ β := by
      intro α β
      by_cases hα0 : α = 0
      · simp only [addF, ite_eq_left hα0]
        rw [hα0, hψ_zero, zero_add]
      · simp only [addF, ite_eq_right hα0, hψ_mul, hψ_subOne, hψ_inv, hψ_neg]
        have hψα_ne0 : ψ α ≠ 0 := fun h => hα0 (hψ_inj (h.trans hψ_zero.symm))
        exact ((divisionRing_neg_and_add_from_mul_subOne (R := Scalar A)).2.2
          (ψ α) (ψ β) hψα_ne0).symm
    refine ⟨addF, negF,
      fun a b c => hψ_inj (by simp only [hψ_add, add_assoc]),
      fun a => hψ_inj (by simp only [hψ_add, hψ_zero, zero_add]),
      fun a => hψ_inj (by simp only [hψ_add, hψ_zero, add_zero]),
      fun a => hψ_inj (by simp only [hψ_add, hψ_neg, hψ_zero, neg_add_cancel]),
      fun a b => hψ_inj (by simp only [hψ_add, add_comm]),
      fun a b c => hψ_inj (by simp only [hψ_mul, hψ_add, left_distrib]),
      fun a b c => hψ_inj (by simp only [hψ_mul, hψ_add, right_distrib]),
      fun a => hψ_inj (by rw [hψ_add, hψ_one, hψ_neg, hψ_subOne, sub_eq_add_neg])⟩
  · push Not at hex
    have h0or1 : ∀ α : FiniteProscalar X, α = 0 ∨ α = 1 := fun α => by
      by_cases h0 : α.1 = zeroProscalar X
      · exact Or.inl (Subtype.ext h0)
      · exact Or.inr (Subtype.ext (hex α h0))
    let add2 : FiniteProscalar X → FiniteProscalar X → FiniteProscalar X :=
      fun a b => if a = b then 0 else 1
    refine ⟨add2, id,
      fun a b c => by
        rcases h0or1 a with rfl | rfl <;> rcases h0or1 b with rfl | rfl <;>
          rcases h0or1 c with rfl | rfl <;> simp [add2, h01, h01.symm],
      fun a => by rcases h0or1 a with rfl | rfl <;> simp [add2, h01],
      fun a => by rcases h0or1 a with rfl | rfl <;> simp [add2, h01.symm],
      fun a => by simp [add2],
      fun a b => by
        rcases h0or1 a with rfl | rfl <;> rcases h0or1 b with rfl | rfl <;>
          simp [add2, h01, h01.symm],
      fun a b c => by
        rcases h0or1 a with rfl | rfl <;> rcases h0or1 b with rfl | rfl <;>
          rcases h0or1 c with rfl | rfl <;> simp [add2, h01, h01.symm],
      fun a b c => by
        rcases h0or1 a with rfl | rfl <;> rcases h0or1 b with rfl | rfl <;>
          rcases h0or1 c with rfl | rfl <;> simp [add2, h01, h01.symm],
      fun a => by
        rcases h0or1 a with rfl | rfl
        · simp only [add2, id, ite_eq_right h01.symm]
          exact Subtype.ext proportionSubOne_zero.symm
        · simp only [add2, id, ite_eq_left rfl]
          exact Subtype.ext proportionSubOne_one.symm⟩

/-- Theorem 24.7.1 / Definition 24.7.2: The proscalar field `𝔽_X` of a projective space `X`. -/
@[instance_reducible]
noncomputable def proscalarField (hPS : IsProjectiveSpace X) : Field (FiniteProscalar X) :=
  letI := finiteProscalarCommMonoidWithZero hPS
  have h01 : (0 : FiniteProscalar X) ≠ 1 :=
    fun h => zeroProscalar_ne_oneProscalar hPS (congrArg Subtype.val h)
  have hinv_zero : finiteProscalarInv hPS 0 = 0 := by
    unfold finiteProscalarInv
    split_ifs with h0
    · rfl
    · exact absurd rfl h0
  have hmul_inv : ∀ α : FiniteProscalar X, α ≠ 0 → α * finiteProscalarInv hPS α = 1 := by
    intro α hα0
    have hα0' : α.1 ≠ zeroProscalar X := fun h => hα0 (Subtype.ext h)
    apply Subtype.ext
    change proscalarMul α.1 (finiteProscalarInv hPS α).1 = oneProscalar X
    simp only [finiteProscalarInv, dite_eq_right hα0']
    have hinv_mem := (proportionInv_mem_nonzeroFiniteProscalarSet_iff hPS α.2.1).mpr ⟨α.2, hα0'⟩
    rw [proscalarMul_eq_proportionMul hα0' α.2.2 hinv_mem.2 hinv_mem.1.2]
    exact (proportionMul_inv_self hPS ⟨α.2, hα0'⟩).1
  let hadd_struct := exists_proscalarField_add hPS
  let addF := Classical.choose hadd_struct
  let negF := Classical.choose (Classical.choose_spec hadd_struct)
  have hspec := Classical.choose_spec (Classical.choose_spec hadd_struct)
  letI : Add (FiniteProscalar X) := ⟨addF⟩
  letI : Neg (FiniteProscalar X) := ⟨negF⟩
  { add := (· + ·)
    add_assoc := hspec.1
    zero := 0
    zero_add := hspec.2.1
    add_zero := hspec.2.2.1
    nsmul := nsmulRec
    neg := (- ·)
    zsmul := zsmulRec
    neg_add_cancel := hspec.2.2.2.1
    add_comm := hspec.2.2.2.2.1
    mul := (· * ·)
    left_distrib := hspec.2.2.2.2.2.1
    right_distrib := hspec.2.2.2.2.2.2.1
    zero_mul := zero_mul
    mul_zero := mul_zero
    mul_assoc := mul_assoc
    one := 1
    one_mul := one_mul
    mul_one := mul_one
    mul_comm := mul_comm
    exists_pair_ne := ⟨0, 1, h01⟩
    inv := finiteProscalarInv hPS
    mul_inv_cancel := hmul_inv
    inv_zero := hinv_zero
    nnqsmul := _
    qsmul := _ }

/-- Theorem 24.7.1 (compatibility with `01`-involution): in `proscalarField hPS`,
`1 - α = finiteProscalarSubOne hPS α`. -/
theorem proscalarField_one_sub (hPS : IsProjectiveSpace X) (α : FiniteProscalar X) :
    letI := proscalarField hPS
    1 - α = finiteProscalarSubOne hPS α := by
  let := proscalarField hPS
  rw [sub_eq_add_neg]
  exact (Classical.choose_spec (Classical.choose_spec
    (exists_proscalarField_add hPS))).2.2.2.2.2.2.2 α

/-- Theorem 24.7.1 (uniqueness): Any field structure `F` on `FiniteProscalar X` extending
`finiteProscalarCommMonoidWithZero hPS` with `1 - α = finiteProscalarSubOne hPS α`
has the same addition as `proscalarField hPS`. -/
theorem proscalarField_add_unique (hPS : IsProjectiveSpace X)
    (F : Field (FiniteProscalar X))
    (h0 : F.zero = (proscalarField hPS).zero)
    (h1 : F.one = (proscalarField hPS).one)
    (hmul : F.mul = (proscalarField hPS).mul)
    (hsub : ∀ α : FiniteProscalar X,
      @HSub.hSub _ _ _ (@instHSub _ F.toSub) F.one α = finiteProscalarSubOne hPS α) :
    F.add = (proscalarField hPS).add := by
  set F₂ := proscalarField hPS
  have hsub' : ∀ α : FiniteProscalar X,
      @HSub.hSub _ _ _ (@instHSub _ F.toSub) F.one α =
      @HSub.hSub _ _ _ (@instHSub _ F₂.toSub) F₂.one α := fun α =>
    (hsub α).trans (proscalarField_one_sub hPS α).symm
  have hinv : ∀ x : FiniteProscalar X, F.inv x = F₂.inv x := by
    intro x
    by_cases hx : x = F.zero
    · rw [hx]
      have h1z : F.inv F.zero = F.zero := F.inv_zero
      have h2z : F₂.inv F₂.zero = F₂.zero := F₂.inv_zero
      rw [h1z, h0, h2z]
    · have hx2 : x ≠ F₂.zero := h0 ▸ hx
      have hmul1 : F₂.mul x (F.inv x) = F₂.one := by
        rw [← hmul, ← h1]; exact F.mul_inv_cancel x hx
      let := F₂
      exact eq_inv_of_mul_eq_one_right hmul1
  have hneg : ∀ y : FiniteProscalar X, F.neg y = F₂.neg y := by
    intro y
    by_cases hy1 : y = F.one
    · have hset : {v : FiniteProscalar X |
          v ∉ {w | ∃ x, x ≠ F.zero ∧
            w = F.mul x (@HSub.hSub _ _ _ (@instHSub _ F.toSub) F.one (F.inv x))}} =
          {v : FiniteProscalar X |
          v ∉ {w | ∃ x, x ≠ F₂.zero ∧
            w = F₂.mul x (@HSub.hSub _ _ _ (@instHSub _ F₂.toSub) F₂.one (F₂.inv x))}} := by
        ext v; simp only [Set.mem_ofPred_eq, h0, hmul, hinv, hsub']
      have hS1 : {v : FiniteProscalar X |
          v ∉ {w | ∃ x, x ≠ F.zero ∧
            w = F.mul x (@HSub.hSub _ _ _ (@instHSub _ F.toSub) F.one (F.inv x))}} =
          {F.neg F.one} := (@divisionRing_neg_and_add_from_mul_subOne _ F.toDivisionRing).2.1
      have hS2 : {v : FiniteProscalar X |
          v ∉ {w | ∃ x, x ≠ F₂.zero ∧
            w = F₂.mul x (@HSub.hSub _ _ _ (@instHSub _ F₂.toSub) F₂.one (F₂.inv x))}} =
          {F₂.neg F₂.one} := (@divisionRing_neg_and_add_from_mul_subOne _ F₂.toDivisionRing).2.1
      have hEq : ({F.neg F.one} : Set (FiniteProscalar X)) = {F₂.neg F₂.one} :=
        hS1.symm.trans (hset.trans hS2)
      rw [hy1]
      exact (Set.singleton_eq_singleton_iff.mp hEq).trans (congrArg F₂.neg h1.symm)
    · have hy2 : y ≠ F₂.one := h1 ▸ hy1
      have h1' : F.neg y =
          F.mul (@HSub.hSub _ _ _ (@instHSub _ F.toSub) F.one y)
            (@HSub.hSub _ _ _ (@instHSub _ F.toSub) F.one
              (F.inv (@HSub.hSub _ _ _ (@instHSub _ F.toSub) F.one y))) :=
        (@divisionRing_neg_and_add_from_mul_subOne _ F.toDivisionRing).1 y hy1
      have h2' : F₂.neg y =
          F₂.mul (@HSub.hSub _ _ _ (@instHSub _ F₂.toSub) F₂.one y)
            (@HSub.hSub _ _ _ (@instHSub _ F₂.toSub) F₂.one
              (F₂.inv (@HSub.hSub _ _ _ (@instHSub _ F₂.toSub) F₂.one y))) :=
        (@divisionRing_neg_and_add_from_mul_subOne _ F₂.toDivisionRing).1 y hy2
      rw [h1', h2', hmul, hsub', hinv, hsub']
  funext x y
  by_cases hx : x = F.zero
  · rw [hx]
    have h1z : F.add F.zero y = y := F.zero_add y
    have h2z : F₂.add F₂.zero y = y := F₂.zero_add y
    rw [h1z, h0, h2z]
  · have hx2 : x ≠ F₂.zero := h0 ▸ hx
    have h1' : F.add x y =
        F.mul x (@HSub.hSub _ _ _ (@instHSub _ F.toSub) F.one
          (F.mul (F.inv x) (F.neg y))) :=
      (@divisionRing_neg_and_add_from_mul_subOne _ F.toDivisionRing).2.2 x y hx
    have h2' : F₂.add x y =
        F₂.mul x (@HSub.hSub _ _ _ (@instHSub _ F₂.toSub) F₂.one
          (F₂.mul (F₂.inv x) (F₂.neg y))) :=
      (@divisionRing_neg_and_add_from_mul_subOne _ F₂.toDivisionRing).2.2 x y hx2
    rw [h1', h2', hmul, hsub', hinv, hneg]

/-- Corollary 24.7.3: For every projective completion `X` of a Desarguesian affine space `A`,
`Ψ_A : 𝔽_X → Z(ℝ_A)` is a ring (hence field) isomorphism. -/
noncomputable def psiACenterRingEquiv {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A) (hDes : IsDesarguesian A) :
    let hTh : IsThalesian A :=
      isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
    letI := proscalarField (hPC.isProjectiveSpace hAffSp)
    letI := thalesianScalarDivisionRing hAffSp hTh
    FiniteProscalar X ≃+* Subring.center (Scalar A) := by
  have hTh : IsThalesian A :=
    isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
  letI := proscalarField (hPC.isProjectiveSpace hAffSp)
  letI := thalesianScalarDivisionRing hAffSp hTh
  have hPS := hPC.isProjectiveSpace hAffSp
  have hψ0 : psiA hPC hAffSp 0 = 0 := Subtype.ext (psiA_zero hPC hAffSp)
  have hψ1 : psiA hPC hAffSp 1 = 1 := Subtype.ext (psiA_one hPC hAffSp)
  have hψmul : ∀ α β : FiniteProscalar X,
      psiA hPC hAffSp (α * β) = psiA hPC hAffSp α * psiA hPC hAffSp β :=
    fun α β => Subtype.ext (psiA_mul hPC hAffSp α β)
  have hψsubOne : ∀ α : FiniteProscalar X, psiA hPC hAffSp (1 - α) = 1 - psiA hPC hAffSp α := by
    intro α
    rw [proscalarField_one_sub hPS α]
    exact psiA_subOne_eq_one_sub hPC hAffSp hTh α
  have hψinv : ∀ α : FiniteProscalar X, psiA hPC hAffSp α⁻¹ = (psiA hPC hAffSp α)⁻¹ := by
    intro α
    by_cases hα0 : α = 0
    · rw [hα0, inv_zero, hψ0, inv_zero]
    · have hmul1 : psiA hPC hAffSp α * psiA hPC hAffSp α⁻¹ = 1 := by
        rw [← hψmul, mul_inv_cancel₀ hα0, hψ1]
      exact eq_inv_of_mul_eq_one_right hmul1
  have hmem_center : ∀ α : FiniteProscalar X, psiA hPC hAffSp α ∈ Subring.center (Scalar A) := by
    intro α
    rw [Subring.mem_center_iff]
    intro β
    exact Subtype.ext (psiA_mem_center_portions hPC hAffSp α β.2.isPortion).symm
  have hsurj : Function.Surjective (fun α : FiniteProscalar X =>
      (⟨psiA hPC hAffSp α, hmem_center α⟩ : Subring.center (Scalar A))) := by
    rintro ⟨s, hs⟩
    have hcomm : ∀ β : Set (A × A × A), IsScalar β → portionMul s.1 β = portionMul β s.1 := by
      intro β hβ
      exact congrArg Subtype.val ((Subring.mem_center_iff.mp hs) ⟨β, hβ⟩).symm
    have hmem : s.1 ∈ Set.range (fun α : FiniteProscalar X => (psiA hPC hAffSp α).1) := by
      rw [range_psiA_eq_center_of_isDesarguesian hPC hAffSp hDes]
      exact ⟨s.2, hcomm⟩
    rcases hmem with ⟨α, hα⟩
    exact ⟨α, Subtype.ext (Subtype.ext hα)⟩
  have hψneg : ∀ α : FiniteProscalar X, psiA hPC hAffSp (-α) = -(psiA hPC hAffSp α) := by
    intro α
    by_cases hα1 : α = 1
    · subst hα1
      by_cases hex : ∃ β : FiniteProscalar X, β ≠ 0 ∧ β ≠ 1
      · rcases hex with ⟨β, hβ0, hβ1⟩
        have hβneg : psiA hPC hAffSp (-β) = -(psiA hPC hAffSp β) := by
          rw [(divisionRing_neg_and_add_from_mul_subOne (R := FiniteProscalar X)).1 β hβ1,
              hψmul, hψsubOne, hψsubOne, hψinv, hψsubOne]
          have hψβ1 : psiA hPC hAffSp β ≠ 1 := fun h =>
            hβ1 (psiA_injective hPC hAffSp (h.trans hψ1.symm))
          exact ((divisionRing_neg_and_add_from_mul_subOne (R := Scalar A)).1
            (psiA hPC hAffSp β) hψβ1).symm
        have hψβ0 : psiA hPC hAffSp β ≠ 0 := fun h =>
          hβ0 (psiA_injective hPC hAffSp (h.trans hψ0.symm))
        calc psiA hPC hAffSp (-1 : FiniteProscalar X)
            = psiA hPC hAffSp (β⁻¹ * (-β)) := by rw [mul_neg, inv_mul_cancel₀ hβ0]
          _ = (psiA hPC hAffSp β)⁻¹ * (-(psiA hPC hAffSp β)) := by rw [hψmul, hψinv, hβneg]
          _ = -1 := by rw [mul_neg, inv_mul_cancel₀ hψβ0]
          _ = -(psiA hPC hAffSp 1) := by rw [hψ1]
      · push Not at hex
        have hneg1_F : (-1 : FiniteProscalar X) = 1 := hex (-1) (neg_ne_zero.mpr one_ne_zero)
        have hneg1_Z : (-1 : Scalar A) ∈ Subring.center (Scalar A) :=
          Subring.neg_mem _ (Subring.one_mem _)
        obtain ⟨γ, hγ⟩ := hsurj ⟨-1, hneg1_Z⟩
        have hγ_val : psiA hPC hAffSp γ = -1 := congrArg Subtype.val hγ
        have hγ0 : γ ≠ 0 := fun h => by
          rw [h, hψ0] at hγ_val
          exact (neg_ne_zero.mpr one_ne_zero) hγ_val.symm
        have hγ1 : γ = 1 := hex γ hγ0
        rw [hneg1_F, hψ1, ← hγ_val, hγ1, hψ1]
    · rw [(divisionRing_neg_and_add_from_mul_subOne (R := FiniteProscalar X)).1 α hα1,
          hψmul, hψsubOne, hψsubOne, hψinv, hψsubOne]
      have hψα1 : psiA hPC hAffSp α ≠ 1 := fun h =>
        hα1 (psiA_injective hPC hAffSp (h.trans hψ1.symm))
      exact ((divisionRing_neg_and_add_from_mul_subOne (R := Scalar A)).1
        (psiA hPC hAffSp α) hψα1).symm
  have hψadd : ∀ α β : FiniteProscalar X,
      psiA hPC hAffSp (α + β) = psiA hPC hAffSp α + psiA hPC hAffSp β := by
    intro α β
    by_cases hα0 : α = 0
    · rw [hα0, zero_add, hψ0, zero_add]
    · rw [(divisionRing_neg_and_add_from_mul_subOne (R := FiniteProscalar X)).2.2 α β hα0,
          hψmul, hψsubOne, hψmul, hψinv, hψneg]
      have hψα0 : psiA hPC hAffSp α ≠ 0 := fun h =>
        hα0 (psiA_injective hPC hAffSp (h.trans hψ0.symm))
      exact ((divisionRing_neg_and_add_from_mul_subOne (R := Scalar A)).2.2
        (psiA hPC hAffSp α) (psiA hPC hAffSp β) hψα0).symm
  refine RingEquiv.ofBijective
    ({ toFun := fun α => ⟨psiA hPC hAffSp α, hmem_center α⟩
       map_one' := Subtype.ext hψ1
       map_mul' := fun α β => Subtype.ext (hψmul α β)
       map_zero' := Subtype.ext hψ0
       map_add' := fun α β => Subtype.ext (hψadd α β) } :
      FiniteProscalar X →+* Subring.center (Scalar A))
    ⟨fun α β h => psiA_injective hPC hAffSp (congrArg Subtype.val h), hsurj⟩

/-! ### Extended addition on `Proscalar X` (`𝔽̄_X`) -/

/-- Extended addition on `Proscalar X` (`𝔽̄_X`): `∞ + ∞ = 0`, `∞ + α = α + ∞ = ∞` for `α ∈ 𝔽_X`,
and field addition on `𝔽_X`. -/
noncomputable def proscalarExtAdd (hPS : IsProjectiveSpace X)
    (α β : Proscalar X) : Proscalar X := by
  classical
  letI := proscalarField hPS
  exact if hα : α.1 = inftyProscalar X then
      if β.1 = inftyProscalar X then
        ⟨zeroProscalar X, zeroProscalar_isProscalar hPS⟩
      else
        ⟨inftyProscalar X, inftyProscalar_isProscalar hPS⟩
    else if hβ : β.1 = inftyProscalar X then
      ⟨inftyProscalar X, inftyProscalar_isProscalar hPS⟩
    else
      let s := (⟨α.1, ⟨α.2, hα⟩⟩ : FiniteProscalar X) + ⟨β.1, ⟨β.2, hβ⟩⟩
      ⟨s.1, s.2.1⟩

end Liner
