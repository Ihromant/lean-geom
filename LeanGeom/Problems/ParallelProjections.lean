import LeanGeom.Liner.ParallelProjections

/-!
# Question 13.5.3

Formalization and positive resolution of **Question 13.5.3** from Chapter 13 (§13.5):
Is there a translation `T : X → X` of an affine space `X` such that for some line `L ⊆ X`,
the restriction `T|_L` is not a line translation?

## Proof Idea

By Krauz's Theorem (Theorem 12.2.13), for any infinite non-abelian group `G` (here
`Equiv.Perm ℕ`) there is a Playfair plane `X` with `Tra(X) ≅ G`. Pick non-commuting
translations `T₁, T₂ ∈ Tra(X)`. By Claim 12.2.8 (`IsTranslation.comm_of_orbitLines_ne`),
`T₁` and `T₂` share the same spread of orbit lines. For any line `L` in this spread,
`T₂ '' L = L`; if `T₁|_L` were a line translation, Theorem 13.5.5 would imply
`T₂ (T₁ x) = T₁ (T₂ x)` for `x ∈ L`, forcing `T₂ * T₁ = T₁ * T₂` by Proposition 12.2.4.
-/

namespace Liner

private def perm01 : Equiv.Perm ℕ where
  toFun
    | 0 => 1
    | 1 => 0
    | n => n
  invFun
    | 0 => 1
    | 1 => 0
    | n => n
  left_inv n := by rcases n with _ | _ | n <;> rfl
  right_inv n := by rcases n with _ | _ | n <;> rfl

private def perm12 : Equiv.Perm ℕ where
  toFun
    | 1 => 2
    | 2 => 1
    | n => n
  invFun
    | 1 => 2
    | 2 => 1
    | n => n
  left_inv n := by rcases n with _ | _ | _ | n <;> rfl
  right_inv n := by rcases n with _ | _ | _ | n <;> rfl

private def swapZero (k : ℕ) : Equiv.Perm ℕ where
  toFun n := if n = 0 then k else if n = k then 0 else n
  invFun n := if n = 0 then k else if n = k then 0 else n
  left_inv n := by
    by_cases h0 : n = 0
    · subst h0; by_cases hk : k = 0 <;> simp [hk]
    · by_cases hk : n = k
      · subst hk; simp [h0]
      · simp [h0, hk]
  right_inv n := by
    by_cases h0 : n = 0
    · subst h0; by_cases hk : k = 0 <;> simp [hk]
    · by_cases hk : n = k
      · subst hk; simp [h0]
      · simp [h0, hk]

/-- **Question 13.5.3.** There exists an affine space `X`, a translation `T` of `X`, and a line
`L ⊆ X` such that the restriction `T|_L` is not a line translation. -/
theorem question_13_5_3 :
    ∃ (X : Type) (_ : Liner X), IsAffineSpace X ∧
      ∃ (T : LinerEquiv X X), IsTranslation T ∧
        ∃ (L : Set X), IsLine L ∧ ¬ IsLineTranslation (equivRestrict T L) := by
  have : Infinite (Equiv.Perm ℕ) :=
    Infinite.of_injective swapZero fun a b h => by
      have h0 := congrArg (fun f : Equiv.Perm ℕ => f 0) h
      simpa [swapZero] using h0
  have hnoncomm : perm01 * perm12 ≠ perm12 * perm01 := by
    intro h
    have h0 := congrArg (fun f : Equiv.Perm ℕ => f 0) h
    change perm01 (perm12 0) = perm12 (perm01 0) at h0
    exact absurd h0 (by decide)
  obtain ⟨X, inst, _, hPlay, hPlane, _, hPA, hReg, hrk, ⟨e⟩⟩ :=
    exists_playfair_plane_dil_eq_tra_iso (Equiv.Perm ℕ)
  have hAffSp : IsAffineSpace X := isAffineSpace_of_isPlayfair_isPlaneLiner hPlay hPlane
  let T₁ : LinerEquiv X X := (e perm01).1
  let T₂ : LinerEquiv X X := (e perm12).1
  have hT₁ : IsTranslation T₁ := (e perm01).2
  have hT₂ : IsTranslation T₂ := (e perm12).2
  have hne_mul : T₁ * T₂ ≠ T₂ * T₁ := by
    intro h
    apply hnoncomm
    apply e.injective
    rw [map_mul, map_mul]
    exact Subtype.ext h
  have hT₁ne : T₁ ≠ 1 := fun h => hne_mul (by rw [h, one_mul, mul_one])
  have hT₂ne : T₂ ≠ 1 := fun h => hne_mul (by rw [h, one_mul, mul_one])
  have horb : orbitLines T₁ = orbitLines T₂ := by
    by_contra hne
    exact hne_mul (IsTranslation.comm_of_orbitLines_ne hPA hReg hrk hT₁ hT₂ hT₁ne hT₂ne hne)
  obtain ⟨_, _, _, x, _, _⟩ :=
    exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hrk
  set L := line x (T₁ x)
  have hL_mem₁ : L ∈ orbitLines T₁ := line_mem_orbitLines T₁ x
  have hL_mem₂ : L ∈ orbitLines T₂ := horb ▸ hL_mem₁
  have hL : IsLine L := (hT₁.orbitLines_isSpread hT₁ne).1 L hL_mem₁
  have hT₂L : T₂ '' L = L := hT₂.orbitLines_map_eq hT₂ne hL_mem₂
  refine ⟨X, inst, hAffSp, T₁, hT₁, L, hL, ?_⟩
  intro hLT
  have hcomm := hLT.comm_translation hAffSp hT₂ (by rw [equivRestrict_fst_image, hT₂L])
  have hmem : (x, T₂ (T₁ x)) ∈ relComp (funGraph T₂) (equivRestrict T₁ L) :=
    ⟨T₁ x, ⟨refl_left x (T₁ x), rfl⟩, rfl⟩
  rw [hcomm] at hmem
  obtain ⟨z, hz, _, hEq⟩ := hmem
  change z = T₂ x at hz
  rw [hz] at hEq
  have hmul_x : (T₂ * T₁) x = (T₁ * T₂) x := by
    rw [LinerEquiv.mul_apply, LinerEquiv.mul_apply]
    exact hEq
  have hT₂₁ : IsTranslation (T₂ * T₁) := (traSubgroup hPA hReg hrk).mul_mem hT₂ hT₁
  have hT₁₂ : IsTranslation (T₁ * T₂) := (traSubgroup hPA hReg hrk).mul_mem hT₁ hT₂
  exact hne_mul (hT₂₁.eq_of_apply_eq (isProclus_of_isPlayfair hPlay) hrk hT₁₂ hmul_x).symm

end Liner
