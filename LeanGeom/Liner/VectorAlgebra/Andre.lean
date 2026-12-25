import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import LeanGeom.Liner.VectorAlgebra.LinesAndFlats

/-!
# The André Description of Thalesian Affine Spaces (Chapter 17, §17.4)

Formalization of §17.4 of *Liner Geometry*:
- `IsSubmoduleSpread` and `IsDirectSubmoduleSpread` (**Definition 17.4.1**).
- `IsDirectSubmoduleSpread.equiv_and_ne_bot_top` (**Lemma 17.4.2**): any two submodules in a
  direct spread are isomorphic, and every submodule in the spread is nontrivial and proper.
- `lineSubmoduleSpread` and `lineSubmoduleSpread_isSpread` / `lineSubmoduleSpread_isDirect`
  (**Theorem 17.4.3**, André 1954): the family of line submodules in a Thalesian affine space
  forms a spread (and a direct spread if `X` is a plane).
- `IsSubmoduleSpread.parallelogram_eq` (**Lemma 17.4.4**): parallelogram identity in a spread.
- `andreLines`, `andreLiner`, and `andreLiner_isThalesian_playfair_plane`
  (**Theorem 17.4.5**, André 1954): every direct spread of submodules of cardinality `≥ 3`
  defines a Thalesian Playfair plane.
-/

namespace Liner

open scoped Cardinal

universe u

section Spreads

variable {R : Type u} {M : Type u} [DivisionRing R] [AddCommGroup M] [Module R M]

/-- **Definition 17.4.1 (1)**: A family `𝒮` of `R`-submodules of `M` is a *spread* if its union
covers `M` and any two distinct members intersect trivially. -/
def IsSubmoduleSpread (𝒮 : Set (Submodule R M)) : Prop :=
  (∀ x : M, ∃ A ∈ 𝒮, x ∈ A) ∧ ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ≠ B → A ⊓ B = ⊥

/-- **Definition 17.4.1 (2)**: A spread `𝒮` of `R`-submodules is *direct* if `#𝒮 ≥ 3` and
`A ⊔ B = ⊤` for any distinct `A, B ∈ 𝒮`. -/
def IsDirectSubmoduleSpread (𝒮 : Set (Submodule R M)) : Prop :=
  IsSubmoduleSpread 𝒮 ∧ (3 : Cardinal.{u}) ≤ #𝒮 ∧
    ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ≠ B → A ⊔ B = ⊤

/-- **Lemma 17.4.2**: In a direct spread `𝒮` of `R`-submodules of `M`, any two members `A, B ∈ 𝒮`
are isomorphic as `R`-modules, and every `S ∈ 𝒮` satisfies `S ≠ ⊥` and `S ≠ ⊤`. -/
theorem IsDirectSubmoduleSpread.equiv_and_ne_bot_top {𝒮 : Set (Submodule R M)}
    (h𝒮 : IsDirectSubmoduleSpread 𝒮) :
    (∀ A ∈ 𝒮, ∀ B ∈ 𝒮, Nonempty (A ≃ₗ[R] B)) ∧
    (∀ S ∈ 𝒮, S ≠ ⊥ ∧ S ≠ ⊤) := by
  have h_iso : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, Nonempty (A ≃ₗ[R] B) := by
    intro A hA B hB
    by_cases hAB : A = B
    · subst hAB; exact ⟨LinearEquiv.refl R A⟩
    · have h2 : (2 : Cardinal.{u}) < #𝒮 := lt_of_lt_of_le (by norm_num) h𝒮.2.1
      obtain ⟨C, hC, hCA, hCB⟩ := exists_third_ne_of_two_lt_mk h2 A B
      have hBC_top : B ⊔ C = ⊤ := h𝒮.2.2 B hB C hC hCB.symm
      have hAC_top : A ⊔ C = ⊤ := h𝒮.2.2 A hA C hC hCA.symm
      have hBC_bot : B ⊓ C = ⊥ := h𝒮.1.2 B hB C hC hCB.symm
      have hAC_bot : A ⊓ C = ⊥ := h𝒮.1.2 A hA C hC hCA.symm
      have hex_b : ∀ a : A, ∃ b : B, (a : M) - (b : M) ∈ C := by
        intro a
        have ha_mem : (a : M) ∈ B ⊔ C := hBC_top ▸ Submodule.mem_top
        obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp ha_mem
        refine ⟨⟨b, hb⟩, ?_⟩
        have : (a : M) - b = c := by rw [← hbc]; abel
        rw [this]; exact hc
      have huniq_b : ∀ (a : A) (b₁ b₂ : B),
          (a : M) - (b₁ : M) ∈ C → (a : M) - (b₂ : M) ∈ C → b₁ = b₂ := by
        intro a b₁ b₂ h1 h2
        have hdiffC : (b₂ : M) - (b₁ : M) ∈ C := by
          have : (b₂ : M) - (b₁ : M) = ((a : M) - (b₁ : M)) - ((a : M) - (b₂ : M)) := by abel
          rw [this]; exact C.sub_mem h1 h2
        have hdiffB : (b₂ : M) - (b₁ : M) ∈ B := B.sub_mem b₂.2 b₁.2
        have hmem : (b₂ : M) - (b₁ : M) ∈ B ⊓ C := ⟨hdiffB, hdiffC⟩
        rw [hBC_bot, Submodule.mem_bot] at hmem
        exact Subtype.ext (sub_eq_zero.mp hmem).symm
      let f : A → B := fun a => Classical.choose (hex_b a)
      have hf_spec : ∀ a : A, (a : M) - (f a : M) ∈ C := fun a =>
        Classical.choose_spec (hex_b a)
      have hf_add : ∀ x y : A, f (x + y) = f x + f y := by
        intro x y
        apply huniq_b (x + y) _ _ (hf_spec (x + y))
        have : ((x + y : A) : M) - ((f x + f y : B) : M) =
            ((x : M) - (f x : M)) + ((y : M) - (f y : M)) := by
          simp only [Submodule.coe_add]; abel
        rw [this]; exact C.add_mem (hf_spec x) (hf_spec y)
      have hf_smul : ∀ (r : R) (x : A), f (r • x) = r • f x := by
        intro r x
        apply huniq_b (r • x) _ _ (hf_spec (r • x))
        have : ((r • x : A) : M) - ((r • f x : B) : M) = r • ((x : M) - (f x : M)) := by
          simp only [Submodule.coe_smul, smul_sub]
        rw [this]; exact C.smul_mem r (hf_spec x)
      have hf_inj : Function.Injective f := by
        intro x y hxy
        have hdiffC : (x : M) - (y : M) ∈ C := by
          have : (x : M) - (y : M) = ((x : M) - (f x : M)) - ((y : M) - (f y : M)) := by
            rw [hxy]; abel
          rw [this]; exact C.sub_mem (hf_spec x) (hf_spec y)
        have hmem : (x : M) - (y : M) ∈ A ⊓ C := ⟨A.sub_mem x.2 y.2, hdiffC⟩
        rw [hAC_bot, Submodule.mem_bot] at hmem
        exact Subtype.ext (sub_eq_zero.mp hmem)
      have hf_surj : Function.Surjective f := by
        intro b
        have hb_mem : (b : M) ∈ A ⊔ C := hAC_top ▸ Submodule.mem_top
        obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp hb_mem
        refine ⟨⟨a, ha⟩, huniq_b ⟨a, ha⟩ _ b (hf_spec ⟨a, ha⟩) ?_⟩
        have : a - (b : M) = -c := by rw [← hac]; abel
        rw [this]; exact C.neg_mem hc
      exact ⟨LinearEquiv.ofBijective
        { toFun := f, map_add' := hf_add, map_smul' := hf_smul } ⟨hf_inj, hf_surj⟩⟩
  refine ⟨h_iso, fun S hS => ?_⟩
  have h2 : (2 : Cardinal.{u}) ≤ #𝒮 := le_trans (by norm_num) h𝒮.2.1
  obtain ⟨A, hA, B, hB, hAB⟩ := exists_pair_ne_of_two_le_mk h2
  have hnot_bot : ∀ T ∈ 𝒮, T ≠ ⊥ := by
    intro T hT hTbot
    have hall_bot : ∀ U ∈ 𝒮, U = ⊥ := by
      intro U hU
      obtain ⟨e⟩ := h_iso T hT U hU
      rw [Submodule.eq_bot_iff]
      intro u hu
      have h1 : e.symm ⟨u, hu⟩ = 0 := Subtype.ext (by
        have hm : (e.symm ⟨u, hu⟩ : M) ∈ (⊥ : Submodule R M) := hTbot ▸ (e.symm ⟨u, hu⟩).2
        exact (Submodule.mem_bot R).mp hm)
      have h2 := congrArg (fun v : T => (e v : M)) h1
      simpa using h2
    exact hAB ((hall_bot A hA).trans (hall_bot B hB).symm)
  refine ⟨hnot_bot S hS, ?_⟩
  intro hStop
  have h_other : ∃ T ∈ 𝒮, T ≠ S := by
    by_cases hAS : A = S
    · exact ⟨B, hB, hAS ▸ hAB.symm⟩
    · exact ⟨A, hA, hAS⟩
  obtain ⟨T, hT, hTS⟩ := h_other
  have hTbot : T = ⊥ := by
    have := h𝒮.1.2 S hS T hT hTS.symm
    rwa [hStop, top_inf_eq] at this
  exact hnot_bot T hT hTbot

/-- **Lemma 17.4.4**: In a spread `𝒮` of `R`-submodules of `M`, if `A, B ∈ 𝒮` are distinct and
`b - a, c - d ∈ A` and `c - b, d - a ∈ B`, then `b - a = c - d` and `d - a = c - b`. -/
lemma IsSubmoduleSpread.parallelogram_eq {𝒮 : Set (Submodule R M)}
    (h𝒮 : IsSubmoduleSpread 𝒮) {A B : Submodule R M} (hA : A ∈ 𝒮) (hB : B ∈ 𝒮) (hAB : A ≠ B)
    {a b c d : M} (hba : b - a ∈ A) (hcd : c - d ∈ A) (hcb : c - b ∈ B) (hda : d - a ∈ B) :
    b - a = c - d ∧ d - a = c - b := by
  have h_id : (b - a) - (c - d) = (d - a) - (c - b) := by abel
  have hmemA : (b - a) - (c - d) ∈ A := A.sub_mem hba hcd
  have hmemB : (b - a) - (c - d) ∈ B := h_id ▸ B.sub_mem hda hcb
  have hzero : (b - a) - (c - d) = 0 := by
    have hmem : (b - a) - (c - d) ∈ A ⊓ B := ⟨hmemA, hmemB⟩
    rwa [h𝒮.2 A hA B hB hAB, Submodule.mem_bot] at hmem
  exact ⟨sub_eq_zero.mp hzero, sub_eq_zero.mp (h_id.symm.trans hzero)⟩

end Spreads

section AndreForward

variable {X : Type u} [Liner X]

/-- The family of `Scalar X`-submodules of `FunVector X` corresponding to lines in a Thalesian
affine space `X` (Theorem 17.4.3). -/
def lineSubmoduleSpread (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :
    letI := thalesianScalarDivisionRing hAffSp hTh
    letI := funVectorAddCommGroup hAffSp hTh
    letI := funVectorModule hAffSp hTh
    Set (Submodule (Scalar X) (FunVector X)) :=
  {M | ∃ (L : Set X) (hL : IsLine L), M = flatSubmodule hAffSp hTh (isFlat_of_isLine hL)}

/-- **Theorem 17.4.3 (André, 1954)**: In a Thalesian affine space `X`, `lineSubmoduleSpread` is
a spread of `Scalar X`-submodules of `FunVector X`. If `X` is a plane, the spread is direct. -/
theorem lineSubmoduleSpread_isSpread (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :
    letI := thalesianScalarDivisionRing hAffSp hTh
    letI := funVectorAddCommGroup hAffSp hTh
    letI := funVectorModule hAffSp hTh
    IsSubmoduleSpread (lineSubmoduleSpread hAffSp hTh) ∧
      (IsPlaneLiner X → IsDirectSubmoduleSpread (lineSubmoduleSpread hAffSp hTh)) := by
  let := thalesianScalarDivisionRing hAffSp hTh
  let := funVectorAddCommGroup hAffSp hTh
  let := funVectorModule hAffSp hTh
  have hspread : IsSubmoduleSpread (lineSubmoduleSpread hAffSp hTh) := by
    constructor
    · intro v
      obtain ⟨x, y, hv_eq⟩ := v.2.1
      by_cases hxy : x = y
      · obtain ⟨a, b, hab⟩ := hAffSp.exists_two_ne
        refine ⟨flatSubmodule hAffSp hTh (isFlat_line a b),
          ⟨line a b, ⟨a, b, hab, rfl⟩, rfl⟩, ?_⟩
        have hv0 : v = 0 := Subtype.ext (by
          rw [hv_eq, hxy]; exact (zeroVec_eq_vec hAffSp y).symm)
        rw [hv0]; exact Submodule.zero_mem _
      · refine ⟨flatSubmodule hAffSp hTh (isFlat_line x y),
          ⟨line x y, ⟨x, y, hxy, rfl⟩, rfl⟩, ?_⟩
        change VecSubparallelFlat v.1 (line x y)
        rw [hv_eq]
        exact (vecSubparallelFlat_iff_exists hAffSp ⟨x, y, rfl⟩ (isFlat_line x y)).mpr
          ⟨(x, y), mem_vec_self hAffSp x y, isSubparallel_of_subset Set.Subset.rfl⟩
    · rintro _ ⟨L, hL, rfl⟩ _ ⟨Λ, hΛ, rfl⟩ hne
      rw [Submodule.eq_bot_iff]
      intro v hv
      by_contra hv0
      obtain ⟨x, y, hv_eq⟩ := v.2.1
      have hxy : x ≠ y := by
        intro h; apply hv0; apply Subtype.ext
        rw [hv_eq, h]; exact (zeroVec_eq_vec hAffSp y).symm
      have hvL : IsSubparallel (line x y) L := hv.1 (x, y) (hv_eq ▸ mem_vec_self hAffSp x y)
      have hvΛ : IsSubparallel (line x y) Λ := hv.2 (x, y) (hv_eq ▸ mem_vec_self hAffSp x y)
      have hparL : IsParallel (line x y) L :=
        ⟨hvL, (isSubparallel_comm_of_rank_eq hAffSp.isKRanked_three (by norm_num)
          (isFlat_line x y) (isFlat_of_isLine hL)
          (((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x, y, hxy, rfl⟩).2.trans
            ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2.symm)
          (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2]; norm_num)).mp hvL⟩
      have hparΛ : IsParallel (line x y) Λ :=
        ⟨hvΛ, (isSubparallel_comm_of_rank_eq hAffSp.isKRanked_three (by norm_num)
          (isFlat_line x y) (isFlat_of_isLine hΛ)
          (((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x, y, hxy, rfl⟩).2.trans
            ((isLine_iff_isFlat_and_rank_eq_two _).mp hΛ).2.symm)
          (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hΛ).2]; norm_num)).mp hvΛ⟩
      have hpar : IsParallel L Λ :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          hL ⟨x, y, hxy, rfl⟩ hΛ (isParallel_symm hparL) hparΛ
      apply hne
      ext w
      change VecSubparallelFlat w.1 L ↔ VecSubparallelFlat w.1 Λ
      constructor
      · intro hw p hp
        exact isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          (isFlat_line p.1 p.2) (isFlat_of_isLine hL) (isFlat_of_isLine hΛ) (hw p hp) hpar.1
      · intro hw p hp
        exact isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          (isFlat_line p.1 p.2) (isFlat_of_isLine hΛ) (isFlat_of_isLine hL) (hw p hp) hpar.2
  refine ⟨hspread, fun hPlane => ?_⟩
  have h_all_fun := (isThalesian_vectors_tfae hAffSp).out 1 2 |>.mp hTh
  have hsup : ∀ A ∈ lineSubmoduleSpread hAffSp hTh, ∀ B ∈ lineSubmoduleSpread hAffSp hTh,
      A ≠ B → A ⊔ B = ⊤ := by
    rintro _ ⟨L, hL, rfl⟩ _ ⟨Λ, hΛ, rfl⟩ hne
    have hnpar : ¬ IsParallel L Λ := by
      intro hpar; apply hne; ext w
      change VecSubparallelFlat w.1 L ↔ VecSubparallelFlat w.1 Λ
      constructor
      · intro hw p hp
        exact isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          (isFlat_line p.1 p.2) (isFlat_of_isLine hL) (isFlat_of_isLine hΛ) (hw p hp) hpar.1
      · intro hw p hp
        exact isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          (isFlat_line p.1 p.2) (isFlat_of_isLine hΛ) (isFlat_of_isLine hL) (hw p hp) hpar.2
    have hinter : (L ∩ Λ).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      apply hnpar
      exact (isParallel_lines_iff hAffSp.isKRanked_three hL hΛ).mpr
        ⟨by rw [← hPlane]; exact rank_mono (Set.subset_univ _), Or.inr h⟩
    obtain ⟨o, hoL, hoΛ⟩ := hinter
    rw [Submodule.eq_top_iff']
    intro v
    let z := funVecApply v.2 o
    have hv_eq : vec o z = v.1 := vec_funVecApply hAffSp v.2 o
    by_cases hzL : z ∈ L
    · apply Submodule.mem_sup_left
      change VecSubparallelFlat v.1 L
      rw [← hv_eq]
      exact (vecSubparallelFlat_iff_exists hAffSp ⟨o, z, rfl⟩ (isFlat_of_isLine hL)).mpr
        ⟨(o, z), mem_vec_self hAffSp o z, isSubparallel_of_subset (isFlat_of_isLine hL o hoL z hzL)⟩
    · by_cases hzΛ : z ∈ Λ
      · apply Submodule.mem_sup_right
        change VecSubparallelFlat v.1 Λ
        rw [← hv_eq]
        exact (vecSubparallelFlat_iff_exists hAffSp ⟨o, z, rfl⟩ (isFlat_of_isLine hΛ)).mpr
          ⟨(o, z), mem_vec_self hAffSp o z,
            isSubparallel_of_subset (isFlat_of_isLine hΛ o hoΛ z hzΛ)⟩
      · obtain ⟨Λz, ⟨hΛz_line, hzΛz, hΛz_par⟩, _⟩ :=
          existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hΛ hzΛ
        have hΛz_inter : (Λz ∩ L).Nonempty := by
          by_contra h
          rw [Set.not_nonempty_iff_eq_empty] at h
          have hpar_ΛzL : IsParallel Λz L :=
            (isParallel_lines_iff hAffSp.isKRanked_three hΛz_line hL).mpr
              ⟨by rw [← hPlane]; exact rank_mono (Set.subset_univ _), Or.inr h⟩
          exact hnpar (isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine
            hAffSp.isRegular hL hΛz_line hΛ (isParallel_symm hpar_ΛzL) hΛz_par)
        obtain ⟨x, hxΛz, hxL⟩ := hΛz_inter
        let u : FunVector X := ⟨vec o x, h_all_fun _ ⟨o, x, rfl⟩⟩
        let w : FunVector X := ⟨vec x z, h_all_fun _ ⟨x, z, rfl⟩⟩
        have huL : u ∈ flatSubmodule hAffSp hTh (isFlat_of_isLine hL) := by
          change VecSubparallelFlat (vec o x) L
          exact (vecSubparallelFlat_iff_exists hAffSp ⟨o, x, rfl⟩ (isFlat_of_isLine hL)).mpr
            ⟨(o, x), mem_vec_self hAffSp o x,
              isSubparallel_of_subset (isFlat_of_isLine hL o hoL x hxL)⟩
        have hwΛ : w ∈ flatSubmodule hAffSp hTh (isFlat_of_isLine hΛ) := by
          change VecSubparallelFlat (vec x z) Λ
          have hsub : line x z ⊆ Λz := isFlat_of_isLine hΛz_line x hxΛz z hzΛz
          exact (vecSubparallelFlat_iff_exists hAffSp ⟨x, z, rfl⟩ (isFlat_of_isLine hΛ)).mpr
            ⟨(x, z), mem_vec_self hAffSp x z,
              isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
                (isFlat_line x z) (isFlat_of_isLine hΛz_line) (isFlat_of_isLine hΛ)
                (isSubparallel_of_subset hsub) hΛz_par.1⟩
        have huv : u + w = v := Subtype.ext ((vecAdd_vec hAffSp u.2 w.2).trans hv_eq)
        exact huv ▸ Submodule.add_mem_sup huL hwΛ
  -- Show `#(lineSubmoduleSpread hAffSp hTh) ≥ 3` using 3 lines through a point in a 3-long plane
  have hcard3 : (3 : Cardinal.{u}) ≤ #(lineSubmoduleSpread hAffSp hTh) := by
    obtain ⟨L, hL, _, x, _, hxL⟩ :=
      exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hAffSp.three_le_rank
    obtain ⟨a, haL, b, hbL, hab⟩ := hL.exists_two_ne
    obtain ⟨c, hcL, hca, hcb⟩ := hAffSp.isLong_three.exists_third_point hab
    have hcL' : c ∈ L := hL.line_eq haL hbL hab ▸ hcL
    have hxa : x ≠ a := fun h => hxL (h ▸ haL)
    have hxb : x ≠ b := fun h => hxL (h ▸ hbL)
    have hxc : x ≠ c := fun h => hxL (h ▸ hcL')
    let Ma := flatSubmodule hAffSp hTh (isFlat_line x a)
    let Mb := flatSubmodule hAffSp hTh (isFlat_line x b)
    let Mc := flatSubmodule hAffSp hTh (isFlat_line x c)
    have hne_pair : ∀ {p q : X}, p ∈ L → q ∈ L → p ≠ q →
        flatSubmodule hAffSp hTh (isFlat_line x p) ≠
        flatSubmodule hAffSp hTh (isFlat_line x q) := by
      intro p q hpL hqL hpq heq
      have hxp : x ≠ p := fun h => hxL (h ▸ hpL)
      have hmem_p : (⟨vec x p, h_all_fun _ ⟨x, p, rfl⟩⟩ : FunVector X) ∈
          flatSubmodule hAffSp hTh (isFlat_line x q) := by
        rw [← heq]
        change VecSubparallelFlat (vec x p) (line x p)
        exact (vecSubparallelFlat_iff_exists hAffSp ⟨x, p, rfl⟩ (isFlat_line x p)).mpr
          ⟨(x, p), mem_vec_self hAffSp x p, isSubparallel_of_subset Set.Subset.rfl⟩
      have hsub : line x p ⊆ line x q :=
        (isSubparallel_iff_subset_of_inter_nonempty (isFlat_line x q)
          ⟨x, refl_left x p, refl_left x q⟩).mp (hmem_p (x, p) (mem_vec_self hAffSp x p))
      have hp_xq : p ∈ line x q := hsub (refl_right x p)
      have hxq_eq : line x q = line p q :=
        (line_eq_of_mem hp_xq (refl_right x q) hpq).symm
      exact hxL (hL.line_eq hpL hqL hpq ▸ hxq_eq ▸ refl_left x q)
    have hsub3 : ({Ma, Mb, Mc} : Set _) ⊆ lineSubmoduleSpread hAffSp hTh := by
      intro M hM
      rcases hM with rfl | rfl | rfl
      · exact ⟨line x a, ⟨x, a, hxa, rfl⟩, rfl⟩
      · exact ⟨line x b, ⟨x, b, hxb, rfl⟩, rfl⟩
      · exact ⟨line x c, ⟨x, c, hxc, rfl⟩, rfl⟩
    calc (3 : Cardinal.{u}) = #({Ma, Mb, Mc} : Set _) :=
          (mk_triple_eq_three (hne_pair haL hbL hab) (hne_pair haL hcL' hca.symm)
            (hne_pair hbL hcL' hcb.symm)).symm
      _ ≤ #(lineSubmoduleSpread hAffSp hTh) := Cardinal.mk_le_mk_of_subset hsub3
  exact ⟨hspread, hcard3, hsup⟩

end AndreForward

section AndreInverse

variable {R : Type u} {M : Type u} [DivisionRing R] [AddCommGroup M] [Module R M]

/-- The family of lines `{S + x | S ∈ 𝒮, x ∈ M}` determined by a spread `𝒮` of `R`-submodules
of `M` (Theorem 17.4.5). -/
def andreLines (𝒮 : Set (Submodule R M)) : Set (Set M) :=
  {L | ∃ S ∈ 𝒮, ∃ x : M, L = (fun s : M => s + x) '' (S : Set M)}

private lemma andreLines_axioms {𝒮 : Set (Submodule R M)} (h𝒮 : IsDirectSubmoduleSpread 𝒮)
    (hcard : ∀ S ∈ 𝒮, (3 : Cardinal.{u}) ≤ #(S : Set M)) :
    (∀ x y : M, x ≠ y → ∃! L : Set M, L ∈ andreLines 𝒮 ∧ x ∈ L ∧ y ∈ L) ∧
    (∀ L ∈ andreLines 𝒮, ∃ x y : M, x ≠ y ∧ x ∈ L ∧ y ∈ L) := by
  constructor
  · intro x y hxy
    obtain ⟨S, hS, hmemS⟩ := h𝒮.1.1 (y - x)
    refine ⟨(fun s : M => s + x) '' (S : Set M),
      ⟨⟨S, hS, x, rfl⟩, ⟨0, S.zero_mem, zero_add x⟩, ⟨y - x, hmemS, sub_add_cancel y x⟩⟩, ?_⟩
    rintro L ⟨⟨S', hS', z, rfl⟩, ⟨s₁, hs₁, hx⟩, ⟨s₂, hs₂, hy⟩⟩
    have hdiff : y - x ∈ S' := by
      have : y - x = s₂ - s₁ := by
        dsimp only at hx hy
        rw [← hy, ← hx]
        exact add_sub_add_right_eq_sub s₂ s₁ z
      rw [this]; exact S'.sub_mem hs₂ hs₁
    have hSS' : S = S' := by
      by_contra hne
      have hmem : y - x ∈ S ⊓ S' := ⟨hmemS, hdiff⟩
      rw [h𝒮.1.2 S hS S' hS' hne, Submodule.mem_bot] at hmem
      exact hxy (sub_eq_zero.mp hmem).symm
    subst hSS'
    dsimp only at hx
    ext w
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s - s₁, S.sub_mem hs hs₁, ?_⟩
      dsimp only
      rw [← hx]; abel
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s + s₁, S.add_mem hs hs₁, ?_⟩
      dsimp only
      rw [← hx]; abel
  · rintro L ⟨S, hS, x, rfl⟩
    have h2 : (2 : Cardinal.{u}) ≤ #(S : Set M) := le_trans (by norm_num) (hcard S hS)
    obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := exists_pair_ne_of_two_le_mk h2
    exact ⟨s₁ + x, s₂ + x, fun h => hne (add_right_cancel h), ⟨s₁, hs₁, rfl⟩, ⟨s₂, hs₂, rfl⟩⟩

/-- The liner structure on `M` induced by a direct spread `𝒮` of `R`-submodules of cardinality
at least `3` (Theorem 17.4.5). -/
@[instance_reducible]
noncomputable def andreLiner {𝒮 : Set (Submodule R M)} (h𝒮 : IsDirectSubmoduleSpread 𝒮)
    (hcard : ∀ S ∈ 𝒮, (3 : Cardinal.{u}) ≤ #(S : Set M)) : Liner M :=
  ofLineFamily (andreLines 𝒮) (andreLines_axioms h𝒮 hcard).1 (andreLines_axioms h𝒮 hcard).2

/-- **Theorem 17.4.5 (André, 1954)**: Let `𝒮` be a direct spread of `R`-submodules of `M` such
that `#S ≥ 3` for every `S ∈ 𝒮`. Then `(M, andreLiner h𝒮 hcard)` is a Thalesian Playfair plane
whose lines through `0` are precisely the submodules in `𝒮`. -/
theorem andreLiner_isThalesian_playfair_plane {𝒮 : Set (Submodule R M)}
    (h𝒮 : IsDirectSubmoduleSpread 𝒮)
    (hcard : ∀ S ∈ 𝒮, (3 : Cardinal.{u}) ≤ #(S : Set M)) :
    letI := andreLiner h𝒮 hcard
    IsThalesian M ∧ IsPlayfair M ∧ IsPlaneLiner M ∧
      {L : Set M | IsLine L ∧ (0 : M) ∈ L} = (fun S : Submodule R M => (S : Set M)) '' 𝒮 := by
  let := andreLiner h𝒮 hcard
  have hax := andreLines_axioms h𝒮 hcard
  have hline_iff : ∀ L : Set M, IsLine L ↔ L ∈ andreLines 𝒮 :=
    ofLineFamily_isLine_iff (andreLines 𝒮) hax.1 hax.2
  have hcoset_eq : ∀ (S : Submodule R M) (x z : M),
      x ∈ (fun s : M => s + z) '' (S : Set M) →
      (fun s : M => s + z) '' (S : Set M) = (fun s : M => s + x) '' (S : Set M) := by
    rintro S x z ⟨s₀, hs₀, rfl⟩
    ext w
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s - s₀, S.sub_mem hs hs₀, by dsimp only; abel⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s + s₀, S.add_mem hs hs₀, by dsimp only; abel⟩
  have hcoset_inter : ∀ {S S' : Submodule R M}, S ∈ 𝒮 → S' ∈ 𝒮 → S ≠ S' → ∀ x y : M,
      (((fun s : M => s + x) '' (S : Set M)) ∩
      ((fun s : M => s + y) '' (S' : Set M))).Nonempty := by
    intro S S' hS hS' hne x y
    have htop : S ⊔ S' = ⊤ := h𝒮.2.2 S hS S' hS' hne
    obtain ⟨s, hs, s', hs', hss'⟩ :=
      Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : y - x ∈ S ⊔ S')
    refine ⟨s + x, ⟨s, hs, rfl⟩, ⟨-s', S'.neg_mem hs', ?_⟩⟩
    dsimp only
    rw [← sub_eq_zero]
    calc -s' + y - (s + x) = (y - x) - (s + s') := by abel
      _ = 0 := sub_eq_zero.mpr hss'.symm
  have h3long : IsLong M 3 := by
    intro L hL
    obtain ⟨S, hS, x, rfl⟩ := (hline_iff L).mp hL
    have hinj : Function.Injective (fun s : M => s + x) := fun _ _ h => add_right_cancel h
    rw [Cardinal.mk_image_eq hinj]
    exact hcard S hS
  have hplay_plane : IsPlayfair M ∧ IsPlaneLiner M := by
    rw [isPlayfair_and_isPlaneLiner_iff]
    refine ⟨h3long, ?_, ?_⟩
    · -- `2 < rank Set.univ`: every line is a proper subset of `M`
      by_contra hle
      have hle2 : rank (Set.univ : Set M) ≤ 2 := le_of_not_gt hle
      have h2 : (2 : Cardinal.{u}) ≤ #𝒮 := le_trans (by norm_num) h𝒮.2.1
      obtain ⟨S, hS, _, _, _⟩ := exists_pair_ne_of_two_le_mk h2
      have hSL : IsLine (S : Set M) := (hline_iff (S : Set M)).mpr
        ⟨S, hS, 0, by ext w; simp⟩
      have hS_ne_top : S ≠ ⊤ := (h𝒮.equiv_and_ne_bot_top.2 S hS).2
      have hS_ne_univ : (S : Set M) ≠ Set.univ := fun h =>
        hS_ne_top (Submodule.eq_top_iff'.mpr fun x => by
          change x ∈ (S : Set M)
          rw [h]
          exact Set.mem_univ x)
      have hrankS : rank (S : Set M) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hSL).2
      have hrank_univ : rank (Set.univ : Set M) = 2 :=
        le_antisymm hle2 (hrankS ▸ rank_mono (Set.subset_univ _))
      exact hS_ne_univ (isKRanked_two (S : Set M) Set.univ (isFlat_of_isLine hSL) isFlat_univ
        (Set.subset_univ _) (hrankS.trans hrank_univ.symm)
        (by rw [hrankS]; exact Cardinal.natCast_lt_aleph0) (le_of_eq hrankS))
    · intro L hL x hxL
      obtain ⟨S, hS, y, rfl⟩ := (hline_iff L).mp hL
      refine ⟨(fun s : M => s + x) '' (S : Set M),
        ⟨(hline_iff _).mpr ⟨S, hS, x, rfl⟩, ⟨0, S.zero_mem, zero_add x⟩, ?_⟩, ?_⟩
      · intro w hw
        refine ⟨Set.mem_univ w, fun hwL => hxL ?_⟩
        rw [hcoset_eq S w y hwL, ← hcoset_eq S w x hw]
        exact ⟨0, S.zero_mem, zero_add x⟩
      · rintro Λ ⟨hΛ, hxΛ, hΛsub⟩
        obtain ⟨S', hS', z, rfl⟩ := (hline_iff Λ).mp hΛ
        rw [hcoset_eq S' x z hxΛ] at hΛsub ⊢
        have hSS' : S' = S := by
          by_contra hne
          obtain ⟨w, hw1, hw2⟩ := hcoset_inter hS' hS hne x y
          exact (hΛsub hw1).2 hw2
        subst hSS'; rfl
  have hTh : IsThalesian M := by
    intro P A B C _ hA hB hC _ _ _ hAB hAC hBC a haA a' ha'A b hbB b' hb'B c hcC c' hc'C
      hab_disj hbc_disj
    obtain ⟨SA, hSA, xA, rfl⟩ := (hline_iff A).mp hA
    obtain ⟨SB, hSB, xB, rfl⟩ := (hline_iff B).mp hB
    obtain ⟨SC, hSC, xC, rfl⟩ := (hline_iff C).mp hC
    have hSAB : SA = SB := by
      by_contra hne
      obtain ⟨w, hw⟩ := hcoset_inter hSA hSB hne xA xB
      exact not_mem_of_inter_eq_empty hAB hw.1 hw.2
    have hSAC : SA = SC := by
      by_contra hne
      obtain ⟨w, hw⟩ := hcoset_inter hSA hSC hne xA xC
      exact not_mem_of_inter_eq_empty hAC hw.1 hw.2
    subst hSAB; subst hSAC
    have ha'a : a' - a ∈ SA := by
      obtain ⟨s₁, hs₁, rfl⟩ := haA
      obtain ⟨s₂, hs₂, rfl⟩ := ha'A
      have : (s₂ + xA) - (s₁ + xA) = s₂ - s₁ := by abel
      rw [this]; exact SA.sub_mem hs₂ hs₁
    have hb'b : b' - b ∈ SA := by
      obtain ⟨s₁, hs₁, rfl⟩ := hbB
      obtain ⟨s₂, hs₂, rfl⟩ := hb'B
      have : (s₂ + xB) - (s₁ + xB) = s₂ - s₁ := by abel
      rw [this]; exact SA.sub_mem hs₂ hs₁
    have hc'c : c' - c ∈ SA := by
      obtain ⟨s₁, hs₁, rfl⟩ := hcC
      obtain ⟨s₂, hs₂, rfl⟩ := hc'C
      have : (s₂ + xC) - (s₁ + xC) = s₂ - s₁ := by abel
      rw [this]; exact SA.sub_mem hs₂ hs₁
    have hab_ne : a ≠ b := fun h => not_mem_of_inter_eq_empty hAB haA (h ▸ hbB)
    have ha'b'_ne : a' ≠ b' := fun h => not_mem_of_inter_eq_empty hAB ha'A (h ▸ hb'B)
    have hbc_ne : b ≠ c := fun h => not_mem_of_inter_eq_empty hBC hbB (h ▸ hcC)
    have hb'c'_ne : b' ≠ c' := fun h => not_mem_of_inter_eq_empty hBC hb'B (h ▸ hc'C)
    have hac_ne : a ≠ c := fun h => not_mem_of_inter_eq_empty hAC haA (h ▸ hcC)
    have ha'c'_ne : a' ≠ c' := fun h => not_mem_of_inter_eq_empty hAC ha'A (h ▸ hc'C)
    obtain ⟨S₁, hS₁, z₁, hlab⟩ := (hline_iff (line a b)).mp ⟨a, b, hab_ne, rfl⟩
    obtain ⟨S₁', hS₁', z₁', hla'b'⟩ := (hline_iff (line a' b')).mp ⟨a', b', ha'b'_ne, rfl⟩
    have hS₁_eq : S₁ = S₁' := by
      by_contra hne
      obtain ⟨w, hw1, hw2⟩ := hcoset_inter hS₁ hS₁' hne z₁ z₁'
      exact not_mem_of_inter_eq_empty hab_disj (hlab ▸ hw1) (hla'b' ▸ hw2)
    subst hS₁_eq
    have hba_S₁ : b - a ∈ S₁ := by
      have ha_m : a ∈ (fun s : M => s + z₁) '' (S₁ : Set M) := hlab ▸ refl_left a b
      have hb_m : b ∈ (fun s : M => s + z₁) '' (S₁ : Set M) := hlab ▸ refl_right a b
      obtain ⟨s₁, hs₁, rfl⟩ := ha_m; obtain ⟨s₂, hs₂, rfl⟩ := hb_m
      have : (s₂ + z₁) - (s₁ + z₁) = s₂ - s₁ := by abel
      rw [this]; exact S₁.sub_mem hs₂ hs₁
    have hb'a'_S₁ : b' - a' ∈ S₁ := by
      have ha_m : a' ∈ (fun s : M => s + z₁') '' (S₁ : Set M) := hla'b' ▸ refl_left a' b'
      have hb_m : b' ∈ (fun s : M => s + z₁') '' (S₁ : Set M) := hla'b' ▸ refl_right a' b'
      obtain ⟨s₁, hs₁, rfl⟩ := ha_m; obtain ⟨s₂, hs₂, rfl⟩ := hb_m
      have : (s₂ + z₁') - (s₁ + z₁') = s₂ - s₁ := by abel
      rw [this]; exact S₁.sub_mem hs₂ hs₁
    have hS₁_ne_SA : SA ≠ S₁ := by
      intro h; subst h
      have hB_eq : (fun s : M => s + xB) '' (SA : Set M) =
          (fun s : M => s + xA) '' (SA : Set M) := by
        rw [hcoset_eq SA b xB hbB, hcoset_eq SA a xA haA]
        ext w; constructor
        · rintro ⟨s, hs, rfl⟩
          exact ⟨s + (b - a), SA.add_mem hs hba_S₁, by dsimp only; abel⟩
        · rintro ⟨s, hs, rfl⟩
          exact ⟨s - (b - a), SA.sub_mem hs hba_S₁, by dsimp only; abel⟩
      exact not_mem_of_inter_eq_empty hAB haA (hB_eq ▸ haA)
    have h_eq1 : a' - a = b' - b :=
      (h𝒮.1.parallelogram_eq hSA hS₁ hS₁_ne_SA ha'a hb'b hb'a'_S₁ hba_S₁).1
    obtain ⟨S₂, hS₂, z₂, hlbc⟩ := (hline_iff (line b c)).mp ⟨b, c, hbc_ne, rfl⟩
    obtain ⟨S₂', hS₂', z₂', hlb'c'⟩ := (hline_iff (line b' c')).mp ⟨b', c', hb'c'_ne, rfl⟩
    have hS₂_eq : S₂ = S₂' := by
      by_contra hne
      obtain ⟨w, hw1, hw2⟩ := hcoset_inter hS₂ hS₂' hne z₂ z₂'
      exact not_mem_of_inter_eq_empty hbc_disj (hlbc ▸ hw1) (hlb'c' ▸ hw2)
    subst hS₂_eq
    have hcb_S₂ : c - b ∈ S₂ := by
      have hb_m : b ∈ (fun s : M => s + z₂) '' (S₂ : Set M) := hlbc ▸ refl_left b c
      have hc_m : c ∈ (fun s : M => s + z₂) '' (S₂ : Set M) := hlbc ▸ refl_right b c
      obtain ⟨s₁, hs₁, rfl⟩ := hb_m; obtain ⟨s₂, hs₂, rfl⟩ := hc_m
      have : (s₂ + z₂) - (s₁ + z₂) = s₂ - s₁ := by abel
      rw [this]; exact S₂.sub_mem hs₂ hs₁
    have hc'b'_S₂ : c' - b' ∈ S₂ := by
      have hb_m : b' ∈ (fun s : M => s + z₂') '' (S₂ : Set M) := hlb'c' ▸ refl_left b' c'
      have hc_m : c' ∈ (fun s : M => s + z₂') '' (S₂ : Set M) := hlb'c' ▸ refl_right b' c'
      obtain ⟨s₁, hs₁, rfl⟩ := hb_m; obtain ⟨s₂, hs₂, rfl⟩ := hc_m
      have : (s₂ + z₂') - (s₁ + z₂') = s₂ - s₁ := by abel
      rw [this]; exact S₂.sub_mem hs₂ hs₁
    have hS₂_ne_SA : SA ≠ S₂ := by
      intro h; subst h
      have hC_eq : (fun s : M => s + xC) '' (SA : Set M) =
          (fun s : M => s + xB) '' (SA : Set M) := by
        rw [hcoset_eq SA c xC hcC, hcoset_eq SA b xB hbB]
        ext w; constructor
        · rintro ⟨s, hs, rfl⟩
          exact ⟨s + (c - b), SA.add_mem hs hcb_S₂, by dsimp only; abel⟩
        · rintro ⟨s, hs, rfl⟩
          exact ⟨s - (c - b), SA.sub_mem hs hcb_S₂, by dsimp only; abel⟩
      exact not_mem_of_inter_eq_empty hBC hbB (hC_eq ▸ hbB)
    have h_eq2 : b' - b = c' - c :=
      (h𝒮.1.parallelogram_eq hSA hS₂ hS₂_ne_SA hb'b hc'c hc'b'_S₂ hcb_S₂).1
    have h_eq3 : c - a = c' - a' := by
      have h1 : a' - a = c' - c := h_eq1.trans h_eq2
      have : (c - a) - (c' - a') = (a' - a) - (c' - c) := by abel
      exact sub_eq_zero.mp (this.trans (sub_eq_zero.mpr h1))
    obtain ⟨S₃, hS₃, hca_S₃⟩ := h𝒮.1.1 (c - a)
    have hline_ac : line a c = (fun s : M => s + a) '' (S₃ : Set M) :=
      ofLineFamily_line_eq (andreLines 𝒮) hax.1 hax.2 ⟨S₃, hS₃, a, rfl⟩
        ⟨0, S₃.zero_mem, zero_add a⟩ ⟨c - a, hca_S₃, sub_add_cancel c a⟩ hac_ne
    have hline_a'c' : line a' c' = (fun s : M => s + a') '' (S₃ : Set M) :=
      ofLineFamily_line_eq (andreLines 𝒮) hax.1 hax.2 ⟨S₃, hS₃, a', rfl⟩
        ⟨0, S₃.zero_mem, zero_add a'⟩
        ⟨c' - a', h_eq3 ▸ hca_S₃, sub_add_cancel c' a'⟩ ha'c'_ne
    have hS₃_ne_SA : SA ≠ S₃ := by
      intro h; subst h
      have hC_eq : (fun s : M => s + xC) '' (SA : Set M) =
          (fun s : M => s + xA) '' (SA : Set M) := by
        rw [hcoset_eq SA c xC hcC, hcoset_eq SA a xA haA]
        ext w; constructor
        · rintro ⟨s, hs, rfl⟩
          exact ⟨s + (c - a), SA.add_mem hs hca_S₃, by dsimp only; abel⟩
        · rintro ⟨s, hs, rfl⟩
          exact ⟨s - (c - a), SA.sub_mem hs hca_S₃, by dsimp only; abel⟩
      exact not_mem_of_inter_eq_empty hAC haA (hC_eq ▸ haA)
    ext w
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hw1 hw2
    rw [hline_ac] at hw1; rw [hline_a'c'] at hw2
    obtain ⟨s₁, hs₁, rfl⟩ := hw1
    obtain ⟨s₂, hs₂, hw_eq⟩ := hw2
    have ha'a_S₃ : a' - a ∈ S₃ := by
      have : a' - a = s₁ - s₂ := by rw [← sub_eq_zero]; calc
        a' - a - (s₁ - s₂) = (s₂ + a') - (s₁ + a) := by abel
        _ = 0 := sub_eq_zero.mpr hw_eq
      rw [this]; exact S₃.sub_mem hs₁ hs₂
    have ha'a_zero : a' - a = 0 := by
      have hmem : a' - a ∈ SA ⊓ S₃ := ⟨ha'a, ha'a_S₃⟩
      rwa [h𝒮.1.2 SA hSA S₃ hS₃ hS₃_ne_SA, Submodule.mem_bot] at hmem
    have ha'a_eq : a' = a := sub_eq_zero.mp ha'a_zero
    exact not_mem_of_inter_eq_empty hab_disj (refl_left a b) (ha'a_eq ▸ refl_left a' b')
  refine ⟨hTh, hplay_plane.1, hplay_plane.2, ?_⟩
  ext L
  constructor
  · rintro ⟨hL, h0L⟩
    obtain ⟨S, hS, x, rfl⟩ := (hline_iff L).mp hL
    refine ⟨S, hS, ?_⟩
    rw [hcoset_eq S 0 x h0L]
    ext w; simp
  · rintro ⟨S, hS, rfl⟩
    exact ⟨(hline_iff _).mpr ⟨S, hS, 0, by ext w; simp⟩, S.zero_mem⟩

end AndreInverse

end Liner
