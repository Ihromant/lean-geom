import LeanGeom.Liner.Axioms.Proclus
import LeanGeom.Liner.Modularity.Partitions
import LeanGeom.Liner.Parallelity.Parallel

/-!
# Para-Playfair Liners (Chapter 7, §7.1)

This file defines para-Playfair liners (Definition 7.1.1) and establishes their basic
properties:
- Every Playfair liner is para-Playfair and every para-Playfair liner is Proclus
  (Proposition 7.1.2).
- Invariance of the para-Playfair property under liner isomorphisms.
- Existence of a parallel line through an external point to a pair of disjoint coplanar
  lines in a weakly modular liner (Claim 7.1.4).
- Every proaffine regular liner of rank `≠ 3` is para-Playfair (Theorem 7.1.3).

Example 7.1.5 (a countable ω-long Proclus plane that is not para-Playfair) is a concrete
model construction and belongs in `LeanGeom/Examples/`.
-/

universe u

namespace Liner

open scoped Cardinal

variable {X : Type u} [Liner X]

/-- **Definition 7.1.1.** A liner `X` is *para-Playfair* if for every plane `P ⊆ X`,
disjoint lines `L, L' ⊆ P`, and point `x ∈ P \ L`, there exists a unique line `Λ`
such that `x ∈ Λ ⊆ P \ L`. -/
def IsParaPlayfair (X : Type u) [Liner X] : Prop :=
  ∀ P L L' : Set X, IsPlane P → IsLine L → IsLine L' → L ⊆ P → L' ⊆ P →
    Disjoint L L' → ∀ x ∈ P \ L, ∃! Λ : Set X, Λ ∈ parallelLines P L x

/-- **Proposition 7.1.2 (1).** Every Playfair liner is para-Playfair. -/
theorem isParaPlayfair_of_isPlayfair (hPlay : IsPlayfair X) : IsParaPlayfair X := by
  intro P L _ hP hL _ hLP _ _ x hx
  exact hPlay P L hP hL hLP x hx

/-- **Proposition 7.1.2 (2).** Every para-Playfair liner is Proclus. -/
theorem isProclus_of_isParaPlayfair (hPP : IsParaPlayfair X) : IsProclus X := by
  intro P L hP hL hLP x hx Λ₁ hΛ₁ Λ₂ hΛ₂
  have hΛ₁_sub : Λ₁ ⊆ P := fun y hy => (hΛ₁.2.2 hy).1
  have hdisj : Disjoint L Λ₁ :=
    Set.disjoint_left.mpr fun y hyL hyΛ₁ => (hΛ₁.2.2 hyΛ₁).2 hyL
  obtain ⟨Λ, _, huniq⟩ := hPP P L Λ₁ hP hL hΛ₁.1 hLP hΛ₁_sub hdisj x hx
  exact (huniq Λ₁ hΛ₁).trans (huniq Λ₂ hΛ₂).symm

/-- Forward transfer of `IsParaPlayfair` along a liner isomorphism. -/
private theorem isParaPlayfair_of_equiv {Y : Type u} [Liner Y] (e : LinerEquiv X Y)
    (hX : IsParaPlayfair X) : IsParaPlayfair Y := by
  intro P L L' hP hL hL' hLP hL'P hdisj x hx
  have hP₀ : IsPlane (e.symm '' P) := (e.symm.isPlane_image_iff P).mpr hP
  have hL₀ : IsLine (e.symm '' L) := (e.symm.isLine_image_iff L).mpr hL
  have hL₀' : IsLine (e.symm '' L') := (e.symm.isLine_image_iff L').mpr hL'
  have hdisj₀ : Disjoint (e.symm '' L) (e.symm '' L') :=
    Set.disjoint_image_of_injective e.symm.injective hdisj
  have hx₀ : e.symm x ∈ (e.symm '' P) \ (e.symm '' L) := by
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro ⟨y, hyL, hy⟩
    exact hx.2 (e.symm.injective hy ▸ hyL)
  obtain ⟨Λ₀, hΛ₀, huniq⟩ := hX (e.symm '' P) (e.symm '' L) (e.symm '' L')
    hP₀ hL₀ hL₀' (Set.image_mono hLP) (Set.image_mono hL'P) hdisj₀ (e.symm x) hx₀
  refine ⟨e '' Λ₀, ?_, ?_⟩
  · refine ⟨(e.isLine_image_iff Λ₀).mpr hΛ₀.1, ⟨e.symm x, hΛ₀.2.1, e.apply_symm_apply x⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy' := hΛ₀.2.2 hy
    refine ⟨?_, ?_⟩
    · obtain ⟨p, hpP, hpy⟩ := hy'.1
      have : p = e y := by rw [← hpy, e.apply_symm_apply]
      exact this ▸ hpP
    · intro hmem
      exact hy'.2 ⟨e y, hmem, e.injective (e.apply_symm_apply (e y))⟩
  · intro Λ hΛ
    have hΛ' : e.symm '' Λ ∈ parallelLines (e.symm '' P) (e.symm '' L) (e.symm x) := by
      refine ⟨(e.symm.isLine_image_iff Λ).mpr hΛ.1, ⟨x, hΛ.2.1, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have hy' := hΛ.2.2 hy
      refine ⟨⟨y, hy'.1, rfl⟩, ?_⟩
      rintro ⟨z, hzL, hzy⟩
      exact hy'.2 (e.symm.injective hzy ▸ hzL)
    have heq : e.symm '' Λ = Λ₀ := huniq (e.symm '' Λ) hΛ'
    rw [← heq]
    ext y
    constructor
    · intro hy
      exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, hzy⟩
      have : z = y := by rw [← hzy, e.apply_symm_apply]
      exact this ▸ hz

/-- Invariance of `IsParaPlayfair` under liner isomorphisms. -/
theorem LinerEquiv.isParaPlayfair_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :
    IsParaPlayfair X ↔ IsParaPlayfair Y :=
  ⟨isParaPlayfair_of_equiv e, isParaPlayfair_of_equiv e.symm⟩

/-- **Claim 7.1.4.** In a weakly modular liner (in particular, any regular liner),
for any disjoint coplanar lines `L, L'` and point `x ∉ flatHull (L ∪ L')`,
there exists a line `Λ` through `x` parallel to `L`. -/
theorem exists_parallel_line_of_disjoint_coplanar_not_mem (hWM : IsWeaklyModular X)
    {L L' : Set X} (hL : IsLine L) (hL' : IsLine L') (hdisj : Disjoint L L')
    (hcop : rank (L ∪ L') ≤ 3) {x : X} (hx : x ∉ flatHull (L ∪ L')) :
    ∃ Λ : Set X, IsLine Λ ∧ x ∈ Λ ∧ IsParallel Λ L := by
  have hRk : IsRanked X := by
    have hiff : IsWeaklyModular X ↔ (IsRanked X ∧ IsWeaklyRegular X) :=
      (weaklyModular_char_tfae (X := X)).out 1 3
    exact (hiff.mp hWM).1
  set P₀ := flatHull (L ∪ L')
  have hP₀ : IsPlane P₀ := by
    refine ⟨isFlat_flatHull _, le_antisymm (by rw [rank_flatHull]; exact hcop) ?_⟩
    obtain ⟨y, hyL', _, _, _⟩ := hL'.exists_two_ne
    have hyL : y ∉ L := Set.disjoint_right.mp hdisj hyL'
    have hPy : IsPlane (flatHull (insert y L)) := isPlane_flatHull_insert hL hyL
    have hsub : insert y L ⊆ L ∪ L' := Set.insert_subset (Or.inr hyL') Set.subset_union_left
    calc (3 : Cardinal.{u}) = rank (flatHull (insert y L)) := hPy.2.symm
      _ = rank (insert y L) := rank_flatHull _
      _ ≤ rank (L ∪ L') := rank_mono hsub
      _ = rank P₀ := (rank_flatHull _).symm
  have hxL : x ∉ L := fun h => hx (subset_flatHull _ (Or.inl h))
  have hxL' : x ∉ L' := fun h => hx (subset_flatHull _ (Or.inr h))
  set P₁ := flatHull (insert x L)
  set P₂ := flatHull (insert x L')
  have hP₁ : IsPlane P₁ := isPlane_flatHull_insert hL hxL
  have hP₂ : IsPlane P₂ := isPlane_flatHull_insert hL' hxL'
  have hL'P₀ : L' ⊆ P₀ := Set.Subset.trans Set.subset_union_right (subset_flatHull _)
  have hP₂P₀ : P₂ ∩ P₀ = L' := flatHull_insert_inter_plane_eq_line hRk hP₀ hL' hL'P₀ hx
  have hxΛ : x ∈ P₁ ∩ P₂ :=
    ⟨subset_flatHull _ (Set.mem_insert x L), subset_flatHull _ (Set.mem_insert x L')⟩
  have hΛ_flat : IsFlat (P₁ ∩ P₂) := fun a ha b hb z hz =>
    ⟨hP₁.1 a ha.1 b hb.1 hz, hP₂.1 a ha.2 b hb.2 hz⟩
  have h31 : (3 : Cardinal.{u}) + 1 = 4 := by
    change ((3 : ℕ) : Cardinal.{u}) + ((1 : ℕ) : Cardinal.{u}) = ((4 : ℕ) : Cardinal.{u})
    exact_mod_cast (rfl : 3 + 1 = 4)
  have h33 : (3 : Cardinal.{u}) + 3 = 4 + 2 := by
    change ((3 : ℕ) : Cardinal.{u}) + ((3 : ℕ) : Cardinal.{u}) =
      ((4 : ℕ) : Cardinal.{u}) + ((2 : ℕ) : Cardinal.{u})
    exact_mod_cast (rfl : 3 + 3 = 4 + 2)
  have hP12_le : rank (P₁ ∪ P₂) ≤ 4 := by
    have hsub : P₁ ∪ P₂ ⊆ flatHull (insert x P₀) := by
      refine Set.union_subset ?_ ?_
      · exact flatHull_mono (Set.insert_subset_insert
          (Set.Subset.trans Set.subset_union_left (subset_flatHull _)))
      · exact flatHull_mono (Set.insert_subset_insert hL'P₀)
    have hrel : relRank P₀ (insert x P₀) ≤ 1 := by
      calc relRank P₀ (insert x P₀)
          ≤ #({x} : Set X) := relRank_le_mk_of_subset (by
            intro z hz
            apply subset_flatHull
            rcases hz with rfl | hz
            · exact Or.inr rfl
            · exact Or.inl hz)
        _ = 1 := Cardinal.mk_singleton x
    calc rank (P₁ ∪ P₂)
        ≤ rank (flatHull (insert x P₀)) := rank_mono hsub
      _ = rank (insert x P₀) := rank_flatHull _
      _ ≤ rank P₀ + relRank P₀ (insert x P₀) := rank_le_add_relRank P₀ (insert x P₀)
      _ ≤ 3 + 1 := add_le_add (le_of_eq hP₀.2) hrel
      _ = 4 := h31
  have hP12_ge : 4 ≤ rank (P₁ ∪ P₂) := by
    have hP₀_sub : P₀ ⊆ flatHull (P₁ ∪ P₂) := by
      refine flatHull_minimal (isFlat_flatHull _) ?_
      refine Set.union_subset ?_ ?_
      · exact Set.Subset.trans
          (Set.Subset.trans (Set.subset_insert x L) (subset_flatHull _))
          (Set.Subset.trans Set.subset_union_left (subset_flatHull _))
      · exact Set.Subset.trans
          (Set.Subset.trans (Set.subset_insert x L') (subset_flatHull _))
          (Set.Subset.trans Set.subset_union_right (subset_flatHull _))
    have hlt : 3 < rank (P₁ ∪ P₂) := by
      by_contra hle
      push Not at hle
      have h3le : 3 ≤ rank (flatHull (P₁ ∪ P₂)) := hP₀.2 ▸ rank_mono hP₀_sub
      have heq : rank P₀ = rank (flatHull (P₁ ∪ P₂)) := by
        rw [hP₀.2, rank_flatHull]
        rw [rank_flatHull] at h3le
        exact (le_antisymm hle h3le).symm
      have h3fin : rank P₀ < ℵ₀ := by rw [hP₀.2]; simp
      have hP₀_eq := hRk P₀ (flatHull (P₁ ∪ P₂)) hP₀.1 (isFlat_flatHull _) hP₀_sub heq h3fin
      have hx_mem : x ∈ flatHull (P₁ ∪ P₂) :=
        subset_flatHull _ (Or.inl (subset_flatHull _ (Set.mem_insert x L)))
      exact hx (hP₀_eq ▸ hx_mem)
    have h3fin : (3 : Cardinal.{u}) < ℵ₀ := by simp
    exact h31 ▸ cardinal_add_one_le_of_lt h3fin hlt
  have hP12_rk : rank (P₁ ∪ P₂) = 4 := le_antisymm hP12_le hP12_ge
  have hmod : rank (P₁ ∪ P₂) + rank (P₁ ∩ P₂) = rank P₁ + rank P₂ :=
    hWM P₁ P₂ hP₁.1 hP₂.1 ⟨x, hxΛ⟩
  have hΛ_rk : rank (P₁ ∩ P₂) = 2 := by
    rw [hP12_rk, hP₁.2, hP₂.2, h33] at hmod
    have h4fin : (4 : Cardinal.{u}) < ℵ₀ := by simp
    exact cardinal_add_left_cancel hmod (Or.inl h4fin)
  have hΛ_line : IsLine (P₁ ∩ P₂) := (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨hΛ_flat, hΛ_rk⟩
  have hΛ_disj : (P₁ ∩ P₂) ∩ L = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro ⟨_, hyP₂⟩ hyL
    have hyL' : y ∈ L' := hP₂P₀ ▸ ⟨hyP₂, subset_flatHull _ (Or.inl hyL)⟩
    exact Set.disjoint_left.mp hdisj hyL hyL'
  have hΛ_rk_le : rank ((P₁ ∩ P₂) ∪ L) ≤ 3 := by
    have hsub : (P₁ ∩ P₂) ∪ L ⊆ P₁ :=
      Set.union_subset Set.inter_subset_left
        (Set.Subset.trans (Set.subset_insert x L) (subset_flatHull _))
    exact hP₁.2 ▸ rank_mono hsub
  have hΛ_par : IsParallel (P₁ ∩ P₂) L :=
    (isParallel_lines_iff (hRk.isKRanked 3) hΛ_line hL).mpr ⟨hΛ_rk_le, Or.inr hΛ_disj⟩
  exact ⟨P₁ ∩ P₂, hΛ_line, hxΛ, hΛ_par⟩

/-- **Theorem 7.1.3.** Every proaffine regular liner `X` of rank `≠ 3` is para-Playfair. -/
theorem isParaPlayfair_of_isProaffine_of_isRegular_of_rank_ne_three (hPA : IsProaffine X)
    (hReg : IsRegular X) (hrk : rank (Set.univ : Set X) ≠ 3) : IsParaPlayfair X := by
  have hProreg : IsProregular X := (isProregular_and_isWeaklyRegular_of_isRegular hReg).1
  have hWR : IsWeaklyRegular X := (isProregular_and_isWeaklyRegular_of_isRegular hReg).2
  have hRk : IsRanked X := (isRanked_and_hasExchange_of_isProregular hProreg).1
  have h3rk : IsKRanked X 3 := hRk.isKRanked 3
  have hWM : IsWeaklyModular X := fun _ _ hA hB hAB =>
    isModularPair_of_isWeaklyRegular_of_isRanked hWR hRk hA hB hAB
  have hProclus : IsProclus X := by
    have hiff : (IsProaffine X ∧ IsKProregular X 3) ↔ IsProclus X :=
      (proclus_tfae (X := X)).out 2 1
    exact hiff.mp ⟨hPA, isKProregular_of_isKRegular (isRegular_iff_forall_isKRegular.mp hReg 3)⟩
  intro P L L' hP hL hL' hLP hL'P hdisj x hx
  have hy_ex : ∃ y : X, y ∉ P := by
    by_contra h
    push Not at h
    have hPu : P = Set.univ := Set.eq_univ_iff_forall.mpr h
    exact hrk (hPu ▸ hP.2)
  obtain ⟨y, hyP⟩ := hy_ex
  have hcop : rank (L ∪ L') ≤ 3 := hP.2 ▸ rank_mono (Set.union_subset hLP hL'P)
  have hy_not_hull : y ∉ flatHull (L ∪ L') :=
    fun hy => hyP (flatHull_minimal hP.1 (Set.union_subset hLP hL'P) hy)
  obtain ⟨Ly, hLy_line, hyLy, hLy_par⟩ :=
    exists_parallel_line_of_disjoint_coplanar_not_mem hWM hL hL' hdisj hcop hy_not_hull
  have hdisj_L_Ly : Disjoint L Ly := by
    refine Set.disjoint_left.mpr fun z hzL hzLy => ?_
    have heq : Ly = L := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLy_line)
      (isFlat_of_isLine hL) ⟨z, hzLy, hzL⟩).mp hLy_par
    exact hyP (hLP (heq ▸ hyLy))
  have hcop_L_Ly : rank (L ∪ Ly) ≤ 3 := by
    rw [Set.union_comm]
    exact ((isParallel_lines_iff h3rk hLy_line hL).mp hLy_par).1
  have hLy_hull : flatHull (L ∪ Ly) = flatHull (insert y L) := by
    apply le_antisymm
    · refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset ?_ (hLy_par.1 y hyLy))
      exact Set.Subset.trans (Set.subset_insert y L) (subset_flatHull _)
    · exact flatHull_mono (Set.insert_subset (Or.inr hyLy) Set.subset_union_left)
  have hx_not_hull : x ∉ flatHull (L ∪ Ly) := by
    rw [hLy_hull]
    intro hx_in
    have hP_inter : flatHull (insert y L) ∩ P = L :=
      flatHull_insert_inter_plane_eq_line hRk hP hL hLP hyP
    exact hx.2 (hP_inter ▸ ⟨hx_in, hx.1⟩)
  obtain ⟨Lx, hLx_line, hxLx, hLx_par⟩ :=
    exists_parallel_line_of_disjoint_coplanar_not_mem hWM hL hLy_line hdisj_L_Ly hcop_L_Ly
      hx_not_hull
  have hLx_mem : Lx ∈ parallelLines P L x := by
    refine ⟨hLx_line, hxLx, ?_⟩
    intro z hz
    refine ⟨?_, ?_⟩
    · have hsub : Lx ⊆ flatHull (insert x L) := hLx_par.1 x hxLx
      exact flatHull_minimal hP.1 (Set.insert_subset hx.1 hLP) (hsub hz)
    · intro hzL
      have heq : Lx = L := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLx_line)
        (isFlat_of_isLine hL) ⟨z, hz, hzL⟩).mp hLx_par
      exact hx.2 (heq ▸ hxLx)
  exact ⟨Lx, hLx_mem, fun Λ hΛ => hProclus P L hP hL hLP x hx hΛ hLx_mem⟩

end Liner
