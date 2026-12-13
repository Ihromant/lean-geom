import Mathlib.Data.List.TFAE
import LeanGeom.Liner.Modularity.Submodularity
import LeanGeom.Liner.Axioms.Balanced
import LeanGeom.Liner.Axioms.Projective
import LeanGeom.Liner.Playfair.Regularity

/-!
# Modular and Weakly Modular Liners (Chapter 5, §5.3–5.5)

This file formalizes:
- §5.3: Definition 5.3.1 (`IsModular`, `IsWeaklyModular`), Theorem 5.3.2 (`modular_tfae`,
  `weaklyModular_tfae`), and Exercise 5.3.3 (isomorphism invariance).
- §5.4: Theorem 5.4.1 (`weaklyModular_char_tfae`), Corollary 5.4.2 (`playfair_weaklyModular_tfae`),
  and Corollary 5.4.3 (`isBalanced_iff_isKBalanced_two_and_three_of_isWeaklyModular`).
- §5.5: Theorem 5.5.1 (`modular_char_tfae`).
-/

universe u

namespace Liner

open Cardinal

variable {X : Type u} [Liner X]

/-! ### §5.3. Modular and weakly modular liners -/

/-- **Definition 5.3.1 (1)**: A liner `X` is *modular* if every pair of flats in `X` is modular. -/
def IsModular (X : Type u) [Liner X] : Prop :=
  ∀ A B : Set X, IsFlat A → IsFlat B → IsModularPair A B

/-- **Definition 5.3.1 (2)**: A liner `X` is *weakly modular* if every pair of intersecting flats
in `X` is modular. -/
def IsWeaklyModular (X : Type u) [Liner X] : Prop :=
  ∀ A B : Set X, IsFlat A → IsFlat B → (A ∩ B).Nonempty → IsModularPair A B

lemma isWeaklyModular_of_isModular (h : IsModular X) : IsWeaklyModular X :=
  fun A B hA hB _ => h A B hA hB

private lemma isFlat_inter {A B : Set X} (hA : IsFlat A) (hB : IsFlat B) : IsFlat (A ∩ B) :=
  fun x hx y hy _ hz => ⟨hA x hx.1 y hy.1 hz, hB x hx.2 y hy.2 hz⟩

private lemma modular_flatHull_inter_of_lt_aleph0 (hR : IsRanked X)
    {A B C : Set X} (hA : IsFlat A) (hCA : C ⊆ A) (hfin : rank (A ∪ B) < ℵ₀)
    (hModAB : IsModularPair A B)
    (hModA : IsModularPair A (flatHull (B ∪ ((A ∩ B) ∪ C))))
    (hModB : IsModularPair B (flatHull ((A ∩ B) ∪ C))) :
    A ∩ flatHull (B ∪ C) = flatHull ((A ∩ B) ∪ C) := by
  let C' : Set X := (A ∩ B) ∪ C
  have hC'A : C' ⊆ A := Set.union_subset Set.inter_subset_left hCA
  have hBC'_eq : flatHull (B ∪ C') = flatHull (B ∪ C) := by
    apply le_antisymm
    · refine flatHull_minimal (isFlat_flatHull _) ?_
      rintro x (hxB | ⟨_, hxB⟩ | hxC)
      · exact subset_flatHull _ (Or.inl hxB)
      · exact subset_flatHull _ (Or.inl hxB)
      · exact subset_flatHull _ (Or.inr hxC)
    · exact flatHull_mono (Set.union_subset_union_right _ Set.subset_union_right)
  rw [← hBC'_eq]
  have hsub : flatHull C' ⊆ A ∩ flatHull (B ∪ C') :=
    flatHull_minimal (isFlat_inter hA (isFlat_flatHull _))
      (fun x hx => ⟨hC'A hx, subset_flatHull _ (Or.inr hx)⟩)
  have hle_fin : ∀ {S : Set X}, S ⊆ flatHull (A ∪ B) → rank S < ℵ₀ := fun {S} hS =>
    lt_of_le_of_lt ((rank_mono hS).trans_eq (rank_flatHull _)) hfin
  have hAB_eq : rank (A ∪ flatHull (B ∪ C')) = rank (A ∪ B) := by
    rw [← rank_flatHull (A ∪ flatHull (B ∪ C')), ← rank_flatHull (A ∪ B)]
    congr 1
    apply le_antisymm
    · refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset ?_ ?_)
      · exact (subset_flatHull _).trans (flatHull_mono Set.subset_union_left)
      · refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset ?_ ?_)
        · exact (subset_flatHull _).trans (flatHull_mono Set.subset_union_right)
        · exact hC'A.trans (Set.subset_union_left.trans (subset_flatHull _))
    · exact flatHull_mono (Set.union_subset_union_right _
        (Set.subset_union_left.trans (subset_flatHull _)))
  have hBC'_rk : rank (B ∪ flatHull C') = rank (flatHull (B ∪ C')) := by
    rw [← rank_flatHull (B ∪ flatHull C'), flatHull_union_flatHull_right]
  have hAB_le_BC' : rank (A ∩ B) ≤ rank (B ∩ flatHull C') :=
    rank_mono (fun x hx => ⟨hx.2, subset_flatHull _ (Or.inl hx)⟩)
  have hrk_le : rank (A ∩ flatHull (B ∪ C')) ≤ rank (flatHull C') := by
    obtain ⟨nAB, hnAB⟩ := Cardinal.lt_aleph0.mp hfin
    obtain ⟨nA, hnA⟩ := Cardinal.lt_aleph0.mp
      (hle_fin (Set.subset_union_left.trans (subset_flatHull _)))
    obtain ⟨nB, hnB⟩ := Cardinal.lt_aleph0.mp
      (hle_fin (Set.subset_union_right.trans (subset_flatHull _)))
    obtain ⟨nI, hnI⟩ := Cardinal.lt_aleph0.mp
      (hle_fin (S := A ∩ B)
        ((Set.inter_subset_left.trans Set.subset_union_left).trans (subset_flatHull _)))
    obtain ⟨nC', hnC'⟩ := Cardinal.lt_aleph0.mp
      (hle_fin (flatHull_mono (hC'A.trans Set.subset_union_left)))
    obtain ⟨nBC', hnBC'⟩ := Cardinal.lt_aleph0.mp
      (hle_fin (flatHull_mono (Set.union_subset Set.subset_union_right
        (hC'A.trans Set.subset_union_left))))
    obtain ⟨nL, hnL⟩ := Cardinal.lt_aleph0.mp
      (hle_fin (S := A ∩ flatHull (B ∪ C'))
        ((Set.inter_subset_left.trans Set.subset_union_left).trans (subset_flatHull _)))
    obtain ⟨nM, hnM⟩ := Cardinal.lt_aleph0.mp
      (hle_fin (S := B ∩ flatHull C')
        ((Set.inter_subset_left.trans Set.subset_union_right).trans (subset_flatHull _)))
    unfold IsModularPair at hModAB hModA hModB
    rw [hAB_eq] at hModA
    rw [hBC'_rk] at hModB
    rw [hnL, hnC']
    norm_cast
    rw [hnAB, hnI, hnA, hnB] at hModAB
    rw [hnAB, hnL, hnA, hnBC'] at hModA
    rw [hnBC', hnM, hnB, hnC'] at hModB
    rw [hnI, hnM] at hAB_le_BC'
    norm_cast at hModAB hModA hModB hAB_le_BC'
    omega
  have hrk_eq : rank (flatHull C') = rank (A ∩ flatHull (B ∪ C')) :=
    le_antisymm (rank_mono hsub) hrk_le
  have hC'_fin : rank (flatHull C') < ℵ₀ :=
    hle_fin (flatHull_mono (hC'A.trans Set.subset_union_left))
  exact (hR (flatHull C') (A ∩ flatHull (B ∪ C')) (isFlat_flatHull _)
    (isFlat_inter hA (isFlat_flatHull _)) hsub hrk_eq hC'_fin).symm

/-- **Theorem 5.3.2 (modular)**: Characterizations of modular ranked liners. -/
theorem modular_tfae (hR : IsRanked X) :
    List.TFAE [
      IsModular X,
      ∀ A B C : Set X, IsFlat A → IsFlat B → C ⊆ A →
        A ∩ flatHull (B ∪ C) = flatHull ((A ∩ B) ∪ C),
      ∀ A B C : Set X, IsFlat A → IsFlat B → C ⊆ A → rank (A ∪ B) < ℵ₀ →
        A ∩ flatHull (B ∪ C) = flatHull ((A ∩ B) ∪ C)
    ] := by
  classical
  tfae_have 1 → 3 := fun hMod A B C hA hB hCA hfin =>
    modular_flatHull_inter_of_lt_aleph0 hR hA hCA hfin
      (hMod A B hA hB) (hMod A _ hA (isFlat_flatHull _)) (hMod B _ hB (isFlat_flatHull _))
  tfae_have 3 → 2 := by
    intro h3 A B C hA hB hCA
    apply le_antisymm
    · intro a ⟨haA, haBC⟩
      obtain ⟨G, hGsub, haG⟩ := mem_flatHull_iff_exists_finset.mp haBC
      let F : Finset X := G.filter (· ∈ B)
      let C' : Finset X := G.filter (· ∈ C)
      have hFB : (F : Set X) ⊆ B := fun x hx => (Finset.mem_filter.mp hx).2
      have hC'C : (C' : Set X) ⊆ C := fun x hx => (Finset.mem_filter.mp hx).2
      have hG_sub : (G : Set X) ⊆ (F : Set X) ∪ (C' : Set X) := by
        intro x hx
        rcases hGsub hx with hxB | hxC
        · exact Or.inl (Finset.mem_filter.mpr ⟨hx, hxB⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hx, hxC⟩)
      let A' : Set X := flatHull ({a} ∪ (C' : Set X) ∪ (A ∩ (F : Set X)))
      let B' : Set X := flatHull (F : Set X)
      have hA'A : A' ⊆ A := flatHull_minimal hA
        (Set.union_subset (Set.union_subset (Set.singleton_subset_iff.mpr haA) (hC'C.trans hCA))
          Set.inter_subset_left)
      have hB'B : B' ⊆ B := flatHull_minimal hB hFB
      have hC'A' : (C' : Set X) ⊆ A' :=
        (Set.subset_union_right.trans Set.subset_union_left).trans (subset_flatHull _)
      have hfin : rank (A' ∪ B') < ℵ₀ := by
        have hsub : A' ∪ B' ⊆ flatHull ((insert a (C' ∪ F) : Finset X) : Set X) := by
          refine Set.union_subset (flatHull_minimal (isFlat_flatHull _) ?_)
            (flatHull_mono (by intro x hx; simp [hx]))
          rintro x ((rfl | hxC') | ⟨_, hxF⟩)
          · exact subset_flatHull _ (by simp)
          · exact subset_flatHull _ (by simp [hxC'])
          · exact subset_flatHull _ (by simp [hxF])
        exact lt_of_le_of_lt (rank_le_mk_of_subset_flatHull hsub)
          (Cardinal.lt_aleph0_of_finite _)
      have ha_in : a ∈ A' ∩ flatHull (B' ∪ (C' : Set X)) := by
        refine ⟨subset_flatHull _ (Or.inl (Or.inl rfl)), ?_⟩
        exact flatHull_mono
          (hG_sub.trans (Set.union_subset_union_left _ (subset_flatHull _))) haG
      rw [h3 A' B' (C' : Set X) (isFlat_flatHull _) (isFlat_flatHull _) hC'A' hfin] at ha_in
      exact flatHull_mono (Set.union_subset_union (Set.inter_subset_inter hA'A hB'B) hC'C) ha_in
    · refine flatHull_minimal (isFlat_inter hA (isFlat_flatHull _)) ?_
      rintro x (⟨hxA, hxB⟩ | hxC)
      · exact ⟨hxA, subset_flatHull _ (Or.inl hxB)⟩
      · exact ⟨hCA hxC, subset_flatHull _ (Or.inr hxC)⟩
  tfae_have 2 → 1 := by
    intro h2 A B hA hB
    refine isModularPair_of_flatHull_inter hR (fun C hCA => h2 A B C hA hB hCA) ?_
    intro D hDB
    have h := h2 B A D hB hA hDB
    rwa [Set.inter_comm B, Set.union_comm A D, Set.inter_comm B A, Set.union_comm (A ∩ B) D] at h
  tfae_finish

/-- **Theorem 5.3.2 (weakly modular)**: Characterizations of weakly modular ranked liners. -/
theorem weaklyModular_tfae (hR : IsRanked X) :
    List.TFAE [
      IsWeaklyModular X,
      ∀ A B C : Set X, IsFlat A → IsFlat B → (A ∩ B).Nonempty → C ⊆ A →
        A ∩ flatHull (B ∪ C) = flatHull ((A ∩ B) ∪ C),
      ∀ A B C : Set X, IsFlat A → IsFlat B → (A ∩ B).Nonempty → C ⊆ A → rank (A ∪ B) < ℵ₀ →
        A ∩ flatHull (B ∪ C) = flatHull ((A ∩ B) ∪ C)
    ] := by
  classical
  tfae_have 1 → 3 := by
    intro hWM A B C hA hB hAB hCA hfin
    obtain ⟨o, hoA, hoB⟩ := hAB
    refine modular_flatHull_inter_of_lt_aleph0 hR hA hCA hfin
      (hWM A B hA hB ⟨o, hoA, hoB⟩)
      (hWM A _ hA (isFlat_flatHull _) ⟨o, hoA, subset_flatHull _ (Or.inl hoB)⟩)
      (hWM B _ hB (isFlat_flatHull _) ⟨o, hoB, subset_flatHull _ (Or.inl ⟨hoA, hoB⟩)⟩)
  tfae_have 3 → 2 := by
    intro h3 A B C hA hB hAB hCA
    obtain ⟨o, hoA, hoB⟩ := hAB
    apply le_antisymm
    · intro a ⟨haA, haBC⟩
      obtain ⟨G, hGsub, haG⟩ := mem_flatHull_iff_exists_finset.mp haBC
      let F : Finset X := insert o (G.filter (· ∈ B))
      let C' : Finset X := G.filter (· ∈ C)
      have hFB : (F : Set X) ⊆ B := by
        intro x hx
        simp only [F, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
          Finset.mem_filter] at hx
        rcases hx with rfl | ⟨_, hxB⟩
        · exact hoB
        · exact hxB
      have hC'C : (C' : Set X) ⊆ C := fun x hx => (Finset.mem_filter.mp hx).2
      have hG_sub : (G : Set X) ⊆ (F : Set X) ∪ (C' : Set X) := by
        intro x hx
        rcases hGsub hx with hxB | hxC
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨hx, hxB⟩)))
        · exact Or.inr (Finset.mem_filter.mpr ⟨hx, hxC⟩)
      let A' : Set X := flatHull ({a} ∪ (C' : Set X) ∪ (A ∩ (F : Set X)))
      let B' : Set X := flatHull (F : Set X)
      have hA'A : A' ⊆ A := flatHull_minimal hA
        (Set.union_subset (Set.union_subset (Set.singleton_subset_iff.mpr haA) (hC'C.trans hCA))
          Set.inter_subset_left)
      have hB'B : B' ⊆ B := flatHull_minimal hB hFB
      have hC'A' : (C' : Set X) ⊆ A' :=
        (Set.subset_union_right.trans Set.subset_union_left).trans (subset_flatHull _)
      have hA'B'_ne : (A' ∩ B').Nonempty :=
        ⟨o, subset_flatHull _ (Or.inr ⟨hoA, Finset.mem_coe.mpr (Finset.mem_insert_self o _)⟩),
          subset_flatHull _ (Finset.mem_coe.mpr (Finset.mem_insert_self o _))⟩
      have hfin : rank (A' ∪ B') < ℵ₀ := by
        have hsub : A' ∪ B' ⊆ flatHull ((insert a (C' ∪ F) : Finset X) : Set X) := by
          refine Set.union_subset (flatHull_minimal (isFlat_flatHull _) ?_)
            (flatHull_mono (by intro x hx; simp [hx]))
          rintro x ((rfl | hxC') | ⟨_, hxF⟩)
          · exact subset_flatHull _ (by simp)
          · exact subset_flatHull _ (by simp [hxC'])
          · exact subset_flatHull _ (by simp [hxF])
        exact lt_of_le_of_lt (rank_le_mk_of_subset_flatHull hsub)
          (Cardinal.lt_aleph0_of_finite _)
      have ha_in : a ∈ A' ∩ flatHull (B' ∪ (C' : Set X)) := by
        refine ⟨subset_flatHull _ (Or.inl (Or.inl rfl)), ?_⟩
        exact flatHull_mono
          (hG_sub.trans (Set.union_subset_union_left _ (subset_flatHull _))) haG
      rw [h3 A' B' (C' : Set X) (isFlat_flatHull _) (isFlat_flatHull _) hA'B'_ne hC'A' hfin]
        at ha_in
      exact flatHull_mono (Set.union_subset_union (Set.inter_subset_inter hA'A hB'B) hC'C) ha_in
    · refine flatHull_minimal (isFlat_inter hA (isFlat_flatHull _)) ?_
      rintro x (⟨hxA, hxB⟩ | hxC)
      · exact ⟨hxA, subset_flatHull _ (Or.inl hxB)⟩
      · exact ⟨hCA hxC, subset_flatHull _ (Or.inr hxC)⟩
  tfae_have 2 → 1 := by
    intro h2 A B hA hB hAB
    refine isModularPair_of_flatHull_inter hR (fun C hCA => h2 A B C hA hB hAB hCA) ?_
    intro D hDB
    have hBA : (B ∩ A).Nonempty := by rwa [Set.inter_comm]
    have h := h2 B A D hB hA hBA hDB
    rwa [Set.inter_comm B, Set.union_comm A D, Set.inter_comm B A, Set.union_comm (A ∩ B) D] at h
  tfae_finish

/-- **Exercise 5.3.3 (1)**: Modularity is invariant under liner isomorphisms. -/
theorem LinerEquiv.isModular_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :
    IsModular X ↔ IsModular Y := by
  have hfwd : ∀ {X₁ X₂ : Type u} [Liner X₁] [Liner X₂] (f : LinerEquiv X₁ X₂),
      IsModular X₁ → IsModular X₂ := by
    intro X₁ X₂ _ _ f hM A B hA hB
    have hA' : IsFlat (f.symm '' A) := (f.symm.isFlat_image_iff A).mpr hA
    have hB' : IsFlat (f.symm '' B) := (f.symm.isFlat_image_iff B).mpr hB
    have h := hM (f.symm '' A) (f.symm '' B) hA' hB'
    unfold IsModularPair at h ⊢
    rw [← Set.image_union, ← Set.image_inter f.symm.injective,
      f.symm.rank_image, f.symm.rank_image, f.symm.rank_image, f.symm.rank_image] at h
    exact h
  exact ⟨hfwd e, hfwd e.symm⟩

/-- **Exercise 5.3.3 (2)**: Weak modularity is invariant under liner isomorphisms. -/
theorem LinerEquiv.isWeaklyModular_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :
    IsWeaklyModular X ↔ IsWeaklyModular Y := by
  have hfwd : ∀ {X₁ X₂ : Type u} [Liner X₁] [Liner X₂] (f : LinerEquiv X₁ X₂),
      IsWeaklyModular X₁ → IsWeaklyModular X₂ := by
    intro X₁ X₂ _ _ f hWM A B hA hB hAB
    have hA' : IsFlat (f.symm '' A) := (f.symm.isFlat_image_iff A).mpr hA
    have hB' : IsFlat (f.symm '' B) := (f.symm.isFlat_image_iff B).mpr hB
    have hAB' : ((f.symm '' A) ∩ (f.symm '' B)).Nonempty := by
      rw [← Set.image_inter f.symm.injective]
      exact hAB.image f.symm
    have h := hWM (f.symm '' A) (f.symm '' B) hA' hB' hAB'
    unfold IsModularPair at h ⊢
    rw [← Set.image_union, ← Set.image_inter f.symm.injective,
      f.symm.rank_image, f.symm.rank_image, f.symm.rank_image, f.symm.rank_image] at h
    exact h
  exact ⟨hfwd e, hfwd e.symm⟩

/-! ### §5.4. Characterizing weakly modular liners -/

/-- **Theorem 5.4.1**: Characterizations of weakly modular liners. -/
theorem weaklyModular_char_tfae :
    List.TFAE [
      IsWeaklyModular X,
      IsRanked X ∧ ∀ P Q : Set X, IsPlane P → IsPlane Q → rank (P ∪ Q) = 4 →
        ∀ x : X, P ∩ Q ≠ {x},
      IsRanked X ∧ IsWeaklyRegular X
    ] := by
  tfae_have 1 → 2 := by
    intro hWM
    have hR : IsRanked X := by
      intro A B hA hB hAB hrk hfin
      by_cases hA0 : rank A = 0
      · have hAe : A = ∅ := by
          by_contra hne
          exact rank_ne_zero_of_nonempty (Set.nonempty_iff_ne_empty.mpr hne) hA0
        have hBe : B = ∅ := by
          by_contra hne
          exact rank_ne_zero_of_nonempty (Set.nonempty_iff_ne_empty.mpr hne) (hrk ▸ hA0)
        rw [hAe, hBe]
      · have hAne : A.Nonempty := by
          rw [Set.nonempty_iff_ne_empty]
          rintro rfl
          exact hA0 rank_empty
        obtain ⟨a, haA⟩ := hAne
        by_contra hne
        have hss : A ⊂ B := lt_of_le_of_ne hAB hne
        obtain ⟨b, hbB, hbA⟩ := Set.exists_of_ssubset hss
        have hab : a ≠ b := fun h => hbA (h ▸ haA)
        have hMod := hWM (line a b) A (isFlat_line a b) hA
          ⟨a, pair_subset_line a b (Or.inl rfl), haA⟩
        unfold IsModularPair at hMod
        have hinter : line a b ∩ A = {a} := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hx, hxA⟩
            by_contra hxa
            have hb_in : b ∈ line a x := mem_line_right_of_mem hx (Ne.symm hxa)
            exact hbA (hA a haA x hxA hb_in)
          · rintro rfl
            exact ⟨pair_subset_line x b (Or.inl rfl), haA⟩
        have hrk_line : rank (line a b) = 2 :=
          ((isLine_iff_isFlat_and_rank_eq_two (line a b)).mp ⟨a, b, hab, rfl⟩).2
        have hrk_inter : rank (line a b ∩ A) = 1 := by rw [hinter, rank_singleton]
        have hrk_union : rank (line a b ∪ A) ≤ rank A := by
          rw [hrk]
          exact rank_mono (Set.union_subset (hB a (hAB haA) b hbB) hAB)
        obtain ⟨nA, hnA⟩ := Cardinal.lt_aleph0.mp hfin
        obtain ⟨nU, hnU⟩ := Cardinal.lt_aleph0.mp (lt_of_le_of_lt hrk_union hfin)
        rw [hrk_inter, hrk_line, hnU, hnA] at hMod
        rw [hnU, hnA] at hrk_union
        norm_cast at hMod hrk_union
        omega
    refine ⟨hR, fun P Q hP hQ h4 x hx => ?_⟩
    have hMod := hWM P Q hP.1 hQ.1 ⟨x, hx.symm ▸ Set.mem_singleton x⟩
    unfold IsModularPair at hMod
    rw [h4, hx, rank_singleton, hP.2, hQ.2] at hMod
    norm_cast at hMod
  tfae_have 2 → 3 := by
    rintro ⟨hR, hNoSing⟩
    refine ⟨hR, fun A hA o hoA b hbA => ?_⟩
    let Λ : Set X := ⋃ x ∈ A, flatHull {o, b, x}
    have hΛ_sub : Λ ⊆ flatHull (insert b A) := by
      refine Set.iUnion₂_subset fun x hxA => flatHull_minimal (isFlat_flatHull _) ?_
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact subset_flatHull _ (Or.inr hoA)
      · exact subset_flatHull _ (Or.inl rfl)
      · exact subset_flatHull _ (Or.inr hxA)
    have hΛ_flat : IsFlat Λ := by
      intro p hp q hq r hr
      by_cases hrob : r ∈ line o b
      · refine Set.mem_iUnion₂.mpr ⟨o, hoA, ?_⟩
        rw [← flatHull_pair] at hrob
        exact flatHull_mono (by intro z hz; rcases hz with rfl | rfl <;> simp) hrob
      · have hob : o ≠ b := fun h => hbA (h ▸ hoA)
        have hP_rob : IsPlane (flatHull {o, b, r}) := by
          have h := isPlane_flatHull_insert (S := line o b) ⟨o, b, hob, rfl⟩ hrob
          have heq : flatHull (insert r (line o b)) = flatHull {o, b, r} := by
            rw [← flatHull_pair, flatHull_insert_flatHull]
            congr 1; ext z; simp [or_comm, or_left_comm]
          rwa [heq] at h
        obtain ⟨x, hxA, hpx⟩ := Set.mem_iUnion₂.mp hp
        obtain ⟨y, hyA, hqy⟩ := Set.mem_iUnion₂.mp hq
        by_cases hyx : y ∈ flatHull {o, b, x}
        · refine Set.mem_iUnion₂.mpr ⟨x, hxA, ?_⟩
          have hq_in : q ∈ flatHull {o, b, x} :=
            flatHull_minimal (isFlat_flatHull _)
              (Set.insert_subset (subset_flatHull _ (Or.inl rfl))
                (Set.insert_subset (subset_flatHull _ (Or.inr (Or.inl rfl)))
                  (Set.singleton_subset_iff.mpr hyx))) hqy
          exact isFlat_flatHull _ p hpx q hq_in hr
        · by_cases hxy : x ∈ flatHull {o, b, y}
          · refine Set.mem_iUnion₂.mpr ⟨y, hyA, ?_⟩
            have hp_in : p ∈ flatHull {o, b, y} :=
              flatHull_minimal (isFlat_flatHull _)
                (Set.insert_subset (subset_flatHull _ (Or.inl rfl))
                  (Set.insert_subset (subset_flatHull _ (Or.inr (Or.inl rfl)))
                    (Set.singleton_subset_iff.mpr hxy))) hpx
            exact isFlat_flatHull _ p hp_in q hqy hr
          · have hox : o ≠ x := fun h => hxy (subset_flatHull _ (Or.inl h.symm))
            have hy_ox : y ∉ line o x := fun hy => hyx (by
              rw [← flatHull_pair] at hy
              exact flatHull_mono (by intro z hz; rcases hz with rfl | rfl <;> simp) hy)
            have hP_xoy : IsPlane (flatHull {x, o, y}) := by
              have h := isPlane_flatHull_insert (S := line o x) ⟨o, x, hox, rfl⟩ hy_ox
              have heq : flatHull (insert y (line o x)) = flatHull {x, o, y} := by
                rw [← flatHull_pair, flatHull_insert_flatHull]
                congr 1; ext z; simp [or_comm, or_left_comm]
              rwa [heq] at h
            have hU_le : rank (flatHull {x, o, y} ∪ flatHull {o, b, r}) ≤ 4 := by
              have hsub : flatHull {x, o, y} ∪ flatHull {o, b, r} ⊆ flatHull {x, o, y, b} := by
                refine Set.union_subset
                  (flatHull_mono (by intro z hz; rcases hz with rfl | rfl | rfl <;> simp)) ?_
                refine flatHull_minimal (isFlat_flatHull _) ?_
                have hp4 : p ∈ flatHull {x, o, y, b} :=
                  flatHull_mono (by intro z hz; rcases hz with rfl | rfl | rfl <;> simp) hpx
                have hq4 : q ∈ flatHull {x, o, y, b} :=
                  flatHull_mono (by intro z hz; rcases hz with rfl | rfl | rfl <;> simp) hqy
                have hr4 : r ∈ flatHull {x, o, y, b} := isFlat_flatHull _ p hp4 q hq4 hr
                intro z hz
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
                rcases hz with rfl | rfl | rfl
                · exact subset_flatHull _ (by simp)
                · exact subset_flatHull _ (by simp)
                · exact hr4
              exact (rank_le_mk_of_subset_flatHull hsub).trans (mk_quad_le_four x o y b)
            have hU_gt : 3 < rank (flatHull {x, o, y} ∪ flatHull {o, b, r}) := by
              have hle : 3 ≤ rank (flatHull {x, o, y} ∪ flatHull {o, b, r}) :=
                hP_xoy.2 ▸ rank_mono Set.subset_union_left
              refine lt_of_le_of_ne hle (fun heq => ?_)
              have hEq := hR (flatHull {x, o, y})
                (flatHull (flatHull {x, o, y} ∪ flatHull {o, b, r}))
                hP_xoy.1 (isFlat_flatHull _)
                (Set.subset_union_left.trans (subset_flatHull _))
                (by rw [hP_xoy.2, rank_flatHull, ← heq])
                (by rw [hP_xoy.2]; exact Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩)
              have hb_in : b ∈ flatHull {x, o, y} := by
                rw [hEq]
                exact subset_flatHull _ (Or.inr (subset_flatHull _ (Or.inr (Or.inl rfl))))
              have hsubA : flatHull {x, o, y} ⊆ A := flatHull_minimal hA
                (Set.insert_subset hxA (Set.insert_subset hoA (Set.singleton_subset_iff.mpr hyA)))
              exact hbA (hsubA hb_in)
            have hU_eq : rank (flatHull {x, o, y} ∪ flatHull {o, b, r}) = 4 :=
              cardinal_eq_succ_of_lt_of_le hU_gt hU_le
            have hne_sing := hNoSing _ _ hP_xoy hP_rob hU_eq o
            have ho_in : o ∈ flatHull {x, o, y} ∩ flatHull {o, b, r} :=
              ⟨subset_flatHull _ (Or.inr (Or.inl rfl)), subset_flatHull _ (Or.inl rfl)⟩
            have hex : ∃ a ∈ flatHull {x, o, y} ∩ flatHull {o, b, r}, a ≠ o := by
              by_contra hall
              push Not at hall
              apply hne_sing
              ext z
              exact ⟨fun hz => hall z hz, fun hz => hz ▸ ho_in⟩
            obtain ⟨a, ⟨ha_xoy, ha_rob⟩, hao⟩ := hex
            have haA : a ∈ A := flatHull_minimal hA
              (Set.insert_subset hxA (Set.insert_subset hoA (Set.singleton_subset_iff.mpr hyA)))
              ha_xoy
            have hb_oa : b ∉ line o a := fun hb => hbA (hA o hoA a haA hb)
            have hP_oba : IsPlane (flatHull {o, b, a}) := by
              have h := isPlane_flatHull_insert (S := line o a) ⟨o, a, hao.symm, rfl⟩ hb_oa
              have heq : flatHull (insert b (line o a)) = flatHull {o, b, a} := by
                rw [← flatHull_pair, flatHull_insert_flatHull]
                congr 1; ext z; simp [or_left_comm]
              rwa [heq] at h
            have hsub_rob : flatHull {o, b, a} ⊆ flatHull {o, b, r} :=
              flatHull_minimal hP_rob.1
                (Set.insert_subset (subset_flatHull _ (Or.inl rfl))
                  (Set.insert_subset (subset_flatHull _ (Or.inr (Or.inl rfl)))
                    (Set.singleton_subset_iff.mpr ha_rob)))
            have hEq_rob := hR _ _ hP_oba.1 hP_rob.1 hsub_rob (by rw [hP_oba.2, hP_rob.2])
              (by rw [hP_oba.2]; exact Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩)
            refine Set.mem_iUnion₂.mpr ⟨a, haA, ?_⟩
            rw [hEq_rob]
            exact subset_flatHull _ (Or.inr (Or.inr rfl))
    apply le_antisymm
    · refine flatHull_minimal hΛ_flat ?_
      rintro z (rfl | hzA)
      · exact Set.mem_iUnion₂.mpr ⟨o, hoA, subset_flatHull _ (Or.inr (Or.inl rfl))⟩
      · exact Set.mem_iUnion₂.mpr ⟨z, hzA, subset_flatHull _ (Or.inr (Or.inr rfl))⟩
    · exact hΛ_sub
  tfae_have 3 → 1 := fun ⟨hR, hW⟩ _ _ hA hB hAB =>
    isModularPair_of_isWeaklyRegular_of_isRanked hW hR hA hB hAB
  tfae_finish

/-- **Corollary 5.4.2**: Characterizations of weakly modular Playfair liners. -/
theorem playfair_weaklyModular_tfae (hPlay : IsPlayfair X) :
    List.TFAE [
      IsWeaklyModular X,
      IsRegular X,
      IsWeaklyRegular X,
      IsRanked X,
      IsBalanced X,
      IsKRanked X 4 ∨ IsKBalanced X 4,
      ¬ ∃ F : Set X, IsFlat F ∧ rank F = 4 ∧ #F = 81
    ] := by
  have hP := playfair_regular_tfae hPlay
  have hWM_iff : IsWeaklyModular X ↔ IsRanked X ∧ IsWeaklyRegular X :=
    (weaklyModular_char_tfae (X := X)).out 1 3
  tfae_have 1 → 4 := fun h => (hWM_iff.mp h).1
  tfae_have 4 → 1 := fun h => hWM_iff.mpr ⟨h, (hP.out 3 2).mp h⟩
  tfae_have 2 ↔ 3 := hP.out 1 2
  tfae_have 3 ↔ 4 := hP.out 2 3
  tfae_have 4 ↔ 5 := hP.out 3 4
  tfae_have 5 ↔ 6 := hP.out 4 5
  tfae_have 6 ↔ 7 := hP.out 5 6
  tfae_finish

/-- **Corollary 5.4.3**: A finite weakly modular liner is balanced if and only if it is
2-balanced and 3-balanced. -/
theorem isBalanced_iff_isKBalanced_two_and_three_of_isWeaklyModular [Finite X]
    (hWM : IsWeaklyModular X) :
    IsBalanced X ↔ IsKBalanced X 2 ∧ IsKBalanced X 3 := by
  refine ⟨fun hBal => ⟨hBal 2, hBal 3⟩, ?_⟩
  rintro ⟨⟨μ, h2⟩, ⟨ν, h3⟩⟩
  by_cases h3rk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)
  · have ⟨hR, hW⟩ : IsRanked X ∧ IsWeaklyRegular X :=
      ((weaklyModular_char_tfae (X := X)).out 1 3 rfl rfl).mp hWM
    obtain ⟨P, hP⟩ := exists_plane_of_three_le_rank_univ h3rk
    obtain ⟨L, hL, hLP, x, hxP, hxL⟩ := exists_line_and_point_not_mem_of_isPlane hP
    have hμ_lt_ν : μ < ν := by
      obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (Cardinal.lt_aleph0_of_finite L)
      have hle : (m : Cardinal.{u}) + 1 ≤ ν := by
        rw [← hm, ← Cardinal.mk_insert hxL, ← h3 P hP.1 hP.2]
        exact Cardinal.mk_le_mk_of_subset (Set.insert_subset hxP hLP)
      rw [← h2.mk_line hL, hm]
      exact lt_of_lt_of_le (by norm_cast; omega) hle
    obtain ⟨_, hpar_imp, _⟩ := balanced2_balanced3_structure h3rk h2 h3
    obtain ⟨κ, ⟨hPar, _⟩, _⟩ := hpar_imp hμ_lt_ν
    exact (isBalanced_of_isWeaklyRegular_isKRanked_three_isKBalanced_two_isKParallel
      hW (hR.isKRanked 3) h2 hPar).1
  · intro κ
    by_cases h0 : κ = 0
    · subst h0
      refine ⟨0, fun A _ hA => ?_⟩
      by_contra hne
      have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
        rintro rfl; exact hne (by simp))
      exact rank_ne_zero_of_nonempty hAne hA
    by_cases h1 : κ = 1
    · subst h1; exact ⟨1, isKBalancedWith_one⟩
    by_cases h2' : κ = 2
    · subst h2'; exact ⟨μ, h2⟩
    · refine ⟨0, fun A _ hA => False.elim ?_⟩
      have hle : κ ≤ rank (Set.univ : Set X) := hA ▸ rank_mono (Set.subset_univ A)
      have hlt : κ < 3 := lt_of_le_of_lt hle (lt_of_not_ge h3rk)
      obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp
        (lt_trans hlt (Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩))
      have hn : n < 3 := by exact_mod_cast hlt
      match n with
      | 0 => exact h0 (by norm_cast)
      | 1 => exact h1 (by norm_cast)
      | 2 => exact h2' (by norm_cast)
      | n + 3 => omega

/-! ### §5.5. Characterizing modular liners -/

/-- **Theorem 5.5.1**: A liner is modular iff it is strongly regular iff it is projective. -/
theorem modular_char_tfae :
    List.TFAE [
      IsModular X,
      IsStronglyRegular X,
      IsProjective X
    ] := by
  tfae_have 2 ↔ 3 :=
    ⟨fun h => isKParallel_zero_iff_isProjective.mp
      (isKHypoparallel_zero_iff_isKParallel_zero.mp
        (isKHypoparallel_zero_of_isStronglyRegular h)),
     isStronglyRegular_of_isProjective⟩
  tfae_have 1 → 2 := by
    classical
    intro hMod A hA hAne b hbA
    apply le_antisymm
    · intro x hx
      by_cases hxb : x = b
      · obtain ⟨a, haA⟩ := hAne
        exact mem_lineUnion.mpr ⟨a, haA, b, rfl, hxb ▸ pair_subset_line a b (Or.inr rfl)⟩
      · obtain ⟨G, hGsub, hxG⟩ := mem_flatHull_iff_exists_finset.mp hx
        let F : Finset X := G.filter (· ∈ A)
        have hFA : (F : Set X) ⊆ A := fun z hz => (Finset.mem_filter.mp hz).2
        have hxFb : x ∈ flatHull (insert b (F : Set X)) := by
          refine flatHull_mono ?_ hxG
          intro z hz
          rcases hGsub hz with rfl | hzA
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_filter.mpr ⟨hz, hzA⟩)
        have hU_eq : flatHull (line x b ∪ flatHull (F : Set X)) =
            flatHull (insert b (F : Set X)) := by
          apply le_antisymm
          · refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset ?_ ?_)
            · exact isFlat_flatHull _ x hxFb b (subset_flatHull _ (Or.inl rfl))
            · exact flatHull_mono (Set.subset_insert _ _)
          · refine flatHull_minimal (isFlat_flatHull _) ?_
            rintro z (rfl | hzF)
            · exact subset_flatHull _ (Or.inl (pair_subset_line x z (Or.inr rfl)))
            · exact subset_flatHull _ (Or.inr (subset_flatHull _ hzF))
        have hU_le : rank (line x b ∪ flatHull (F : Set X)) ≤ rank (F : Set X) + 1 := by
          rw [← rank_flatHull (line x b ∪ flatHull (F : Set X)), hU_eq]
          obtain ⟨B, hFB, hBmk⟩ := exists_set_mk_eq_rank (F : Set X)
          have hsub : insert b (F : Set X) ⊆ flatHull (insert b B) :=
            Set.insert_subset (subset_flatHull _ (Or.inl rfl))
              (hFB.trans (flatHull_mono (Set.subset_insert _ _)))
          calc rank (flatHull (insert b (F : Set X)))
              = rank (insert b (F : Set X)) := rank_flatHull _
            _ ≤ #(insert b B : Set X) := rank_le_mk_of_subset_flatHull hsub
            _ ≤ #B + 1 := Cardinal.mk_insert_le
            _ = rank (F : Set X) + 1 := by rw [hBmk]
        have hF_fin : rank (F : Set X) < ℵ₀ :=
          lt_of_le_of_lt (rank_le_mk _) (Cardinal.lt_aleph0_of_finite _)
        have hM := hMod (line x b) (flatHull (F : Set X)) (isFlat_line x b) (isFlat_flatHull _)
        unfold IsModularPair at hM
        have hrk_xb : rank (line x b) = 2 :=
          ((isLine_iff_isFlat_and_rank_eq_two (line x b)).mp ⟨x, b, hxb, rfl⟩).2
        have hinter_ne : (line x b ∩ flatHull (F : Set X)).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          rw [hempty, rank_empty, add_zero, hrk_xb, rank_flatHull] at hM
          obtain ⟨nF, hnF⟩ := Cardinal.lt_aleph0.mp hF_fin
          rw [hM, hnF] at hU_le
          norm_cast at hU_le
          omega
        obtain ⟨a, haxb, haF⟩ := hinter_ne
        have haA : a ∈ A := flatHull_minimal hA hFA haF
        have hab : a ≠ b := fun h => hbA (h ▸ haA)
        have hxab : x ∈ line a b := mem_line_left_of_mem' haxb hab
        exact mem_lineUnion.mpr ⟨a, haA, b, rfl, hxab⟩
    · refine Set.iUnion₂_subset fun a haA => Set.iUnion₂_subset fun c hc => ?_
      rw [Set.mem_singleton_iff] at hc
      subst hc
      exact isFlat_flatHull _ a (subset_flatHull _ (Or.inr haA)) _ (subset_flatHull _ (Or.inl rfl))
  tfae_have 2 → 1 := by
    intro hSR A B hA hB
    have hR : IsRanked X :=
      (isRanked_and_hasExchange_of_isProregular
        (isProregular_and_isWeaklyRegular_of_isRegular
          (isRegular_of_isStronglyRegular hSR)).1).1
    have hW : IsWeaklyRegular X :=
      (isProregular_and_isWeaklyRegular_of_isRegular
        (isRegular_of_isStronglyRegular hSR)).2
    have hEx : HasExchange X := isRanked_iff_hasExchange.mp hR
    by_cases hAB : (A ∩ B).Nonempty
    · exact isModularPair_of_isWeaklyRegular_of_isRanked hW hR hA hB hAB
    · rw [Set.not_nonempty_iff_eq_empty] at hAB
      have hProj : IsProjective X :=
        isKParallel_zero_iff_isProjective.mp
          (isKHypoparallel_zero_iff_isKParallel_zero.mp
            (isKHypoparallel_zero_of_isStronglyRegular hSR))
      have hrel : relRank A B = rank B :=
        relRank_eq_rank_of_disjoint hProj hB hA (Set.disjoint_iff_inter_eq_empty.mpr hAB).symm
      unfold IsModularPair
      rw [hAB, rank_empty, add_zero,
        rank_eq_add_relRank (flatHull_mono Set.subset_union_left)
          (hasKExchange_of_hasExchange hEx _)]
      have hrel_u : relRank A (A ∪ B) = relRank A B := by
        apply le_antisymm
        · obtain ⟨C, hBC, hCmk⟩ := exists_set_mk_eq_relRank A B
          rw [← hCmk]
          refine relRank_le_mk_of_subset (Set.union_subset ?_ hBC)
          exact Set.subset_union_left.trans (subset_flatHull _)
        · exact relRank_mono Set.subset_union_right Set.Subset.rfl
      rw [hrel_u, hrel]
  tfae_finish

end Liner
