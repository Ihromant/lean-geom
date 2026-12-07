import LeanGeom.Liner.Foundations.RelRank

/-!
# Independence, Basis Cardinality, and Rank Additivity (§2.5)

Independence and relative independence (`IsIndependent`, `IsRelIndependent`), maximal
independent sets (`IsMaximalRelIndependent`, `exists_maximal_relIndependent`), basis
cardinality (`mk_eq_relRank_of_isMaximalRelIndependent`, `mk_eq_rank_of_isMaximalIndependent`),
additivity of `rank`, `relRank`, and `dim`, and the codimension-1 characterization of
hyperplanes (`isHyperplane_iff_relRank_eq_one`).
-/

open Set Cardinal

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-! ## 2.5. Independence in liners -/

/-- Definition 2.5.1: A set `A` is independent if `a ∉ flatHull (A \ {a})` for all `a ∈ A`. -/
def IsIndependent (A : Set X) : Prop :=
  ∀ a ∈ A, a ∉ flatHull (A \ {a})

/-- Definition 2.5.6: A set `A` is `B`-independent if `a ∉ flatHull (B ∪ (A \ {a}))` for all
    `a ∈ A`. -/
def IsRelIndependent (B A : Set X) : Prop :=
  ∀ a ∈ A, a ∉ flatHull (B ∪ (A \ {a}))

lemma isIndependent_iff_relIndependent_empty (A : Set X) :
    IsIndependent A ↔ IsRelIndependent ∅ A := by
  simp [IsIndependent, IsRelIndependent]

/-- Exercise 2.5.2: Any subset of a `B`-independent set is `B`-independent. -/
lemma isRelIndependent_subset {B A₁ A₂ : Set X} (h : IsRelIndependent B A₂) (hsub : A₁ ⊆ A₂) :
    IsRelIndependent B A₁ :=
  fun a ha hmem => h a (hsub ha)
    (flatHull_mono (union_subset_union_right B (sdiff_subset_sdiff_left hsub)) hmem)

/-- Exercise 2.5.4: If `A ⊆ Y` is independent in `X`, then `A` is independent in the subliner
    `Y`. -/
theorem isIndependent_subliner {Y : Set X} {A : Set Y}
    (hA : IsIndependent (Subtype.val '' A)) : IsIndependent A := by
  intro a ha hmem
  have hflat : IsFlat ((Subtype.val : Y → X) ⁻¹' flatHull (Subtype.val '' (A \ {a}))) := by
    intro u hu v hv z hz
    exact isFlat_flatHull _ u.1 hu v.1 hv hz
  have hsub : A \ {a} ⊆ (Subtype.val : Y → X) ⁻¹' flatHull (Subtype.val '' (A \ {a})) :=
    fun x hx => subset_flatHull _ ⟨x, hx, rfl⟩
  have haX : a.1 ∈ flatHull (Subtype.val '' (A \ {a})) :=
    flatHull_minimal hflat hsub hmem
  have hEq : Subtype.val '' (A \ {a}) = (Subtype.val '' A) \ {a.1} := by
    rw [Set.image_sdiff Subtype.val_injective, Set.image_singleton]
  rw [hEq] at haX
  exact hA a.1 ⟨a, ha, rfl⟩ haX

/-- Exercise 2.5.12: An `A`-independent set is disjoint from `flatHull A`. -/
lemma disjoint_flatHull_of_isRelIndependent {A I : Set X} (hI : IsRelIndependent A I) :
    Disjoint I (flatHull A) := by
  rw [Set.disjoint_left]
  intro a haI haA
  exact hI a haI (flatHull_mono subset_union_left haA)

/-- Proposition 2.5.5: In a ranked liner, for an independent set `A` and nonempty finite `F ⊆ A`,
    `flatHull (A \ F) = ⋂ a ∈ F, flatHull (A \ {a})`. -/
theorem flatHull_sdiff_eq_biInter (hX : HasExchange X) {A : Set X} (hA : IsIndependent A)
    {F : Finset X} (hFne : F.Nonempty) (hFA : (F : Set X) ⊆ A) :
    flatHull (A \ (F : Set X)) = ⋂ a ∈ F, flatHull (A \ {a}) := by
  classical
  induction F using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hFne).elim
  | @insert e E heE ih =>
    by_cases hEne : E.Nonempty
    · have hEA : (E : Set X) ⊆ A := (Finset.coe_subset.mpr (Finset.subset_insert e E)).trans hFA
      have hih := ih hEne hEA
      apply Subset.antisymm
      · refine subset_iInter₂ fun a ha => flatHull_mono ?_
        exact sdiff_subset_sdiff_right (singleton_subset_iff.mpr ha)
      · intro x hx
        have hxe : x ∈ flatHull (A \ {e}) := (mem_iInter₂.mp hx) e (Finset.mem_insert_self e E)
        have hxE : x ∈ flatHull (A \ (E : Set X)) := by
          rw [hih]
          exact mem_iInter₂.mpr fun a ha => (mem_iInter₂.mp hx) a (Finset.mem_insert_of_mem ha)
        by_contra hxnot
        have hEq : insert e (A \ (insert e E : Finset X)) = A \ (E : Set X) := by
          ext z
          simp only [mem_insert_iff, mem_sdiff, Finset.mem_coe, Finset.mem_insert, not_or]
          constructor
          · rintro (rfl | ⟨hzA, _, hzE⟩)
            · exact ⟨hFA (Finset.mem_insert_self z E), heE⟩
            · exact ⟨hzA, hzE⟩
          · rintro ⟨hzA, hzE⟩
            by_cases hze : z = e
            · exact Or.inl hze
            · exact Or.inr ⟨hzA, hze, hzE⟩
        have he_in : e ∈ flatHull (insert x (A \ (insert e E : Finset X))) := by
          have := flatHull_insert_eq_of_exchange hX (A \ (insert e E : Finset X)) e x
            (by rwa [hEq]) hxnot
          rw [← this]
          exact subset_flatHull _ (mem_insert e _)
        have hsub : insert x (A \ (insert e E : Finset X)) ⊆ flatHull (A \ {e}) := by
          refine insert_subset hxe ?_
          exact (sdiff_subset_sdiff_right
            (singleton_subset_iff.mpr (Finset.mem_insert_self e E))).trans (subset_flatHull _)
        exact hA e (hFA (Finset.mem_insert_self e E))
          (flatHull_minimal (isFlat_flatHull _) hsub he_in)
    · rw [Finset.not_nonempty_iff_eq_empty] at hEne
      subst hEne
      simp

/-- Exercise 2.5.7: For any `A` of finite `B`-rank, there exists a `B`-independent
    `C ⊆ (flatHull B)ᶜ` with `#C = relRank B A` and `A ⊆ flatHull (B ∪ C)`. -/
theorem exists_relIndependent_mk_eq_relRank {B A : Set X} (hfin : relRank B A < ℵ₀) :
    ∃ C : Set X, C ⊆ (flatHull B)ᶜ ∧ IsRelIndependent B C ∧
      #C = relRank B A ∧ A ⊆ flatHull (B ∪ C) := by
  rcases exists_set_mk_eq_relRank_disjoint B A with ⟨C, hCdisj, hAC, hCcard⟩
  refine ⟨C, hCdisj, ?_, hCcard, hAC⟩
  intro c hc hmem
  have hCfin : C.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hCcard ▸ hfin)
  have hsub : A ⊆ flatHull (B ∪ (C \ {c})) := by
    refine hAC.trans (flatHull_minimal (isFlat_flatHull _) ?_)
    refine union_subset (subset_union_left.trans (subset_flatHull _)) ?_
    intro z hzC
    by_cases hzc : z = c
    · exact hzc ▸ hmem
    · exact subset_flatHull _ (Or.inr ⟨hzC, hzc⟩)
  exact not_lt_of_ge (relRank_le_mk_of_subset hsub) (hCcard ▸ mk_diff_singleton_lt hc hCfin)

/-- Definition 2.5.11: Maximal `B`-independent subset of `A`. -/
def IsMaximalRelIndependent (B A I : Set X) : Prop :=
  I ⊆ A ∧ IsRelIndependent B I ∧ ∀ J : Set X, I ⊆ J → J ⊆ A → IsRelIndependent B J → I = J

/-- Lemma 2.5.13: Every `B`-independent subset `I ⊆ A` can be enlarged to a maximal
    `B`-independent subset `J ⊆ A`. -/
theorem exists_maximal_relIndependent (B A : Set X) {I : Set X}
    (hIA : I ⊆ A) (hI : IsRelIndependent B I) :
    ∃ J : Set X, I ⊆ J ∧ IsMaximalRelIndependent B A J := by
  let ℐ : Set (Set X) := {K : Set X | K ⊆ A ∧ IsRelIndependent B K}
  have hchain : ∀ c ⊆ ℐ, IsChain (· ⊆ ·) c → ∀ y ∈ c, ∃ ub ∈ ℐ, ∀ z ∈ c, z ⊆ ub := by
    intro c hc hch y hy
    refine ⟨⋃₀ c, ⟨sUnion_subset fun K hK => (hc hK).1, ?_⟩, fun z hz => subset_sUnion_of_mem hz⟩
    intro x hx hmem
    rw [mem_flatHull_iff_exists_finset] at hmem
    rcases hmem with ⟨G, hG, hxG⟩
    rcases mem_sUnion.mp hx with ⟨Kx, hKx_c, hx_Kx⟩
    classical
    have hC_exists : ∀ F : Finset X, (F : Set X) ⊆ B ∪ (⋃₀ c \ {x}) →
        ∃ C ∈ c, Kx ⊆ C ∧ (F : Set X) ⊆ B ∪ (C \ {x}) := by
      intro F
      induction F using Finset.induction with
      | empty =>
        intro _
        exact ⟨Kx, hKx_c, Subset.rfl, by simp⟩
      | @insert a F _ ih =>
        intro hFa
        have ha : a ∈ B ∪ (⋃₀ c \ {x}) := hFa (Finset.mem_insert_self a F)
        have hF : (F : Set X) ⊆ B ∪ (⋃₀ c \ {x}) :=
          (Finset.coe_subset.mpr (Finset.subset_insert a F)).trans hFa
        rcases ih hF with ⟨C₁, hC₁_c, hKxC₁, hFC₁⟩
        rcases ha with haB | ⟨haU, hax⟩
        · refine ⟨C₁, hC₁_c, hKxC₁, ?_⟩
          rw [Finset.coe_insert]
          exact insert_subset (Or.inl haB) hFC₁
        · rcases mem_sUnion.mp haU with ⟨Ka, hKa_c, ha_Ka⟩
          have htot : C₁ ⊆ Ka ∨ Ka ⊆ C₁ := by
            by_cases hEq : C₁ = Ka
            · exact Or.inl hEq.subset
            · exact hch hC₁_c hKa_c hEq
          rcases htot with hle | hle
          · refine ⟨Ka, hKa_c, hKxC₁.trans hle, ?_⟩
            rw [Finset.coe_insert]
            exact insert_subset (Or.inr ⟨ha_Ka, hax⟩)
              (hFC₁.trans (union_subset_union_right B (sdiff_subset_sdiff_left hle)))
          · refine ⟨C₁, hC₁_c, hKxC₁, ?_⟩
            rw [Finset.coe_insert]
            exact insert_subset (Or.inr ⟨hle ha_Ka, hax⟩) hFC₁
    rcases hC_exists G hG with ⟨C, hC_c, hKxC, hGC⟩
    exact (hc hC_c).2 x (hKxC hx_Kx) (flatHull_mono hGC hxG)
  rcases zorn_subset_nonempty ℐ (fun c hc hch hne => by
    rcases hne with ⟨y, hy⟩
    exact hchain c hc hch y hy) I ⟨hIA, hI⟩ with ⟨J, hIJ, hJmax⟩
  exact ⟨J, hIJ, hJmax.prop.1, hJmax.prop.2, fun K hJK hKA hK =>
    Subset.antisymm hJK (hJmax.le_of_ge ⟨hKA, hK⟩ hJK)⟩

lemma isRelIndependent_of_flatHull_eq {B₁ B₂ I : Set X} (h : flatHull B₁ = flatHull B₂) :
    IsRelIndependent B₁ I ↔ IsRelIndependent B₂ I := by
  constructor <;> intro hI a ha hmem
  · apply hI a ha
    rwa [← flatHull_union_flatHull_left, h, flatHull_union_flatHull_left]
  · apply hI a ha
    rwa [← flatHull_union_flatHull_left, ← h, flatHull_union_flatHull_left]

/-- Proposition 2.5.8: Union of an `A`-independent set `I` and an `(A ∪ I)`-independent set `J`. -/
theorem isRelIndependent_union {A I J : Set X}
    (hI : IsRelIndependent A I) (hJ : IsRelIndependent (A ∪ I) J)
    (hX : HasKExchange X (rank (A ∪ I ∪ J))) :
    IsRelIndependent A (I ∪ J) := by
  classical
  intro x hx hxmem
  rcases hx with hxI | hxJ
  · have hsub1 : A ∪ ((I ∪ J) \ {x}) ⊆ A ∪ (I \ {x}) ∪ J := by
      rintro z (hzA | ⟨hzI | hzJ, hzx⟩)
      · exact Or.inl (Or.inl hzA)
      · exact Or.inl (Or.inr ⟨hzI, hzx⟩)
      · exact Or.inr hzJ
    have hrank_le : rank (A ∪ (I \ {x}) ∪ J) ≤ rank (A ∪ I ∪ J) :=
      rank_mono (union_subset_union_left J (union_subset_union_right A sdiff_subset))
    rcases exists_subset_mk_eq_rank hX hrank_le with ⟨B, hBsub, hBcard, hB_hull⟩
    have hxB' : x ∈ flatHull B :=
      flatHull_minimal (isFlat_flatHull B) hB_hull (flatHull_mono hsub1 hxmem)
    let S : Set ℕ :=
      {n : ℕ | ∃ F : Finset X, (F : Set X) ⊆ B ∧ x ∈ flatHull (F : Set X) ∧ F.card = n}
    have hSne : S.Nonempty := by
      rcases mem_flatHull_iff_exists_finset.mp hxB' with ⟨F, hFB, hxF⟩
      exact ⟨F.card, F, hFB, hxF, rfl⟩
    let n := Nat.find hSne
    rcases Nat.find_spec hSne with ⟨F, hFB, hxF, hFcard⟩
    have hnot_sub : ¬ (F : Set X) ⊆ A ∪ (I \ {x}) := fun hsub =>
      hI x hxI (flatHull_mono hsub hxF)
    rw [Set.not_subset] at hnot_sub
    rcases hnot_sub with ⟨y, hyF, hyAI⟩
    have hyJ : y ∈ J := by
      rcases hBsub (hFB hyF) with h | hyJ
      · exact (hyAI h).elim
      · exact hyJ
    let F' : Finset X := F.erase y
    have hxF' : x ∉ flatHull (F' : Set X) := by
      intro hxF'
      have hcard_lt : F'.card < Nat.find hSne := by
        rw [← hFcard]
        exact Finset.card_erase_lt_of_mem hyF
      have hF'B : (F' : Set X) ⊆ B :=
        (Finset.coe_subset.mpr (Finset.erase_subset y F)).trans hFB
      exact Nat.find_min hSne hcard_lt ⟨F', hF'B, hxF', rfl⟩
    have hx_in : x ∈ flatHull (insert y (F' : Set X)) := by
      have hEq : insert y (F' : Set X) = (F : Set X) := by
        rw [← Finset.coe_insert, Finset.insert_erase hyF]
      rwa [hEq]
    have hF'_lt : #(F' : Set X) < rank (A ∪ I ∪ J) := by
      have h1 : #(F' : Set X) < #(F : Set X) := by
        have h1' : #(F' : Set X) = (F'.card : Cardinal.{u}) := by simp
        have h2' : #(F : Set X) = (F.card : Cardinal.{u}) := by simp
        rw [h1', h2']
        exact_mod_cast Finset.card_erase_lt_of_mem hyF
      have h2 : #(F : Set X) ≤ #B := Cardinal.mk_le_mk_of_subset hFB
      exact lt_of_lt_of_le h1 (h2.trans (hBcard.le.trans hrank_le))
    have hy_in : y ∈ flatHull (insert x (F' : Set X)) := hX (F' : Set X) hF'_lt y x hx_in hxF'
    have hsub2 : insert x (F' : Set X) ⊆ (A ∪ I) ∪ (J \ {y}) := by
      rintro z (rfl | hzF')
      · exact Or.inl (Or.inr hxI)
      · rw [Finset.mem_coe, Finset.mem_erase] at hzF'
        rcases hBsub (hFB hzF'.2) with (hzA | ⟨hzI, _⟩) | hzJ
        · exact Or.inl (Or.inl hzA)
        · exact Or.inl (Or.inr hzI)
        · exact Or.inr ⟨hzJ, hzF'.1⟩
    exact hJ y hyJ (flatHull_mono hsub2 hy_in)
  · have hsub : A ∪ ((I ∪ J) \ {x}) ⊆ (A ∪ I) ∪ (J \ {x}) := by
      rintro z (hzA | ⟨hzI | hzJ, hzx⟩)
      · exact Or.inl (Or.inl hzA)
      · exact Or.inl (Or.inr hzI)
      · exact Or.inr ⟨hzJ, hzx⟩
    exact hJ x hxJ (flatHull_mono hsub hxmem)

/-- Proposition 2.5.9: Extending an `A`-independent set by `x ∉ flatHull (A ∪ I)`. -/
theorem isRelIndependent_insert {A I : Set X}
    (hI : IsRelIndependent A I) (hX : IsKRanked X (rank (A ∪ I)))
    {x : X} (hx : x ∉ flatHull (A ∪ I)) :
    IsRelIndependent A (insert x I) := by
  have hE : HasKExchange X (rank (A ∪ I)) := (isKRanked_iff_hasKExchange _).mp hX
  intro y hy hymem
  rcases hy with rfl | hyI
  · have hsub : A ∪ (insert y I \ {y}) ⊆ A ∪ I :=
      union_subset_union_right A (fun z ⟨hz, hzy⟩ => hz.resolve_left hzy)
    exact hx (flatHull_mono hsub hymem)
  · have hyx : y ≠ x := fun h => hx (subset_flatHull _ (Or.inr (h ▸ hyI)))
    have hEq_set : A ∪ (insert x I \ {y}) = insert x (A ∪ (I \ {y})) := by
      ext z
      simp only [mem_union, mem_sdiff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro (hzA | ⟨rfl | hzI, hzy⟩)
        · exact Or.inr (Or.inl hzA)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hzI, hzy⟩)
      · rintro (rfl | hzA | ⟨hzI, hzy⟩)
        · exact Or.inr ⟨Or.inl rfl, hyx.symm⟩
        · exact Or.inl hzA
        · exact Or.inr ⟨Or.inr hzI, hzy⟩
    rw [hEq_set] at hymem
    have hy_not : y ∉ flatHull (A ∪ (I \ {y})) := hI y hyI
    by_cases hfin : rank (A ∪ I) < ℵ₀
    · have hlt : rank (A ∪ (I \ {y})) < rank (A ∪ I) := by
        apply lt_of_le_of_ne (rank_mono (union_subset_union_right A sdiff_subset))
        intro hEq
        have hflatEq : flatHull (A ∪ (I \ {y})) = flatHull (A ∪ I) :=
          hX _ _ (isFlat_flatHull _) (isFlat_flatHull _)
            (flatHull_mono (union_subset_union_right A sdiff_subset))
            (by rw [rank_flatHull, rank_flatHull, hEq])
            (by rw [rank_flatHull, hEq]; exact hfin)
            (by rw [rank_flatHull, hEq])
        exact hy_not (hflatEq ▸ subset_flatHull _ (Or.inr hyI))
      rcases exists_subset_mk_eq_rank hE hlt.le with ⟨F, hFsub, hFcard, hFhull⟩
      have hflatF : flatHull F = flatHull (A ∪ (I \ {y})) :=
        Subset.antisymm (flatHull_minimal (isFlat_flatHull _) (hFsub.trans (subset_flatHull _)))
          (flatHull_minimal (isFlat_flatHull F) hFhull)
      have hy_in_F : y ∈ flatHull (insert x F) := by
        rwa [← flatHull_insert_flatHull, hflatF, flatHull_insert_flatHull]
      have hy_not_F : y ∉ flatHull F := by rwa [hflatF]
      have hx_in : x ∈ flatHull (insert y F) := hE F (hFcard ▸ hlt) x y hy_in_F hy_not_F
      have hsub : insert y F ⊆ A ∪ I :=
        insert_subset (Or.inr hyI) (hFsub.trans (union_subset_union_right A sdiff_subset))
      exact hx (flatHull_mono hsub hx_in)
    · push Not at hfin
      have hEx : HasExchange X := by
        rw [hasExchange_iff_forall_nat_kExchange]
        intro n
        exact hasKExchange_mono (Cardinal.natCast_lt_aleph0.le.trans hfin) hE
      have hflatEq := flatHull_insert_eq_of_exchange hEx (A ∪ (I \ {y})) x y hymem hy_not
      have hx_in : x ∈ flatHull (insert y (A ∪ (I \ {y}))) := by
        rw [← hflatEq]
        exact subset_flatHull _ (mem_insert x _)
      have hsub : insert y (A ∪ (I \ {y})) ⊆ A ∪ I :=
        insert_subset (Or.inr hyI) (union_subset_union_right A sdiff_subset)
      exact hx (flatHull_mono hsub hx_in)

lemma subset_flatHull_union_of_isMaximalRelIndependent {A B M : Set X}
    (hX : HasKExchange X (rank (A ∪ B))) (hM : IsMaximalRelIndependent A B M) :
    B ⊆ flatHull (A ∪ M) := by
  intro x hxB
  by_contra hx
  have hrank : rank (A ∪ M) ≤ rank (A ∪ B) := rank_mono (union_subset_union_right A hM.1)
  have hR : IsKRanked X (rank (A ∪ M)) :=
    (isKRanked_iff_hasKExchange _).mpr (hasKExchange_mono hrank hX)
  have hins : IsRelIndependent A (insert x M) := isRelIndependent_insert hM.2.1 hR hx
  have hEq := hM.2.2 (insert x M) (subset_insert x M) (insert_subset hxB hM.1) hins
  exact hx (subset_flatHull _ (Or.inr (hEq.symm ▸ mem_insert x M)))

/-- Theorem 2.5.14: Under the `‖A ∪ B‖`-Exchange Property, every maximal `A`-independent set
    in `B` has cardinality `‖B‖_A`. -/
theorem mk_eq_relRank_of_isMaximalRelIndependent {A B M : Set X}
    (hX : HasKExchange X (rank (A ∪ B))) (hM : IsMaximalRelIndependent A B M) :
    #M = relRank A B := by
  have hB_hull : B ⊆ flatHull (A ∪ M) := subset_flatHull_union_of_isMaximalRelIndependent hX hM
  have hrelEq : relRank A M = relRank A B := by
    apply le_antisymm (relRank_mono hM.1 Subset.rfl)
    rcases exists_set_mk_eq_relRank A M with ⟨C, hMC, hC⟩
    rw [← hC]
    refine relRank_le_mk_of_subset (hB_hull.trans (flatHull_minimal (isFlat_flatHull _) ?_))
    exact union_subset (subset_union_left.trans (subset_flatHull _)) hMC
  have hAM_le : rank (A ∪ M) ≤ rank (A ∪ B) := rank_mono (union_subset_union_right A hM.1)
  rcases exists_subsets_mk_eq_rank_and_relRank hX hAM_le with
    ⟨A', B', hA'A, hB'M, _, hM_hull, _, hB'card⟩
  have hB'eq : B' = M := by
    refine Subset.antisymm (hB'M.trans sdiff_subset) fun x hxM => ?_
    by_contra hxB'
    have hsub : A' ∪ B' ⊆ A ∪ (M \ {x}) :=
      union_subset_union hA'A (fun z hz => ⟨(hB'M hz).1, fun hzx => hxB' (hzx ▸ hz)⟩)
    exact hM.2.1 x hxM (flatHull_mono hsub (hM_hull hxM))
  rw [← hB'eq, hB'card, hrelEq]

/-- Corollary 2.5.15: Under the `‖A‖`-Exchange Property, every maximal independent set in `A`
    has cardinality `‖A‖`. -/
theorem mk_eq_rank_of_isMaximalIndependent {A M : Set X}
    (hX : HasKExchange X (rank A)) (hM : IsMaximalRelIndependent ∅ A M) :
    #M = rank A := by
  have h := mk_eq_relRank_of_isMaximalRelIndependent (A := ∅) (B := A)
    (by simpa using hX) hM
  simpa [relRank_empty_eq_rank] using h

/-- Proposition 2.5.16 (Triangle inequality for relative rank):
    `‖C‖_A ≤ ‖B‖_A + ‖C‖_B`. -/
theorem relRank_le_add (A B C : Set X) :
    relRank A C ≤ relRank A B + relRank B C := by
  rcases exists_set_mk_eq_relRank A B with ⟨B', hBB', hB'⟩
  rcases exists_set_mk_eq_relRank B C with ⟨C', hCC', hC'⟩
  have hsub : C ⊆ flatHull (A ∪ (B' ∪ C')) := by
    refine hCC'.trans (flatHull_minimal (isFlat_flatHull _) ?_)
    refine union_subset ?_
      (subset_union_right.trans (subset_union_right.trans (subset_flatHull _)))
    exact hBB'.trans (flatHull_mono (union_subset_union_right A subset_union_left))
  calc relRank A C ≤ #(B' ∪ C' : Set X) := relRank_le_mk_of_subset hsub
    _ ≤ #B' + #C' := Cardinal.mk_union_le B' C'
    _ = relRank A B + relRank B C := by rw [hB', hC']

/-- Corollary 2.5.17 (Inequality): `‖B‖ ≤ ‖A‖ + ‖B‖_A`. -/
theorem rank_le_add_relRank (A B : Set X) :
    rank B ≤ rank A + relRank A B := by
  simpa [relRank_empty_eq_rank] using relRank_le_add ∅ A B

/-- Proposition 2.5.16 (Equality): If `flatHull A ⊆ flatHull B ⊆ flatHull C` and `X` has the
    `‖C‖`-Exchange Property, then `‖C‖_A = ‖B‖_A + ‖C‖_B`. -/
theorem relRank_eq_add {A B C : Set X}
    (hAB : flatHull A ⊆ flatHull B) (hBC : flatHull B ⊆ flatHull C)
    (hX : HasKExchange X (rank C)) :
    relRank A C = relRank A B + relRank B C := by
  rcases exists_maximal_relIndependent A B (empty_subset B) (fun _ h => h.elim) with ⟨I, _, hImax⟩
  rcases exists_maximal_relIndependent B C (empty_subset C) (fun _ h => h.elim) with ⟨J, _, hJmax⟩
  have hAB_rank : rank (A ∪ B) ≤ rank C := by
    rw [← rank_flatHull C]
    exact rank_mono (union_subset ((subset_flatHull A).trans (hAB.trans hBC))
      ((subset_flatHull B).trans hBC))
  have hBC_rank : rank (B ∪ C) ≤ rank C := by
    rw [← rank_flatHull C]
    exact rank_mono (union_subset ((subset_flatHull B).trans hBC) (subset_flatHull C))
  have hB_hull : B ⊆ flatHull (A ∪ I) :=
    subset_flatHull_union_of_isMaximalRelIndependent (hasKExchange_mono hAB_rank hX) hImax
  have hflatB : flatHull B = flatHull (A ∪ I) := by
    refine Subset.antisymm (flatHull_minimal (isFlat_flatHull _) hB_hull) ?_
    exact flatHull_minimal (isFlat_flatHull B)
      (union_subset ((subset_flatHull A).trans hAB) (hImax.1.trans (subset_flatHull B)))
  have hJ_AI : IsRelIndependent (A ∪ I) J :=
    (isRelIndependent_of_flatHull_eq hflatB).mp hJmax.2.1
  have hAIJ_rank : rank (A ∪ I ∪ J) ≤ rank C := by
    rw [← rank_flatHull C]
    refine rank_mono (union_subset ?_ (hJmax.1.trans (subset_flatHull C)))
    exact union_subset ((subset_flatHull A).trans (hAB.trans hBC))
      (hImax.1.trans ((subset_flatHull B).trans hBC))
  have hIJ_ind : IsRelIndependent A (I ∪ J) :=
    isRelIndependent_union hImax.2.1 hJ_AI (hasKExchange_mono hAIJ_rank hX)
  have hC_hull : C ⊆ flatHull (B ∪ J) :=
    subset_flatHull_union_of_isMaximalRelIndependent (hasKExchange_mono hBC_rank hX) hJmax
  have hflatC_sub : flatHull C ⊆ flatHull (A ∪ (I ∪ J)) := by
    refine flatHull_minimal (isFlat_flatHull _) (hC_hull.trans ?_)
    rw [← flatHull_union_flatHull_left B J, hflatB, flatHull_union_flatHull_left, union_assoc]
  have hIJ_sub_C : I ∪ J ⊆ flatHull C :=
    union_subset (hImax.1.trans ((subset_flatHull B).trans hBC)) (hJmax.1.trans (subset_flatHull C))
  have hIJ_max : IsMaximalRelIndependent A (flatHull C) (I ∪ J) := by
    refine ⟨hIJ_sub_C, hIJ_ind, fun K hIJK hKC hKind => Subset.antisymm hIJK fun x hxK => ?_⟩
    by_contra hxIJ
    have hsub : A ∪ (I ∪ J) ⊆ A ∪ (K \ {x}) :=
      union_subset_union_right A (fun z hz => ⟨hIJK hz, fun hzx => hxIJ (hzx ▸ hz)⟩)
    exact hKind x hxK (flatHull_mono hsub (hflatC_sub (hKC hxK)))
  have hAC_rank : rank (A ∪ flatHull C) ≤ rank C := by
    rw [← rank_flatHull C]
    exact rank_mono (union_subset ((subset_flatHull A).trans (hAB.trans hBC)) Subset.rfl)
  have hIcard : #I = relRank A B :=
    mk_eq_relRank_of_isMaximalRelIndependent (hasKExchange_mono hAB_rank hX) hImax
  have hJcard : #J = relRank B C :=
    mk_eq_relRank_of_isMaximalRelIndependent (hasKExchange_mono hBC_rank hX) hJmax
  have hIJcard : #(I ∪ J : Set X) = relRank A (flatHull C) :=
    mk_eq_relRank_of_isMaximalRelIndependent (hasKExchange_mono hAC_rank hX) hIJ_max
  have hdisj : Disjoint I J :=
    Set.disjoint_left.mpr fun x hxI hxJ =>
      (Set.disjoint_left.mp (disjoint_flatHull_of_isRelIndependent hJmax.2.1) hxJ)
        (subset_flatHull B (hImax.1 hxI))
  rw [← relRank_flatHull_right A C, ← hIJcard, Cardinal.mk_union_of_disjoint hdisj, hIcard, hJcard]

/-- Corollary 2.5.17 (Equality): If `flatHull A ⊆ flatHull B` and `X` has the `‖B‖`-Exchange
    Property, then `‖B‖ = ‖A‖ + ‖B‖_A`. -/
theorem rank_eq_add_relRank {A B : Set X}
    (hAB : flatHull A ⊆ flatHull B) (hX : HasKExchange X (rank B)) :
    rank B = rank A + relRank A B := by
  have h := relRank_eq_add (A := ∅) (B := A) (C := B) (flatHull_mono (empty_subset A)) hAB hX
  simpa [relRank_empty_eq_rank] using h

/-- Corollary 2.5.17 (dimension formula, for all `A`, including `A = ∅`). -/
theorem dim_eq_add_codim {A B : Set X}
    (hAB : flatHull A ⊆ flatHull B) (hX : HasKExchange X (rank B)) :
    dim B = dimAdd (dim A) (codim A B) := by
  unfold dim codim
  rw [rank_eq_add_relRank hAB hX, cardPred_add_eq_dimAdd]

/-- Proposition 2.5.19 ("only if" direction): If `B` is a hyperplane in `A`, then `‖A‖_B = 1`. -/
theorem relRank_eq_one_of_isHyperplane {A B : Set X} (h : IsHyperplane B A) :
    relRank B A = 1 := by
  rcases h with ⟨hBflat, hAflat, hssub, hmax⟩
  rcases exists_of_ssubset hssub with ⟨x, hxA, hxB⟩
  have hhull : flatHull (B ∪ {x}) = A := by
    have hsub : flatHull (B ∪ {x}) ⊆ A :=
      flatHull_minimal hAflat (union_subset hssub.subset (singleton_subset_iff.mpr hxA))
    rcases hmax (flatHull (B ∪ {x})) (isFlat_flatHull _)
      (subset_union_left.trans (subset_flatHull _)) hsub with hEq | hEq
    · exact absurd (hEq ▸ subset_flatHull _ (Or.inr rfl)) hxB
    · exact hEq
  apply le_antisymm
  · calc relRank B A ≤ #({x} : Set X) := relRank_le_mk_of_subset hhull.symm.subset
      _ = 1 := Cardinal.mk_singleton x
  · rcases exists_set_mk_eq_relRank B A with ⟨C, hAC, hC⟩
    rw [← hC]
    have hCne : C.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      subst hempty
      rw [union_empty, flatHull_eq_self hBflat] at hAC
      exact hxB (hAC hxA)
    exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr hCne.to_subtype)

/-- Proposition 2.5.19 ("if" direction): In an `‖A‖`-ranked liner, if `B ⊆ A` are flats with
    `‖A‖_B = 1`, then `B` is a hyperplane in `A`. -/
theorem isHyperplane_of_relRank_eq_one {A B : Set X}
    (hA : IsFlat A) (hB : IsFlat B) (hBA : B ⊆ A)
    (hX : IsKRanked X (rank A)) (h1 : relRank B A = 1) :
    IsHyperplane B A := by
  have hE : HasKExchange X (rank A) := (isKRanked_iff_hasKExchange _).mp hX
  have hBA_rank : rank (B ∪ A) = rank A := by rw [union_eq_right.mpr hBA]
  have hne : B ≠ A := by
    rintro rfl
    have h0 : relRank B B = 0 := by
      apply le_antisymm _ bot_le
      calc relRank B B ≤ #(∅ : Set X) := relRank_le_mk_of_subset (by simp [subset_flatHull])
        _ = 0 := by simp
    rw [h0] at h1
    exact zero_ne_one h1
  refine ⟨hB, hA, ssubset_iff_subset_ne.mpr ⟨hBA, hne⟩, fun C hC hBC hCA => ?_⟩
  by_cases hCB : C = B
  · exact Or.inl hCB
  · right
    rcases exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hBC, Ne.symm hCB⟩) with ⟨x, hxC, hxB⟩
    have hx_ind : IsRelIndependent B ({x} : Set X) := by
      intro z hz hmem
      rw [mem_singleton_iff] at hz
      subst hz
      rw [sdiff_self, union_empty, flatHull_eq_self hB] at hmem
      exact hxB hmem
    rcases exists_maximal_relIndependent B A (singleton_subset_iff.mpr (hCA hxC)) hx_ind with
      ⟨M, hxM, hMmax⟩
    have hMcard : #M = 1 := by
      rw [← h1]
      exact mk_eq_relRank_of_isMaximalRelIndependent (hBA_rank.symm ▸ hE) hMmax
    have hMeq : M = {x} := by
      have hsub : M.Subsingleton := Cardinal.mk_le_one_iff_set_subsingleton.mp hMcard.le
      ext z
      exact ⟨fun hz => hsub hz (hxM rfl), fun hz => hz ▸ hxM rfl⟩
    have hA_sub : A ⊆ flatHull (B ∪ M) :=
      subset_flatHull_union_of_isMaximalRelIndependent (hBA_rank.symm ▸ hE) hMmax
    rw [hMeq] at hA_sub
    exact Subset.antisymm hCA
      (hA_sub.trans (flatHull_minimal hC (union_subset hBC (singleton_subset_iff.mpr hxC))))

/-- Proposition 2.5.19 (full equivalence for an `‖A‖`-ranked liner). -/
theorem isHyperplane_iff_relRank_eq_one {A B : Set X}
    (hA : IsFlat A) (hB : IsFlat B) (hBA : B ⊆ A) (hX : IsKRanked X (rank A)) :
    IsHyperplane B A ↔ relRank B A = 1 :=
  ⟨relRank_eq_one_of_isHyperplane, isHyperplane_of_relRank_eq_one hA hB hBA hX⟩

end Liner
