import LeanGeom.Liner.Completion.KuiperDembowski

/-!
# Characterizing Completely Regular Liners (Chapter 8, §8.6)

- Theorem 8.6.1:
  - `isCompletelyRegular_tfae` (equivalences (1)–(3) for non-projective liners)
  - `isCompletelyRegular_tfae_of_finite` (equivalences (1)–(4) for finite non-projective liners)
  - `isCompletelyRegular_tfae_of_finite_four_long` (equivalences (1)–(5) for finite 4-long
    non-projective liners)
-/

open Cardinal

namespace Liner

section CompletelyRegularChar

variable {X : Type u} [Liner X]

/-- Transport `IsBolyaiLine` across a `LinerEquiv`. -/
private lemma isBolyaiLine_image_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) (L : Set X) :
    IsBolyaiLine (e '' L) ↔ IsBolyaiLine L := by
  constructor
  · rintro ⟨hLe, hpar⟩
    have hL : IsLine L := (e.isLine_image_iff L).mp hLe
    refine ⟨hL, fun x hxL => ?_⟩
    have hex : e x ∉ e '' L := fun ⟨y, hyL, hEq⟩ => hxL (e.injective hEq ▸ hyL)
    obtain ⟨Λ, hΛ, hexΛ, hΛsub⟩ := hpar (e x) hex
    refine ⟨e.symm '' Λ, (e.symm.isLine_image_iff Λ).mpr hΛ,
      ⟨e x, hexΛ, e.symm_apply_apply x⟩, fun z hz => ?_⟩
    obtain ⟨w, hwΛ, rfl⟩ := hz
    have hw := hΛsub hwΛ
    have hw1 : e.symm w ∈ flatHull (insert x L) := by
      have hEq : e '' flatHull (insert x L) = flatHull (insert (e x) (e '' L)) := by
        rw [image_flatHull, Set.image_insert_eq]
      have hmem : w ∈ e '' flatHull (insert x L) := hEq ▸ hw.1
      obtain ⟨u, hu, rfl⟩ := hmem
      exact (show e.symm.toFun (e.toFun u) = u from e.symm_apply_apply u).symm ▸ hu
    have hw2 : e.symm w ∉ L := fun h =>
      hw.2 ⟨e.symm w, h, e.apply_symm_apply w⟩
    exact ⟨hw1, hw2⟩
  · rintro ⟨hL, hpar⟩
    refine ⟨(e.isLine_image_iff L).mpr hL, fun y hyL => ?_⟩
    have hsym : e.symm y ∉ L := fun h => hyL ⟨e.symm y, h, e.apply_symm_apply y⟩
    obtain ⟨Λ, hΛ, hyΛ, hΛsub⟩ := hpar (e.symm y) hsym
    refine ⟨e '' Λ, (e.isLine_image_iff Λ).mpr hΛ, ⟨e.symm y, hyΛ, e.apply_symm_apply y⟩,
      fun z hz => ?_⟩
    obtain ⟨u, huΛ, rfl⟩ := hz
    have hu := hΛsub huΛ
    have hu1 : e u ∈ flatHull (insert y (e '' L)) := by
      have hEq : e '' flatHull (insert (e.symm y) L) = flatHull (insert y (e '' L)) := by
        rw [image_flatHull, Set.image_insert_eq, e.apply_symm_apply]
      exact hEq ▸ ⟨u, hu.1, rfl⟩
    have hu2 : e u ∉ e '' L := fun ⟨v, hvL, hEq⟩ => hu.2 (e.injective hEq ▸ hvL)
    exact ⟨hu1, hu2⟩

/-- Transport `IsBiBolyai` across a `LinerEquiv`. -/
private lemma isBiBolyai_of_equiv {Y : Type u} [Liner Y] (e : LinerEquiv X Y)
    (hBB : IsBiBolyai Y) : IsBiBolyai X := by
  intro A B hconc hBA hBB' L hL hLsub
  have hconc' : Concurrent (e '' A) (e '' B) := by
    refine ⟨(e.isLine_image_iff A).mpr hconc.1, (e.isLine_image_iff B).mpr hconc.2.1, ?_⟩
    obtain ⟨o, ⟨hoA, hoB⟩, huniq⟩ := hconc.2.2
    refine ⟨e o, ⟨⟨o, hoA, rfl⟩, ⟨o, hoB, rfl⟩⟩, ?_⟩
    rintro y ⟨⟨a, haA, rfl⟩, ⟨b, hbB, hEq⟩⟩
    have hab : a = b := e.injective hEq.symm
    exact congrArg e (huniq a ⟨haA, hab ▸ hbB⟩)
  have hLsub' : e '' L ⊆ flatHull (e '' A ∪ e '' B) := by
    rw [← Set.image_union, ← image_flatHull]
    exact Set.image_mono hLsub
  have hBL' : IsBolyaiLine (e '' L) :=
    hBB (e '' A) (e '' B) hconc' ((isBolyaiLine_image_iff e A).mpr hBA)
      ((isBolyaiLine_image_iff e B).mpr hBB') (e '' L) ((e.isLine_image_iff L).mpr hL) hLsub'
  exact (isBolyaiLine_image_iff e L).mp hBL'

/-- **Theorem 8.6.1** (general part).
For a non-projective liner `X`, the following conditions are equivalent:
1. `X` is completely regular;
2. `X` is regular, para-Playfair, and has a projective completion;
3. `X` is regular and has a projective completion `Y` with flat horizon `Y \ X`. -/
theorem isCompletelyRegular_tfae (hNotProj : ¬ IsProjective X) :
    List.TFAE [
      IsCompletelyRegular X,
      IsRegular X ∧ IsParaPlayfair X ∧ HasProjectiveCompletion X,
      IsRegular X ∧ ∃ (Y : Type u) (_ : Liner Y) (S : Set Y),
        Nonempty (LinerEquiv X S) ∧ IsProjectiveCompletion S ∧ IsFlat (Set.univ \ S)
    ] := by
  tfae_have 1 → 2 := fun hCR =>
    ⟨isRegular_of_isCompletelyRegular hCR,
     isParaPlayfair_of_isCompletelyRegular hCR,
     hasProjectiveCompletion_of_isCompletelyRegular hCR hNotProj⟩
  tfae_have 2 → 3 := by
    rintro ⟨hReg, hPP, ⟨Y, instY, S, ⟨e⟩, hPC⟩⟩
    have hPPS : IsParaPlayfair S := e.isParaPlayfair_iff.mp hPP
    exact ⟨hReg, Y, instY, S, ⟨e⟩, hPC, (isParaPlayfair_iff_isFlat_horizon hPC).mp hPPS⟩
  tfae_have 3 → 1 := by
    rintro ⟨hReg, Y, instY, S, ⟨e⟩, hPC, hHflat⟩
    have hRegS : IsRegular S := (regularity_invariance e 0).1.mp hReg
    have hPPS : IsParaPlayfair S := (isParaPlayfair_iff_isFlat_horizon hPC).mpr hHflat
    have hPP : IsParaPlayfair X := e.isParaPlayfair_iff.mpr hPPS
    have hBBS : IsBiBolyai S := by
      intro A B hconc hBA hBB L hL hLsub
      let P₀ : Set S := flatHull (A ∪ B)
      have hP₀ : IsPlane P₀ := hconc.isPlane_flatHull_union
      have hrk3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set S) :=
        hP₀.2 ▸ rank_mono (Set.subset_univ P₀)
      have hA_sub : A ⊆ P₀ := Set.subset_union_left.trans (subset_flatHull _)
      have hB_sub : B ⊆ P₀ := Set.subset_union_right.trans (subset_flatHull _)
      obtain ⟨xb, hxbB, hxbA⟩ := hconc.symm.exists_mem_not_mem
      obtain ⟨xa, hxaA, hxaB⟩ := hconc.exists_mem_not_mem
      obtain ⟨A', hA'line, _, hA'sub, hA'disj⟩ :=
        (isBolyaiLine_iff_planes hconc.1).mp hBA P₀ hP₀ hA_sub xb ⟨hB_sub hxbB, hxbA⟩
      obtain ⟨B', hB'line, _, hB'sub, hB'disj⟩ :=
        (isBolyaiLine_iff_planes hconc.2.1).mp hBB P₀ hP₀ hB_sub xa ⟨hA_sub hxaA, hxaB⟩
      let H : Set Y := Set.univ \ S
      let AY : Set Y := flatHull (Subtype.val '' A : Set Y)
      let A'Y : Set Y := flatHull (Subtype.val '' A' : Set Y)
      let BY : Set Y := flatHull (Subtype.val '' B : Set Y)
      let B'Y : Set Y := flatHull (Subtype.val '' B' : Set Y)
      let LY : Set Y := flatHull (Subtype.val '' L : Set Y)
      let P₀Y : Set Y := flatHull (Subtype.val '' P₀ : Set Y)
      have hAY := ambient_line_of_subliner_line hconc.1
      have hA'Y := ambient_line_of_subliner_line hA'line
      have hBY := ambient_line_of_subliner_line hconc.2.1
      have hB'Y := ambient_line_of_subliner_line hB'line
      have hLY := ambient_line_of_subliner_line hL
      have hAY_sub : AY ⊆ P₀Y := flatHull_mono (Set.image_mono hA_sub)
      have hA'Y_sub : A'Y ⊆ P₀Y := flatHull_mono (Set.image_mono hA'sub)
      have hBY_sub : BY ⊆ P₀Y := flatHull_mono (Set.image_mono hB_sub)
      have hB'Y_sub : B'Y ⊆ P₀Y := flatHull_mono (Set.image_mono hB'sub)
      have hLY_sub : LY ⊆ P₀Y := flatHull_mono (Set.image_mono hLsub)
      have hP₀Y_plane : IsPlane P₀Y := by
        refine ⟨isFlat_flatHull _, le_antisymm ?_ ?_⟩
        · obtain ⟨C, hCspan, hCmk⟩ := exists_set_mk_eq_rank P₀
          have hsub : Subtype.val '' P₀ ⊆ flatHull (Subtype.val '' C : Set Y) :=
            (Set.image_mono hCspan).trans (image_flatHull_subset_flatHull_image C)
          calc rank P₀Y = rank (Subtype.val '' P₀) := rank_flatHull _
            _ ≤ #(Subtype.val '' C : Set Y) := rank_le_mk_of_subset_flatHull hsub
            _ = #C := Cardinal.mk_image_eq Subtype.val_injective
            _ = 3 := hCmk.trans hP₀.2
        · have hxbnotAY : xb.1 ∉ AY := fun h => hxbA (hAY.2 ▸ h)
          have hPl := isPlane_flatHull_insert hAY.1 hxbnotAY
          have hsub : flatHull (insert xb.1 AY) ⊆ P₀Y :=
            flatHull_minimal (isFlat_flatHull _)
              (Set.insert_subset (subset_flatHull _ ⟨xb, hB_sub hxbB, rfl⟩) hAY_sub)
          exact hPl.2 ▸ rank_mono hsub
      obtain ⟨a, haAY, haA'Y⟩ := hPC.2.1.inter_nonempty_of_subset_plane hP₀Y_plane
        hAY.1 hA'Y.1 hAY_sub hA'Y_sub
      obtain ⟨b, hbBY, hbB'Y⟩ := hPC.2.1.inter_nonempty_of_subset_plane hP₀Y_plane
        hBY.1 hB'Y.1 hBY_sub hB'Y_sub
      have haH : a ∈ H := ⟨Set.mem_univ a, fun haS =>
        Set.eq_empty_iff_forall_notMem.mp hA'disj ⟨a, haS⟩
          ⟨hA'Y.2.subset (show (⟨a, haS⟩ : S) ∈ _ from haA'Y),
           hAY.2.subset (show (⟨a, haS⟩ : S) ∈ _ from haAY)⟩⟩
      have hbH : b ∈ H := ⟨Set.mem_univ b, fun hbS =>
        Set.eq_empty_iff_forall_notMem.mp hB'disj ⟨b, hbS⟩
          ⟨hB'Y.2.subset (show (⟨b, hbS⟩ : S) ∈ _ from hbB'Y),
           hBY.2.subset (show (⟨b, hbS⟩ : S) ∈ _ from hbBY)⟩⟩
      have hab : a ≠ b := by
        rintro rfl
        obtain ⟨o, ⟨hoA, hoB⟩, _⟩ := hconc.2.2
        have hoa : o.1 ≠ a := fun h => haH.2 (h ▸ o.2)
        have hEqY : AY = BY :=
          hAY.1.eq_of_mem_two hBY.1 (subset_flatHull _ ⟨o, hoA, rfl⟩) haAY
            (subset_flatHull _ ⟨o, hoB, rfl⟩) hbBY hoa
        exact hconc.ne (by rw [← hAY.2, ← hBY.2]; exact congrArg (Set.preimage Subtype.val) hEqY)
      have hlab_sub : line a b ⊆ P₀Y := hP₀Y_plane.1 a (hAY_sub haAY) b (hBY_sub hbBY)
      obtain ⟨c, hcLY, hcab⟩ := hPC.2.1.inter_nonempty_of_subset_plane hP₀Y_plane
        hLY.1 ⟨a, b, hab, rfl⟩ hLY_sub hlab_sub
      have hcH : c ∈ H := hHflat a haH b hbH hcab
      -- Show `Subtype.val ⁻¹' P₀Y ⊆ P₀` using the disjoint lines `A, A' ⊆ P₀`.
      have hP₀Y_pre : (Subtype.val : S → Y) ⁻¹' P₀Y ⊆ P₀ := by
        intro z hzP₀Y
        by_cases hzA : z ∈ A
        · exact hA_sub hzA
        by_cases hzA' : z ∈ A'
        · exact hA'sub hzA'
        obtain ⟨u, huA, _⟩ := hconc.1.exists_two_ne
        have huz : u.1 ≠ z.1 := fun h => hzA (Subtype.ext h ▸ huA)
        have hznotAY : z.1 ∉ AY := fun h => hzA (hAY.2 ▸ h)
        obtain ⟨v, hvuz, hvA'Y⟩ := hPC.2.1.inter_nonempty_of_subset_plane hP₀Y_plane
          ⟨u.1, z.1, huz, rfl⟩ hA'Y.1
          (hP₀Y_plane.1 u.1 (subset_flatHull _ ⟨u, hA_sub huA, rfl⟩) z.1 hzP₀Y) hA'Y_sub
        have hva : v ≠ a := by
          intro h; rw [h] at hvuz
          have hua : u.1 ≠ a := fun h' => haH.2 (h' ▸ u.2)
          have hEq : line u.1 a = AY := hAY.1.line_eq (subset_flatHull _ ⟨u, huA, rfl⟩) haAY hua
          exact hznotAY (hEq ▸ mem_line_right_of_mem hvuz hua)
        have hvS : v ∈ S := by
          by_contra hvnotS
          have hvH : v ∈ H := ⟨Set.mem_univ v, hvnotS⟩
          have hEq : line v a = A'Y := hA'Y.1.line_eq hvA'Y haA'Y hva
          obtain ⟨w, hwA', _⟩ := hA'line.exists_two_ne
          exact (hHflat v hvH a haH (hEq.symm.subset (subset_flatHull _ ⟨w, hwA', rfl⟩))).2 w.2
        have hvA' : (⟨v, hvS⟩ : S) ∈ A' := hA'Y.2 ▸ hvA'Y
        have huv : u ≠ ⟨v, hvS⟩ := fun h =>
          Set.eq_empty_iff_forall_notMem.mp hA'disj u ⟨h.symm ▸ hvA', huA⟩
        exact hP₀.1 u (hA_sub huA) ⟨v, hvS⟩ (hA'sub hvA') (mem_line_right_of_mem hvuz huv)
      -- Pick `x ∈ P₀ \ L`; then `Λ := Subtype.val ⁻¹' line x.1 c`
      -- is a line in `P₀` disjoint from `L`.
      obtain ⟨x, hxP₀, hxL⟩ : ∃ x ∈ P₀, x ∉ L := by
        by_contra h; push Not at h
        have hle2 : rank P₀ ≤ 2 :=
          (rank_mono h).trans ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2.le
        rw [hP₀.2] at hle2; exact absurd hle2 (by norm_num)
      have hxc : x.1 ≠ c := fun h => hcH.2 (h ▸ x.2)
      let Λ : Set S := (Subtype.val : S → Y) ⁻¹' line x.1 c
      have hΛline : IsLine Λ :=
        isLine_preimage_of_isCompletion hPC.1 ⟨x.1, c, hxc, rfl⟩
          (fun h => (flatHull_eq_self hHflat ▸ h (pair_subset_line x.1 c (Or.inl rfl))).2 x.2)
      have hΛsubP₀ : Λ ⊆ P₀ := fun z hz =>
        hP₀Y_pre (hP₀Y_plane.1 x.1 (subset_flatHull _ ⟨x, hxP₀, rfl⟩) c (hLY_sub hcLY) hz)
      have hLdisjΛ : L ∩ Λ = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hzL hzΛ
        have hzc : z.1 ≠ c := fun h => hcH.2 (h ▸ z.2)
        have hEq : line x.1 c = LY := by
          rw [← line_eq_of_mem hzΛ (pair_subset_line x.1 c (Or.inr rfl)) hzc,
            hLY.1.line_eq (subset_flatHull _ ⟨z, hzL, rfl⟩) hcLY hzc]
        exact hxL (hLY.2.subset (hEq.subset (pair_subset_line x.1 c (Or.inl rfl))))
      have hcop : Coplanar L Λ :=
        ⟨hL, hΛline, (rank_mono (Set.union_subset hLsub hΛsubP₀)).trans hP₀.2.le⟩
      exact (isBolyaiLine_iff_exists_disjoint_coplanar_of_isRegular hPPS hRegS hrk3 hL).mpr
        ⟨Λ, hΛline, hLdisjΛ, hcop⟩
    exact isCompletelyRegular_iff.mpr ⟨hReg, hPP, isBiBolyai_of_equiv e hBBS⟩
  tfae_finish

/-- **Theorem 8.6.1** (finite part).
For a finite non-projective liner `X`, the following conditions are equivalent:
1. `X` is completely regular;
2. `X` is regular, para-Playfair, and has a projective completion;
3. `X` is regular and has a projective completion `Y` with flat horizon `Y \ X`;
4. `X` is regular and para-Playfair. -/
theorem isCompletelyRegular_tfae_of_finite [Finite X] (hNotProj : ¬ IsProjective X) :
    List.TFAE [
      IsCompletelyRegular X,
      IsRegular X ∧ IsParaPlayfair X ∧ HasProjectiveCompletion X,
      IsRegular X ∧ ∃ (Y : Type u) (_ : Liner Y) (S : Set Y),
        Nonempty (LinerEquiv X S) ∧ IsProjectiveCompletion S ∧ IsFlat (Set.univ \ S),
      IsRegular X ∧ IsParaPlayfair X
    ] := by
  have h13 := isCompletelyRegular_tfae hNotProj
  tfae_have 1 ↔ 2 := h13.out 1 2
  tfae_have 2 ↔ 3 := h13.out 2 3
  tfae_have 2 → 4 := fun h => ⟨h.1, h.2.1⟩
  tfae_have 4 → 2 := by
    rintro ⟨hReg, hPP⟩
    have hPA : IsProaffine X := isProaffine_of_isProclus (isProclus_of_isParaPlayfair hPP)
    exact ⟨hReg, hPP, hasProjectiveCompletion_of_finite_proaffine_regular hNotProj hPA hReg⟩
  tfae_finish

/-- A flat plane `P` in a para-Playfair liner `X` is itself para-Playfair. -/
private lemma isParaPlayfair_subliner_of_isFlat (hPP : IsParaPlayfair X) {P : Set X}
    (hP : IsFlat P) : IsParaPlayfair P := by
  intro Q L Λ hQ hL hΛ hLQ hΛQ hdisj x hx
  have hL_amb := ambient_line_of_subliner_line hL
  have hΛ_amb := ambient_line_of_subliner_line hΛ
  let LY : Set X := flatHull (Subtype.val '' L : Set X)
  let ΛY : Set X := flatHull (Subtype.val '' Λ : Set X)
  let QY : Set X := Subtype.val '' Q
  have hQY_flat : IsFlat QY := by
    rintro _ ⟨a, haQ, rfl⟩ _ ⟨b, hbQ, rfl⟩ z hz
    have hzP : z ∈ P := hP a.1 a.2 b.1 b.2 hz
    exact ⟨⟨z, hzP⟩, hQ.1 a haQ b hbQ hz, rfl⟩
  have hQY_plane : IsPlane QY := by
    refine ⟨hQY_flat, le_antisymm ?_ ?_⟩
    · obtain ⟨B, hBspan, hBmk⟩ := exists_set_mk_eq_rank Q
      have hsub : QY ⊆ flatHull (Subtype.val '' B : Set X) :=
        (Set.image_mono hBspan).trans (image_flatHull_subset_flatHull_image B)
      calc rank QY ≤ #(Subtype.val '' B : Set X) := rank_le_mk_of_subset_flatHull hsub
        _ = #B := Cardinal.mk_image_eq Subtype.val_injective
        _ = 3 := hBmk.trans hQ.2
    · have hLY_sub : LY ⊆ QY := flatHull_minimal hQY_flat (Set.image_mono hLQ)
      have hxnotLY : x.1 ∉ LY := fun h => hx.2 (hL_amb.2 ▸ h)
      have hPl := isPlane_flatHull_insert hL_amb.1 hxnotLY
      have hsub : flatHull (insert x.1 LY) ⊆ QY :=
        flatHull_minimal hQY_flat (Set.insert_subset ⟨x, hx.1, rfl⟩ hLY_sub)
      exact hPl.2 ▸ rank_mono hsub
  have hLY_sub : LY ⊆ QY := flatHull_minimal hQY_flat (Set.image_mono hLQ)
  have hΛY_sub : ΛY ⊆ QY := flatHull_minimal hQY_flat (Set.image_mono hΛQ)
  have hdisjY : Disjoint LY ΛY := by
    rw [Set.disjoint_left]
    intro z hzL hzΛ
    have hzP : z ∈ P := by
      obtain ⟨w, _, rfl⟩ := hLY_sub hzL; exact w.2
    exact Set.disjoint_left.mp hdisj
      (hL_amb.2.subset (show (⟨z, hzP⟩ : P) ∈ _ from hzL))
      (hΛ_amb.2.subset (show (⟨z, hzP⟩ : P) ∈ _ from hzΛ))
  obtain ⟨M, ⟨hMline, hxM, hMsub⟩, hMuniq⟩ :=
    hPP QY LY ΛY hQY_plane hL_amb.1 hΛ_amb.1 hLY_sub hΛY_sub hdisjY x.1
      ⟨⟨x, hx.1, rfl⟩, fun h => hx.2 (hL_amb.2 ▸ h)⟩
  let MP : Set P := (Subtype.val : P → X) ⁻¹' M
  have hMP_line : IsLine MP := by
    obtain ⟨u, huM, v, hvM, huv⟩ := hMline.exists_two_ne
    obtain ⟨u', _, hu'eq⟩ := (hMsub huM).1
    obtain ⟨v', _, hv'eq⟩ := (hMsub hvM).1
    refine ⟨u', v', fun h => huv (hu'eq.symm.trans (congrArg Subtype.val h |>.trans hv'eq)), ?_⟩
    rw [line_subliner_eq_preimage, hu'eq, hv'eq, hMline.line_eq huM hvM huv]
  have hMP_mem : MP ∈ parallelLines Q L x := by
    refine ⟨hMP_line, hxM, fun z hz => ⟨?_, ?_⟩⟩
    · obtain ⟨w, hwQ, hweq⟩ := (hMsub hz).1
      exact Subtype.ext hweq ▸ hwQ
    · intro hzL
      exact (hMsub hz).2 (hL_amb.2.symm.subset hzL)
  refine ⟨MP, hMP_mem, fun M' hM' => ?_⟩
  have hM'_amb := ambient_line_of_subliner_line hM'.1
  let M'Y : Set X := flatHull (Subtype.val '' M' : Set X)
  have hM'Y_mem : M'Y ∈ parallelLines QY LY x.1 := by
    refine ⟨hM'_amb.1, subset_flatHull _ ⟨x, hM'.2.1, rfl⟩, fun z hz => ⟨?_, ?_⟩⟩
    · exact flatHull_minimal hQY_flat (Set.image_mono (fun w hwM' => (hM'.2.2 hwM').1)) hz
    · intro hzLY
      have hzP : z ∈ P := by
        obtain ⟨w, _, rfl⟩ := hLY_sub hzLY; exact w.2
      exact (hM'.2.2 (hM'_amb.2.subset (show (⟨z, hzP⟩ : P) ∈ _ from hz))).2
        (hL_amb.2.subset (show (⟨z, hzP⟩ : P) ∈ _ from hzLY))
  have hEqY : M'Y = M := hMuniq M'Y hM'Y_mem
  rw [← hM'_amb.2]
  exact congrArg (Set.preimage Subtype.val) hEqY

/-- **Theorem 8.6.1** (finite 4-long part).
For a finite 4-long non-projective liner `X`, the following conditions are equivalent:
1. `X` is completely regular;
2. `X` is regular, para-Playfair, and has a projective completion;
3. `X` is regular and has a projective completion `Y` with flat horizon `Y \ X`;
4. `X` is regular and para-Playfair;
5. `X` is para-Playfair. -/
theorem isCompletelyRegular_tfae_of_finite_four_long [Finite X]
    (hNotProj : ¬ IsProjective X) (h4 : IsLong X 4) :
    List.TFAE [
      IsCompletelyRegular X,
      IsRegular X ∧ IsParaPlayfair X ∧ HasProjectiveCompletion X,
      IsRegular X ∧ ∃ (Y : Type u) (_ : Liner Y) (S : Set Y),
        Nonempty (LinerEquiv X S) ∧ IsProjectiveCompletion S ∧ IsFlat (Set.univ \ S),
      IsRegular X ∧ IsParaPlayfair X,
      IsParaPlayfair X
    ] := by
  have h14 := isCompletelyRegular_tfae_of_finite hNotProj
  tfae_have 1 ↔ 2 := h14.out 1 2
  tfae_have 2 ↔ 3 := h14.out 2 3
  tfae_have 3 ↔ 4 := h14.out 3 4
  tfae_have 4 → 5 := And.right
  tfae_have 5 → 4 := by
    intro hPP
    refine ⟨?_, hPP⟩
    have hBB : IsBiBolyai X := by
      intro A B hconc hBA hBB' L hL hLsub
      let P : Set X := flatHull (A ∪ B)
      have hP : IsPlane P := hconc.isPlane_flatHull_union
      have hrk3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) :=
        hP.2 ▸ rank_mono (Set.subset_univ P)
      have hProcl : IsProclus X := isProclus_of_isParaPlayfair hPP
      have hEx3 : HasKExchange X 3 :=
        (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).2
      have hPrk3 : rank (Set.univ : Set P) = 3 :=
        (rank_univ_subliner_of_isFlat hP.1 (hP.2.symm ▸ hEx3)).trans hP.2
      have hPPP : IsParaPlayfair P := isParaPlayfair_subliner_of_isFlat hPP hP.1
      have hProclP : IsProclus P := isProclus_of_isParaPlayfair hPPP
      have h3P : IsLong P 3 := by
        rintro M ⟨a, b, hab, rfl⟩
        rw [mk_line_subliner_of_isFlat hP.1 a b]
        exact le_trans (by norm_num) (h4 _ ⟨a.1, b.1, fun h => hab (Subtype.ext h), rfl⟩)
      have h3regP : IsKRegular P 3 :=
        (isKRegular_iff_isKProregular_of_isLong_three h3P 3).mpr
          (isKProregular_three_of_isProclus hProclP)
      have hRegP : IsRegular P := isRegular_iff_isKRegular_rank_univ.mpr (hPrk3 ▸ h3regP)
      -- `P` is not projective because `A` is a Bolyai line in `P`.
      have hA_sub : A ⊆ P := Set.subset_union_left.trans (subset_flatHull _)
      have hB_sub : B ⊆ P := Set.subset_union_right.trans (subset_flatHull _)
      obtain ⟨xb, hxbB, hxbA⟩ := hconc.symm.exists_mem_not_mem
      obtain ⟨A', hA'line, _, hA'sub, hA'disj⟩ :=
        (isBolyaiLine_iff_planes hconc.1).mp hBA P hP hA_sub xb ⟨hB_sub hxbB, hxbA⟩
      have hNotProjP : ¬ IsProjective P := by
        intro hProjP
        let AP : Set P := (Subtype.val : P → X) ⁻¹' A
        let A'P : Set P := (Subtype.val : P → X) ⁻¹' A'
        have hAP : IsLine AP := by
          obtain ⟨u, hu, v, hv, huv⟩ := hconc.1.exists_two_ne
          refine ⟨⟨u, hA_sub hu⟩, ⟨v, hA_sub hv⟩, fun h => huv (congrArg Subtype.val h), ?_⟩
          rw [line_subliner_eq_preimage, hconc.1.line_eq hu hv huv]
        have hA'P : IsLine A'P := by
          obtain ⟨u, hu, v, hv, huv⟩ := hA'line.exists_two_ne
          refine ⟨⟨u, hA'sub hu⟩, ⟨v, hA'sub hv⟩, fun h => huv (congrArg Subtype.val h), ?_⟩
          rw [line_subliner_eq_preimage, hA'line.line_eq hu hv huv]
        obtain ⟨z, hz1, hz2⟩ := hProjP.inter_nonempty_of_subset_plane ⟨isFlat_univ, hPrk3⟩
          hAP hA'P (Set.subset_univ _) (Set.subset_univ _)
        exact Set.eq_empty_iff_forall_notMem.mp hA'disj z.1 ⟨hz2, hz1⟩
      -- By the finite `(4) → (1)` equivalence on `P`, `P` is completely regular, hence bi-Bolyai.
      have h41 : (IsRegular P ∧ IsParaPlayfair P) ↔ IsCompletelyRegular P :=
        (isCompletelyRegular_tfae_of_finite hNotProjP).out 4 1
      have hCRP : IsCompletelyRegular P := h41.mp ⟨hRegP, hPPP⟩
      have hBBP : IsBiBolyai P := isBiBolyai_of_isCompletelyRegular hCRP
      let AP : Set P := (Subtype.val : P → X) ⁻¹' A
      let BP : Set P := (Subtype.val : P → X) ⁻¹' B
      let LP : Set P := (Subtype.val : P → X) ⁻¹' L
      have hpre_line : ∀ {M : Set X}, IsLine M → M ⊆ P →
          IsLine ((Subtype.val : P → X) ⁻¹' M) := by
        intro M hM hMP
        obtain ⟨u, hu, v, hv, huv⟩ := hM.exists_two_ne
        refine ⟨⟨u, hMP hu⟩, ⟨v, hMP hv⟩, fun h => huv (congrArg Subtype.val h), ?_⟩
        rw [line_subliner_eq_preimage, hM.line_eq hu hv huv]
      have hAP : IsLine AP := hpre_line hconc.1 hA_sub
      have hBP : IsLine BP := hpre_line hconc.2.1 hB_sub
      have hLP : IsLine LP := hpre_line hL hLsub
      have hconcP : Concurrent AP BP := by
        refine ⟨hAP, hBP, ?_⟩
        obtain ⟨o, ⟨hoA, hoB⟩, huniq⟩ := hconc.2.2
        exact ⟨⟨o, hA_sub hoA⟩, ⟨hoA, hoB⟩, fun z ⟨hzA, hzB⟩ => Subtype.ext (huniq z.1 ⟨hzA, hzB⟩)⟩
      have hBAP : IsBolyaiLine AP := by
        refine (isBolyaiLine_iff_exists_disjoint_coplanar_of_isRegular hPPP hRegP hPrk3.ge hAP).mpr
          ⟨(Subtype.val : P → X) ⁻¹' A', hpre_line hA'line hA'sub, ?_,
            ⟨hAP, hpre_line hA'line hA'sub, (rank_mono (Set.subset_univ _)).trans hPrk3.le⟩⟩
        ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hz1 hz2
        exact Set.eq_empty_iff_forall_notMem.mp hA'disj z.1 ⟨hz2, hz1⟩
      have hBBP' : IsBolyaiLine BP := by
        obtain ⟨xa, hxaA, hxaB⟩ := hconc.exists_mem_not_mem
        obtain ⟨B', hB'line, _, hB'sub, hB'disj⟩ :=
          (isBolyaiLine_iff_planes hconc.2.1).mp hBB' P hP hB_sub xa ⟨hA_sub hxaA, hxaB⟩
        refine (isBolyaiLine_iff_exists_disjoint_coplanar_of_isRegular hPPP hRegP hPrk3.ge hBP).mpr
          ⟨(Subtype.val : P → X) ⁻¹' B', hpre_line hB'line hB'sub, ?_,
            ⟨hBP, hpre_line hB'line hB'sub, (rank_mono (Set.subset_univ _)).trans hPrk3.le⟩⟩
        ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hz1 hz2
        exact Set.eq_empty_iff_forall_notMem.mp hB'disj z.1 ⟨hz2, hz1⟩
      have hLP_sub : LP ⊆ flatHull (AP ∪ BP) := by
        have hPlP : IsPlane (flatHull (AP ∪ BP)) := hconcP.isPlane_flatHull_union
        have h3rkP : IsKRanked P 3 :=
          (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProclP)).1
        have hEq : flatHull (AP ∪ BP) = Set.univ :=
          h3rkP _ Set.univ hPlP.1 isFlat_univ (Set.subset_univ _) (hPlP.2.trans hPrk3.symm)
            (by rw [hPlP.2]; simp) hPlP.2.le
        rw [hEq]; exact Set.subset_univ _
      have hBLP : IsBolyaiLine LP := hBBP AP BP hconcP hBAP hBBP' LP hLP hLP_sub
      obtain ⟨L'P, hL'P, hL'P_disj, _⟩ :=
        exists_disjoint_coplanar_of_isBolyaiLine hPrk3.ge hBLP
      have hL'_amb := ambient_line_of_subliner_line hL'P
      let L' : Set X := flatHull (Subtype.val '' L'P : Set X)
      have hL'_sub : L' ⊆ P := flatHull_minimal hP.1 (fun _ ⟨w, _, h⟩ => h ▸ w.2)
      have hLdisjL' : L ∩ L' = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hzL hzL'
        have hzP : z ∈ P := hLsub hzL
        exact Set.eq_empty_iff_forall_notMem.mp hL'P_disj ⟨z, hzP⟩
          ⟨hzL, hL'_amb.2.subset (show (⟨z, hzP⟩ : P) ∈ _ from hzL')⟩
      have hcop : Coplanar L L' :=
        ⟨hL, hL'_amb.1, (rank_mono (Set.union_subset hLsub hL'_sub)).trans hP.2.le⟩
      exact (isBolyaiLine_iff_exists_disjoint_coplanar_of_isLong_four h4 hPP hrk3 hL).mpr
        ⟨L', hL'_amb.1, hLdisjL', hcop⟩
    exact isRegular_of_isLong_four_isParaPlayfair_isBiBolyai h4 hPP hBB
  tfae_finish

end CompletelyRegularChar

end Liner
