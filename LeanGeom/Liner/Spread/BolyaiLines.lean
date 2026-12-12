import LeanGeom.Liner.Spread.ParaPlayfair

/-!
# Bolyai Lines in Liners (Chapter 7, §7.2)

This file defines Bolyai lines (Definition 7.2.1) and establishes their characterizations:
- Plane characterization of Bolyai lines (Exercise 7.2.2).
- A liner is Bolyai iff every line is Bolyai, and Playfair iff Proclus and every line is
  Bolyai (Proposition 7.2.3).
- In a para-Playfair regular liner of rank `≥ 3`, a line is Bolyai iff it is disjoint from
  some coplanar line (Proposition 7.2.4).
-/

universe u

namespace Liner

open scoped Cardinal

variable {X : Type u} [Liner X]

/-- **Definition 7.2.1.** A line `L` in a liner `X` is *Bolyai* if for every `x ∉ L`
there exists a line `Λ` such that `x ∈ Λ ⊆ flatHull (insert x L) \ L`. -/
def IsBolyaiLine (L : Set X) : Prop :=
  IsLine L ∧ ∀ x : X, x ∉ L → ∃ Λ : Set X, IsLine Λ ∧ x ∈ Λ ∧ Λ ⊆ flatHull (insert x L) \ L

/-- **Exercise 7.2.2.** A line `L` is Bolyai iff for every plane `P` containing `L` and
every `x ∈ P \ L`, there exists a line `Λ ⊆ P` with `x ∈ Λ` and `Λ ∩ L = ∅`. -/
theorem isBolyaiLine_iff_planes {L : Set X} (hL : IsLine L) :
    IsBolyaiLine L ↔ ∀ P : Set X, IsPlane P → L ⊆ P → ∀ x ∈ P \ L,
      ∃ Λ : Set X, IsLine Λ ∧ x ∈ Λ ∧ Λ ⊆ P ∧ Λ ∩ L = ∅ := by
  constructor
  · rintro ⟨_, hB⟩ P hP hLP x ⟨hxP, hxL⟩
    obtain ⟨Λ, hΛ, hxΛ, hsub⟩ := hB x hxL
    refine ⟨Λ, hΛ, hxΛ, ?_, ?_⟩
    · exact Set.Subset.trans (fun z hz => (hsub hz).1)
        (flatHull_minimal hP.1 (Set.insert_subset hxP hLP))
    · ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hzΛ => (hsub hzΛ).2
  · intro h
    refine ⟨hL, fun x hxL => ?_⟩
    have hP : IsPlane (flatHull (insert x L)) := isPlane_flatHull_insert hL hxL
    have hLP : L ⊆ flatHull (insert x L) :=
      Set.Subset.trans (Set.subset_insert x L) (subset_flatHull _)
    have hxP : x ∈ flatHull (insert x L) := subset_flatHull _ (Set.mem_insert x L)
    obtain ⟨Λ, hΛ, hxΛ, hΛP, hdisj⟩ := h _ hP hLP x ⟨hxP, hxL⟩
    exact ⟨Λ, hΛ, hxΛ, fun z hz => ⟨hΛP hz, fun hzL => not_mem_of_inter_eq_empty hdisj hz hzL⟩⟩

/-- A liner `X` is Bolyai iff every line in `X` is Bolyai. -/
theorem isBolyai_iff_forall_isBolyaiLine :
    IsBolyai X ↔ ∀ L : Set X, IsLine L → IsBolyaiLine L := by
  constructor
  · intro hB L hL
    rw [isBolyaiLine_iff_planes hL]
    intro P hP hLP x hx
    obtain ⟨Λ, hΛ, hxΛ, hsub⟩ := hB P L hP hL hLP x hx
    refine ⟨Λ, hΛ, hxΛ, fun z hz => (hsub hz).1, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hzΛ => (hsub hzΛ).2
  · intro h P L hP hL hLP x hx
    obtain ⟨Λ, hΛ, hxΛ, hΛP, hdisj⟩ := (isBolyaiLine_iff_planes hL).mp (h L hL) P hP hLP x hx
    exact ⟨Λ, hΛ, hxΛ, fun z hz => ⟨hΛP hz, fun hzL => not_mem_of_inter_eq_empty hdisj hz hzL⟩⟩

/-- **Proposition 7.2.3.** For a liner `X`, being Playfair, being Proclus and Bolyai, and
being Proclus with every line Bolyai are equivalent. -/
theorem playfair_bolyai_tfae :
    List.TFAE [IsPlayfair X, IsProclus X ∧ IsBolyai X,
      IsProclus X ∧ ∀ L : Set X, IsLine L → IsBolyaiLine L] := by
  tfae_have 1 → 2 := fun h => ⟨isProclus_of_isPlayfair h, isBolyai_of_isPlayfair h⟩
  tfae_have 2 → 3 := fun ⟨hP, hB⟩ => ⟨hP, isBolyai_iff_forall_isBolyaiLine.mp hB⟩
  tfae_have 3 → 1 := by
    rintro ⟨hP, hL⟩ P L hPl hLine hLP x hx
    have hB : IsBolyai X := isBolyai_iff_forall_isBolyaiLine.mpr hL
    obtain ⟨Λ, hΛ⟩ := hB P L hPl hLine hLP x hx
    exact ⟨Λ, hΛ, fun Λ' hΛ' => hP P L hPl hLine hLP x hx hΛ' hΛ⟩
  tfae_finish

/-- Helper: in any liner of rank `≥ 3`, a Bolyai line has a disjoint coplanar line. -/
theorem exists_disjoint_coplanar_of_isBolyaiLine
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) {L : Set X} (hB : IsBolyaiLine L) :
    ∃ Λ : Set X, IsLine Λ ∧ L ∩ Λ = ∅ ∧ Coplanar L Λ := by
  have hx_ex : ∃ x : X, x ∉ L := by
    by_contra h
    push Not at h
    have hLu : L = Set.univ := Set.eq_univ_iff_forall.mpr h
    have h2 : rank L = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hB.1).2
    rw [hLu] at h2
    rw [h2] at hrk
    exact absurd hrk (by norm_num)
  obtain ⟨x, hxL⟩ := hx_ex
  obtain ⟨Λ, hΛ, _, hsub⟩ := hB.2 x hxL
  have hdisj : L ∩ Λ = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hzL hzΛ => (hsub hzΛ).2 hzL
  have hP : IsPlane (flatHull (insert x L)) := isPlane_flatHull_insert hB.1 hxL
  have hcop : rank (L ∪ Λ) ≤ 3 := by
    have hU : L ∪ Λ ⊆ flatHull (insert x L) :=
      Set.union_subset (Set.Subset.trans (Set.subset_insert x L) (subset_flatHull _))
        (fun z hz => (hsub hz).1)
    exact hP.2 ▸ rank_mono hU
  exact ⟨Λ, hΛ, hdisj, hB.1, hΛ, hcop⟩

/-- **Proposition 7.2.4.** A line `L` in a para-Playfair regular liner `X` of rank `≥ 3`
is Bolyai iff there exists a line `Λ` disjoint from `L` and coplanar with `L`. -/
theorem isBolyaiLine_iff_exists_disjoint_coplanar_of_isRegular (hPP : IsParaPlayfair X)
    (hReg : IsRegular X) (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {L : Set X} (hL : IsLine L) :
    IsBolyaiLine L ↔ ∃ Λ : Set X, IsLine Λ ∧ L ∩ Λ = ∅ ∧ Coplanar L Λ := by
  constructor
  · exact exists_disjoint_coplanar_of_isBolyaiLine hrk
  · rintro ⟨Λ, hΛ, hdisj_eq, _, _, hcop⟩
    have hProreg : IsProregular X := (isProregular_and_isWeaklyRegular_of_isRegular hReg).1
    have hWR : IsWeaklyRegular X := (isProregular_and_isWeaklyRegular_of_isRegular hReg).2
    have hRk : IsRanked X := (isRanked_and_hasExchange_of_isProregular hProreg).1
    have hWM : IsWeaklyModular X := fun _ _ hA hB hAB =>
      isModularPair_of_isWeaklyRegular_of_isRanked hWR hRk hA hB hAB
    have hdisj : Disjoint L Λ := Set.disjoint_iff_inter_eq_empty.mpr hdisj_eq
    refine ⟨hL, fun x hxL => ?_⟩
    by_cases hxP : x ∈ flatHull (L ∪ Λ)
    · have hP₀ : IsPlane (flatHull (L ∪ Λ)) := by
        refine ⟨isFlat_flatHull _, le_antisymm (by rw [rank_flatHull]; exact hcop) ?_⟩
        obtain ⟨y, hyΛ, _, _, _⟩ := hΛ.exists_two_ne
        have hyL : y ∉ L := Set.disjoint_right.mp hdisj hyΛ
        have hPy : IsPlane (flatHull (insert y L)) := isPlane_flatHull_insert hL hyL
        calc (3 : Cardinal.{u}) = rank (flatHull (insert y L)) := hPy.2.symm
          _ = rank (insert y L) := rank_flatHull _
          _ ≤ rank (L ∪ Λ) := rank_mono (Set.insert_subset (Or.inr hyΛ) Set.subset_union_left)
          _ = rank (flatHull (L ∪ Λ)) := (rank_flatHull _).symm
      have hLP₀ : L ⊆ flatHull (L ∪ Λ) :=
        Set.Subset.trans Set.subset_union_left (subset_flatHull _)
      have hΛP₀ : Λ ⊆ flatHull (L ∪ Λ) :=
        Set.Subset.trans Set.subset_union_right (subset_flatHull _)
      obtain ⟨Lx, hLx, _⟩ := hPP _ L Λ hP₀ hL hΛ hLP₀ hΛP₀ hdisj x ⟨hxP, hxL⟩
      have heq : flatHull (L ∪ Λ) = flatHull (insert x L) :=
        plane_eq_flatHull_insert_of_isKRanked_three (hRk.isKRanked 3) hP₀ hL hLP₀ hxP hxL
      exact ⟨Lx, hLx.1, hLx.2.1, heq ▸ hLx.2.2⟩
    · obtain ⟨Lx, hLx_line, hxLx, hLx_par⟩ :=
        exists_parallel_line_of_disjoint_coplanar_not_mem hWM hL hΛ hdisj hcop hxP
      refine ⟨Lx, hLx_line, hxLx, fun z hz => ⟨hLx_par.1 x hxLx hz, fun hzL => ?_⟩⟩
      have heq : Lx = L := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLx_line)
        (isFlat_of_isLine hL) ⟨z, hz, hzL⟩).mp hLx_par
      exact hxL (heq ▸ hxLx)

/-- Helper: in a 3-ranked liner, if `P₀` is a plane, `L ⊆ P₀` is a line, and `x ∉ P₀`,
then `flatHull (insert x L) ∩ P₀ = L`. -/
private theorem flatHull_insert_inter_plane_eq_line_of_isKRanked_three (h3rk : IsKRanked X 3)
    {P₀ L : Set X} (hP₀ : IsPlane P₀) (hL : IsLine L) (hLP₀ : L ⊆ P₀) {x : X} (hx : x ∉ P₀) :
    flatHull (insert x L) ∩ P₀ = L := by
  ext z
  constructor
  · rintro ⟨hzP, hzP₀⟩
    by_contra hzL
    have hP : IsPlane (flatHull (insert x L)) :=
      isPlane_flatHull_insert hL (fun h => hx (hLP₀ h))
    have hLP : L ⊆ flatHull (insert x L) :=
      Set.Subset.trans (Set.subset_insert x L) (subset_flatHull _)
    have heq : flatHull (insert x L) = flatHull (insert z L) :=
      plane_eq_flatHull_insert_of_isKRanked_three h3rk hP hL hLP hzP hzL
    have hx_in : x ∈ flatHull (insert z L) := heq ▸ subset_flatHull _ (Set.mem_insert x L)
    exact hx (flatHull_minimal hP₀.1 (Set.insert_subset hzP₀ hLP₀) hx_in)
  · intro hzL
    exact ⟨subset_flatHull _ (Set.mem_insert_of_mem x hzL), hLP₀ hzL⟩

/-- **Proposition 7.2.5 (4-long version).** A line `L` in a 4-long para-Playfair liner `X`
of rank `≥ 3` is Bolyai iff there exists a line `L'` disjoint from `L` and coplanar with `L`.
(Note: the textbook states this for 3-long liners, but Case 2 of its proof invokes
`|I ∩ line z y'| ≤ 1` for `y' ≠ y` without `c ∈ line x y'`. Under `IsLong X 4`, which is
all that is needed for Theorem 7.3.2, a pigeonhole argument on two parallel lines `Λ₁, Λ₂`
and three points of `L` closes the proof cleanly.) -/
theorem isBolyaiLine_iff_exists_disjoint_coplanar_of_isLong_four (h4 : IsLong X 4)
    (hPP : IsParaPlayfair X) (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {L : Set X} (hL : IsLine L) :
    IsBolyaiLine L ↔ ∃ L' : Set X, IsLine L' ∧ L ∩ L' = ∅ ∧ Coplanar L L' := by
  constructor
  · exact exists_disjoint_coplanar_of_isBolyaiLine hrk
  · rintro ⟨L', hL', hdisj_eq, _, _, hcop⟩
    have h3 : IsLong X 3 := fun S hS => le_trans (by norm_num) (h4 S hS)
    have hProclus : IsProclus X := isProclus_of_isParaPlayfair hPP
    have hPA : IsProaffine X := isProaffine_of_isProclus hProclus
    have h3pr : IsKProregular X 3 := isKProregular_three_of_isProclus hProclus
    have h3rk : IsKRanked X 3 := (isKRanked_and_hasKExchange_of_isKProregular h3pr).1
    have hdisj : Disjoint L L' := Set.disjoint_iff_inter_eq_empty.mpr hdisj_eq
    set P₀ := flatHull (L ∪ L')
    have hP₀ : IsPlane P₀ := by
      refine ⟨isFlat_flatHull _, le_antisymm (by rw [rank_flatHull]; exact hcop) ?_⟩
      obtain ⟨y, hyL', _, _, _⟩ := hL'.exists_two_ne
      have hyL : y ∉ L := Set.disjoint_right.mp hdisj hyL'
      have hPy : IsPlane (flatHull (insert y L)) := isPlane_flatHull_insert hL hyL
      calc (3 : Cardinal.{u}) = rank (flatHull (insert y L)) := hPy.2.symm
        _ = rank (insert y L) := rank_flatHull _
        _ ≤ rank (L ∪ L') := rank_mono (Set.insert_subset (Or.inr hyL') Set.subset_union_left)
        _ = rank P₀ := (rank_flatHull _).symm
    have hLP₀ : L ⊆ P₀ := Set.Subset.trans Set.subset_union_left (subset_flatHull _)
    have hL'P₀ : L' ⊆ P₀ := Set.Subset.trans Set.subset_union_right (subset_flatHull _)
    refine ⟨hL, fun x hxL => ?_⟩
    set P := flatHull (insert x L)
    have hP : IsPlane P := isPlane_flatHull_insert hL hxL
    have hLP : L ⊆ P := Set.Subset.trans (Set.subset_insert x L) (subset_flatHull _)
    have hxP : x ∈ P := subset_flatHull _ (Set.mem_insert x L)
    by_cases hxP₀ : x ∈ P₀
    · obtain ⟨Lx, hLx, _⟩ := hPP P₀ L L' hP₀ hL hL' hLP₀ hL'P₀ hdisj x ⟨hxP₀, hxL⟩
      have heq : P₀ = P :=
        plane_eq_flatHull_insert_of_isKRanked_three h3rk hP₀ hL hLP₀ hxP₀ hxL
      exact ⟨Lx, hLx.1, hLx.2.1, heq ▸ hLx.2.2⟩
    · have hP_inter_P₀ : P ∩ P₀ = L :=
        flatHull_insert_inter_plane_eq_line_of_isKRanked_three h3rk hP₀ hL hLP₀ hxP₀
      obtain ⟨y, hyL', _, _, _⟩ := hL'.exists_two_ne
      have hyP₀ : y ∈ P₀ := hL'P₀ hyL'
      have hyL : y ∉ L := Set.disjoint_right.mp hdisj hyL'
      have hxy : x ≠ y := fun h => hxP₀ (h ▸ hyP₀)
      obtain ⟨c, hc_xy, hcx, hcy⟩ := h3.exists_third_point hxy
      have hcP : c ∉ P := by
        intro hcP
        have hyP : y ∈ P := hP.1 x hxP c hcP (mem_line_right_of_mem hc_xy hcx.symm)
        exact hyL (hP_inter_P₀ ▸ ⟨hyP, hyP₀⟩)
      have hcP₀ : c ∉ P₀ := by
        intro hcP₀
        exact hxP₀ (hP₀.1 y hyP₀ c hcP₀ (mem_line_left_of_mem hc_xy hcy.symm))
      set I : Set X := {p ∈ P₀ | line p c ∩ P = ∅}
      have hI_sub : ∀ z ∈ L, (I ∩ line y z).Subsingleton := by
        intro z hzL
        have hczx : c ∉ line z x := fun h => hcP (hP.1 z (hLP hzL) x hxP h)
        obtain ⟨u, _, hu⟩ := hPA z x y c ⟨hc_xy, hczx⟩
        intro p₁ hp₁ p₂ hp₂
        have hp₁_eq : p₁ = u := by
          by_contra hne
          obtain ⟨q, hq1, hq2⟩ := hu p₁ ⟨line_comm y z ▸ hp₁.2, hne⟩
          exact not_mem_of_inter_eq_empty hp₁.1.2 hq1 (hP.1 z (hLP hzL) x hxP hq2)
        have hp₂_eq : p₂ = u := by
          by_contra hne
          obtain ⟨q, hq1, hq2⟩ := hu p₂ ⟨line_comm y z ▸ hp₂.2, hne⟩
          exact not_mem_of_inter_eq_empty hp₂.1.2 hq1 (hP.1 z (hLP hzL) x hxP hq2)
        exact hp₁_eq.trans hp₂_eq.symm
      -- Pick 3 distinct points `z₁, z₂, z₃ ∈ L` and 2 distinct lines `Λ₁, Λ₂ ⊆ P₀ \ L`.
      obtain ⟨z₁, hz₁L, z₂, hz₂L, hz₁₂⟩ := hL.exists_two_ne
      have h2lt_L : (2 : Cardinal.{u}) < #L := lt_of_lt_of_le (by norm_num) (h3 L hL)
      obtain ⟨z₃, hz₃L, hz₃₁, hz₃₂⟩ := exists_third_ne_of_two_lt_mk h2lt_L z₁ z₂
      have hyz₁ : y ≠ z₁ := fun h => hyL (h ▸ hz₁L)
      have h4_yz₁ : (4 : Cardinal.{u}) ≤ #(line y z₁) := h4 (line y z₁) ⟨y, z₁, hyz₁, rfl⟩
      obtain ⟨a₁, ha₁_yz₁, ha₁y, ha₁z₁⟩ := h3.exists_third_point hyz₁
      have h3lt_yz₁ : (3 : Cardinal.{u}) < #(line y z₁) := lt_of_lt_of_le (by norm_num) h4_yz₁
      have ha₂_ex : ∃ a₂ ∈ line y z₁, a₂ ≠ y ∧ a₂ ≠ z₁ ∧ a₂ ≠ a₁ := by
        by_contra h
        push Not at h
        have hsub : line y z₁ ⊆ ({y, z₁, a₁} : Set X) := by
          intro t ht
          by_cases hty : t = y
          · exact Or.inl hty
          · by_cases htz : t = z₁
            · exact Or.inr (Or.inl htz)
            · exact Or.inr (Or.inr (h t ht hty htz))
        have hle : #(line y z₁) ≤ 3 :=
          le_trans (Cardinal.mk_le_mk_of_subset hsub) (mk_triple_le_three y z₁ a₁)
        exact not_lt_of_ge hle h3lt_yz₁
      obtain ⟨a₂, ha₂_yz₁, ha₂y, ha₂z₁, ha₂₁⟩ := ha₂_ex
      have ha₁P₀ : a₁ ∈ P₀ := hP₀.1 y hyP₀ z₁ (hLP₀ hz₁L) ha₁_yz₁
      have ha₂P₀ : a₂ ∈ P₀ := hP₀.1 y hyP₀ z₁ (hLP₀ hz₁L) ha₂_yz₁
      have ha₁L : a₁ ∉ L := fun h =>
        hyL ((isFlat_of_isLine hL) z₁ hz₁L a₁ h (mem_line_left_of_mem ha₁_yz₁ ha₁z₁.symm))
      have ha₂L : a₂ ∉ L := fun h =>
        hyL ((isFlat_of_isLine hL) z₁ hz₁L a₂ h (mem_line_left_of_mem ha₂_yz₁ ha₂z₁.symm))
      obtain ⟨Λ₁, hΛ₁_mem, _⟩ := hPP P₀ L L' hP₀ hL hL' hLP₀ hL'P₀ hdisj a₁ ⟨ha₁P₀, ha₁L⟩
      obtain ⟨Λ₂, hΛ₂_mem, _⟩ := hPP P₀ L L' hP₀ hL hL' hLP₀ hL'P₀ hdisj a₂ ⟨ha₂P₀, ha₂L⟩
      have hΛ₁P₀ : Λ₁ ⊆ P₀ := fun t ht => (hΛ₁_mem.2.2 ht).1
      have hΛ₂P₀ : Λ₂ ⊆ P₀ := fun t ht => (hΛ₂_mem.2.2 ht).1
      have hΛ₁_disj : Disjoint L Λ₁ :=
        Set.disjoint_left.mpr fun t htL htΛ => (hΛ₁_mem.2.2 htΛ).2 htL
      have hΛ₂_disj : Disjoint L Λ₂ :=
        Set.disjoint_left.mpr fun t htL htΛ => (hΛ₂_mem.2.2 htΛ).2 htL
      have hΛ₁₂_ne : Λ₁ ≠ Λ₂ := by
        rintro rfl
        have hz₁Λ : z₁ ∈ Λ₁ := by
          have : line a₁ a₂ = line y z₁ := line_eq_of_mem ha₁_yz₁ ha₂_yz₁ ha₂₁.symm
          exact (isFlat_of_isLine hΛ₁_mem.1) a₁ hΛ₁_mem.2.1 a₂ hΛ₂_mem.2.1
            (this ▸ refl_right y z₁)
        exact Set.disjoint_left.mp hΛ₁_disj hz₁L hz₁Λ
      have hΛ₁₂_disj : Disjoint Λ₁ Λ₂ := by
        refine Set.disjoint_left.mpr fun w hw₁ hw₂ => hΛ₁₂_ne ?_
        have hwP₀ : w ∈ P₀ := hΛ₁P₀ hw₁
        have hwL : w ∉ L := (hΛ₁_mem.2.2 hw₁).2
        exact hProclus P₀ L hP₀ hL hLP₀ w ⟨hwP₀, hwL⟩
          ⟨hΛ₁_mem.1, hw₁, hΛ₁_mem.2.2⟩ ⟨hΛ₂_mem.1, hw₂, hΛ₂_mem.2.2⟩
      have hy_not_Λ₁ : y ∉ Λ₁ := fun hyΛ₁ => by
        have : line y a₁ = line y z₁ := line_eq_of_mem (refl_left y z₁) ha₁_yz₁ ha₁y.symm
        have hz₁Λ : z₁ ∈ Λ₁ := (isFlat_of_isLine hΛ₁_mem.1) y hyΛ₁ a₁ hΛ₁_mem.2.1
          (this ▸ refl_right y z₁)
        exact Set.disjoint_left.mp hΛ₁_disj hz₁L hz₁Λ
      have hy_not_Λ₂ : y ∉ Λ₂ := fun hyΛ₂ => by
        have : line y a₂ = line y z₁ := line_eq_of_mem (refl_left y z₁) ha₂_yz₁ ha₂y.symm
        have hz₁Λ : z₁ ∈ Λ₂ := (isFlat_of_isLine hΛ₂_mem.1) y hyΛ₂ a₂ hΛ₂_mem.2.1
          (this ▸ refl_right y z₁)
        exact Set.disjoint_left.mp hΛ₂_disj hz₁L hz₁Λ
      -- Each `line y z` (`z ∈ L`) meets `Λ₁` and `Λ₂` at distinct points, at least one `∉ I`.
      have hmeet : ∀ z ∈ L, ∃ p ∈ Λ₁ ∩ line y z, ∃ q ∈ Λ₂ ∩ line y z, p ∉ I ∨ q ∉ I := by
        intro z hzL
        have hyz : y ≠ z := fun h => hyL (h ▸ hzL)
        have hyz_line : IsLine (line y z) := ⟨y, z, hyz, rfl⟩
        have hyz_P₀ : line y z ⊆ P₀ := fun t ht => hP₀.1 y hyP₀ z (hLP₀ hzL) ht
        have hinter_L : ∃! o : X, o ∈ line y z ∩ L := by
          refine ⟨z, ⟨refl_right y z, hzL⟩, fun o ⟨ho1, ho2⟩ => ?_⟩
          by_contra hoz
          exact hyL ((isFlat_of_isLine hL) z hzL o ho2 (mem_line_left_of_mem ho1 (Ne.symm hoz)))
        obtain ⟨p, ⟨hp_yz, hpΛ₁⟩, _⟩ :=
          proclus_postulate hProclus hP₀ hL hΛ₁_mem.1 hyz_line hLP₀ hΛ₁P₀ hyz_P₀ hΛ₁_disj hinter_L
        obtain ⟨q, ⟨hq_yz, hqΛ₂⟩, _⟩ :=
          proclus_postulate hProclus hP₀ hL hΛ₂_mem.1 hyz_line hLP₀ hΛ₂P₀ hyz_P₀ hΛ₂_disj hinter_L
        refine ⟨p, ⟨hpΛ₁, hp_yz⟩, q, ⟨hqΛ₂, hq_yz⟩, ?_⟩
        by_contra hboth
        push Not at hboth
        have hpq : p = q := hI_sub z hzL ⟨hboth.1, hp_yz⟩ ⟨hboth.2, hq_yz⟩
        exact Set.disjoint_left.mp hΛ₁₂_disj hpΛ₁ (hpq ▸ hqΛ₂)
      obtain ⟨p₁, hp₁, q₁, hq₁, h1⟩ := hmeet z₁ hz₁L
      obtain ⟨p₂, hp₂, q₂, hq₂, h2⟩ := hmeet z₂ hz₂L
      obtain ⟨p₃, hp₃, q₃, hq₃, h3'⟩ := hmeet z₃ hz₃L
      have hne_of_z : ∀ {u v z z' : X}, z ∈ L → z' ∈ L → z ≠ z' →
          u ∈ line y z → v ∈ line y z' → u ≠ y → u ≠ v := by
        intro u v z z' hzL hz'L hzz' hu hv huy huv
        subst huv
        have h1 : line y u = line y z := line_eq_of_mem (refl_left y z) hu huy.symm
        have h2 : line y u = line y z' := line_eq_of_mem (refl_left y z') hv huy.symm
        have hz'_yz : z' ∈ line y z := h1 ▸ h2.symm ▸ refl_right y z'
        exact hyL ((isFlat_of_isLine hL) z hzL z' hz'L (mem_line_left_of_mem hz'_yz hzz'))
      -- By pigeonhole, either `Λ₁` or `Λ₂` has two distinct points not in `I`.
      have hgood : ∃ Λ : Set X, IsLine Λ ∧ Λ ⊆ P₀ ∧ Disjoint L Λ ∧
          ∃ u₁ ∈ Λ, ∃ u₂ ∈ Λ, u₁ ≠ u₂ ∧ u₁ ∉ I ∧ u₂ ∉ I := by
        rcases h1 with hp₁I | hq₁I
        · rcases h2 with hp₂I | hq₂I
          · exact ⟨Λ₁, hΛ₁_mem.1, hΛ₁P₀, hΛ₁_disj, p₁, hp₁.1, p₂, hp₂.1,
              hne_of_z hz₁L hz₂L hz₁₂ hp₁.2 hp₂.2 (fun h => hy_not_Λ₁ (h ▸ hp₁.1)), hp₁I, hp₂I⟩
          · rcases h3' with hp₃I | hq₃I
            · exact ⟨Λ₁, hΛ₁_mem.1, hΛ₁P₀, hΛ₁_disj, p₁, hp₁.1, p₃, hp₃.1,
                hne_of_z hz₁L hz₃L hz₃₁.symm hp₁.2 hp₃.2 (fun h => hy_not_Λ₁ (h ▸ hp₁.1)),
                hp₁I, hp₃I⟩
            · exact ⟨Λ₂, hΛ₂_mem.1, hΛ₂P₀, hΛ₂_disj, q₂, hq₂.1, q₃, hq₃.1,
                hne_of_z hz₂L hz₃L hz₃₂.symm hq₂.2 hq₃.2 (fun h => hy_not_Λ₂ (h ▸ hq₂.1)),
                hq₂I, hq₃I⟩
        · rcases h2 with hp₂I | hq₂I
          · rcases h3' with hp₃I | hq₃I
            · exact ⟨Λ₁, hΛ₁_mem.1, hΛ₁P₀, hΛ₁_disj, p₂, hp₂.1, p₃, hp₃.1,
                hne_of_z hz₂L hz₃L hz₃₂.symm hp₂.2 hp₃.2 (fun h => hy_not_Λ₁ (h ▸ hp₂.1)),
                hp₂I, hp₃I⟩
            · exact ⟨Λ₂, hΛ₂_mem.1, hΛ₂P₀, hΛ₂_disj, q₁, hq₁.1, q₃, hq₃.1,
                hne_of_z hz₁L hz₃L hz₃₁.symm hq₁.2 hq₃.2 (fun h => hy_not_Λ₂ (h ▸ hq₁.1)),
                hq₁I, hq₃I⟩
          · exact ⟨Λ₂, hΛ₂_mem.1, hΛ₂P₀, hΛ₂_disj, q₁, hq₁.1, q₂, hq₂.1,
              hne_of_z hz₁L hz₂L hz₁₂ hq₁.2 hq₂.2 (fun h => hy_not_Λ₂ (h ▸ hq₁.1)), hq₁I, hq₂I⟩
      obtain ⟨Λ, hΛ_line, hΛP₀, hΛ_disj, u₁, hu₁Λ, u₂, hu₂Λ, hu₁₂, hu₁I, hu₂I⟩ := hgood
      have hv₁_ex : (line u₁ c ∩ P).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        exact hu₁I ⟨hΛP₀ hu₁Λ, hempty⟩
      have hv₂_ex : (line u₂ c ∩ P).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        exact hu₂I ⟨hΛP₀ hu₂Λ, hempty⟩
      obtain ⟨v₁, hv₁_u₁c, hv₁P⟩ := hv₁_ex
      obtain ⟨v₂, hv₂_u₂c, hv₂P⟩ := hv₂_ex
      have hv₁₂ : v₁ ≠ v₂ := by
        rintro rfl
        have hcv₁ : c ≠ v₁ := fun h => hcP (h ▸ hv₁P)
        have hu₂_u₁c : u₂ ∈ line u₁ c := by
          have h1 : line c v₁ = line u₁ c := line_eq_of_mem (refl_right u₁ c) hv₁_u₁c hcv₁
          have h2 : line c v₁ = line u₂ c := line_eq_of_mem (refl_right u₂ c) hv₂_u₂c hcv₁
          exact h1 ▸ h2.symm ▸ refl_left u₂ c
        exact hcP₀ (hP₀.1 u₁ (hΛP₀ hu₁Λ) u₂ (hΛP₀ hu₂Λ) (mem_line_right_of_mem hu₂_u₁c hu₁₂))
      set L'' := line v₁ v₂
      have hL''_line : IsLine L'' := ⟨v₁, v₂, hv₁₂, rfl⟩
      have hL''P : L'' ⊆ P := fun t ht => hP.1 v₁ hv₁P v₂ hv₂P ht
      have hL''_disj : Disjoint L L'' := by
        refine Set.disjoint_left.mpr fun w hwL hwL'' => ?_
        set Q := flatHull (insert c Λ)
        have hQ_inter : Q ∩ P₀ = Λ :=
          flatHull_insert_inter_plane_eq_line_of_isKRanked_three h3rk hP₀ hΛ_line hΛP₀ hcP₀
        have hcQ : c ∈ Q := subset_flatHull _ (Set.mem_insert c Λ)
        have hu₁Q : u₁ ∈ Q := subset_flatHull _ (Set.mem_insert_of_mem c hu₁Λ)
        have hu₂Q : u₂ ∈ Q := subset_flatHull _ (Set.mem_insert_of_mem c hu₂Λ)
        have hv₁Q : v₁ ∈ Q := (isFlat_flatHull _) u₁ hu₁Q c hcQ hv₁_u₁c
        have hv₂Q : v₂ ∈ Q := (isFlat_flatHull _) u₂ hu₂Q c hcQ hv₂_u₂c
        have hwQ : w ∈ Q := (isFlat_flatHull _) v₁ hv₁Q v₂ hv₂Q hwL''
        have hwΛ : w ∈ Λ := hQ_inter ▸ ⟨hwQ, hLP₀ hwL⟩
        exact Set.disjoint_left.mp hΛ_disj hwL hwΛ
      obtain ⟨Lx, hLx, _⟩ := hPP P L L'' hP hL hL''_line hLP hL''P hL''_disj x ⟨hxP, hxL⟩
      exact ⟨Lx, hLx.1, hLx.2.1, hLx.2.2⟩

end Liner
