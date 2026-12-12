import LeanGeom.Liner.Spread.BolyaiLines

/-!
# Bi-Bolyai Liners (Chapter 7, §7.3)

This file defines bi-Bolyai liners (Definition 7.3.1) and proves the main regularity
theorem of §7.3:
- Every Bolyai liner (and hence every Playfair liner) is bi-Bolyai.
- Every 4-long para-Playfair bi-Bolyai liner is regular (Theorem 7.3.2, via
  Claims 7.3.3–7.3.9).
-/

universe u

namespace Liner

open scoped Cardinal

variable {X : Type u} [Liner X]

/-- **Definition 7.3.1.** A liner `X` is *bi-Bolyai* if for every concurrent Bolyai lines
`L, Λ` in `X`, every line in the plane `flatHull (L ∪ Λ)` is Bolyai in `X`. -/
def IsBiBolyai (X : Type u) [Liner X] : Prop :=
  ∀ L Λ : Set X, Concurrent L Λ → IsBolyaiLine L → IsBolyaiLine Λ →
    ∀ M : Set X, IsLine M → M ⊆ flatHull (L ∪ Λ) → IsBolyaiLine M

/-- Every Bolyai liner is bi-Bolyai. -/
theorem isBiBolyai_of_isBolyai (hB : IsBolyai X) : IsBiBolyai X :=
  fun _ _ _ _ _ M hM _ => isBolyai_iff_forall_isBolyaiLine.mp hB M hM

/-- Every Playfair liner is bi-Bolyai. -/
theorem isBiBolyai_of_isPlayfair (hPlay : IsPlayfair X) : IsBiBolyai X :=
  isBiBolyai_of_isBolyai (isBolyai_of_isPlayfair hPlay)

/-- Helper: a 4-long line has a point outside any 3 given points. -/
private theorem exists_point_ne_three_of_isLong_four (h4 : IsLong X 4) {L : Set X} (hL : IsLine L)
    (a b c : X) : ∃ d ∈ L, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  by_contra h
  push Not at h
  have hsub : L ⊆ ({a, b, c} : Set X) := by
    intro t ht
    by_cases hta : t = a
    · exact Or.inl hta
    · by_cases htb : t = b
      · exact Or.inr (Or.inl htb)
      · exact Or.inr (Or.inr (h t ht hta htb))
  have hle : #L ≤ 3 := le_trans (Cardinal.mk_le_mk_of_subset hsub) (mk_triple_le_three a b c)
  have h4le : (4 : Cardinal.{u}) ≤ #L := h4 L hL
  exact not_lt_of_ge hle (lt_of_lt_of_le (by norm_num) h4le)

/-- Helper: in a 3-regular liner, `flatHull (insert x Λ) = lineUnion Λ (line o x)`
for any line `Λ`, `o ∈ Λ`, and `x ∉ Λ`. -/
private theorem flatHull_insert_line_eq_lineUnion (h3reg : IsKRegular X 3) {Λ : Set X}
    (hΛ : IsLine Λ) {o x : X} (ho : o ∈ Λ) (hx : x ∉ Λ) :
    flatHull (insert x Λ) = lineUnion Λ (line o x) := by
  obtain ⟨u, v, _, hΛ_eq⟩ := hΛ
  have hpair_lt : #({u, v} : Set X) < 3 := lt_of_le_of_lt (mk_pair_le_two u v) (by norm_num)
  have hΛ_hull : flatHull ({u, v} : Set X) = Λ := by rw [flatHull_pair, hΛ_eq]
  have hreg := h3reg {u, v} hpair_lt o (hΛ_hull.symm ▸ ho) x (hΛ_hull.symm ▸ hx)
  rw [← hΛ_hull, flatHull_insert_flatHull, hreg, hΛ_hull]

/-- **Claim 7.3.3.** In a 4-long Proclus liner, if `A` is a plane, `Λ` is a line with
`A ∩ Λ = {o}`, and `a, b ∈ lineUnion A Λ` are distinct with `line a b ∩ A = ∅`, then
`line a b ⊆ lineUnion A Λ`. -/
private theorem claim_7_3_3 (h4 : IsLong X 4) (hProclus : IsProclus X) {A Λ : Set X}
    (hA : IsPlane A) (hΛ : IsLine Λ) {o : X} (hAΛ : A ∩ Λ = {o}) {a b : X} (hab : a ≠ b)
    (ha : a ∈ lineUnion A Λ) (hb : b ∈ lineUnion A Λ) (hdisj : line a b ∩ A = ∅) :
    line a b ⊆ lineUnion A Λ := by
  have hPA : IsProaffine X := isProaffine_of_isProclus hProclus
  have hoA : o ∈ A := (hAΛ.symm ▸ Set.mem_singleton o).1
  have hoΛ : o ∈ Λ := (hAΛ.symm ▸ Set.mem_singleton o).2
  have haA : a ∉ A := fun h => not_mem_of_inter_eq_empty hdisj (refl_left a b) h
  have hbA : b ∉ A := fun h => not_mem_of_inter_eq_empty hdisj (refl_right a b) h
  obtain ⟨α, hαA, u, huΛ, ha_αu⟩ := mem_lineUnion.mp ha
  obtain ⟨β, hβA, v, hvΛ, hb_βv⟩ := mem_lineUnion.mp hb
  have huo : u ≠ o := fun h => haA (hA.1 α hαA o hoA (h ▸ ha_αu))
  have hvo : v ≠ o := fun h => hbA (hA.1 β hβA o hoA (h ▸ hb_βv))
  have hΛ_ou : line o u = Λ := hΛ.line_eq hoΛ huΛ huo.symm
  have hΛ_ov : line o v = Λ := hΛ.line_eq hoΛ hvΛ hvo.symm
  have ha_not_oα : a ∉ line o α := fun h => haA (hA.1 o hoA α hαA h)
  have hb_not_oβ : b ∉ line o β := fun h => hbA (hA.1 o hoA β hβA h)
  obtain ⟨u₀, _, hu₀⟩ := hPA o α u a ⟨ha_αu, ha_not_oα⟩
  obtain ⟨v₀, _, hv₀⟩ := hPA o β v b ⟨hb_βv, hb_not_oβ⟩
  obtain ⟨lam, hlamΛ, hlam_o, hlam_u₀, hlam_v₀⟩ :=
    exists_point_ne_three_of_isLong_four h4 hΛ o u₀ v₀
  obtain ⟨α', hα'_lama, hα'_oα⟩ := hu₀ lam ⟨hΛ_ou.symm ▸ hlamΛ, hlam_u₀⟩
  obtain ⟨β', hβ'_lamb, hβ'_oβ⟩ := hv₀ lam ⟨hΛ_ov.symm ▸ hlamΛ, hlam_v₀⟩
  have hα'A : α' ∈ A := hA.1 o hoA α hαA hα'_oα
  have hβ'A : β' ∈ A := hA.1 o hoA β hβA hβ'_oβ
  have hlamA : lam ∉ A := fun h => hlam_o (Set.mem_singleton_iff.mp (hAΛ ▸ ⟨h, hlamΛ⟩))
  have hlam_not_ab : lam ∉ line a b := by
    intro hlam_ab
    have hα'_ab : α' ∈ line a b :=
      (isFlat_line a b) lam hlam_ab a (refl_left a b) hα'_lama
    exact not_mem_of_inter_eq_empty hdisj hα'_ab hα'A
  have hα'β' : α' ≠ β' := by
    rintro rfl
    have hlamα' : lam ≠ α' := fun h => hlamA (h ▸ hα'A)
    have ha_lamα' : a ∈ line lam α' := mem_line_right_of_mem hα'_lama hlamα'
    have hb_lamα' : b ∈ line lam α' := mem_line_right_of_mem hβ'_lamb hlamα'
    have hα'_ab : α' ∈ line a b := by
      have : line a b = line lam α' := line_eq_of_mem ha_lamα' hb_lamα' hab
      exact this ▸ refl_right lam α'
    exact not_mem_of_inter_eq_empty hdisj hα'_ab hα'A
  set P := flatHull (insert lam (line a b))
  have hP : IsPlane P := isPlane_flatHull_insert ⟨a, b, hab, rfl⟩ hlam_not_ab
  have hab_P : line a b ⊆ P := Set.Subset.trans (Set.subset_insert lam _) (subset_flatHull _)
  have hlamP : lam ∈ P := subset_flatHull _ (Set.mem_insert lam _)
  have haP : a ∈ P := hab_P (refl_left a b)
  have hbP : b ∈ P := hab_P (refl_right a b)
  have hα'P : α' ∈ P := hP.1 lam hlamP a haP hα'_lama
  have hβ'P : β' ∈ P := hP.1 lam hlamP b hbP hβ'_lamb
  have hα'β'_P : line α' β' ⊆ P := fun z hz => hP.1 α' hα'P β' hβ'P hz
  have hα'β'_A : line α' β' ⊆ A := fun z hz => hA.1 α' hα'A β' hβ'A hz
  have hdisj_lines : Disjoint (line a b) (line α' β') :=
    Set.disjoint_left.mpr fun z hz1 hz2 => not_mem_of_inter_eq_empty hdisj hz1 (hα'β'_A hz2)
  intro c hc_ab
  have hlamc : lam ≠ c := fun h => hlam_not_ab (h ▸ hc_ab)
  have hlamc_line : IsLine (line lam c) := ⟨lam, c, hlamc, rfl⟩
  have hlamc_P : line lam c ⊆ P := fun z hz => hP.1 lam hlamP c (hab_P hc_ab) hz
  have hinter : ∃! q : X, q ∈ line lam c ∩ line a b := by
    refine ⟨c, ⟨refl_right lam c, hc_ab⟩, fun q ⟨hq1, hq2⟩ => ?_⟩
    by_contra hqc
    exact hlam_not_ab ((isFlat_line a b) c hc_ab q hq2 (mem_line_left_of_mem hq1 (Ne.symm hqc)))
  obtain ⟨γ, ⟨hγ_lamc, hγ_α'β'⟩, _⟩ :=
    proclus_postulate hProclus hP ⟨a, b, hab, rfl⟩ ⟨α', β', hα'β', rfl⟩ hlamc_line
      hab_P hα'β'_P hlamc_P hdisj_lines hinter
  have hγA : γ ∈ A := hα'β'_A hγ_α'β'
  have hγlam : γ ≠ lam := fun h => hlamA (h ▸ hγA)
  have hc_γlam : c ∈ line γ lam :=
    line_comm lam γ ▸ mem_line_right_of_mem hγ_lamc hγlam.symm
  exact mem_lineUnion.mpr ⟨γ, hγA, lam, hlamΛ, hc_γlam⟩

/-- **Claim 7.3.4.** In a 4-long Proclus liner, if `A` is a plane, `Λ` is a line with
`A ∩ Λ = {o}`, and `a, b ∈ lineUnion A Λ` are distinct such that `line a b` and `Λ` are
coplanar, then `line a b ⊆ lineUnion A Λ`. -/
private theorem claim_7_3_4 (h4 : IsLong X 4) (hProclus : IsProclus X) {A Λ : Set X}
    (hA : IsPlane A) (hΛ : IsLine Λ) {o : X} (hAΛ : A ∩ Λ = {o}) {a b : X} (hab : a ≠ b)
    (ha : a ∈ lineUnion A Λ) (hb : b ∈ lineUnion A Λ) (hcop : rank (line a b ∪ Λ) ≤ 3) :
    line a b ⊆ lineUnion A Λ := by
  by_cases hdisj : line a b ∩ A = ∅
  · exact claim_7_3_3 h4 hProclus hA hΛ hAΛ hab ha hb hdisj
  · have h3 : IsLong X 3 := fun S hS => le_trans (by norm_num) (h4 S hS)
    have h3reg : IsKRegular X 3 :=
      (isKRegular_iff_isKProregular_of_isLong_three h3 3).mpr
        (isKProregular_three_of_isProclus hProclus)
    have h3rk : IsKRanked X 3 := (isKRanked_and_hasKExchange_of_isKProregular
      (isKProregular_three_of_isProclus hProclus)).1
    have hoA : o ∈ A := (hAΛ.symm ▸ Set.mem_singleton o).1
    have hoΛ : o ∈ Λ := (hAΛ.symm ▸ Set.mem_singleton o).2
    by_cases hsubA : line a b ⊆ A
    · intro z hz
      exact mem_lineUnion.mpr ⟨z, hsubA hz, o, hoΛ, refl_left z o⟩
    · by_cases hsubΛ : line a b ⊆ Λ
      · intro z hz
        exact mem_lineUnion.mpr ⟨o, hoA, z, hsubΛ hz, refl_right o z⟩
      · -- At least one of `a, b` is outside `A ∪ Λ`, or one is in `A` and the other in `Λ`.
        have hcase : (a ∈ A ∧ b ∈ Λ) ∨ (b ∈ A ∧ a ∈ Λ) ∨
            (∃ b₀ ∈ ({a, b} : Set X), b₀ ∉ A ∧ b₀ ∉ Λ) := by
          by_cases haA : a ∈ A
          · by_cases hbΛ : b ∈ Λ
            · exact Or.inl ⟨haA, hbΛ⟩
            · by_cases hbA : b ∈ A
              · exfalso; exact hsubA (fun z hz => hA.1 a haA b hbA hz)
              · exact Or.inr (Or.inr ⟨b, Or.inr rfl, hbA, hbΛ⟩)
          · by_cases haΛ : a ∈ Λ
            · by_cases hbA : b ∈ A
              · exact Or.inr (Or.inl ⟨hbA, haΛ⟩)
              · by_cases hbΛ : b ∈ Λ
                · exfalso; exact hsubΛ (fun z hz => (isFlat_of_isLine hΛ) a haΛ b hbΛ hz)
                · exact Or.inr (Or.inr ⟨b, Or.inr rfl, hbA, hbΛ⟩)
            · exact Or.inr (Or.inr ⟨a, Or.inl rfl, haA, haΛ⟩)
        rcases hcase with ⟨haA, hbΛ⟩ | ⟨hbA, haΛ⟩ | ⟨b₀, hb₀_pair, hb₀A, hb₀Λ⟩
        · intro z hz; exact mem_lineUnion.mpr ⟨a, haA, b, hbΛ, hz⟩
        · intro z hz; exact mem_lineUnion.mpr ⟨b, hbA, a, haΛ, line_comm a b ▸ hz⟩
        · have hb₀_ab : b₀ ∈ line a b := by
            rcases hb₀_pair with rfl | rfl
            · exact refl_left b₀ b
            · exact refl_right a b₀
          have hb₀_lu : b₀ ∈ lineUnion A Λ := by
            rcases hb₀_pair with rfl | rfl
            · exact ha
            · exact hb
          obtain ⟨β, hβA, lam, hlamΛ, hb₀_βlam⟩ := mem_lineUnion.mp hb₀_lu
          have hβo : β ≠ o := fun h => hb₀Λ ((isFlat_of_isLine hΛ) o hoΛ lam hlamΛ (h ▸ hb₀_βlam))
          have hlam_o : lam ≠ o := fun h => hb₀A (hA.1 β hβA o hoA (h ▸ hb₀_βlam))
          have hβΛ : β ∉ Λ := fun h => hβo (Set.mem_singleton_iff.mp (hAΛ ▸ ⟨hβA, h⟩))
          have hP : IsPlane (flatHull (insert b₀ Λ)) := isPlane_flatHull_insert hΛ hb₀Λ
          have hΛ_sub_P : Λ ⊆ flatHull (insert b₀ Λ) :=
            Set.Subset.trans (Set.subset_insert b₀ Λ) (subset_flatHull _)
          have hP_eq : flatHull (line a b ∪ Λ) = flatHull (insert b₀ Λ) := by
            have hsub1 : flatHull (insert b₀ Λ) ⊆ flatHull (line a b ∪ Λ) :=
              flatHull_minimal (isFlat_flatHull _)
                (Set.insert_subset (subset_flatHull _ (Or.inl hb₀_ab))
                  (Set.Subset.trans Set.subset_union_right (subset_flatHull _)))
            have hrk_le : rank (flatHull (line a b ∪ Λ)) ≤ 3 := by
              rw [rank_flatHull]; exact hcop
            have hrk_ge : 3 ≤ rank (flatHull (line a b ∪ Λ)) := hP.2 ▸ rank_mono hsub1
            have hrk_eq : rank (flatHull (insert b₀ Λ)) = rank (flatHull (line a b ∪ Λ)) :=
              hP.2.trans (le_antisymm hrk_le hrk_ge).symm
            exact (h3rk _ _ hP.1 (isFlat_flatHull _) hsub1 hrk_eq
              (by rw [hP.2]; simp) (le_of_eq hP.2)).symm
          have hlam_b₀ : lam ≠ b₀ := fun h => hb₀Λ (h ▸ hlamΛ)
          have hβP : β ∈ flatHull (insert b₀ Λ) :=
            hP.1 lam (hΛ_sub_P hlamΛ) b₀ (subset_flatHull _ (Set.mem_insert b₀ Λ))
              (mem_line_left_of_mem hb₀_βlam hlam_b₀)
          have hP_eq2 : flatHull (insert b₀ Λ) = flatHull (insert β Λ) :=
            plane_eq_flatHull_insert_of_isKRanked_three h3rk hP hΛ hΛ_sub_P hβP hβΛ
          have hflat_eq : flatHull (insert β Λ) = lineUnion Λ (line o β) :=
            flatHull_insert_line_eq_lineUnion h3reg hΛ hoΛ hβΛ
          intro z hz
          have hz_P : z ∈ flatHull (insert b₀ Λ) := hP_eq ▸ subset_flatHull _ (Or.inl hz)
          have hz_lu : z ∈ lineUnion Λ (line o β) := hflat_eq ▸ hP_eq2 ▸ hz_P
          obtain ⟨μ, hμΛ, γ, hγ_oβ, hz_μγ⟩ := mem_lineUnion.mp hz_lu
          exact mem_lineUnion.mpr ⟨γ, hA.1 o hoA β hβA hγ_oβ, μ, hμΛ,
            line_comm μ γ ▸ hz_μγ⟩

/-- **Claim 7.3.5.** Under the setup of Theorem 7.3.2 with `c ∉ lineUnion A Λ`,
`flatHull (insert c Λ) ∩ A = {o}`. -/
private theorem claim_7_3_5 (h4 : IsLong X 4) (hProclus : IsProclus X) {A Λ : Set X}
    (hA : IsPlane A) (hΛ : IsLine Λ) {o c : X} (hAΛ : A ∩ Λ = {o})
    (hc : c ∉ lineUnion A Λ) : flatHull (insert c Λ) ∩ A = {o} := by
  have h3 : IsLong X 3 := fun S hS => le_trans (by norm_num) (h4 S hS)
  have h3reg : IsKRegular X 3 :=
    (isKRegular_iff_isKProregular_of_isLong_three h3 3).mpr
      (isKProregular_three_of_isProclus hProclus)
  have h3rk : IsKRanked X 3 := (isKRanked_and_hasKExchange_of_isKProregular
    (isKProregular_three_of_isProclus hProclus)).1
  have hoA : o ∈ A := (hAΛ.symm ▸ Set.mem_singleton o).1
  have hoΛ : o ∈ Λ := (hAΛ.symm ▸ Set.mem_singleton o).2
  have hcΛ : c ∉ Λ := fun h => hc (mem_lineUnion.mpr ⟨o, hoA, c, h, refl_right o c⟩)
  ext α
  constructor
  · rintro ⟨hαP, hαA⟩
    by_contra hαo
    have hαΛ : α ∉ Λ := fun h => hαo (Set.mem_singleton_iff.mp (hAΛ ▸ ⟨hαA, h⟩))
    have hP : IsPlane (flatHull (insert c Λ)) := isPlane_flatHull_insert hΛ hcΛ
    have hΛ_sub : Λ ⊆ flatHull (insert c Λ) :=
      Set.Subset.trans (Set.subset_insert c Λ) (subset_flatHull _)
    have hP_eq : flatHull (insert c Λ) = flatHull (insert α Λ) :=
      plane_eq_flatHull_insert_of_isKRanked_three h3rk hP hΛ hΛ_sub hαP hαΛ
    have hc_in : c ∈ lineUnion Λ (line o α) := by
      rw [← flatHull_insert_line_eq_lineUnion h3reg hΛ hoΛ hαΛ, ← hP_eq]
      exact subset_flatHull _ (Set.mem_insert c Λ)
    obtain ⟨lam, hlamΛ, γ, hγ_oα, hc_lamγ⟩ := mem_lineUnion.mp hc_in
    exact hc (mem_lineUnion.mpr ⟨γ, hA.1 o hoA α hαA hγ_oα, lam, hlamΛ,
      line_comm lam γ ▸ hc_lamγ⟩)
  · rintro rfl
    exact ⟨subset_flatHull _ (Set.mem_insert_of_mem c hoΛ), hoA⟩

/-- **Claim 7.3.6.** Under the setup of Theorem 7.3.2 with `c ∉ lineUnion A Λ`,
for any `a, β ∈ A`, `lam ∈ Λ \ {o}`, and `b ∈ line β lam` with `c ∈ line a b`,
the lines `line lam c` and `line a β` are disjoint. -/
private theorem claim_7_3_6 (h4 : IsLong X 4) (hProclus : IsProclus X) {A Λ : Set X}
    (hA : IsPlane A) (hΛ : IsLine Λ) {o c a β lam b : X} (hAΛ : A ∩ Λ = {o})
    (hc : c ∉ lineUnion A Λ) (haA : a ∈ A) (hβA : β ∈ A) (hlamΛ : lam ∈ Λ)
    (hlam_o : lam ≠ o) (hb_βlam : b ∈ line β lam) (hc_ab : c ∈ line a b) :
    line lam c ∩ line a β = ∅ := by
  have hoA : o ∈ A := (hAΛ.symm ▸ Set.mem_singleton o).1
  have hoΛ : o ∈ Λ := (hAΛ.symm ▸ Set.mem_singleton o).2
  have ha_lu : a ∈ lineUnion A Λ := mem_lineUnion.mpr ⟨a, haA, o, hoΛ, refl_left a o⟩
  have hb_lu : b ∈ lineUnion A Λ := mem_lineUnion.mpr ⟨β, hβA, lam, hlamΛ, hb_βlam⟩
  have hab : a ≠ b := by
    rintro rfl
    rw [line_self] at hc_ab
    exact hc (hc_ab ▸ ha_lu)
  have hnot_cop : ¬ rank (line a b ∪ Λ) ≤ 3 := fun hcop =>
    hc (claim_7_3_4 h4 hProclus hA hΛ hAΛ hab ha_lu hb_lu hcop hc_ab)
  have ho_not_lamc : o ∉ line lam c := by
    intro ho_lamc
    have hc_Λ : c ∈ Λ := by
      have hlam_eq : line o lam = Λ := hΛ.line_eq hoΛ hlamΛ hlam_o.symm
      exact hlam_eq ▸ line_comm lam o ▸ mem_line_right_of_mem ho_lamc hlam_o
    exact hc (mem_lineUnion.mpr ⟨o, hoA, c, hc_Λ, refl_right o c⟩)
  ext z
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hz_lamc hz_aβ
  have hzA : z ∈ A := hA.1 a haA β hβA hz_aβ
  have hzP : z ∈ flatHull (insert c Λ) :=
    (isFlat_flatHull _) lam (subset_flatHull _ (Set.mem_insert_of_mem c hlamΛ)) c
      (subset_flatHull _ (Set.mem_insert c Λ)) hz_lamc
  have hzo : z = o := Set.mem_singleton_iff.mp (claim_7_3_5 h4 hProclus hA hΛ hAΛ hc ▸ ⟨hzP, hzA⟩)
  exact ho_not_lamc (hzo ▸ hz_lamc)

/-- **Claim 7.3.7.** Under the setup of Theorem 7.3.2 with `c ∉ lineUnion A Λ`,
for any `a ∈ A` with `∃ b ∈ line a c ∩ lineUnion A Λ, b ≠ a`, we have
`line a c \ {c} ⊆ lineUnion A Λ`. -/
private theorem claim_7_3_7 (h4 : IsLong X 4) (hProclus : IsProclus X) {A Λ : Set X}
    (hA : IsPlane A) (hΛ : IsLine Λ) {o c a : X} (hAΛ : A ∩ Λ = {o})
    (hc : c ∉ lineUnion A Λ) (haA : a ∈ A)
    (hb_ex : ∃ b ∈ line a c ∩ lineUnion A Λ, b ≠ a) :
    line a c \ {c} ⊆ lineUnion A Λ := by
  have hoA : o ∈ A := (hAΛ.symm ▸ Set.mem_singleton o).1
  have hoΛ : o ∈ Λ := (hAΛ.symm ▸ Set.mem_singleton o).2
  obtain ⟨b, ⟨hb_ac, hb_lu⟩, hba⟩ := hb_ex
  have hac : a ≠ c := fun h => hc (mem_lineUnion.mpr ⟨a, haA, o, hoΛ, h ▸ refl_left a o⟩)
  have hc_ab : c ∈ line a b := mem_line_right_of_mem hb_ac hba.symm
  obtain ⟨β, hβA, lam, hlamΛ, hb_βlam⟩ := mem_lineUnion.mp hb_lu
  have hlam_o : lam ≠ o := by
    rintro rfl
    have hbA : b ∈ A := hA.1 β hβA lam hoA hb_βlam
    have hcA : c ∈ A := hA.1 a haA b hbA hc_ab
    exact hc (mem_lineUnion.mpr ⟨c, hcA, lam, hoΛ, refl_left c lam⟩)
  have hdisj_eq : line lam c ∩ line a β = ∅ :=
    claim_7_3_6 h4 hProclus hA hΛ hAΛ hc haA hβA hlamΛ hlam_o hb_βlam hc_ab
  have hdisj : Disjoint (line lam c) (line a β) := Set.disjoint_iff_inter_eq_empty.mpr hdisj_eq
  have hlamA : lam ∉ A := fun h => hlam_o (Set.mem_singleton_iff.mp (hAΛ ▸ ⟨h, hlamΛ⟩))
  have hlam_c : lam ≠ c := fun h =>
    hc (mem_lineUnion.mpr ⟨o, hoA, lam, hlamΛ, h ▸ refl_right o lam⟩)
  have haβ : a ≠ β := by
    rintro rfl
    have hc_a_lam : c ∈ line a lam := by
      have hba' : b ≠ a := hba
      have : line a b = line a lam := line_eq_of_mem (refl_left a lam) hb_βlam hba'.symm
      exact this ▸ hc_ab
    exact hc (mem_lineUnion.mpr ⟨a, haA, lam, hlamΛ, hc_a_lam⟩)
  have hlam_not_ac : lam ∉ line a c := by
    intro hlam_ac
    have hlam_ab : lam ∈ line a b := by
      have : line a b = line a c := line_eq_of_mem (refl_left a c) hb_ac hba.symm
      exact this ▸ hlam_ac
    have hc_a_lam : c ∈ line a lam := by
      have hlama : lam ≠ a := fun h => hlamA (h ▸ haA)
      have : line a lam = line a c := line_eq_of_mem (refl_left a c) hlam_ac hlama.symm
      exact this ▸ refl_right a c
    exact hc (mem_lineUnion.mpr ⟨a, haA, lam, hlamΛ, hc_a_lam⟩)
  set P₀ := flatHull (insert lam (line a c))
  have hP₀ : IsPlane P₀ := isPlane_flatHull_insert ⟨a, c, hac, rfl⟩ hlam_not_ac
  have hlamP₀ : lam ∈ P₀ := subset_flatHull _ (Set.mem_insert lam _)
  have hac_P₀ : line a c ⊆ P₀ := Set.Subset.trans (Set.subset_insert lam _) (subset_flatHull _)
  have haP₀ : a ∈ P₀ := hac_P₀ (refl_left a c)
  have hcP₀ : c ∈ P₀ := hac_P₀ (refl_right a c)
  have hbP₀ : b ∈ P₀ := hac_P₀ hb_ac
  have hlam_b : lam ≠ b := by
    rintro rfl
    exact hc (mem_lineUnion.mpr ⟨a, haA, lam, hlamΛ, hc_ab⟩)
  have hβP₀ : β ∈ P₀ := hP₀.1 lam hlamP₀ b hbP₀ (mem_line_left_of_mem hb_βlam hlam_b)
  have hlamc_P₀ : line lam c ⊆ P₀ := fun z hz => hP₀.1 lam hlamP₀ c hcP₀ hz
  have haβ_P₀ : line a β ⊆ P₀ := fun z hz => hP₀.1 a haP₀ β hβP₀ hz
  intro d ⟨hd_ac, hdc⟩
  have hlamd : lam ≠ d := fun h => hlam_not_ac (h ▸ hd_ac)
  have hlamd_P₀ : line lam d ⊆ P₀ := fun z hz => hP₀.1 lam hlamP₀ d (hac_P₀ hd_ac) hz
  have hinter : ∃! q : X, q ∈ line lam d ∩ line lam c := by
    refine ⟨lam, ⟨refl_left lam d, refl_left lam c⟩, fun q ⟨hq1, hq2⟩ => ?_⟩
    by_contra hqlam
    have hd_lamc : d ∈ line lam c := by
      have h1 : line lam q = line lam d := line_eq_of_mem (refl_left lam d) hq1 (Ne.symm hqlam)
      have h2 : line lam q = line lam c := line_eq_of_mem (refl_left lam c) hq2 (Ne.symm hqlam)
      exact h2 ▸ h1.symm ▸ refl_right lam d
    have hlam_ac' : lam ∈ line a c := by
      have h1 : line c d = line a c := line_eq_of_mem (refl_right a c) hd_ac (Ne.symm hdc)
      have h2 : line c d = line lam c :=
        line_eq_of_mem (refl_right lam c) hd_lamc (Ne.symm hdc)
      exact h1 ▸ h2.symm ▸ refl_left lam c
    exact hlam_not_ac hlam_ac'
  obtain ⟨δ, ⟨hδ_lamd, hδ_aβ⟩, _⟩ :=
    proclus_postulate hProclus hP₀ ⟨lam, c, hlam_c, rfl⟩ ⟨a, β, haβ, rfl⟩ ⟨lam, d, hlamd, rfl⟩
      hlamc_P₀ haβ_P₀ hlamd_P₀ hdisj hinter
  have hδA : δ ∈ A := hA.1 a haA β hβA hδ_aβ
  have hδlam : δ ≠ lam := fun h => hlamA (h ▸ hδA)
  have hd_δlam : d ∈ line δ lam := line_comm lam δ ▸ mem_line_right_of_mem hδ_lamd hδlam.symm
  exact mem_lineUnion.mpr ⟨δ, hδA, lam, hlamΛ, hd_δlam⟩

/-- **Claim 7.3.8.** Under the setup of Theorem 7.3.2 with `c ∉ lineUnion A Λ`,
for any `a ∈ A` with `∃ b ∈ line a c ∩ lineUnion A Λ, b ≠ a`, every line
`L ⊆ flatHull (insert c (line o a))` containing `c` meets `line o a`. -/
private theorem claim_7_3_8 (h4 : IsLong X 4) (hProclus : IsProclus X) {A Λ : Set X}
    (hA : IsPlane A) (hΛ : IsLine Λ) {o c a : X} (hAΛ : A ∩ Λ = {o})
    (hc : c ∉ lineUnion A Λ) (haA : a ∈ A)
    (hb_ex : ∃ b ∈ line a c ∩ lineUnion A Λ, b ≠ a)
    {L : Set X} (hL : IsLine L) (hcL : c ∈ L) (hLP : L ⊆ flatHull (insert c (line o a))) :
    (L ∩ line o a).Nonempty := by
  have hoA : o ∈ A := (hAΛ.symm ▸ Set.mem_singleton o).1
  have hoΛ : o ∈ Λ := (hAΛ.symm ▸ Set.mem_singleton o).2
  have hao : a ≠ o := by
    rintro rfl
    obtain ⟨b, ⟨hb_oc, hb_lu⟩, hbo⟩ := hb_ex
    have hcop : rank (line a b ∪ Λ) ≤ 3 := by
      have hsub : line a b ∪ Λ ⊆ flatHull (insert b Λ) :=
        Set.union_subset (fun z hz => (isFlat_flatHull _) a
          (subset_flatHull _ (Set.mem_insert_of_mem b hoΛ)) b
          (subset_flatHull _ (Set.mem_insert b Λ)) hz)
          (Set.Subset.trans (Set.subset_insert b Λ) (subset_flatHull _))
      by_cases hbΛ : b ∈ Λ
      · have : line a b ∪ Λ = Λ := Set.union_eq_right.mpr
          (fun z hz => (isFlat_of_isLine hΛ) a hoΛ b hbΛ hz)
        rw [this, ((isLine_iff_isFlat_and_rank_eq_two Λ).mp hΛ).2]
        norm_num
      · exact (isPlane_flatHull_insert hΛ hbΛ).2 ▸ rank_mono hsub
    have hc_ob : c ∈ line a b := mem_line_right_of_mem hb_oc hbo.symm
    have ho_lu : a ∈ lineUnion A Λ := mem_lineUnion.mpr ⟨a, hoA, a, hoΛ, refl_left a a⟩
    exact hc (claim_7_3_4 h4 hProclus hA hΛ hAΛ hbo.symm ho_lu hb_lu hcop hc_ob)
  have hc_not_oa : c ∉ line o a := fun h =>
    hc (mem_lineUnion.mpr ⟨c, hA.1 o hoA a haA h, o, hoΛ, refl_left c o⟩)
  have hP : IsPlane (flatHull (insert c (line o a))) :=
    isPlane_flatHull_insert ⟨o, a, hao.symm, rfl⟩ hc_not_oa
  have hoa_P : line o a ⊆ flatHull (insert c (line o a)) :=
    Set.Subset.trans (Set.subset_insert c _) (subset_flatHull _)
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hdisj : Disjoint (line o a) L :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.inter_comm L _ ▸ hempty)
  have hac : a ≠ c := fun h => hc_not_oa (h ▸ refl_right o a)
  have h3 : IsLong X 3 := fun S hS => le_trans (by norm_num) (h4 S hS)
  obtain ⟨b, hb_ac, hba, hbc⟩ := h3.exists_third_point hac
  obtain ⟨d, hd_ac, hda, hdc, hdb⟩ :=
    exists_point_ne_three_of_isLong_four h4 ⟨a, c, hac, rfl⟩ a c b
  have hb_lu : b ∈ lineUnion A Λ := claim_7_3_7 h4 hProclus hA hΛ hAΛ hc haA hb_ex ⟨hb_ac, hbc⟩
  have hd_lu : d ∈ lineUnion A Λ := claim_7_3_7 h4 hProclus hA hΛ hAΛ hc haA hb_ex ⟨hd_ac, hdc⟩
  have ho_not_ac : o ∉ line a c := fun ho_ac =>
    hc_not_oa (line_comm a o ▸ mem_line_right_of_mem ho_ac hao)
  have hob : o ≠ b := fun h => ho_not_ac (h ▸ hb_ac)
  have hod : o ≠ d := fun h => ho_not_ac (h ▸ hd_ac)
  have hP_ac : line a c ⊆ flatHull (insert c (line o a)) := fun z hz =>
    hP.1 a (hoa_P (refl_right o a)) c (subset_flatHull _ (Set.mem_insert c _)) hz
  have hob_P : line o b ⊆ flatHull (insert c (line o a)) := fun z hz =>
    hP.1 o (hoa_P (refl_left o a)) b (hP_ac hb_ac) hz
  have hod_P : line o d ⊆ flatHull (insert c (line o a)) := fun z hz =>
    hP.1 o (hoa_P (refl_left o a)) d (hP_ac hd_ac) hz
  have hinter_b : ∃! q : X, q ∈ line o b ∩ line o a := by
    refine ⟨o, ⟨refl_left o b, refl_left o a⟩, fun q ⟨hq1, hq2⟩ => ?_⟩
    by_contra hqo
    have hb_oa : b ∈ line o a := by
      have h1 : line o q = line o b := line_eq_of_mem (refl_left o b) hq1 (Ne.symm hqo)
      have h2 : line o q = line o a := line_eq_of_mem (refl_left o a) hq2 (Ne.symm hqo)
      exact h2 ▸ h1.symm ▸ refl_right o b
    have hc_oa : c ∈ line o a := by
      have h1 : line a b = line o a := line_eq_of_mem (refl_right o a) hb_oa hba.symm
      have h2 : line a b = line a c := line_eq_of_mem (refl_left a c) hb_ac hba.symm
      exact h1 ▸ h2.symm ▸ refl_right a c
    exact hc_not_oa hc_oa
  have hinter_d : ∃! q : X, q ∈ line o d ∩ line o a := by
    refine ⟨o, ⟨refl_left o d, refl_left o a⟩, fun q ⟨hq1, hq2⟩ => ?_⟩
    by_contra hqo
    have hd_oa : d ∈ line o a := by
      have h1 : line o q = line o d := line_eq_of_mem (refl_left o d) hq1 (Ne.symm hqo)
      have h2 : line o q = line o a := line_eq_of_mem (refl_left o a) hq2 (Ne.symm hqo)
      exact h2 ▸ h1.symm ▸ refl_right o d
    have hc_oa : c ∈ line o a := by
      have h1 : line a d = line o a := line_eq_of_mem (refl_right o a) hd_oa hda.symm
      have h2 : line a d = line a c := line_eq_of_mem (refl_left a c) hd_ac hda.symm
      exact h1 ▸ h2.symm ▸ refl_right a c
    exact hc_not_oa hc_oa
  obtain ⟨β, ⟨hβ_ob, hβL⟩, _⟩ :=
    proclus_postulate hProclus hP ⟨o, a, hao.symm, rfl⟩ hL ⟨o, b, hob, rfl⟩
      hoa_P hLP hob_P hdisj hinter_b
  obtain ⟨δ, ⟨hδ_od, hδL⟩, _⟩ :=
    proclus_postulate hProclus hP ⟨o, a, hao.symm, rfl⟩ hL ⟨o, d, hod, rfl⟩
      hoa_P hLP hod_P hdisj hinter_d
  have hβδ : β ≠ δ := by
    rintro rfl
    have hβo : β ≠ o := fun h =>
      not_mem_of_inter_eq_empty hempty hβL (h ▸ refl_left o a)
    have hd_ob : d ∈ line o b := by
      have h1 : line o β = line o b := line_eq_of_mem (refl_left o b) hβ_ob hβo.symm
      have h2 : line o β = line o d := line_eq_of_mem (refl_left o d) hδ_od hβo.symm
      exact h1 ▸ h2.symm ▸ refl_right o d
    have ho_ac : o ∈ line a c := by
      have h1 : line b d = line o b := line_eq_of_mem (refl_right o b) hd_ob hdb.symm
      have h2 : line b d = line a c := line_eq_of_mem hb_ac hd_ac hdb.symm
      exact h2 ▸ h1.symm ▸ refl_left o b
    exact ho_not_ac ho_ac
  have hL_eq : line β δ = L := hL.line_eq hβL hδL hβδ
  have ho_lu : o ∈ lineUnion A Λ := mem_lineUnion.mpr ⟨o, hoA, o, hoΛ, refl_left o o⟩
  have hcop_ob : rank (line o b ∪ Λ) ≤ 3 := by
    by_cases hbΛ : b ∈ Λ
    · have : line o b ∪ Λ = Λ := Set.union_eq_right.mpr
        (fun z hz => (isFlat_of_isLine hΛ) o hoΛ b hbΛ hz)
      rw [this, ((isLine_iff_isFlat_and_rank_eq_two Λ).mp hΛ).2]; norm_num
    · have hsub : line o b ∪ Λ ⊆ flatHull (insert b Λ) :=
        Set.union_subset (fun z hz => (isFlat_flatHull _) o
          (subset_flatHull _ (Set.mem_insert_of_mem b hoΛ)) b
          (subset_flatHull _ (Set.mem_insert b Λ)) hz)
          (Set.Subset.trans (Set.subset_insert b Λ) (subset_flatHull _))
      exact (isPlane_flatHull_insert hΛ hbΛ).2 ▸ rank_mono hsub
  have hcop_od : rank (line o d ∪ Λ) ≤ 3 := by
    by_cases hdΛ : d ∈ Λ
    · have : line o d ∪ Λ = Λ := Set.union_eq_right.mpr
        (fun z hz => (isFlat_of_isLine hΛ) o hoΛ d hdΛ hz)
      rw [this, ((isLine_iff_isFlat_and_rank_eq_two Λ).mp hΛ).2]; norm_num
    · have hsub : line o d ∪ Λ ⊆ flatHull (insert d Λ) :=
        Set.union_subset (fun z hz => (isFlat_flatHull _) o
          (subset_flatHull _ (Set.mem_insert_of_mem d hoΛ)) d
          (subset_flatHull _ (Set.mem_insert d Λ)) hz)
          (Set.Subset.trans (Set.subset_insert d Λ) (subset_flatHull _))
      exact (isPlane_flatHull_insert hΛ hdΛ).2 ▸ rank_mono hsub
  have hβ_lu : β ∈ lineUnion A Λ :=
    claim_7_3_4 h4 hProclus hA hΛ hAΛ hob ho_lu hb_lu hcop_ob hβ_ob
  have hδ_lu : δ ∈ lineUnion A Λ :=
    claim_7_3_4 h4 hProclus hA hΛ hAΛ hod ho_lu hd_lu hcop_od hδ_od
  have hβδ_disj_A : line β δ ∩ A = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hzL hzA
    have hzP : z ∈ flatHull (insert c (line o a)) := hLP (hL_eq ▸ hzL)
    have h3rk : IsKRanked X 3 := (isKRanked_and_hasKExchange_of_isKProregular
      (isKProregular_three_of_isProclus hProclus)).1
    have hcA : c ∉ A := fun h => hc (mem_lineUnion.mpr ⟨c, h, o, hoΛ, refl_left c o⟩)
    have hP_inter_A : flatHull (insert c (line o a)) ∩ A = line o a := by
      ext w
      constructor
      · rintro ⟨hwP, hwA⟩
        by_contra hw_oa
        have heq : flatHull (insert c (line o a)) = flatHull (insert w (line o a)) :=
          plane_eq_flatHull_insert_of_isKRanked_three h3rk hP ⟨o, a, hao.symm, rfl⟩ hoa_P hwP hw_oa
        have hc_in : c ∈ flatHull (insert w (line o a)) :=
          heq ▸ subset_flatHull _ (Set.mem_insert c _)
        exact hcA (flatHull_minimal hA.1
          (Set.insert_subset hwA (fun t ht => hA.1 o hoA a haA ht)) hc_in)
      · intro hw_oa
        exact ⟨hoa_P hw_oa, hA.1 o hoA a haA hw_oa⟩
    have hz_oa : z ∈ line o a := hP_inter_A ▸ ⟨hzP, hzA⟩
    exact not_mem_of_inter_eq_empty hempty (hL_eq ▸ hzL) hz_oa
  exact hc (claim_7_3_3 h4 hProclus hA hΛ hAΛ hβδ hβ_lu hδ_lu hβδ_disj_A (hL_eq.symm ▸ hcL))

/-- **Claim 7.3.9.** Under the setup of Theorem 7.3.2 with `c ∉ lineUnion A Λ`,
for any `a, β ∈ A`, `lam ∈ Λ`, and `b ∈ line β lam` with `c ∈ line a b`,
the line `line a β` is Bolyai. -/
private theorem claim_7_3_9 (h4 : IsLong X 4) (hPP : IsParaPlayfair X) {A Λ : Set X}
    (hA : IsPlane A) (hΛ : IsLine Λ) {o c a β lam b : X} (hAΛ : A ∩ Λ = {o})
    (hc : c ∉ lineUnion A Λ) (haA : a ∈ A) (hβA : β ∈ A) (hlamΛ : lam ∈ Λ)
    (hb_βlam : b ∈ line β lam) (hc_ab : c ∈ line a b) :
    IsBolyaiLine (line a β) := by
  have hProclus : IsProclus X := isProclus_of_isParaPlayfair hPP
  have hPA : IsProaffine X := isProaffine_of_isProclus hProclus
  have h3rk : IsKRanked X 3 := (isKRanked_and_hasKExchange_of_isKProregular
    (isKProregular_three_of_isProclus hProclus)).1
  have hoA : o ∈ A := (hAΛ.symm ▸ Set.mem_singleton o).1
  have hoΛ : o ∈ Λ := (hAΛ.symm ▸ Set.mem_singleton o).2
  have ha_lu : a ∈ lineUnion A Λ := mem_lineUnion.mpr ⟨a, haA, o, hoΛ, refl_left a o⟩
  have hb_lu : b ∈ lineUnion A Λ := mem_lineUnion.mpr ⟨β, hβA, lam, hlamΛ, hb_βlam⟩
  have hab : a ≠ b := by
    rintro rfl; rw [line_self] at hc_ab; exact hc (hc_ab ▸ ha_lu)
  have hnot_cop : ¬ rank (line a b ∪ Λ) ≤ 3 := fun hcop =>
    hc (claim_7_3_4 h4 hProclus hA hΛ hAΛ hab ha_lu hb_lu hcop hc_ab)
  have hlam_o : lam ≠ o := by
    rintro rfl
    exact hc (mem_lineUnion.mpr ⟨c, hA.1 a haA b (hA.1 β hβA lam hoA hb_βlam) hc_ab,
      lam, hoΛ, refl_left c lam⟩)
  have hβo : β ≠ o := by
    rintro rfl
    exact hc (mem_lineUnion.mpr ⟨a, haA, b, (isFlat_of_isLine hΛ) β hoΛ lam hlamΛ hb_βlam, hc_ab⟩)
  have haβ : a ≠ β := by
    rintro rfl
    have : line a b = line a lam := line_eq_of_mem (refl_left a lam) hb_βlam hab
    exact hc (mem_lineUnion.mpr ⟨a, haA, lam, hlamΛ, this ▸ hc_ab⟩)
  have hb_not_oβ : b ∉ line o β := fun h =>
    hc (mem_lineUnion.mpr ⟨c, hA.1 a haA b (hA.1 o hoA β hβA h) hc_ab, o, hoΛ, refl_left c o⟩)
  have hob : o ≠ b := fun h => hb_not_oβ (h ▸ refl_left o β)
  -- Proaffinity on `o, β, b` with `lam ∈ line β b \ line o β`:
  have hlam_βb : lam ∈ line β b := by
    have hβb : β ≠ b := fun h => hb_not_oβ (h ▸ refl_right o β)
    exact mem_line_right_of_mem hb_βlam hβb
  have hlam_not_oβ : lam ∉ line o β := fun h =>
    hlam_o (Set.mem_singleton_iff.mp (hAΛ ▸ ⟨hA.1 o hoA β hβA h, hlamΛ⟩))
  obtain ⟨u₀, _, hu₀⟩ := hPA o β b lam ⟨hlam_βb, hlam_not_oβ⟩
  obtain ⟨b', hb'_ob, hb'o, hb'b, hb'u₀⟩ :=
    exists_point_ne_three_of_isLong_four h4 ⟨o, b, hob, rfl⟩ o b u₀
  obtain ⟨β', hβ'_b'lam, hβ'_oβ⟩ := hu₀ b' ⟨hb'_ob, hb'u₀⟩
  have hβ'A : β' ∈ A := hA.1 o hoA β hβA hβ'_oβ
  have hlam_β' : lam ≠ β' := fun h =>
    hlam_o (Set.mem_singleton_iff.mp (hAΛ ▸ ⟨h ▸ hβ'A, hlamΛ⟩))
  have hb'_β'lam : b' ∈ line β' lam :=
    line_comm lam β' ▸ mem_line_left_of_mem hβ'_b'lam hlam_β'
  -- Apply Claim 7.3.8 to `line c b'` in plane `flatHull (insert c (line o a))`:
  have hac : a ≠ c := fun h => hc (h ▸ ha_lu)
  have hb_ac : b ∈ line a c := mem_line_right_of_mem hc_ab hac
  have hb_ex : ∃ x ∈ line a c ∩ lineUnion A Λ, x ≠ a := ⟨b, ⟨hb_ac, hb_lu⟩, hab.symm⟩
  have hcb' : c ≠ b' := by
    rintro rfl
    exact hc (mem_lineUnion.mpr ⟨β', hβ'A, lam, hlamΛ, hb'_β'lam⟩)
  have hb'_P : b' ∈ flatHull (insert c (line o a)) := by
    have hP_flat : IsFlat (flatHull (insert c (line o a))) := isFlat_flatHull _
    have hoP : o ∈ flatHull (insert c (line o a)) :=
      subset_flatHull _ (Set.mem_insert_of_mem c (refl_left o a))
    have haP : a ∈ flatHull (insert c (line o a)) :=
      subset_flatHull _ (Set.mem_insert_of_mem c (refl_right o a))
    have hcP : c ∈ flatHull (insert c (line o a)) := subset_flatHull _ (Set.mem_insert c _)
    have hbP : b ∈ flatHull (insert c (line o a)) := hP_flat a haP c hcP hb_ac
    exact hP_flat o hoP b hbP hb'_ob
  have hcb'_P : line c b' ⊆ flatHull (insert c (line o a)) := fun z hz =>
    (isFlat_flatHull _) c (subset_flatHull _ (Set.mem_insert c _)) b' hb'_P hz
  obtain ⟨a', ha'_cb', ha'_oa⟩ :=
    claim_7_3_8 h4 hProclus hA hΛ hAΛ hc haA hb_ex ⟨c, b', hcb', rfl⟩ (refl_left c b') hcb'_P
  have ha'A : a' ∈ A := hA.1 o hoA a haA ha'_oa
  have ha'b' : a' ≠ b' := by
    rintro rfl
    have hβ'b' : a' ∈ A := ha'A
    have hb_A : b ∈ A := hA.1 o hoA a' hβ'b' (mem_line_right_of_mem hb'_ob hb'o.symm)
    exact hb_not_oβ (by
      have : c ∈ A := hA.1 a haA b hb_A hc_ab
      exact absurd (mem_lineUnion.mpr ⟨c, this, o, hoΛ, refl_left c o⟩) hc)
  have hc_a'b' : c ∈ line a' b' := mem_line_left_of_mem' ha'_cb' ha'b'
  have ha'β' : a' ≠ β' := by
    rintro rfl
    have : line a' b' = line a' lam := line_eq_of_mem (refl_left a' lam) hb'_β'lam ha'b'
    exact hc (mem_lineUnion.mpr ⟨a', ha'A, lam, hlamΛ, this ▸ hc_a'b'⟩)
  -- Show `line a' β'` and `line a β` are disjoint in `A`:
  have hdisj : line a β ∩ line a' β' = ∅ := by
    ext α
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hα_aβ hα_a'β'
    -- `c, lam, α` are non-collinear (Claim 7.3.6) and lie in both planes:
    -- and `flatHull (insert lam (line a' β'))`.
    have hdisj1 : line lam c ∩ line a β = ∅ :=
      claim_7_3_6 h4 hProclus hA hΛ hAΛ hc haA hβA hlamΛ hlam_o hb_βlam hc_ab
    have hdisj2 : line lam c ∩ line a' β' = ∅ :=
      claim_7_3_6 h4 hProclus hA hΛ hAΛ hc ha'A hβ'A hlamΛ hlam_o hb'_β'lam hc_a'b'
    have hlam_c : lam ≠ c := fun h =>
      hc (mem_lineUnion.mpr ⟨o, hoA, lam, hlamΛ, h ▸ refl_right o lam⟩)
    have hα_not_lamc : α ∉ line lam c := fun h => not_mem_of_inter_eq_empty hdisj1 h hα_aβ
    set P₁ := flatHull (insert lam (line a β))
    set P₂ := flatHull (insert lam (line a' β'))
    have hlam_not_aβ : lam ∉ line a β := fun h =>
      not_mem_of_inter_eq_empty hdisj1 (refl_left lam c) h
    have hlam_not_a'β' : lam ∉ line a' β' := fun h =>
      not_mem_of_inter_eq_empty hdisj2 (refl_left lam c) h
    have hP₁ : IsPlane P₁ := isPlane_flatHull_insert ⟨a, β, haβ, rfl⟩ hlam_not_aβ
    have hP₂ : IsPlane P₂ := isPlane_flatHull_insert ⟨a', β', ha'β', rfl⟩ hlam_not_a'β'
    have hcP₁ : c ∈ P₁ := by
      have haP₁ : a ∈ P₁ := subset_flatHull _ (Set.mem_insert_of_mem lam (refl_left a β))
      have hβP₁ : β ∈ P₁ := subset_flatHull _ (Set.mem_insert_of_mem lam (refl_right a β))
      have hlamP₁ : lam ∈ P₁ := subset_flatHull _ (Set.mem_insert lam _)
      have hbP₁ : b ∈ P₁ := hP₁.1 β hβP₁ lam hlamP₁ hb_βlam
      exact hP₁.1 a haP₁ b hbP₁ hc_ab
    have hcP₂ : c ∈ P₂ := by
      have ha'P₂ : a' ∈ P₂ := subset_flatHull _ (Set.mem_insert_of_mem lam (refl_left a' β'))
      have hβ'P₂ : β' ∈ P₂ := subset_flatHull _ (Set.mem_insert_of_mem lam (refl_right a' β'))
      have hlamP₂ : lam ∈ P₂ := subset_flatHull _ (Set.mem_insert lam _)
      have hb'P₂ : b' ∈ P₂ := hP₂.1 β' hβ'P₂ lam hlamP₂ hb'_β'lam
      exact hP₂.1 a' ha'P₂ b' hb'P₂ hc_a'b'
    have hlamc_P₁ : line lam c ⊆ P₁ := fun z hz =>
      hP₁.1 lam (subset_flatHull _ (Set.mem_insert lam _)) c hcP₁ hz
    have hlamc_P₂ : line lam c ⊆ P₂ := fun z hz =>
      hP₂.1 lam (subset_flatHull _ (Set.mem_insert lam _)) c hcP₂ hz
    have hαP₁ : α ∈ P₁ := subset_flatHull _ (Set.mem_insert_of_mem lam hα_aβ)
    have hαP₂ : α ∈ P₂ := subset_flatHull _ (Set.mem_insert_of_mem lam hα_a'β')
    have hP₁_eq : P₁ = flatHull (insert α (line lam c)) :=
      plane_eq_flatHull_insert_of_isKRanked_three h3rk hP₁ ⟨lam, c, hlam_c, rfl⟩ hlamc_P₁ hαP₁
        hα_not_lamc
    have hP₂_eq : P₂ = flatHull (insert α (line lam c)) :=
      plane_eq_flatHull_insert_of_isKRanked_three h3rk hP₂ ⟨lam, c, hlam_c, rfl⟩ hlamc_P₂ hαP₂
        hα_not_lamc
    have hP_eq : P₁ = P₂ := hP₁_eq.trans hP₂_eq.symm
    have hbP₁ : b ∈ P₁ := hP₁.1 β (subset_flatHull _ (Set.mem_insert_of_mem lam (refl_right a β)))
      lam (subset_flatHull _ (Set.mem_insert lam _)) hb_βlam
    have hb'P₁ : b' ∈ P₁ := hP_eq ▸ hP₂.1 β'
      (subset_flatHull _ (Set.mem_insert_of_mem lam (refl_right a' β')))
      lam (subset_flatHull _ (Set.mem_insert lam _)) hb'_β'lam
    have hoP₁ : o ∈ P₁ := hP₁.1 b hbP₁ b' hb'P₁ (mem_line_left_of_mem hb'_ob hb'b.symm)
    have hΛ_P₁ : Λ ⊆ P₁ := by
      have hΛ_eq : line o lam = Λ := hΛ.line_eq hoΛ hlamΛ hlam_o.symm
      rw [← hΛ_eq]
      exact fun z hz => hP₁.1 o hoP₁ lam (subset_flatHull _ (Set.mem_insert lam _)) hz
    have hab_P₁ : line a b ⊆ P₁ := fun z hz =>
      hP₁.1 a (subset_flatHull _ (Set.mem_insert_of_mem lam (refl_left a β))) b hbP₁ hz
    exact hnot_cop (hP₁.2 ▸ rank_mono (Set.union_subset hab_P₁ hΛ_P₁))
  have hrk3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) :=
    hA.2 ▸ rank_mono (Set.subset_univ A)
  have hcop : Coplanar (line a β) (line a' β') :=
    ⟨⟨a, β, haβ, rfl⟩, ⟨a', β', ha'β', rfl⟩, hA.2 ▸ rank_mono
      (Set.union_subset (fun z hz => hA.1 a haA β hβA hz) (fun z hz => hA.1 a' ha'A β' hβ'A hz))⟩
  exact (isBolyaiLine_iff_exists_disjoint_coplanar_of_isLong_four h4 hPP hrk3
    ⟨a, β, haβ, rfl⟩).mpr ⟨line a' β', ⟨a', β', ha'β', rfl⟩, hdisj, hcop⟩

/-- **Theorem 7.3.2.** Every 4-long para-Playfair bi-Bolyai liner `X` is regular. -/
theorem isRegular_of_isLong_four_isParaPlayfair_isBiBolyai (h4 : IsLong X 4)
    (hPP : IsParaPlayfair X) (hBB : IsBiBolyai X) : IsRegular X := by
  have h3 : IsLong X 3 := fun S hS => le_trans (by norm_num) (h4 S hS)
  have hProclus : IsProclus X := isProclus_of_isParaPlayfair hPP
  have hPA : IsProaffine X := isProaffine_of_isProclus hProclus
  have h3pr : IsKProregular X 3 := isKProregular_three_of_isProclus hProclus
  have h3reg : IsKRegular X 3 := (isKRegular_iff_isKProregular_of_isLong_three h3 3).mpr h3pr
  have h3rk : IsKRanked X 3 := (isKRanked_and_hasKExchange_of_isKProregular h3pr).1
  rw [isRegular_iff_isKRegular_four_and_AR.1]
  intro S hS_lt o ho p hp
  by_cases hS3 : #S < 3
  · exact h3reg S hS3 o ho p hp
  · push Not at hS3
    set A := flatHull S
    have hA_flat : IsFlat A := isFlat_flatHull S
    by_cases hArk : rank A < 3
    · have hEx3 : HasKExchange X 3 := (isKRanked_and_hasKExchange_of_isKProregular h3pr).2
      obtain ⟨S', hS'S, hS'mk, hSS'⟩ := exists_subset_mk_eq_rank hEx3
        (le_of_lt (rank_flatHull S ▸ hArk))
      have hS'_lt3 : #S' < 3 := by rw [hS'mk, ← rank_flatHull S]; exact hArk
      have hhull_eq : flatHull S' = flatHull S :=
        le_antisymm (flatHull_mono hS'S) (flatHull_minimal (isFlat_flatHull S') hSS')
      have hreg := h3reg S' hS'_lt3 o (hhull_eq.symm ▸ ho) p (hhull_eq.symm ▸ hp)
      rw [← flatHull_insert_flatHull, ← hhull_eq, flatHull_insert_flatHull, hreg, hhull_eq]
    · push Not at hArk
      have hS_le3 : #S ≤ 3 := cardinal_le_nat_of_lt_succ (by exact_mod_cast hS_lt)
      have hA_plane : IsPlane A :=
        ⟨hA_flat, le_antisymm (by rw [rank_flatHull]; exact le_trans (rank_le_mk S) hS_le3) hArk⟩
      have hop : o ≠ p := fun h => hp (h ▸ ho)
      set Λ := line o p
      have hΛ : IsLine Λ := ⟨o, p, hop, rfl⟩
      have hAΛ : A ∩ Λ = {o} := by
        ext z
        constructor
        · rintro ⟨hzA, hzΛ⟩
          by_contra hzo
          have hpA : p ∈ A := hA_flat o ho z hzA (mem_line_right_of_mem hzΛ (Ne.symm hzo))
          exact hp hpA
        · rintro rfl
          exact ⟨ho, refl_left z p⟩
      apply le_antisymm _ (by
        rw [← flatHull_insert_flatHull]
        exact lineUnion_line_subset_flatHull_insert ho)
      -- It suffices to show `IsFlat (lineUnion A Λ)`:
      suffices hflat : IsFlat (lineUnion A Λ) by
        rw [← flatHull_insert_flatHull]
        refine flatHull_minimal hflat (Set.insert_subset ?_ ?_)
        · exact mem_lineUnion.mpr ⟨o, ho, p, refl_right o p, refl_right o p⟩
        · intro x hxA
          exact mem_lineUnion.mpr ⟨x, hxA, o, refl_left o p, refl_left x o⟩
      by_contra hnot_flat
      unfold IsFlat at hnot_flat
      push Not at hnot_flat
      obtain ⟨a₀, ha₀_lu, b₀, hb₀_lu, hnot_sub⟩ := hnot_flat
      rw [Set.not_subset] at hnot_sub
      obtain ⟨c, hc_a₀b₀, hc_not_lu⟩ := hnot_sub
      have ha₀b₀ : a₀ ≠ b₀ := by
        rintro rfl; rw [line_self] at hc_a₀b₀; exact hc_not_lu (hc_a₀b₀ ▸ ha₀_lu)
      have hmeet_A : (line a₀ b₀ ∩ A).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hdisj
        exact hc_not_lu (claim_7_3_3 h4 hProclus hA_plane hΛ hAΛ ha₀b₀ ha₀_lu hb₀_lu hdisj hc_a₀b₀)
      obtain ⟨a, ha_line, haA⟩ := hmeet_A
      have hb_ex : ∃ b ∈ ({a₀, b₀} : Set X), b ∉ A := by
        by_contra h; push Not at h
        have hcA : c ∈ A := hA_flat a₀ (h a₀ (Or.inl rfl)) b₀ (h b₀ (Or.inr rfl)) hc_a₀b₀
        exact hc_not_lu (mem_lineUnion.mpr ⟨c, hcA, o, refl_left o p, refl_left c o⟩)
      obtain ⟨b, hb_pair, hbA⟩ := hb_ex
      have hb_line : b ∈ line a₀ b₀ := by
        rcases hb_pair with rfl | rfl
        · exact refl_left b b₀
        · exact refl_right a₀ b
      have hb_lu : b ∈ lineUnion A Λ := by
        rcases hb_pair with rfl | rfl
        · exact ha₀_lu
        · exact hb₀_lu
      have hab : a ≠ b := fun h => hbA (h ▸ haA)
      have hc_ab : c ∈ line a b := by
        have : line a b = line a₀ b₀ := line_eq_of_mem ha_line hb_line hab
        exact this ▸ hc_a₀b₀
      have hoΛ : o ∈ Λ := refl_left o p
      have ha_lu : a ∈ lineUnion A Λ := mem_lineUnion.mpr ⟨a, haA, o, hoΛ, refl_left a o⟩
      have hnot_cop : ¬ rank (line a b ∪ Λ) ≤ 3 := fun hcop =>
        hc_not_lu (claim_7_3_4 h4 hProclus hA_plane hΛ hAΛ hab ha_lu hb_lu hcop hc_ab)
      obtain ⟨β, hβA, lam, hlamΛ, hb_βlam⟩ := mem_lineUnion.mp hb_lu
      have hβ_bolyai : IsBolyaiLine (line a β) :=
        claim_7_3_9 h4 hPP hA_plane hΛ hAΛ hc_not_lu haA hβA hlamΛ hb_βlam hc_ab
      have hlam_o : lam ≠ o := by
        rintro rfl
        exact hbA (hA_flat β hβA lam ho hb_βlam)
      have hβo : β ≠ o := by
        rintro rfl
        have hbΛ : b ∈ Λ := (isFlat_of_isLine hΛ) β hoΛ lam hlamΛ hb_βlam
        exact hc_not_lu (mem_lineUnion.mpr ⟨a, haA, b, hbΛ, hc_ab⟩)
      have hb_not_oβ : b ∉ line o β := fun h => hbA (hA_flat o ho β hβA h)
      have hΛ_eq : line o lam = Λ := hΛ.line_eq hoΛ hlamΛ hlam_o.symm
      obtain ⟨u₀, _, hu₀⟩ := hPA o β lam b ⟨hb_βlam, hb_not_oβ⟩
      obtain ⟨μ, hμΛ, hμo, hμlam, hμu₀⟩ :=
        exists_point_ne_three_of_isLong_four h4 hΛ o lam u₀
      obtain ⟨γ, hγ_μb, hγ_oβ⟩ := hu₀ μ ⟨hΛ_eq.symm ▸ hμΛ, hμu₀⟩
      have hγA : γ ∈ A := hA_flat o ho β hβA hγ_oβ
      have hμγ : μ ≠ γ := fun h => hμo (Set.mem_singleton_iff.mp (hAΛ ▸ ⟨h ▸ hγA, hμΛ⟩))
      have hb_γμ : b ∈ line γ μ := line_comm μ γ ▸ mem_line_right_of_mem hγ_μb hμγ
      have hγ_bolyai : IsBolyaiLine (line a γ) :=
        claim_7_3_9 h4 hPP hA_plane hΛ hAΛ hc_not_lu haA hγA hμΛ hb_γμ hc_ab
      have hβγ : β ≠ γ := by
        rintro rfl
        have hβb : β ≠ b := fun h => hb_not_oβ (h ▸ refl_right o β)
        have hμ_βlam : μ ∈ line β lam := by
          have h1 : line β b = line β lam := line_eq_of_mem (refl_left β lam) hb_βlam hβb
          have h2 : line β b = line β μ := line_eq_of_mem (refl_left β μ) hb_γμ hβb
          exact h1 ▸ h2.symm ▸ refl_right β μ
        have hβΛ : β ∈ Λ := by
          have h1 : line lam μ = Λ := hΛ.line_eq hlamΛ hμΛ hμlam.symm
          have h2 : line lam μ = line β lam :=
            line_eq_of_mem (refl_right β lam) hμ_βlam hμlam.symm
          exact h1 ▸ h2.symm ▸ refl_left β lam
        exact hβo (Set.mem_singleton_iff.mp (hAΛ ▸ ⟨hβA, hβΛ⟩))
      have ha_not_oβ : a ∉ line o β := by
        intro ha_oβ
        have hβΛ : β ∉ Λ := fun h => hβo (Set.mem_singleton_iff.mp (hAΛ ▸ ⟨hβA, h⟩))
        have hPβ : IsPlane (flatHull (insert β Λ)) := isPlane_flatHull_insert hΛ hβΛ
        have hsub : line a b ∪ Λ ⊆ flatHull (insert β Λ) := by
          refine Set.union_subset ?_ (Set.Subset.trans (Set.subset_insert β Λ) (subset_flatHull _))
          have hoP : o ∈ flatHull (insert β Λ) :=
            subset_flatHull _ (Set.mem_insert_of_mem β hoΛ)
          have hβP : β ∈ flatHull (insert β Λ) := subset_flatHull _ (Set.mem_insert β Λ)
          have hlamP : lam ∈ flatHull (insert β Λ) :=
            subset_flatHull _ (Set.mem_insert_of_mem β hlamΛ)
          have haP : a ∈ flatHull (insert β Λ) := hPβ.1 o hoP β hβP ha_oβ
          have hbP : b ∈ flatHull (insert β Λ) := hPβ.1 β hβP lam hlamP hb_βlam
          exact fun z hz => hPβ.1 a haP b hbP hz
        exact hnot_cop (hPβ.2 ▸ rank_mono hsub)
      have haβ_ne_aγ : line a β ≠ line a γ := by
        intro heq
        have hγ_aβ : γ ∈ line a β := heq ▸ refl_right a γ
        have ha_oβ : a ∈ line o β := by
          have h1 : line β γ = line o β := line_eq_of_mem (refl_right o β) hγ_oβ hβγ
          have h2 : line β γ = line a β :=
            line_eq_of_mem (refl_right a β) hγ_aβ hβγ
          exact h1 ▸ h2.symm ▸ refl_left a β
        exact ha_not_oβ ha_oβ
      have hconc : Concurrent (line a β) (line a γ) :=
        Concurrent.of_inter_nonempty_ne hβ_bolyai.1 hγ_bolyai.1 haβ_ne_aγ
          ⟨a, refl_left a β, refl_left a γ⟩
      have hA_eq_hull : flatHull (line a β ∪ line a γ) = A := by
        have hsub : flatHull (line a β ∪ line a γ) ⊆ A :=
          flatHull_minimal hA_flat (Set.union_subset
            (fun z hz => hA_flat a haA β hβA hz) (fun z hz => hA_flat a haA γ hγA hz))
        have hP_conc : IsPlane (flatHull (line a β ∪ line a γ)) := hconc.isPlane_flatHull_union
        exact h3rk _ _ hP_conc.1 hA_flat hsub (hP_conc.2.trans hA_plane.2.symm)
          (by rw [hP_conc.2]; simp) (le_of_eq hP_conc.2)
      have hao : o ≠ a := fun h => ha_not_oβ (h ▸ refl_left o β)
      have hoa_sub : line o a ⊆ flatHull (line a β ∪ line a γ) := by
        rw [hA_eq_hull]
        exact fun z hz => hA_flat o ho a haA hz
      have hoa_bolyai : IsBolyaiLine (line o a) :=
        hBB (line a β) (line a γ) hconc hβ_bolyai hγ_bolyai (line o a) ⟨o, a, hao, rfl⟩ hoa_sub
      have hc_not_oa : c ∉ line o a := fun h =>
        hc_not_lu (mem_lineUnion.mpr ⟨c, hA_flat o ho a haA h, o, hoΛ, refl_left c o⟩)
      obtain ⟨Lc, hLc_line, hcLc, hLc_sub⟩ := hoa_bolyai.2 c hc_not_oa
      have hac : a ≠ c := fun h => hc_not_lu (h ▸ ha_lu)
      have hb_ac : b ∈ line a c := mem_line_right_of_mem hc_ab hac
      obtain ⟨w, hwLc, hw_oa⟩ :=
        claim_7_3_8 h4 hProclus hA_plane hΛ hAΛ hc_not_lu haA ⟨b, ⟨hb_ac, hb_lu⟩, hab.symm⟩
          hLc_line hcLc (fun z hz => (hLc_sub hz).1)
      exact (hLc_sub hwLc).2 hw_oa

end Liner
