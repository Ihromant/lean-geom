import LeanGeom.Liner.Axioms.Parallelity
import Mathlib.Tactic.TFAE

/-!
# Proaffine and Proclus Liners (§3.6)

Characterization of Proclus liners (`proclus_tfae`, Theorem 3.6.1, with Claims 3.6.2–3.6.6),
first-order axiomatization (`isProclus_iff_firstOrder`, Proposition 3.6.7),
the Proclus Postulate (`proclus_postulate`, Proposition 3.6.10), and equicardinality of
coplanar disjoint lines (`mk_eq_of_disjoint_of_rank_union_le_three`, Corollary 3.6.11).
-/

open Set Cardinal

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-! ## 3.6. Proaffine and Proclus liners -/

/-- Claim 3.6.2: Every Proclus liner is proaffine. -/
theorem isProaffine_of_isProclus (hProclus : IsProclus X) : IsProaffine X :=
  isProaffine_of_isKHypoparallel_one (isProclus_iff_isKHypoparallel_one.mp hProclus)

/-- Claim 3.6.3: Every Proclus liner is 3-proregular. -/
theorem isKProregular_three_of_isProclus (hProclus : IsProclus X) : IsKProregular X 3 := by
  intro A hA o ho p hp hne
  by_cases hA2 : #A < 2
  · exact isKRegular_two A hA2 o ho p hp
  · push Not at hA2
    rcases exists_pair_eq_of_two_le_mk_lt_three hA2 hA with ⟨a₁, a₂, ha₁₂, rfl⟩
    have hL_A : IsLine (flatHull ({a₁, a₂} : Set X)) := by
      rw [flatHull_pair]
      exact ⟨a₁, a₂, ha₁₂, rfl⟩
    set F : Set X := flatHull ({a₁, a₂} : Set X)
    set Λ : Set X := lineUnion F (line o p)
    have hF_flat : IsFlat F := isFlat_flatHull _
    have hop : o ≠ p := fun h => hp (h ▸ ho)
    have hop_line : IsLine (line o p) := ⟨o, p, hop, rfl⟩
    have hF_sub_Λ : F ⊆ Λ :=
      fun z hz => mem_lineUnion.mpr ⟨z, hz, o, refl_left o p, refl_left z o⟩
    have hop_sub_Λ : line o p ⊆ Λ :=
      fun z hz => mem_lineUnion.mpr ⟨o, ho, z, hz, refl_right o z⟩
    have hΛ_sub_Q : Λ ⊆ flatHull (insert p F) := lineUnion_line_subset_flatHull_insert ho
    have hQ : IsPlane (flatHull (insert p F)) := isPlane_flatHull_insert hL_A hp
    rcases exists_third_point_of_line_ne_pair hne with ⟨q, hqop, hqo, hqp⟩
    have hΛ_flat : IsFlat Λ := by
      intro a ha b hb c hc
      by_contra hcΛ
      have hcF : c ∉ F := fun h => hcΛ (hF_sub_Λ h)
      have hcop : c ∉ line o p := fun h => hcΛ (hop_sub_Λ h)
      have hnotF_of_op : ∀ {w : X}, w ∈ line o p → w ≠ o → w ∉ F := fun hwop hwo hwF =>
        hp (hF_flat o ho _ hwF
          ((line_eq_of_mem (refl_left o p) hwop hwo.symm).symm ▸ refl_right o p))
      have hab : a ≠ b := by
        rintro rfl
        rw [line_self, mem_singleton_iff] at hc
        exact hcΛ (hc ▸ ha)
      have hcore : ∀ u v : X, u ∈ Λ → v ∈ Λ → u ≠ v → c ∈ line u v → v ∉ F → False := by
        intro u v hu hv huv hcuv hvF
        by_cases hinter : (line u v ∩ F).Nonempty
        · rcases hinter with ⟨α, hαuv, hαF⟩
          have hαc : α ≠ c := fun h => hcF (h ▸ hαF)
          have hv_αc : v ∈ line α c := by
            rw [line_eq_of_mem hαuv hcuv hαc]
            exact refl_right u v
          rcases mem_lineUnion.mp hv with ⟨x, hxF, y, hyop, hvxy⟩
          have hyF : y ∉ F := fun hyF => hvF (hF_flat x hxF y hyF hvxy)
          have hxv : x ≠ v := fun h => hvF (h ▸ hxF)
          have hy_xv : y ∈ line x v := mem_line_right_of_mem hvxy hxv
          by_cases hαx : α = x
          · subst hαx
            have hline1 : line α v = line α c := line_eq_of_mem (refl_left α c) hv_αc hxv
            have hline2 : line α v = line α y := line_eq_of_mem (refl_left α y) hvxy hxv
            have hc_αy : c ∈ line α y := hline2 ▸ hline1.symm ▸ refl_right α c
            exact hcΛ (mem_lineUnion.mpr ⟨α, hxF, y, hyop, hc_αy⟩)
          · set P : Set X := flatHull (insert c F)
            have hP : IsPlane P := isPlane_flatHull_insert hL_A hcF
            have hvP : v ∈ P :=
              isFlat_flatHull _ α (subset_flatHull _ (Or.inr hαF))
                c (subset_flatHull _ (Or.inl rfl)) hv_αc
            have hyP : y ∈ P :=
              isFlat_flatHull _ x (subset_flatHull _ (Or.inr hxF)) v hvP hy_xv
            have hoy : o ≠ y := fun h => hyF (h ▸ ho)
            have hop_eq_oy : line o p = line o y := (line_eq_of_mem (refl_left o p) hyop hoy).symm
            have hop_sub_P : line o p ⊆ P := by
              rw [hop_eq_oy]
              exact isFlat_flatHull _ o (subset_flatHull _ (Or.inr ho)) y hyP
            have hI_ss : {w : X | w ∈ line o p ∧ line w c ∩ F = ∅}.Subsingleton := by
              intro w₁ ⟨hw₁op, hw₁disj⟩ w₂ ⟨hw₂op, hw₂disj⟩
              by_contra hw₁₂
              have hline_eq : line w₁ c = line w₂ c :=
                hProclus P F hP hL_A (Subset.trans (subset_insert c F) (subset_flatHull _))
                  c ⟨subset_flatHull _ (Or.inl rfl), hcF⟩
                  (line_mem_parallelLines hP (hop_sub_P hw₁op) (subset_flatHull _ (Or.inl rfl))
                    (fun h => hcop (h ▸ hw₁op)) hw₁disj)
                  (line_mem_parallelLines hP (hop_sub_P hw₂op) (subset_flatHull _ (Or.inl rfl))
                    (fun h => hcop (h ▸ hw₂op)) hw₂disj)
              have h3 : line w₁ w₂ = line w₁ c :=
                line_eq_of_mem (refl_left w₁ c) (hline_eq ▸ refl_left w₂ c) hw₁₂
              exact not_mem_of_inter_eq_empty hw₁disj
                (h3 ▸ (line_eq_of_mem hw₁op hw₂op hw₁₂).symm ▸ refl_left o p) ho
            have hw_ex : ∃ w ∈ line o p, w ≠ o ∧ (line w c ∩ F).Nonempty := by
              by_cases hpI : line p c ∩ F = ∅
              · refine ⟨q, hqop, hqo, Set.nonempty_iff_ne_empty.mpr fun hqI => hqp ?_⟩
                exact hI_ss ⟨hqop, hqI⟩ ⟨refl_right o p, hpI⟩
              · exact ⟨p, refl_right o p, hop.symm, Set.nonempty_iff_ne_empty.mpr hpI⟩
            rcases hw_ex with ⟨w, hwop, hwo, γ, hγwc, hγF⟩
            have hγw : γ ≠ w := fun h => hnotF_of_op hwop hwo (h ▸ hγF)
            exact hcΛ (mem_lineUnion.mpr ⟨γ, hγF, w, hwop,
              mem_line_left_of_mem' (line_comm w c ▸ hγwc) hγw⟩)
        · rw [Set.not_nonempty_iff_eq_empty] at hinter
          have huv_sub_Q : line u v ⊆ flatHull (insert p F) :=
            hQ.1 u (hΛ_sub_Q hu) v (hΛ_sub_Q hv)
          have h_inter_op : (line o p ∩ line u v).Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty] at hempty
            have ho_not_uv : o ∉ line u v :=
              fun ho_uv => not_mem_of_inter_eq_empty hinter ho_uv ho
            have hF_par : F ∈ parallelLines (flatHull (insert p F)) (line u v) o :=
              ⟨hL_A, ho, fun _ hz => ⟨subset_flatHull _ (Or.inr hz), fun hzuv =>
                not_mem_of_inter_eq_empty hinter hzuv hz⟩⟩
            have hop_par : line o p ∈ parallelLines (flatHull (insert p F)) (line u v) o :=
              ⟨hop_line, refl_left o p, fun _ hz =>
                ⟨hΛ_sub_Q (hop_sub_Λ hz), not_mem_of_inter_eq_empty hempty hz⟩⟩
            have hEq : F = line o p :=
              hProclus (flatHull (insert p F)) (line u v) hQ ⟨u, v, huv, rfl⟩ huv_sub_Q
                o ⟨subset_flatHull _ (Or.inr ho), ho_not_uv⟩ hF_par hop_par
            exact hp (hEq.symm ▸ refl_right o p)
          rcases h_inter_op with ⟨w, hwop, hwuv⟩
          have hy_ex : ∃ y ∈ line o p, y ≠ o ∧ y ≠ w := by
            by_cases hwp : w = p
            · exact ⟨q, hqop, hqo, hwp.symm ▸ hqp⟩
            · exact ⟨p, refl_right o p, hop.symm, Ne.symm hwp⟩
          rcases hy_ex with ⟨y, hyop, hyo, hyw⟩
          have hyF : y ∉ F := hnotF_of_op hyop hyo
          have hwc : w ≠ c := fun h => hcop (h ▸ hwop)
          have hyc : y ≠ c := fun h => hcop (h ▸ hyop)
          have hwc_eq_uv : line w c = line u v := line_eq_of_mem hwuv hcuv hwc
          have hwc_par : line w c ∈ parallelLines (flatHull (insert p F)) F c :=
            ⟨⟨w, c, hwc, rfl⟩, refl_right w c, fun _ hz =>
              ⟨huv_sub_Q (hwc_eq_uv ▸ hz), not_mem_of_inter_eq_empty hinter (hwc_eq_uv ▸ hz)⟩⟩
          have hyc_inter : (line y c ∩ F).Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty] at hempty
            have hyc_par := line_mem_parallelLines hQ (hΛ_sub_Q (hop_sub_Λ hyop))
              (huv_sub_Q hcuv) hyc hempty
            have hEq : line y c = line w c :=
              hProclus (flatHull (insert p F)) F hQ hL_A
                (Subset.trans (subset_insert p F) (subset_flatHull _))
                c ⟨huv_sub_Q hcuv, hcF⟩ hyc_par hwc_par
            have hy_wc : y ∈ line w c := hEq ▸ refl_left y c
            have h1 : line y w = line w c := line_eq_of_mem hy_wc (refl_left w c) hyw
            have h2 : line y w = line o p := line_eq_of_mem hyop hwop hyw
            exact not_mem_of_inter_eq_empty hinter (hwc_eq_uv ▸ h1 ▸ h2.symm ▸ refl_left o p) ho
          rcases hyc_inter with ⟨x, hxyc, hxF⟩
          have hxy : x ≠ y := fun h => hyF (h ▸ hxF)
          have hc_xy : c ∈ line x y := mem_line_left_of_mem' (line_comm y c ▸ hxyc) hxy
          exact hcΛ (mem_lineUnion.mpr ⟨x, hxF, y, hyop, hc_xy⟩)
      by_cases hbF : b ∈ F
      · by_cases haF : a ∈ F
        · exact hcF (hF_flat a haF b hbF hc)
        · exact hcore b a hb ha hab.symm (line_comm a b ▸ hc) haF
      · exact hcore a b ha hb hab hc hbF
    apply Subset.antisymm
    · rw [← flatHull_insert_flatHull]
      refine flatHull_minimal hΛ_flat ?_
      intro z hz
      rcases hz with rfl | hzF
      · exact hop_sub_Λ (refl_right o z)
      · exact hF_sub_Λ hzF
    · rw [← flatHull_insert_flatHull]
      exact hΛ_sub_Q

/-- Claim 3.6.4: Condition (3) of Theorem 3.6.1 implies that `X` is proaffine. -/
theorem isProaffine_of_proclus_cond3
    (h3 : ∀ L : Set X, IsLine L → ∀ o ∈ L, ∀ x ∉ L, ∀ y ∈ flatHull (insert x L),
      {u : X | u ∈ line o x ∧ line u y ∩ L = ∅}.Subsingleton) :
    IsProaffine X := by
  intro o x y p ⟨hpxy, hpox⟩
  by_cases hox : o = x
  · subst hox
    exact ⟨p, hpxy, fun v ⟨hvoy, hvp⟩ =>
      ⟨o, line_eq_of_mem hvoy hpxy hvp ▸ refl_left o y, refl_left o o⟩⟩
  · have hL : IsLine (line o x) := ⟨o, x, hox, rfl⟩
    have hyox : y ∉ line o x := fun hyox =>
      hpox (isFlat_of_isLine hL x (refl_right o x) y hyox hpxy)
    have hp_hull : p ∈ flatHull (insert y (line o x)) :=
      isFlat_flatHull _ x (subset_flatHull _ (Or.inr (refl_right o x)))
        y (subset_flatHull _ (Or.inl rfl)) hpxy
    have hss := h3 (line o x) hL o (refl_left o x) y hyox p hp_hull
    by_cases hne : {u : X | u ∈ line o y ∧ line u p ∩ line o x = ∅}.Nonempty
    · rcases hne with ⟨u, huoy, hudisj⟩
      refine ⟨u, huoy, fun v ⟨hvoy, hvu⟩ => Set.nonempty_iff_ne_empty.mpr fun hdisj => ?_⟩
      exact hvu (hss ⟨hvoy, hdisj⟩ ⟨huoy, hudisj⟩)
    · refine ⟨o, refl_left o y, fun v ⟨hvoy, _⟩ => Set.nonempty_iff_ne_empty.mpr fun hdisj => ?_⟩
      exact hne ⟨v, hvoy, hdisj⟩

/-- Claim 3.6.5: Condition (3) of Theorem 3.6.1 implies the 3-Exchange Property
    and 3-rankedness. -/
theorem hasKExchange_and_isKRanked_three_of_proclus_cond3
    (h3 : ∀ L : Set X, IsLine L → ∀ o ∈ L, ∀ x ∉ L, ∀ y ∈ flatHull (insert x L),
      {u : X | u ∈ line o x ∧ line u y ∩ L = ∅}.Subsingleton) :
    HasKExchange X 3 ∧ IsKRanked X 3 := by
  have hEx3 : HasKExchange X 3 := by
    intro A hA x y hy hyA
    by_cases hall : ∀ a ∈ flatHull A, line a x = {a, x}
    · have hflat : IsFlat (insert x (flatHull A)) :=
        isFlat_insert_of_line_eq_pair (isFlat_flatHull A) hall
      have hsub : flatHull (insert x A) ⊆ insert x (flatHull A) := by
        rw [← flatHull_insert_flatHull]
        exact flatHull_minimal hflat Subset.rfl
      rcases hsub hy with rfl | hy'
      · exact subset_flatHull _ (Or.inl rfl)
      · exact (hyA hy').elim
    · push Not at hall
      rcases hall with ⟨a, haA, hne⟩
      by_cases hA2 : #A < 2
      · exact hasKExchange_two A hA2 x y hy hyA
      · push Not at hA2
        rcases exists_pair_eq_of_two_le_mk_lt_three hA2 hA with ⟨a₁, a₂, ha₁₂, rfl⟩
        have hL_A : IsLine (flatHull ({a₁, a₂} : Set X)) := by
          rw [flatHull_pair]
          exact ⟨a₁, a₂, ha₁₂, rfl⟩
        have hxA : x ∉ flatHull ({a₁, a₂} : Set X) := by
          intro hxA
          apply hyA
          have hsub : insert x ({a₁, a₂} : Set X) ⊆ flatHull ({a₁, a₂} : Set X) :=
            insert_subset hxA (subset_flatHull _)
          exact flatHull_minimal (isFlat_flatHull _) hsub hy
        by_cases hinter : (line x y ∩ flatHull ({a₁, a₂} : Set X)).Nonempty
        · rcases hinter with ⟨z, hzxy, hzA⟩
          have hzy : z ≠ y := fun h => hyA (h ▸ hzA)
          have hx_zy : x ∈ line z y := mem_line_left_of_mem' hzxy hzy
          rw [← flatHull_insert_flatHull]
          exact isFlat_flatHull _ z (subset_flatHull _ (Or.inr hzA))
            y (subset_flatHull _ (Or.inl rfl)) hx_zy
        · rw [Set.not_nonempty_iff_eq_empty] at hinter
          have hI_ss := h3 (flatHull ({a₁, a₂} : Set X)) hL_A a haA x hxA y
            (by rwa [flatHull_insert_flatHull])
          rcases exists_third_point_of_line_ne_pair hne with ⟨u, huax, hua, hux⟩
          have hu_inter : (line u y ∩ flatHull ({a₁, a₂} : Set X)).Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty] at hempty
            exact hux (hI_ss ⟨huax, hempty⟩ ⟨refl_right a x, hinter⟩)
          rcases hu_inter with ⟨α, hαuy, hαA⟩
          have hαy : α ≠ y := fun h => hyA (h ▸ hαA)
          have hu_αy : u ∈ line α y := mem_line_left_of_mem' hαuy hαy
          have hx_au : x ∈ line a u := mem_line_right_of_mem huax hua.symm
          rw [← flatHull_insert_flatHull]
          have hu_in : u ∈ flatHull (insert y (flatHull ({a₁, a₂} : Set X))) :=
            isFlat_flatHull _ α (subset_flatHull _ (Or.inr hαA))
              y (subset_flatHull _ (Or.inl rfl)) hu_αy
          exact isFlat_flatHull _ a (subset_flatHull _ (Or.inr haA)) u hu_in hx_au
  exact ⟨hEx3, (isKRanked_iff_hasKExchange 3).mpr hEx3⟩

/-- Claim 3.6.6: Under condition (3), if `Λ` is a line in plane `P` through `p ∈ P \ L`
    disjoint from `L`, `o ∈ L`, `λ ∈ Λ \ {p}`, and `y ∈ line o p \ {o, p}`, then
    `line λ y ∩ L` contains a point distinct from `o`. -/
lemma claim_3_6_6
    (h3 : ∀ L : Set X, IsLine L → ∀ o ∈ L, ∀ x ∉ L, ∀ y ∈ flatHull (insert x L),
      {u : X | u ∈ line o x ∧ line u y ∩ L = ∅}.Subsingleton)
    {P L Λ : Set X} (hP : IsPlane P) (hL : IsLine L) (hLP : L ⊆ P)
    {p o lam y : X} (hpP : p ∈ P) (hpL : p ∉ L) (hΛ : Λ ∈ parallelLines P L p)
    (hoL : o ∈ L) (hlamΛ : lam ∈ Λ) (hlamp : lam ≠ p)
    (hyop : y ∈ line o p) (hyo : y ≠ o) (hyp : y ≠ p) :
    ∃ x ∈ line lam y ∩ L, x ≠ o := by
  have h3rk : IsKRanked X 3 := (hasKExchange_and_isKRanked_three_of_proclus_cond3 h3).2
  have hPeq : P = flatHull (insert p L) :=
    plane_eq_flatHull_insert_of_isKRanked_three h3rk hP hL hLP hpP hpL
  have hlam_hull : lam ∈ flatHull (insert p L) := hPeq ▸ (hΛ.2.2 hlamΛ).1
  have hplam_eq : line p lam = Λ := hΛ.1.line_eq hΛ.2.1 hlamΛ hlamp.symm
  have hp_disj : line p lam ∩ L = ∅ := hplam_eq ▸ parallelLines.inter_eq_empty hΛ
  have hI_ss := h3 L hL o hoL p hpL lam hlam_hull
  have hy_inter : (line y lam ∩ L).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hyp (hI_ss ⟨hyop, hempty⟩ ⟨refl_right o p, hp_disj⟩)
  rcases hy_inter with ⟨x, hxylam, hxL⟩
  refine ⟨x, ⟨line_comm y lam ▸ hxylam, hxL⟩, ?_⟩
  rintro rfl
  have h1 : line y lam = line y x := (line_eq_of_mem (refl_left y lam) hxylam hyo).symm
  have h2 : line y x = line x p := line_eq_of_mem hyop (refl_left x p) hyo
  have hlam_op : lam ∈ line x p := h2 ▸ h1 ▸ refl_right y lam
  have h3' : line p lam = line x p := line_eq_of_mem (refl_right x p) hlam_op hlamp.symm
  have ho_in : x ∈ Λ := hplam_eq ▸ h3'.symm ▸ refl_left x p
  exact (hΛ.2.2 ho_in).2 hoL

/-- Claim 3.6.7: Under condition (3), if `Λ` is a line in plane `P` through `p ∈ P \ L`
    disjoint from `L`, `o ∈ L`, `x ∈ L \ {o}`, and `y ∈ line o p \ {o, p}`, then
    `line x y ∩ Λ` contains a point distinct from `p`. -/
lemma claim_3_6_7
    (h3 : ∀ L : Set X, IsLine L → ∀ o ∈ L, ∀ x ∉ L, ∀ y ∈ flatHull (insert x L),
      {u : X | u ∈ line o x ∧ line u y ∩ L = ∅}.Subsingleton)
    {P L Λ : Set X} (hP : IsPlane P) (hL : IsLine L) (hLP : L ⊆ P)
    {p o x y : X} (hpP : p ∈ P) (hpL : p ∉ L) (hΛ : Λ ∈ parallelLines P L p)
    (hoL : o ∈ L) (hxL : x ∈ L) (hxo : x ≠ o)
    (hyop : y ∈ line o p) (hyo : y ≠ o) (hyp : y ≠ p) :
    ∃ q ∈ line x y ∩ Λ, q ≠ p := by
  rcases hΛ.1.exists_ne p with ⟨lam, hlamΛ, hlamp⟩
  rcases claim_3_6_6 h3 hP hL hLP hpP hpL hΛ hoL hlamΛ hlamp hyop hyo hyp with
    ⟨z, ⟨hzlamy, hzL⟩, hzo⟩
  have hLeq_oz : line o z = L := hL.line_eq hoL hzL hzo.symm
  have hx_hull : x ∈ flatHull (insert o Λ) := by
    have hy_in : y ∈ flatHull (insert o Λ) :=
      isFlat_flatHull _ o (subset_flatHull _ (Or.inl rfl))
        p (subset_flatHull _ (Or.inr hΛ.2.1)) hyop
    have hz_in : z ∈ flatHull (insert o Λ) :=
      isFlat_flatHull _ lam (subset_flatHull _ (Or.inr hlamΛ)) y hy_in hzlamy
    exact isFlat_flatHull _ o (subset_flatHull _ (Or.inl rfl)) z hz_in (hLeq_oz.symm ▸ hxL)
  have hoΛ : o ∉ Λ := fun ho => (hΛ.2.2 ho).2 hoL
  have hox_eq_L : line o x = L := hL.line_eq hoL hxL hxo.symm
  have ho_disj : line o x ∩ Λ = ∅ := by
    rw [hox_eq_L, inter_comm]; exact parallelLines.inter_eq_empty hΛ
  have hI_ss := h3 Λ hΛ.1 p hΛ.2.1 o hoΛ x hx_hull
  have hy_inter : (line y x ∩ Λ).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hyo (hI_ss ⟨line_comm o p ▸ hyop, hempty⟩ ⟨refl_right p o, ho_disj⟩)
  rcases hy_inter with ⟨q, hqyx, hqΛ⟩
  refine ⟨q, ⟨line_comm y x ▸ hqyx, hqΛ⟩, ?_⟩
  rintro rfl
  have h1 : line y x = line y q := (line_eq_of_mem (refl_left y x) hqyx hyp).symm
  have h2 : line y q = line o q := line_eq_of_mem hyop (refl_right o q) hyp
  have ho_yx : o ∈ line y x := h1.symm ▸ h2.symm ▸ refl_left o q
  have h3' : line o x = line y x := line_eq_of_mem ho_yx (refl_right y x) hxo.symm
  exact hpL (hox_eq_L ▸ h3'.symm ▸ hqyx)

/-- Theorem 3.6.1: Characterization of Proclus liners.
    The following conditions are equivalent:
    (1) `X` is Proclus;
    (2) `X` is proaffine and 3-proregular;
    (3) for every line `L`, `o ∈ L`, `x ∉ L`, and `y ∈ flatHull (insert x L)`,
        the set `{u ∈ line o x | line u y ∩ L = ∅}` has at most one point. -/
theorem proclus_tfae :
    List.TFAE
      [ IsProclus X
      , IsProaffine X ∧ IsKProregular X 3
      , ∀ L : Set X, IsLine L → ∀ o ∈ L, ∀ x ∉ L, ∀ y ∈ flatHull (insert x L),
          {u : X | u ∈ line o x ∧ line u y ∩ L = ∅}.Subsingleton ] := by
  have h12 : IsProclus X → IsProaffine X ∧ IsKProregular X 3 :=
    fun h => ⟨isProaffine_of_isProclus h, isKProregular_three_of_isProclus h⟩
  have h23 : IsProaffine X ∧ IsKProregular X 3 →
      ∀ L : Set X, IsLine L → ∀ o ∈ L, ∀ x ∉ L, ∀ y ∈ flatHull (insert x L),
        {u : X | u ∈ line o x ∧ line u y ∩ L = ∅}.Subsingleton := by
    rintro ⟨hProaff, h3Pro⟩ L hL o ho x hxL y hy
    intro u₁ ⟨hu₁ox, hu₁disj⟩ u₂ ⟨hu₂ox, hu₂disj⟩
    by_cases hyL : y ∈ L
    · exact (not_mem_of_inter_eq_empty hu₁disj (refl_right u₁ y) hyL).elim
    · by_cases hpair : line o x = {o, x}
      · rw [hpair] at hu₁ox hu₂ox
        have hEq_x : ∀ {u : X}, u ∈ ({o, x} : Set X) → line u y ∩ L = ∅ → u = x := by
          intro u hu hdisj
          rcases hu with rfl | rfl
          · exact (not_mem_of_inter_eq_empty hdisj (refl_left u y) ho).elim
          · rfl
        exact (hEq_x hu₁ox hu₁disj).trans (hEq_x hu₂ox hu₂disj).symm
      · rcases hL with ⟨a, b, hab, rfl⟩
        have hcard : #({a, b} : Set X) < 3 := lt_of_le_of_lt (mk_pair_le_two a b) (by norm_num)
        rw [← flatHull_pair a b] at ho hxL hy hu₁disj hu₂disj hyL
        rw [flatHull_insert_flatHull] at hy
        rw [h3Pro ({a, b} : Set X) hcard o ho x hxL hpair] at hy
        rcases mem_lineUnion.mp hy with ⟨c, hcL, v, hvox, hycv⟩
        have hvo : v ≠ o := by
          rintro rfl
          exact hyL (isFlat_flatHull _ c hcL v ho hycv)
        have hov_eq : line o v = line o x := line_eq_of_mem (refl_left o x) hvox hvo.symm
        have hy_not_oc : y ∉ line o c := fun hyoc =>
          hyL (isFlat_flatHull _ o ho c hcL hyoc)
        rcases hProaff o c v y ⟨hycv, hy_not_oc⟩ with ⟨u₀, _, hall⟩
        have hEq_u₀ : ∀ {u : X}, u ∈ line o x → line u y ∩ flatHull ({a, b} : Set X) = ∅ →
            u = u₀ := by
          intro u huox hdisj
          by_contra hne
          rcases hall u ⟨hov_eq.symm ▸ huox, hne⟩ with ⟨w, hwuy, hwoc⟩
          exact not_mem_of_inter_eq_empty hdisj hwuy (isFlat_flatHull _ o ho c hcL hwoc)
        exact (hEq_u₀ hu₁ox hu₁disj).trans (hEq_u₀ hu₂ox hu₂disj).symm
  have h31 : (∀ L : Set X, IsLine L → ∀ o ∈ L, ∀ x ∉ L, ∀ y ∈ flatHull (insert x L),
        {u : X | u ∈ line o x ∧ line u y ∩ L = ∅}.Subsingleton) →
      IsProclus X := by
    intro h3 P L hP hL hLP p ⟨hpP, hpL⟩ Λ hΛ Λ' hΛ'
    have h3rk : IsKRanked X 3 := (hasKExchange_and_isKRanked_three_of_proclus_cond3 h3).2
    have hPeq : P = flatHull (insert p L) :=
      plane_eq_flatHull_insert_of_isKRanked_three h3rk hP hL hLP hpP hpL
    have ho_ex : ∃ o ∈ L, line o p ≠ {o, p} := by
      by_contra hall
      push Not at hall
      have hflat : IsFlat (insert p L) :=
        isFlat_insert_of_line_eq_pair (isFlat_of_isLine hL) hall
      have hP_ins : P = insert p L := by
        rw [hPeq, flatHull_eq_self hflat]
      rcases hΛ.1 with ⟨u, v, huv, hΛuv⟩
      have hu_p : u = p := by
        have hu := hΛ.2.2 (hΛuv ▸ pair_subset_line u v (Or.inl rfl))
        rw [hP_ins] at hu
        rcases hu.1 with rfl | huL
        · rfl
        · exact (hu.2 huL).elim
      have hv_p : v = p := by
        have hv := hΛ.2.2 (hΛuv ▸ pair_subset_line u v (Or.inr rfl))
        rw [hP_ins] at hv
        rcases hv.1 with rfl | hvL
        · rfl
        · exact (hv.2 hvL).elim
      exact huv (hu_p.trans hv_p.symm)
    rcases ho_ex with ⟨o, hoL, hne⟩
    rcases exists_third_point_of_line_ne_pair hne with ⟨y, hyop, hyo, hyp⟩
    rcases hΛ'.1.exists_ne p with ⟨lam', hlam'Λ', hlam'p⟩
    rcases claim_3_6_6 h3 hP hL hLP hpP hpL hΛ' hoL hlam'Λ' hlam'p hyop hyo hyp with
      ⟨x, ⟨hx_lam'y, hxL⟩, hxo⟩
    rcases claim_3_6_7 h3 hP hL hLP hpP hpL hΛ hoL hxL hxo hyop hyo hyp with
      ⟨lam, ⟨hlam_xy, hlamΛ⟩, hlamp⟩
    have hlamL : lam ∉ L := (hΛ.2.2 hlamΛ).2
    have hx_ne_lam : x ≠ lam := fun h => hlamL (h ▸ hxL)
    have hxy_eq_xlam : line x lam = line x y := line_eq_of_mem (refl_left x y) hlam_xy hx_ne_lam
    have hyL : y ∉ L := fun hyL => by
      have hline : line o y = line o p := line_eq_of_mem (refl_left o p) hyop hyo.symm
      exact hpL (isFlat_of_isLine hL o hoL y hyL (hline.symm ▸ refl_right o p))
    have hxy : x ≠ y := fun h => hyL (h ▸ hxL)
    have hlam'_xlam : lam' ∈ line x lam := by
      rw [hxy_eq_xlam, line_eq_of_mem hx_lam'y (refl_right lam' y) hxy]
      exact refl_left lam' y
    have hp_hull : p ∈ flatHull (insert lam L) := by
      have hy_in : y ∈ flatHull (insert lam L) :=
        isFlat_flatHull _ x (subset_flatHull _ (Or.inr hxL))
          lam (subset_flatHull _ (Or.inl rfl)) (hxy_eq_xlam.symm ▸ refl_right x y)
      have hp_oy : p ∈ line o y := mem_line_right_of_mem hyop hyo.symm
      exact isFlat_flatHull _ o (subset_flatHull _ (Or.inr hoL)) y hy_in hp_oy
    have hlam_p_eq : line lam p = Λ := hΛ.1.line_eq hlamΛ hΛ.2.1 hlamp
    have hlam'_p_eq : line lam' p = Λ' := hΛ'.1.line_eq hlam'Λ' hΛ'.2.1 hlam'p
    have hlam_disj : line lam p ∩ L = ∅ := hlam_p_eq ▸ parallelLines.inter_eq_empty hΛ
    have hlam'_disj : line lam' p ∩ L = ∅ := hlam'_p_eq ▸ parallelLines.inter_eq_empty hΛ'
    have hlam_eq : lam = lam' :=
      h3 L hL x hxL lam hlamL p hp_hull
        ⟨refl_right x lam, hlam_disj⟩ ⟨hlam'_xlam, hlam'_disj⟩
    rw [← hlam_p_eq, ← hlam'_p_eq, hlam_eq]
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 1 := h31
  tfae_finish

/-- Proposition 3.6.8: A liner `(X, L)` is Proclus iff it satisfies the first-order
    proaffinity axiom and the first-order 3-proregularity axiom. -/
theorem isProclus_iff_firstOrder :
    IsProclus X ↔
      (∀ o x y p : X, (L x p y ∧ ¬ L o p x) →
        ∃ u : X, L o u y ∧ ∀ v : X, (L o v y ∧ v ≠ u) → ∃ t : X, L v t p ∧ L o t x) ∧
      Axiom3Proregular X := by
  have h12 : IsProclus X ↔ IsProaffine X ∧ IsKProregular X 3 :=
    (proclus_tfae (X := X)).out 1 2
  rw [h12, isKProregular_three_iff_axiom3Proregular]
  exact Iff.rfl

/-- Proposition 3.6.11 (Proclus Postulate): Let `P` be a plane in a Proclus liner `X` and
    `L, L', Λ` be three lines in `P`. If `L ∩ L' = ∅` and `Λ ∩ L` is a singleton,
    then `Λ ∩ L'` is a singleton. -/
theorem proclus_postulate (hProclus : IsProclus X)
    {P L L' Λ : Set X} (hP : IsPlane P) (hL : IsLine L) (hL' : IsLine L') (hΛ : IsLine Λ)
    (hLP : L ⊆ P) (hL'P : L' ⊆ P) (hΛP : Λ ⊆ P)
    (hdisj : Disjoint L L') (hinter : ∃! o : X, o ∈ Λ ∩ L) :
    ∃! y : X, y ∈ Λ ∩ L' := by
  rcases hinter with ⟨o, ⟨hoΛ, hoL⟩, huniq⟩
  have hoL' : o ∉ L' := Set.disjoint_left.mp hdisj hoL
  have hΛ_ne_L : Λ ≠ L := by
    intro heq
    subst heq
    rcases hΛ with ⟨a, b, hab, rfl⟩
    have ha := huniq a ⟨refl_left a b, refl_left a b⟩
    have hb := huniq b ⟨refl_right a b, refl_right a b⟩
    exact hab (ha.trans hb.symm)
  have hne : (Λ ∩ L').Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hL_par : L ∈ parallelLines P L' o :=
      ⟨hL, hoL, fun z hz => ⟨hLP hz, Set.disjoint_left.mp hdisj hz⟩⟩
    have hΛ_par : Λ ∈ parallelLines P L' o :=
      ⟨hΛ, hoΛ, fun _ hz => ⟨hΛP hz, not_mem_of_inter_eq_empty hempty hz⟩⟩
    have heq : L = Λ := hProclus P L' hP hL' hL'P o ⟨hLP hoL, hoL'⟩ hL_par hΛ_par
    exact hΛ_ne_L heq.symm
  rcases hne with ⟨y, hyΛ, hyL'⟩
  refine ⟨y, ⟨hyΛ, hyL'⟩, fun y' ⟨hy'Λ, hy'L'⟩ => ?_⟩
  by_contra hne_y
  exact hoL' (hΛ.eq_of_mem_two hL' hy'Λ hyΛ hy'L' hyL' hne_y ▸ hoΛ)

/-- Corollary 3.6.12: Let `L, Λ` be two disjoint lines in a Proclus liner `X`.
    If `rank (L ∪ Λ) ≤ 3`, then `#L = #Λ`. -/
theorem mk_eq_of_disjoint_of_rank_union_le_three (hProclus : IsProclus X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ) (hdisj : Disjoint L Λ)
    (hrank : rank (L ∪ Λ) ≤ 3) :
    #L = #Λ := by
  have h3Pro : IsKProregular X 3 := isKProregular_three_of_isProclus hProclus
  have h3rk : IsKRanked X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular h3Pro).1
  rcases hΛ.exists_two_ne with ⟨y₁, hy₁Λ, y₂, hy₂Λ, hy₁₂⟩
  have hy₁L : y₁ ∉ L := Set.disjoint_right.mp hdisj hy₁Λ
  set P : Set X := flatHull (L ∪ Λ)
  have hLP : L ⊆ P := Subset.trans subset_union_left (subset_flatHull _)
  have hΛP : Λ ⊆ P := Subset.trans subset_union_right (subset_flatHull _)
  have hPl : IsPlane (flatHull (insert y₁ L)) := isPlane_flatHull_insert hL hy₁L
  have hsub_P : flatHull (insert y₁ L) ⊆ P :=
    flatHull_mono (insert_subset (Or.inr hy₁Λ) subset_union_left)
  have hrank_eq : rank (flatHull (insert y₁ L)) = rank P :=
    le_antisymm (rank_mono hsub_P) (by rw [rank_flatHull, hPl.2]; exact hrank)
  have hP_eq : flatHull (insert y₁ L) = P :=
    h3rk _ _ hPl.1 (isFlat_flatHull _) hsub_P hrank_eq
      (by rw [hPl.2]; exact Cardinal.lt_aleph0.mpr ⟨3, rfl⟩)
      (by rw [hPl.2])
  have hP : IsPlane P := hP_eq ▸ hPl
  have ho_ex : ∃ o ∈ P, o ∉ L ∧ o ∉ Λ := by
    by_contra hnot
    push Not at hnot
    have hP_sub : P ⊆ L ∪ Λ := fun z hz => by
      by_cases hzL : z ∈ L
      · exact Or.inl hzL
      · exact Or.inr (hnot z hz hzL)
    have hflat_ins : IsFlat (insert y₁ L) := by
      intro u hu v hv z hz
      have hpair : ∀ {x : X}, x ∈ L → z ∈ line y₁ x → z ∈ insert y₁ L := by
        intro x hxL hzy₁x
        have hzP : z ∈ P := hP.1 y₁ (hΛP hy₁Λ) x (hLP hxL) hzy₁x
        rcases hP_sub hzP with hzL | hzΛ
        · exact Or.inr hzL
        · by_cases hzy₁ : z = y₁
          · exact Or.inl hzy₁
          · exfalso
            have h1 : line y₁ z = line y₁ x :=
              line_eq_of_mem (refl_left y₁ x) hzy₁x (Ne.symm hzy₁)
            have h2 : line y₁ z = Λ := hΛ.line_eq hy₁Λ hzΛ (Ne.symm hzy₁)
            exact Set.disjoint_left.mp hdisj hxL (h2 ▸ h1.symm ▸ refl_right y₁ x)
      rcases hu with rfl | huL <;> rcases hv with rfl | hvL
      · rw [line_self] at hz; exact Or.inl (mem_singleton_iff.mp hz)
      · exact hpair hvL hz
      · exact hpair huL (line_comm u v ▸ hz)
      · exact Or.inr (isFlat_of_isLine hL u huL v hvL hz)
    have hP_ins : P = insert y₁ L := by
      rw [← hP_eq, flatHull_eq_self hflat_ins]
    have hy₂_ins : y₂ ∈ insert y₁ L := hP_ins ▸ hΛP hy₂Λ
    rcases hy₂_ins with rfl | hy₂L
    · exact hy₁₂ rfl
    · exact Set.disjoint_left.mp hdisj hy₂L hy₂Λ
  rcases ho_ex with ⟨o, hoP, hoL, hoΛ⟩
  have hmap : ∀ {A B : Set X}, IsLine A → IsLine B → A ⊆ P → B ⊆ P →
      Disjoint A B → o ∉ A → ∀ x ∈ A, ∃! y : X, y ∈ line o x ∩ B := by
    intro A B hA hB hAP hBP hdisjAB hoA x hxA
    have hox : o ≠ x := fun h => hoA (h ▸ hxA)
    have huniq_x : ∃! z : X, z ∈ line o x ∩ A := by
      refine ⟨x, ⟨refl_right o x, hxA⟩, fun z ⟨hzox, hzA⟩ => ?_⟩
      by_contra hzx
      have h1 : line z x = line o x := line_eq_of_mem hzox (refl_right o x) hzx
      exact hoA (hA.line_eq hzA hxA hzx ▸ h1.symm ▸ refl_left o x)
    exact proclus_postulate hProclus hP hA hB ⟨o, x, hox, rfl⟩ hAP hBP
      (hP.1 o hoP x (hAP hxA)) hdisjAB huniq_x
  refine mk_eq_of_rel_bijection (fun x y => line o x = line o y) ?_ ?_
  · intro x hx
    rcases hmap hL hΛ hLP hΛP hdisj hoL x hx with ⟨y, ⟨hyox, hyΛ⟩, huniq⟩
    have hoy : o ≠ y := fun h => hoΛ (h ▸ hyΛ)
    refine ⟨y, ⟨hyΛ, (line_eq_of_mem (refl_left o x) hyox hoy).symm⟩, fun y' ⟨hy'Λ, hline⟩ => ?_⟩
    exact huniq y' ⟨hline ▸ refl_right o y', hy'Λ⟩
  · intro y hy
    rcases hmap hΛ hL hΛP hLP hdisj.symm hoΛ y hy with ⟨x, ⟨hxoy, hxL⟩, huniq⟩
    have hox : o ≠ x := fun h => hoL (h ▸ hxL)
    refine ⟨x, ⟨hxL, line_eq_of_mem (refl_left o y) hxoy hox⟩, fun x' ⟨hx'L, hline⟩ => ?_⟩
    exact huniq x' ⟨hline.symm ▸ refl_right o x', hx'L⟩

end Liner
