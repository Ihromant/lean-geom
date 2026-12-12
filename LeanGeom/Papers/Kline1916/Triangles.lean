import LeanGeom.Papers.Kline1916.LinearOrder

/-!
# Kline (1916): Order Trichotomy and Triangles (Section 5, Theorems 21–32)

Formalization of Theorems 21–32 of:
J. R. Kline, *Double Elliptic Geometry in Terms of Point and Order Alone*,
Annals of Mathematics, Vol. 18, No. 1 (Sep., 1916), pp. 31–44.

## Main Results (`[KlinePlane P]`)
- `exists_not_mem_line` (Theorem 21)
- `betw_or_betw_opp_of_betw_betw` (Theorem 22)
- `betw_or_betw_of_betw_betw_right` (Theorem 23)
- `betw_or_betw_of_betw_betw_mid` (Theorem 24)
- `betw_or_betw_of_betw_betw_left` (Theorem 25)
- `pasch_inner` (Theorem 26), `pasch_outer` (Theorem 27),
  `not_meet_third_side` (Theorem 28)
- `exists_betw_of_mem_triangleInterior` (Theorem 29)
- `not_opp_mem_triangleInterior` (Theorem 30)
- `mem_triangleInterior_of_betw_betw` (Theorem 31)
- `opp_mem_triangleInterior_opp` (Theorem 32)
-/

namespace LeanGeom.Papers.Kline1916

section Section5Triangles

variable {P : Type*} [KlinePlane P]

/-- Theorem 21: For any line `line K E` (with `K ≠ E` and `E ≠ opp K`),
there exists a point not on `line K E`. -/
theorem exists_not_mem_line {K E : P} (hKE : K ≠ E) (hKE' : E ≠ opp K) :
    ∃ C : P, C ∉ line K E := by
  obtain ⟨F, hF⟩ := exists_betw_of_ne_of_not_isOpposite hKE
    (fun h => hKE' (isOpposite_iff_eq_opp.mp h))
  have h3 : ∃ X Y Z : P, X ≠ Y ∧ Y ≠ Z ∧ X ≠ Z ∧
      ¬ IsOpposite X Y ∧ ¬ IsOpposite Y X ∧
      ¬ IsOpposite Y Z ∧ ¬ IsOpposite Z Y ∧
      ¬ IsOpposite X Z ∧ ¬ IsOpposite Z X := by
    refine ⟨K, E, F, hKE, (betw_ne_right hF).symm,
      (betw_ne_of_left hF).symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun h => hKE' (isOpposite_iff_eq_opp.mp h)
    · exact fun h => hKE' (isOpposite_iff_eq_opp.mp h.symm)
    · exact betw_not_isOpposite_right hF
    · exact fun h => betw_not_isOpposite_right hF h.symm
    · exact betw_not_isOpposite_left hF
    · exact fun h => betw_not_isOpposite_left hF h.symm
  obtain ⟨A, B, C, hAB, _, _, hBA', hC⟩ := KlinePlane.axiomVI h3
  by_contra hall
  push Not at hall
  have hAB' : B ≠ opp A := fun h => hBA' (isOpposite_iff_eq_opp.mpr h).symm
  have hEq : line A B = line K E :=
    line_eq_of_mem_of_mem hKE hKE' (hall A) (hall B) hAB hAB'
  exact hC (hEq ▸ hall C)

/-- Theorem 22: If `Betw A B C`, `Betw B C D`, and `D ≠ opp A`, then
either `Betw A B D` or `Betw A (opp B) D`. -/
theorem betw_or_betw_opp_of_betw_betw {A B C D : P}
    (h1 : Betw A B C) (h2 : Betw B C D) (hDA' : D ≠ opp A) :
    Betw A B D ∨ Betw A (opp B) D := by
  have hBC : B ≠ C := (betw_ne_left h2).symm
  have hBC' : C ≠ opp B := betw_ne_opp_mid_left h2
  obtain ⟨P₀, hP₀⟩ := exists_not_mem_line hBC hBC'
  have hBP₀ : B ≠ P₀ := fun h => hP₀ (h ▸ left_mem_line B C)
  have hBP₀' : ¬ IsOpposite B P₀ := fun h =>
    hP₀ (isOpposite_iff_eq_opp.mp h ▸ opp_mem_line (left_mem_line B C))
  obtain ⟨O, hO⟩ := exists_betw_of_ne_of_not_isOpposite hBP₀ hBP₀'
  have hO_not : O ∉ line B C := by
    intro hOBC
    have hEq := line_eq_of_mem_of_mem hBC hBC' (left_mem_line B C) hOBC
      (betw_ne_of_left hO).symm (betw_ne_opp_left hO)
    exact hP₀ (hEq ▸ mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hO)))))))
  have hOC : O ≠ C := fun h => hO_not (h ▸ right_mem_line B C)
  have hOC' : C ≠ opp O := fun h =>
    hO_not (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (right_mem_line B C))
  obtain ⟨F₁, hF₁⟩ := exists_betw_mid hOC hOC'
  obtain ⟨E, hAPE, hOEC⟩ := KlinePasch.axiomVII (line_comm B C ▸ hO_not)
    (KlineOrder.axiomIII h1) hO ⟨F₁, hF₁⟩
  have hOB : O ≠ B := betw_ne_of_left hO
  have hOB' : B ≠ opp O := fun h =>
    betw_ne_opp_left hO (eq_opp_iff_opp_eq.mp h).symm
  obtain ⟨F₂, hF₂⟩ := exists_betw_mid hOB hOB'
  obtain ⟨G, hDEG, hOGB⟩ := KlinePasch.axiomVII hO_not h2 (KlineOrder.axiomIII hOEC) ⟨F₂, hF₂⟩
  have hBGO : Betw B G O := KlineOrder.axiomIII hOGB
  have hE_not : E ∉ line B C := by
    intro hEBC
    have hEq := line_eq_of_mem_of_mem hBC hBC' (right_mem_line B C) hEBC
      (betw_ne_right hOEC) (fun h => betw_ne_opp_right hOEC (eq_opp_iff_opp_eq.mp h).symm)
    exact hO_not (hEq ▸ mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomIII hOEC)))))))))
  have hDA : D ≠ A := by
    rintro rfl
    exact not_betw_cyc h1 h2
  have hGP : G ≠ P₀ := by
    rintro rfl
    have hPE : G ≠ E := (betw_ne_right hAPE).symm
    have hPE' : E ≠ opp G := betw_ne_opp_right hAPE
    have hne : line G E ≠ line B C := fun h => hE_not (h ▸ right_mem_line G E)
    have hA_PE : A ∈ line G E := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAPE)))))
    have hA_BC : A ∈ line B C := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
    have hD_PE : D ∈ line G E := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomIII hDEG))))))))
    have hD_BC : D ∈ line B C := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2)))))))
    have h1l : IsLine (line G E) := ⟨G, E, hPE, fun h => hPE' (isOpposite_iff_eq_opp.mp h), rfl⟩
    have h2l : IsLine (line B C) := ⟨B, C, hBC, fun h => hBC' (isOpposite_iff_eq_opp.mp h), rfl⟩
    rcases eq_or_eq_opp_of_mem_inter_line h1l h2l hne hA_PE hA_BC hD_PE hD_BC with h | h
    · exact hDA h
    · exact hDA' h
  have hGP' : G ≠ opp P₀ := fun h => not_betw_opp_mid hO (h ▸ hBGO)
  have hBO_eq : line B O = line G P₀ := by
    have hBO : B ≠ O := (betw_ne_of_left hO).symm
    have hBO' : O ≠ opp B := betw_ne_opp_left hO
    have hG_BO : G ∈ line B O := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBGO))))))
    have hP_BO : P₀ ∈ line B O := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hO))))))
    exact (line_eq_of_mem_of_mem hBO hBO' hG_BO hP_BO hGP
      (fun h => hGP' (eq_opp_iff_opp_eq.mp h).symm)).symm
  have hA_not_DE : A ∉ line D E := by
    intro hADE
    have hDE : D ≠ E := (betw_ne_left hDEG).symm
    have hDE' : E ≠ opp D := betw_ne_opp_mid_left hDEG
    have hAE : A ≠ E := (betw_ne_of_left hAPE).symm
    have hAE' : E ≠ opp A := betw_ne_opp_left hAPE
    have hEq1 : line A E = line D E :=
      line_eq_of_mem_of_mem hDE hDE' hADE (right_mem_line D E) hAE hAE'
    have hP_DE : P₀ ∈ line D E := hEq1 ▸ mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAPE))))))
    have hG_DE : G ∈ line D E := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hDEG)))))))
    have hEq2 : line G P₀ = line D E :=
      line_eq_of_mem_of_mem hDE hDE' hG_DE hP_DE hGP
        (fun h => hGP' (eq_opp_iff_opp_eq.mp h).symm)
    have hE_BO : E ∈ line B O := hBO_eq ▸ hEq2 ▸ right_mem_line D E
    have hOE : O ≠ E := (betw_ne_left hOEC).symm
    have hOE' : E ≠ opp O := betw_ne_opp_mid_left hOEC
    have hBO : B ≠ O := (betw_ne_of_left hO).symm
    have hBO' : O ≠ opp B := betw_ne_opp_left hO
    have hEq3 : line O E = line B O :=
      line_eq_of_mem_of_mem hBO hBO' (right_mem_line B O) hE_BO hOE hOE'
    have hC_BO : C ∈ line B O := hEq3 ▸ mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hOEC)))))))
    have hEq4 : line B C = line B O :=
      line_eq_of_mem_of_mem hBO hBO' (left_mem_line B O) hC_BO hBC hBC'
    exact hO_not (hEq4 ▸ right_mem_line B O)
  obtain ⟨F₃, hF₃⟩ := exists_betw_mid hDA.symm hDA'
  obtain ⟨H, hGPH, hAHD⟩ := KlinePasch.axiomVII hA_not_DE hDEG (KlineOrder.axiomIII hAPE) ⟨F₃, hF₃⟩
  have hH_BO : H ∈ line B O := hBO_eq ▸ mem_line_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hGPH)))))))
  have hAD_eq : line A D = line B C := by
    have hA_BC : A ∈ line B C := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
    have hD_BC : D ∈ line B C := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2)))))))
    exact line_eq_of_mem_of_mem hBC hBC' hA_BC hD_BC hDA.symm hDA'
  have hH_BC : H ∈ line B C := hAD_eq ▸ mem_line_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAHD))))))
  have hBO_ne_BC : line B O ≠ line B C := fun h => hO_not (h ▸ right_mem_line B O)
  have hBO_l : IsLine (line B O) :=
    ⟨B, O, (betw_ne_of_left hO).symm, betw_not_isOpposite_left hO, rfl⟩
  have hBC_l : IsLine (line B C) :=
    ⟨B, C, hBC, fun h => hBC' (isOpposite_iff_eq_opp.mp h), rfl⟩
  rcases eq_or_eq_opp_of_mem_inter_line hBO_l hBC_l hBO_ne_BC
      (left_mem_line B O) (left_mem_line B C) hH_BO hH_BC with rfl | rfl
  · exact Or.inl hAHD
  · exact Or.inr hAHD

/-- Theorem 23: If `Betw A B C`, `Betw A B D`, and `D ≠ C`, then `Betw B C D ∨ Betw B D C`. -/
theorem betw_or_betw_of_betw_betw_right {A B C D : P}
    (h1 : Betw A B C) (h2 : Betw A B D) (hDC : D ≠ C) :
    Betw B C D ∨ Betw B D C := by
  have h1' : Betw C B A := KlineOrder.axiomIII h1
  have h2' : Betw B A (opp D) := betw_opp_right h2
  have hne : opp D ≠ opp C := fun h => hDC (opp_inj.mp h)
  rcases betw_or_betw_opp_of_betw_betw h1' h2' hne with h | h
  · refine Or.inl ?_
    have h' := KlineOrder.axiomIII (betw_opp_left (KlineOrder.axiomIII h))
    rwa [opp_opp] at h'
  · refine Or.inr ?_
    have h' := KlineOrder.axiomIII (betw_opp_mid_swap h)
    rwa [opp_opp] at h'

/-- Theorem 24: If `Betw A B C`, `Betw A B D`, and `D ≠ C`, then `Betw A C D ∨ Betw A D C`. -/
theorem betw_or_betw_of_betw_betw_mid {A B C D : P}
    (h1 : Betw A B C) (h2 : Betw A B D) (hDC : D ≠ C) :
    Betw A C D ∨ Betw A D C := by
  have h2' : Betw (opp D) A B := betw_opp_left (KlineOrder.axiomIII h2)
  have hne : C ≠ opp (opp D) := by simpa [opp_opp] using hDC.symm
  rcases betw_or_betw_opp_of_betw_betw h2' h1 hne with h | h
  · exact Or.inl (KlineOrder.axiomIII (by simpa [opp_opp] using betw_opp_left h))
  · exact Or.inr (by simpa [opp_opp] using betw_opp_left (KlineOrder.axiomIII (betw_opp_left h)))

/-- Theorem 25: If `Betw A B D`, `Betw A C D`, and `B ≠ C`, then `Betw A B C ∨ Betw A C B`. -/
theorem betw_or_betw_of_betw_betw_left {A B C D : P}
    (h1 : Betw A B D) (h2 : Betw A C D) (hBC : B ≠ C) :
    Betw A B C ∨ Betw A C B := by
  have h1' : Betw B A (opp D) := betw_opp_right h1
  have h2' : Betw A (opp D) (opp C) :=
    betw_opp_right (KlineOrder.axiomIII (betw_opp_right h2))
  have hne : opp C ≠ opp B := fun h => hBC (opp_inj.mp h).symm
  rcases betw_or_betw_opp_of_betw_betw h1' h2' hne with h | h
  · refine Or.inl ?_
    have h' := KlineOrder.axiomIII (betw_opp_left (KlineOrder.axiomIII h))
    rwa [opp_opp] at h'
  · refine Or.inr ?_
    have h' := KlineOrder.axiomIII (betw_opp_mid_swap h)
    rwa [opp_opp] at h'

/-- Theorem 26: If `C ∉ line A B`, `Betw A B E`, and `Betw A F C`,
then there exists `G` such that `Betw F G E` and `Betw B G C`. -/
theorem pasch_inner {A B C E F : P} (hC : C ∉ line A B)
    (hABE : Betw A B E) (hAFC : Betw A F C) :
    ∃ G : P, Betw F G E ∧ Betw B G C := by
  have hCB : C ≠ B := fun h => hC (h ▸ right_mem_line A B)
  have hCB' : B ≠ opp C := fun h =>
    hC (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (right_mem_line A B))
  obtain ⟨K, hK⟩ := exists_betw_mid hCB hCB'
  obtain ⟨G, hEFG, hCGB⟩ := KlinePasch.axiomVII (line_comm A B ▸ hC)
    (betw_opp_right hABE) hAFC ⟨K, hK⟩
  exact ⟨G, KlineOrder.axiomIII (by simpa [opp_opp] using betw_opp_left hEFG),
    KlineOrder.axiomIII hCGB⟩

/-- Theorem 27: If `C ∉ line A B`, `Betw A F B`, and `Betw A E C`,
then there exists `D` such that `Betw B C D` and `Betw F E D`. -/
theorem pasch_outer {A B C E F : P} (hC : C ∉ line A B)
    (hAFB : Betw A F B) (hAEC : Betw A E C) :
    ∃ D : P, Betw B C D ∧ Betw F E D := by
  have hC' : C ∉ line (opp B) A := by
    rwa [line_comm, ← line_opp_right]
  have hCB' : C ≠ opp B := fun h => hC (h ▸ opp_mem_line (right_mem_line A B))
  have hCB'' : opp B ≠ opp C := fun h => hC (opp_inj.mp h.symm ▸ right_mem_line A B)
  obtain ⟨K, hK⟩ := exists_betw_mid hCB' hCB''
  obtain ⟨D, hFED, hCDB'⟩ := KlinePasch.axiomVII hC'
    (betw_opp_left (KlineOrder.axiomIII hAFB)) hAEC ⟨K, hK⟩
  exact ⟨D, by simpa [opp_opp] using betw_opp_left (KlineOrder.axiomIII hCDB'), hFED⟩

/-- Theorem 28: A line meeting two sides of a triangle cannot meet the third side. -/
theorem not_meet_third_side {A B C E F G : P} (hC : C ∉ line A B)
    (hAFB : Betw A F B) (hAEC : Betw A E C) (hG : G ∈ line F E) :
    ¬ Betw B G C := by
  obtain ⟨D, hBCD, hFED⟩ := pasch_outer hC hAFB hAEC
  have hFE : F ≠ E := (betw_ne_left hFED).symm
  have hFE' : E ≠ opp F := betw_ne_opp_mid_left hFED
  have hBC : B ≠ C := (betw_ne_left hBCD).symm
  have hBC' : C ≠ opp B := betw_ne_opp_mid_left hBCD
  have hF_not_BC : F ∉ line B C := by
    intro hFBC
    have hAB : A ≠ B := (betw_ne_of_left hAFB).symm
    have hAB' : B ≠ opp A := betw_ne_opp_left hAFB
    have hne : line A B ≠ line B C := fun h => hC (h ▸ right_mem_line B C)
    have hAB_l : IsLine (line A B) :=
      ⟨A, B, hAB, fun h => hAB' (isOpposite_iff_eq_opp.mp h), rfl⟩
    have hBC_l : IsLine (line B C) :=
      ⟨B, C, hBC, fun h => hBC' (isOpposite_iff_eq_opp.mp h), rfl⟩
    have hF_AB : F ∈ line A B := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAFB))))))
    rcases eq_or_eq_opp_of_mem_inter_line hAB_l hBC_l hne
        (right_mem_line A B) (left_mem_line B C) hF_AB hFBC with rfl | rfl
    · exact betw_ne_right hAFB rfl
    · exact betw_ne_opp_right hAFB (opp_opp B).symm
  have hne : line F E ≠ line B C := fun h => hF_not_BC (h ▸ left_mem_line F E)
  have hFE_l : IsLine (line F E) :=
    ⟨F, E, hFE, fun h => hFE' (isOpposite_iff_eq_opp.mp h), rfl⟩
  have hBC_l : IsLine (line B C) :=
    ⟨B, C, hBC, fun h => hBC' (isOpposite_iff_eq_opp.mp h), rfl⟩
  have hD_FE : D ∈ line F E := mem_line_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hFED)))))))
  have hD_BC : D ∈ line B C := mem_line_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBCD)))))))
  intro hBGC
  have hG_BC : G ∈ line B C := mem_line_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBGC))))))
  rcases eq_or_eq_opp_of_mem_inter_line hFE_l hBC_l hne hD_FE hD_BC hG hG_BC with rfl | rfl
  · exact not_betw_cyc hBCD (KlineOrder.axiomIII hBGC)
  · exact not_betw_opp_mid hBCD (betw_opp_mid_swap hBGC)

private theorem exists_betw_of_side_AB_BC {A B C O M N : P} (hC : C ∉ line A B)
    (hAMB : Betw A M B) (hBNC : Betw B N C) (hMON : Betw M O N) :
    ∃ Q : P, Betw A O Q ∧ Betw B Q C := by
  have hAB : A ≠ B := (betw_ne_of_left hAMB).symm
  have hAB' : B ≠ opp A := betw_ne_opp_left hAMB
  have hBC : B ≠ C := (betw_ne_of_left hBNC).symm
  have hBC' : C ≠ opp B := betw_ne_opp_left hBNC
  have hN_not_AB : N ∉ line A B := by
    intro hNAB
    have hne : line A B ≠ line B C := fun h => hC (h ▸ right_mem_line B C)
    have hAB_l : IsLine (line A B) :=
      ⟨A, B, hAB, fun h => hAB' (isOpposite_iff_eq_opp.mp h), rfl⟩
    have hBC_l : IsLine (line B C) :=
      ⟨B, C, hBC, fun h => hBC' (isOpposite_iff_eq_opp.mp h), rfl⟩
    have hN_BC : N ∈ line B C := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBNC))))))
    rcases eq_or_eq_opp_of_mem_inter_line hAB_l hBC_l hne
        (right_mem_line A B) (left_mem_line B C) hNAB hN_BC with rfl | rfl
    · exact betw_ne_left hBNC rfl
    · exact betw_ne_opp_mid_left hBNC rfl
  have hBM_eq : line B M = line A B := line_eq_of_mem_of_mem hAB hAB'
    (right_mem_line A B)
    (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAMB)))))))
    (betw_ne_right hAMB) (fun h => betw_ne_opp_right hAMB (eq_opp_iff_opp_eq.mp h).symm)
  have hNB : N ≠ B := betw_ne_left hBNC
  have hNB' : B ≠ opp N := fun h => betw_ne_opp_mid_left hBNC (eq_opp_iff_opp_eq.mp h).symm
  obtain ⟨F, hF⟩ := exists_betw_mid hNB hNB'
  obtain ⟨Q, hAOQ, hNQB⟩ := KlinePasch.axiomVII (hBM_eq.symm ▸ hN_not_AB)
    (KlineOrder.axiomIII hAMB) hMON ⟨F, hF⟩
  exact ⟨Q, hAOQ, KlineOrder.axiomV (KlineOrder.axiomIII hNQB) hBNC⟩

private theorem exists_betw_of_side_AB_AC {A B C O M N : P} (hC : C ∉ line A B)
    (hAMB : Betw A M B) (hANC : Betw A N C) (hMON : Betw M O N) :
    ∃ Q : P, Betw A O Q ∧ Betw B Q C := by
  have hAB : A ≠ B := (betw_ne_of_left hAMB).symm
  have hAB' : B ≠ opp A := betw_ne_opp_left hAMB
  have hAC : A ≠ C := (betw_ne_of_left hANC).symm
  have hAC' : C ≠ opp A := betw_ne_opp_left hANC
  have hN_not_AB : N ∉ line A B := by
    intro hNAB
    have hne : line A B ≠ line A C := fun h => hC (h ▸ right_mem_line A C)
    have hAB_l : IsLine (line A B) :=
      ⟨A, B, hAB, fun h => hAB' (isOpposite_iff_eq_opp.mp h), rfl⟩
    have hAC_l : IsLine (line A C) :=
      ⟨A, C, hAC, fun h => hAC' (isOpposite_iff_eq_opp.mp h), rfl⟩
    have hN_AC : N ∈ line A C := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hANC))))))
    rcases eq_or_eq_opp_of_mem_inter_line hAB_l hAC_l hne
        (left_mem_line A B) (left_mem_line A C) hNAB hN_AC with rfl | rfl
    · exact betw_ne_left hANC rfl
    · exact betw_ne_opp_mid_left hANC rfl
  have hBM_eq : line B M = line A B := line_eq_of_mem_of_mem hAB hAB'
    (right_mem_line A B)
    (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAMB)))))))
    (betw_ne_right hAMB) (fun h => betw_ne_opp_right hAMB (eq_opp_iff_opp_eq.mp h).symm)
  have hNB : N ≠ B := fun h => hN_not_AB (h ▸ right_mem_line A B)
  have hNB' : B ≠ opp N := fun h =>
    hN_not_AB (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (right_mem_line A B))
  obtain ⟨F₁, hF₁⟩ := exists_betw_mid hNB hNB'
  obtain ⟨E, hAOE, hNEB⟩ := KlinePasch.axiomVII (hBM_eq.symm ▸ hN_not_AB)
    (KlineOrder.axiomIII hAMB) hMON ⟨F₁, hF₁⟩
  have hB_not_AC : B ∉ line A C := by
    intro hBAC
    have hEq := line_eq_of_mem_of_mem hAC hAC' (left_mem_line A C) hBAC hAB hAB'
    exact hC (hEq ▸ right_mem_line A C)
  have hCN_eq : line C N = line A C := line_eq_of_mem_of_mem hAC hAC'
    (right_mem_line A C)
    (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hANC)))))))
    (betw_ne_right hANC) (fun h => betw_ne_opp_right hANC (eq_opp_iff_opp_eq.mp h).symm)
  have hBC : B ≠ C := fun h => hC (h ▸ right_mem_line A B)
  have hBC' : C ≠ opp B := fun h => hC (h ▸ opp_mem_line (right_mem_line A B))
  obtain ⟨F₂, hF₂⟩ := exists_betw_mid hBC hBC'
  obtain ⟨Q, hAEQ, hBQC⟩ := KlinePasch.axiomVII (hCN_eq.symm ▸ hB_not_AC)
    (KlineOrder.axiomIII hANC) hNEB ⟨F₂, hF₂⟩
  exact ⟨Q, KlineOrder.axiomV hAOE hAEQ, hBQC⟩

/-- Theorem 29: If `O ∈ triangleInterior A B C` (with `C ∉ line A B`),
then there exists `Q` such that `Betw A O Q` and `Betw B Q C`. -/
theorem exists_betw_of_mem_triangleInterior {A B C O : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hO : O ∈ triangleInterior A B C) : ∃ Q : P, Betw A O Q ∧ Betw B Q C := by
  rcases hO with ⟨M, N, (⟨hM, hN⟩ | ⟨hM, hN⟩ | ⟨hM, hN⟩), hMON⟩
  · rcases hMON with hMON | hNOM
    · exact exists_betw_of_side_AB_BC hC hM hN hMON
    · exact exists_betw_of_side_AB_BC hC hM hN (KlineOrder.axiomIII hNOM)
  · have hB_not_AC : B ∉ line A C := by
      intro hBAC
      have hAC : A ≠ C := (betw_ne_of_left hN)
      have hAC' : C ≠ opp A := fun h => betw_ne_opp_left hN (eq_opp_iff_opp_eq.mp h).symm
      have hEq := line_eq_of_mem_of_mem hAC hAC' (left_mem_line A C) hBAC hAB hAB'
      exact hC (hEq ▸ right_mem_line A C)
    have hMON' : Betw N O M := hMON.elim KlineOrder.axiomIII id
    obtain ⟨Q, hAOQ, hCQB⟩ := exists_betw_of_side_AB_BC hB_not_AC
      (KlineOrder.axiomIII hN) (KlineOrder.axiomIII hM) hMON'
    exact ⟨Q, hAOQ, KlineOrder.axiomIII hCQB⟩
  · have hMON' : Betw N O M := hMON.elim KlineOrder.axiomIII id
    exact exists_betw_of_side_AB_AC hC hN (KlineOrder.axiomIII hM) hMON'

/-- Theorem 30: A point and its opposite cannot both lie in the interior of the same triangle. -/
theorem not_opp_mem_triangleInterior {A B C X : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hX : X ∈ triangleInterior A B C) : opp X ∉ triangleInterior A B C := by
  intro hX'
  obtain ⟨E, hAXE, hBEC⟩ := exists_betw_of_mem_triangleInterior hAB hAB' hC hX
  obtain ⟨F, hAX'F, hBFC⟩ := exists_betw_of_mem_triangleInterior hAB hAB' hC hX'
  have hAX : A ≠ X := (betw_ne_left hAXE).symm
  have hAX' : X ≠ opp A := betw_ne_opp_mid_left hAXE
  have hBC : B ≠ C := (betw_ne_of_left hBEC).symm
  have hBC' : C ≠ opp B := betw_ne_opp_left hBEC
  have hA_not_BC : A ∉ line B C := by
    intro hABC
    have hEq := line_eq_of_mem_of_mem hBC hBC' hABC (left_mem_line B C) hAB hAB'
    exact hC (hEq ▸ right_mem_line B C)
  have hne : line A X ≠ line B C := fun h => hA_not_BC (h ▸ left_mem_line A X)
  have hAX_l : IsLine (line A X) :=
    ⟨A, X, hAX, fun h => hAX' (isOpposite_iff_eq_opp.mp h), rfl⟩
  have hBC_l : IsLine (line B C) :=
    ⟨B, C, hBC, fun h => hBC' (isOpposite_iff_eq_opp.mp h), rfl⟩
  have hE_AX : E ∈ line A X := mem_line_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAXE)))))))
  have hE_BC : E ∈ line B C := mem_line_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBEC))))))
  have hF_AX : F ∈ line A X := mem_line_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (betw_opp_mid_swap hAX'F))))))))
  have hF_BC : F ∈ line B C := mem_line_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBFC))))))
  rcases eq_or_eq_opp_of_mem_inter_line hAX_l hBC_l hne hE_AX hE_BC hF_AX hF_BC with rfl | rfl
  · exact not_betw_opp_mid hAXE hAX'F
  · exact not_betw_opp_mid hBEC hBFC

/-- Theorem 31: If `C ∉ line A B`, `Betw A X F`, and `Betw B F C`,
then `X ∈ triangleInterior A B C`. -/
theorem mem_triangleInterior_of_betw_betw {A B C X F : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hAXF : Betw A X F) (hBFC : Betw B F C) : X ∈ triangleInterior A B C := by
  have hCF : C ≠ F := betw_ne_right hBFC
  have hCF' : F ≠ opp C := fun h => betw_ne_opp_right hBFC (eq_opp_iff_opp_eq.mp h).symm
  obtain ⟨E, hCEF⟩ := exists_betw_mid hCF hCF'
  have hCFB : Betw C F B := KlineOrder.axiomIII hBFC
  have hCEB : Betw C E B := KlineOrder.axiomV hCEF hCFB
  have hEFB : Betw E F B := betw_trans_right hCEF hCFB
  have hBC : B ≠ C := (betw_ne_of_left hBFC).symm
  have hBC' : C ≠ opp B := betw_ne_opp_left hBFC
  have hBF_eq : line B F = line B C := line_eq_of_mem_of_mem hBC hBC'
    (left_mem_line B C)
    (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBFC)))))))
    (betw_ne_left hBFC).symm (betw_ne_opp_mid_left hBFC)
  have hA_not_BF : A ∉ line B F := by
    rw [hBF_eq]
    intro hABC
    have hEq := line_eq_of_mem_of_mem hBC hBC' hABC (left_mem_line B C) hAB hAB'
    exact hC (hEq ▸ right_mem_line B C)
  have hAE : A ≠ E := fun h => hA_not_BF (hBF_eq.symm ▸ h ▸ mem_line_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomIII hCEB))))))))
  have hAE' : E ≠ opp A := fun h => hA_not_BF (hBF_eq.symm ▸ eq_opp_iff_opp_eq.mp h ▸
    opp_mem_line (mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomIII hCEB)))))))))
  obtain ⟨G, hG⟩ := exists_betw_mid hAE hAE'
  have hEF_eq : line E F = line B C := by
    have hE_BC : E ∈ line B C := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomIII hCEB)))))))
    have hF_BC : F ∈ line B C := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBFC))))))
    exact line_eq_of_mem_of_mem hBC hBC' hE_BC hF_BC
      (betw_ne_left hEFB).symm (betw_ne_opp_mid_left hEFB)
  have hA_not_EF : A ∉ line E F := by
    rw [hEF_eq, ← hBF_eq]
    exact hA_not_BF
  obtain ⟨K, hBXK, hAKE⟩ := KlinePasch.axiomVII hA_not_EF hEFB (KlineOrder.axiomIII hAXF) ⟨G, hG⟩
  -- Wait: `axiomVII` on `E F B`, `F X A` gives `Betw B X K` and `Betw A K E`.
  -- Actually we want `Betw K X E` and `Betw A K B`!
  -- Apply `axiomVII` to `B F E` (`axiomIII hEFB`) and `F X A` (`axiomIII hAXF`)!
  have hA_not_BF' : A ∉ line B F := hA_not_BF
  obtain ⟨G₂, hG₂⟩ := exists_betw_mid hAB hAB'
  obtain ⟨K₂, hEXK₂, hAK₂B⟩ := KlinePasch.axiomVII hA_not_BF'
    (KlineOrder.axiomIII hEFB) (KlineOrder.axiomIII hAXF) ⟨G₂, hG₂⟩
  exact ⟨K₂, E, Or.inl ⟨hAK₂B, KlineOrder.axiomIII hCEB⟩, Or.inr hEXK₂⟩

/-- Theorem 32: If `X ∈ triangleInterior A B C` (with `C ∉ line A B`),
then `opp X ∈ triangleInterior (opp A) (opp B) (opp C)`. -/
theorem opp_mem_triangleInterior_opp {A B C X : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hX : X ∈ triangleInterior A B C) :
    opp X ∈ triangleInterior (opp A) (opp B) (opp C) := by
  obtain ⟨Q, hAXQ, hBQC⟩ := exists_betw_of_mem_triangleInterior hAB hAB' hC hX
  have hC' : opp C ∉ line (opp A) (opp B) := by
    rw [← line_opp_opp]
    intro h
    exact hC (by simpa [opp_opp] using opp_mem_line h)
  exact mem_triangleInterior_of_betw_betw (opp_inj.not.mpr hAB)
    (opp_inj.not.mpr hAB') hC' (betw_opp_all hAXQ) (betw_opp_all hBQC)

end Section5Triangles

end LeanGeom.Papers.Kline1916
