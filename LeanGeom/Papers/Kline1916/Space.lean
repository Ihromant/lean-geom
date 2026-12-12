import LeanGeom.Papers.Kline1916.Tetrahedra

/-!
# Kline (1916): 3-Dimensional Space and Intersecting Planes (Section 6, Theorems 40–46)

Formalization of Theorems 40–46 of:
J. R. Kline, *Double Elliptic Geometry in Terms of Point and Order Alone*,
Annals of Mathematics, Vol. 18, No. 1 (Sep., 1916), pp. 31–44.

## Main Results (`[KlineSpace P]`)
- `tetrahedronSurface`: surface (vertices, edges, and open faces) of a tetrahedron
- `exists_betw_tetrahedronSurface_of_mem_tetrahedronInterior` (Theorem 40)
-/

namespace LeanGeom.Papers.Kline1916

section Section6Space

variable {P : Type*} [KlineSpace P]

/-- The surface of tetrahedron `ABCD`: the union of its four triangle boundaries
(vertices and edges) and its four open faces. -/
def tetrahedronSurface (A B C D : P) : Set P :=
  triangleBoundary A B C ∪ triangleBoundary B C D ∪
    triangleBoundary C D A ∪ triangleBoundary D A B ∪
    tetrahedronFaces A B C D

/-! ### 2D helper: line through a triangle interior point meets the boundary on both sides -/

private theorem not_mem_line_perm₁' {A B C : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)
    (hC : C ∉ line A B) : A ∉ line B C := by
  intro hABC
  have hBC : B ≠ C := fun h => hC (h ▸ right_mem_line A B)
  have hBC' : C ≠ opp B := fun h => hC (h ▸ opp_mem_line (right_mem_line A B))
  exact hC (line_eq_of_mem_of_mem hBC hBC' hABC (left_mem_line B C) hAB hAB' ▸ right_mem_line B C)

private theorem triangleBoundary_perm' (A B C : P) :
    triangleBoundary A B C = triangleBoundary B C A := by
  ext X
  simp only [triangleBoundary, triangleSides, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

private theorem triangleInterior_perm'' (A B C : P) :
    triangleInterior A B C = triangleInterior B C A := by
  ext X
  simp only [triangleInterior, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨M, N, hMN, hX⟩ <;> refine ⟨M, N, ?_, hX⟩ <;> tauto

private theorem exists_betw_boundary_of_betw_BCH {A B C O E H : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hAOE : Betw A O E) (hBEC : Betw B E C) (hBCH : Betw B C H) :
    ∃ Q ∈ triangleBoundary A B C, ∃ R ∈ triangleBoundary A B C,
      Q ∈ line O H ∧ R ∈ line O H ∧ Betw Q O R := by
  have hBC : B ≠ C := (betw_ne_of_left hBEC).symm
  have hBC' : C ≠ opp B := betw_ne_opp_left hBEC
  have hA_not_BC : A ∉ line B C := not_mem_line_perm₁' hAB hAB' hC
  have hECH : Betw E C H := betw_trans_right hBEC hBCH
  have hBEH : Betw B E H := KlineOrder.axiomV hBEC hBCH
  have hEC_eq : line E C = line B C := line_eq_of_mem_of_mem hBC hBC'
    (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBEC)))))))
    (right_mem_line B C) (betw_ne_right hBEC).symm (betw_ne_opp_right hBEC)
  obtain ⟨Q, hOQH, hCQA⟩ := pasch_inner (hEC_eq.symm ▸ hA_not_BC) hECH (KlineOrder.axiomIII hAOE)
  have hBE_eq : line B E = line B C := line_eq_of_mem_of_mem hBC hBC'
    (left_mem_line B C)
    (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBEC)))))))
    (betw_ne_left hBEC).symm (betw_ne_opp_mid_left hBEC)
  obtain ⟨F, hF⟩ := exists_betw_mid hAB hAB'
  obtain ⟨R, hHOR, hARB⟩ := KlinePasch.axiomVII (hBE_eq.symm ▸ hA_not_BC) hBEH
    (KlineOrder.axiomIII hAOE) ⟨F, hF⟩
  have hQOR : Betw Q O R := betw_trans_right (KlineOrder.axiomIII hOQH) hHOR
  have hQ_bd : Q ∈ triangleBoundary A B C := Or.inr (Or.inr hCQA)
  have hR_bd : R ∈ triangleBoundary A B C := Or.inr (Or.inl (Or.inl hARB))
  have hQ_OH : Q ∈ line O H :=
    mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hOQH))))))
  have hR_OH : R ∈ line O H :=
    mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomIII hHOR))))))
  exact ⟨Q, hQ_bd, R, hR_bd, hQ_OH, hR_OH, hQOR⟩

/-- A line through an interior point `O` of triangle `ABC` and another point `X ∈ plane A B C`
(`X ≠ O`, `X ≠ opp O`) meets `triangleBoundary A B C` in two points `Q, R` with `Betw Q O R`. -/
theorem exists_betw_triangleBoundary_of_mem_triangleInterior {A B C O X : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hO : O ∈ triangleInterior A B C) (hX : X ∈ plane A B C)
    (hOX : O ≠ X) (hOX' : X ≠ opp O) :
    ∃ Q ∈ triangleBoundary A B C, ∃ R ∈ triangleBoundary A B C,
      Q ∈ line O X ∧ R ∈ line O X ∧ Betw Q O R := by
  obtain ⟨E, hAOE, hBEC⟩ := exists_betw_of_mem_triangleInterior hAB hAB' hC hO
  have hBC : B ≠ C := (betw_ne_of_left hBEC).symm
  have hBC' : C ≠ opp B := betw_ne_opp_left hBEC
  have hCA : C ≠ A := fun h => hC (h ▸ left_mem_line A B)
  have hCA' : A ≠ opp C := fun h =>
    hC (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line A B))
  have hA_not_BC : A ∉ line B C := not_mem_line_perm₁' hAB hAB' hC
  have hB_not_CA : B ∉ line C A := not_mem_line_perm₁' hBC hBC' hA_not_BC
  by_cases hX_AO : X ∈ line A O
  · have hEq : line O X = line A O := line_eq_of_mem_of_mem
      (betw_ne_left hAOE).symm (betw_ne_opp_mid_left hAOE)
      (right_mem_line A O) hX_AO hOX hOX'
    refine ⟨A, Or.inl (Or.inl rfl), E, Or.inr (Or.inl (Or.inr hBEC)),
      hEq.symm ▸ left_mem_line A O, ?_, hAOE⟩
    exact hEq.symm ▸ mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAOE)))))))
  · obtain ⟨H₀, hH₀_OX, hH₀_BC, _, _⟩ := exists_inter_of_coplanar_lines hAB hAB' hC hOX hOX'
      hBC hBC' (triangleInterior_subset_plane hO) hX
      (line_BC_subset_plane hBC hBC' (left_mem_line B C))
      (line_BC_subset_plane hBC hBC' (right_mem_line B C))
    have hcases : ∃ H : P, H ∈ line O X ∧
        (H = B ∨ H = C ∨ Betw B H C ∨ Betw B C H ∨ Betw H B C) := by
      rw [mem_line_iff] at hH₀_BC
      rcases hH₀_BC with rfl | rfl | rfl | rfl | h | h | h | h
      · exact ⟨H₀, hH₀_OX, Or.inl rfl⟩
      · exact ⟨B, by simpa [opp_opp] using opp_mem_line hH₀_OX, Or.inl rfl⟩
      · exact ⟨H₀, hH₀_OX, Or.inr (Or.inl rfl)⟩
      · exact ⟨C, by simpa [opp_opp] using opp_mem_line hH₀_OX, Or.inr (Or.inl rfl)⟩
      · exact ⟨H₀, hH₀_OX, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
      · exact ⟨H₀, hH₀_OX, Or.inr (Or.inr (Or.inl h))⟩
      · exact ⟨H₀, hH₀_OX, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
      · exact ⟨opp H₀, opp_mem_line hH₀_OX, Or.inr (Or.inr (Or.inl h))⟩
    obtain ⟨H, hH_OX, hH_pos⟩ := hcases
    have hO_not_BC : O ∉ line B C := by
      intro hOBC
      have hOE : O ≠ E := (betw_ne_right hAOE).symm
      have hOE' : E ≠ opp O := betw_ne_opp_right hAOE
      have hE_BC : E ∈ line B C :=
        mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBEC))))))
      have hEq := line_eq_of_mem_of_mem hBC hBC' hOBC hE_BC hOE hOE'
      exact hA_not_BC (hEq ▸ mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAOE))))))
    have hH_BC : H ∈ line B C := by
      rcases hH_pos with rfl | rfl | h | h | h
      · exact left_mem_line H C
      · exact right_mem_line B H
      · exact mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hOH : O ≠ H := fun h => hO_not_BC (h ▸ hH_BC)
    have hOH' : H ≠ opp O := fun h => hO_not_BC (by
      have h1 : opp O ∈ line B C := h ▸ hH_BC
      simpa [opp_opp] using opp_mem_line h1)
    have hOH_eq : line O H = line O X :=
      line_eq_of_mem_of_mem hOX hOX' (left_mem_line O X) hH_OX hOH hOH'
    have hHE : H ≠ E := by
      rintro rfl
      have hOE_AO : line O H = line A O := line_eq_of_mem_of_mem
        (betw_ne_left hAOE).symm (betw_ne_opp_mid_left hAOE)
        (right_mem_line A O)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAOE))))))))
        (betw_ne_right hAOE).symm (betw_ne_opp_right hAOE)
      exact hX_AO (hOE_AO ▸ hOH_eq ▸ right_mem_line O X)
    rcases hH_pos with hHB | hHC | hBHC | hBCH | hHBC
    · rw [hHB] at hH_OX hOH_eq
      obtain ⟨R, hBOR, hCRA⟩ := exists_betw_of_mem_triangleInterior hBC hBC' hA_not_BC
        (triangleInterior_perm'' A B C ▸ hO)
      refine ⟨B, Or.inl (Or.inr (Or.inl rfl)), R, Or.inr (Or.inr hCRA), hH_OX, ?_, hBOR⟩
      exact hOH_eq ▸ line_comm B O ▸ mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBOR)))))))
    · rw [hHC] at hH_OX hOH_eq
      obtain ⟨R, hCOR, hARB⟩ := exists_betw_of_mem_triangleInterior hCA hCA' hB_not_CA
        (triangleInterior_perm'' B C A ▸ triangleInterior_perm'' A B C ▸ hO)
      refine ⟨C, Or.inl (Or.inr (Or.inr rfl)), R, Or.inr (Or.inl (Or.inl hARB)), hH_OX, ?_, hCOR⟩
      exact hOH_eq ▸ line_comm C O ▸ mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hCOR)))))))
    · rcases betw_or_betw_of_betw_betw_left hBHC hBEC hHE with hBHE | hBEH
      · have hHEC : Betw H E C := betw_trans_right hBHE hBEC
        have hCE_eq : line C E = line B C := line_eq_of_mem_of_mem hBC hBC'
          (right_mem_line B C)
          (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBEC)))))))
          (betw_ne_right hBEC) (fun h => betw_ne_opp_right hBEC (eq_opp_iff_opp_eq.mp h).symm)
        obtain ⟨F, hF⟩ := exists_betw_mid hCA.symm (fun h => hCA' (eq_opp_iff_opp_eq.mp h).symm)
        obtain ⟨R, hHOR, hARC⟩ := KlinePasch.axiomVII (hCE_eq.symm ▸ hA_not_BC)
          (KlineOrder.axiomIII hHEC) (KlineOrder.axiomIII hAOE) ⟨F, hF⟩
        refine ⟨H, Or.inr (Or.inl (Or.inr hBHC)), R, Or.inr (Or.inr (KlineOrder.axiomIII hARC)),
          hH_OX, ?_, hHOR⟩
        exact hOH_eq ▸ line_comm H O ▸ mem_line_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hHOR)))))))
      · have hBE_eq : line B E = line B C := line_eq_of_mem_of_mem hBC hBC'
          (left_mem_line B C)
          (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBEC)))))))
          (betw_ne_left hBEC).symm (betw_ne_opp_mid_left hBEC)
        obtain ⟨F, hF⟩ := exists_betw_mid hAB hAB'
        obtain ⟨R, hHOR, hARB⟩ := KlinePasch.axiomVII (hBE_eq.symm ▸ hA_not_BC) hBEH
          (KlineOrder.axiomIII hAOE) ⟨F, hF⟩
        refine ⟨H, Or.inr (Or.inl (Or.inr hBHC)), R, Or.inr (Or.inl (Or.inl hARB)),
          hH_OX, ?_, hHOR⟩
        exact hOH_eq ▸ line_comm H O ▸ mem_line_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hHOR)))))))
    · obtain ⟨Q, hQ, R, hR, hQ_OH, hR_OH, hQOR⟩ :=
        exists_betw_boundary_of_betw_BCH hAB hAB' hC hAOE hBEC hBCH
      exact ⟨Q, hQ, R, hR, hOH_eq ▸ hQ_OH, hOH_eq ▸ hR_OH, hQOR⟩
    · have hAC : A ≠ C := hCA.symm
      have hAC' : C ≠ opp A := fun h => hCA' (eq_opp_iff_opp_eq.mp h).symm
      have hB_not_AC : B ∉ line A C := line_comm C A ▸ hB_not_CA
      obtain ⟨Q, hQ, R, hR, hQ_OH, hR_OH, hQOR⟩ := exists_betw_boundary_of_betw_BCH hAC hAC'
        hB_not_AC hAOE (KlineOrder.axiomIII hBEC) (KlineOrder.axiomIII hHBC)
      have hbd_eq : triangleBoundary A C B = triangleBoundary A B C := by
        ext Y
        simp only [triangleBoundary, triangleSides, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        have hseg : ∀ U V : P, Y ∈ segment U V ↔ Y ∈ segment V U :=
          fun _ _ => ⟨KlineOrder.axiomIII, KlineOrder.axiomIII⟩
        simp only [hseg A C, hseg C B, hseg B A]
        tauto
      exact ⟨Q, hbd_eq ▸ hQ, R, hbd_eq ▸ hR, hOH_eq ▸ hQ_OH, hOH_eq ▸ hR_OH, hQOR⟩

/-! ### Theorem 40: Line through a tetrahedron interior point meets the surface on both sides -/

private theorem triangleBoundary_subset_surface_ABC (A B C D : P) :
    triangleBoundary A B C ⊆ tetrahedronSurface A B C D :=
  fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h)))

private theorem triangleBoundary_subset_surface_BCD (A B C D : P) :
    triangleBoundary B C D ⊆ tetrahedronSurface A B C D :=
  fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h)))

private theorem triangleBoundary_subset_surface_CDA (A B C D : P) :
    triangleBoundary C D A ⊆ tetrahedronSurface A B C D :=
  fun _ h => Or.inl (Or.inl (Or.inr h))

private theorem triangleBoundary_subset_surface_DAB (A B C D : P) :
    triangleBoundary D A B ⊆ tetrahedronSurface A B C D :=
  fun _ h => Or.inl (Or.inr h)

private theorem segment_vertex_boundary_subset_surface {A B C D M : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hM : M ∈ triangleBoundary B C D) :
    segment A M ⊆ tetrahedronSurface A B C D := by
  intro Y hY
  have hAC : A ≠ C := fun h => hC (h ▸ left_mem_line A B)
  have hAC' : C ≠ opp A := fun h => hC (h ▸ opp_mem_line (left_mem_line A B))
  have hD_not_AB : D ∉ line A B := fun h => hD (line_AB_subset_plane hAB hAB' h)
  have hD_not_AC : D ∉ line A C := fun h =>
    hD (line_CA_subset_plane hAC.symm (fun h' => hAC' (eq_opp_iff_opp_eq.mp h').symm)
      (line_comm A C ▸ h))
  rcases hM with (rfl | rfl | rfl) | ((hMBC | hMCD) | hMDB)
  · exact triangleBoundary_subset_surface_ABC A M C D (Or.inr (Or.inl (Or.inl hY)))
  · exact triangleBoundary_subset_surface_ABC A B M D
      (Or.inr (Or.inr (KlineOrder.axiomIII hY)))
  · exact triangleBoundary_subset_surface_DAB A B C M
      (Or.inr (Or.inl (Or.inl (KlineOrder.axiomIII hY))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl (mem_triangleInterior_of_betw_betw hAB hAB' hC hY hMBC))))
  · have hY_ACD : Y ∈ triangleInterior A C D :=
      mem_triangleInterior_of_betw_betw hAC hAC' hD_not_AC hY hMCD
    exact Or.inr (Or.inl (Or.inr (triangleInterior_perm'' A C D ▸ hY_ACD)))
  · have hY_ABD : Y ∈ triangleInterior A B D :=
      mem_triangleInterior_of_betw_betw hAB hAB' hD_not_AB hY (KlineOrder.axiomIII hMDB)
    exact Or.inr (Or.inr (triangleInterior_perm'' B D A ▸ triangleInterior_perm'' A B D ▸ hY_ABD))

private theorem segment_boundary_boundary_subset_surface {A B C D M N : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hM : M ∈ triangleBoundary B C D) (hN : N ∈ triangleBoundary B C D) :
    segment M N ⊆ tetrahedronSurface A B C D := by
  intro Y hY
  have hBC : B ≠ C := fun h => hC (h ▸ right_mem_line A B)
  have hBC' : C ≠ opp B := fun h => hC (h ▸ opp_mem_line (right_mem_line A B))
  have hD_not_BC : D ∉ line B C := fun h => hD (line_BC_subset_plane hBC hBC' h)
  have hCD : C ≠ D := fun h => hD_not_BC (h ▸ right_mem_line B C)
  have hCD' : D ≠ opp C := fun h => hD_not_BC (h ▸ opp_mem_line (right_mem_line B C))
  have hDB : D ≠ B := fun h => hD_not_BC (h ▸ left_mem_line B C)
  have hDB' : B ≠ opp D := fun h =>
    hD_not_BC (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line B C))
  have hB_not_CD : B ∉ line C D := not_mem_line_perm₁' hBC hBC' hD_not_BC
  have hC_not_DB : C ∉ line D B := not_mem_line_perm₁' hCD hCD' hB_not_CD
  have hseg_sub : ∀ {U V : P}, Betw U M V → Betw U N V → Betw U Y V := by
    intro U V hUMV hUNV
    rcases betw_or_betw_of_betw_betw_left hUMV hUNV (betw_ne_of_left hY).symm with hUMN | hUNM
    · exact KlineOrder.axiomV (KlineOrder.axiomIII (KlineOrder.axiomV
        (KlineOrder.axiomIII hY) (KlineOrder.axiomIII hUMN))) hUNV
    · exact KlineOrder.axiomV (KlineOrder.axiomIII (KlineOrder.axiomV
        hY (KlineOrder.axiomIII hUNM))) hUMV
  rcases hM with (rfl | rfl | rfl) | ((hMBC | hMCD) | hMDB) <;>
  rcases hN with (rfl | rfl | rfl) | ((hNBC | hNCD) | hNDB)
  · exact (betw_ne_of_left hY rfl).elim
  · exact triangleBoundary_subset_surface_BCD A M N D (Or.inr (Or.inl (Or.inl hY)))
  · exact triangleBoundary_subset_surface_BCD A M C N (Or.inr (Or.inr (KlineOrder.axiomIII hY)))
  · exact triangleBoundary_subset_surface_BCD A M C D
      (Or.inr (Or.inl (Or.inl (KlineOrder.axiomV hY hNBC))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr
      (mem_triangleInterior_of_betw_betw hBC hBC' hD_not_BC hY hNCD))))
  · exact triangleBoundary_subset_surface_BCD A M C D
      (Or.inr (Or.inr (KlineOrder.axiomIII (KlineOrder.axiomV hY (KlineOrder.axiomIII hNDB)))))
  · exact triangleBoundary_subset_surface_BCD A N M D
      (Or.inr (Or.inl (Or.inl (KlineOrder.axiomIII hY))))
  · exact (betw_ne_of_left hY rfl).elim
  · exact triangleBoundary_subset_surface_BCD A B M N (Or.inr (Or.inl (Or.inr hY)))
  · exact triangleBoundary_subset_surface_BCD A B M D
      (Or.inr (Or.inl (Or.inl
      (KlineOrder.axiomIII (KlineOrder.axiomV hY (KlineOrder.axiomIII hNBC))))))
  · exact triangleBoundary_subset_surface_BCD A B M D
      (Or.inr (Or.inl (Or.inr (KlineOrder.axiomV hY hNCD))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (triangleInterior_perm'' B M D ▸
      mem_triangleInterior_of_betw_betw hCD hCD' hB_not_CD hY hNDB))))
  · exact triangleBoundary_subset_surface_BCD A N C M (Or.inr (Or.inr hY))
  · exact triangleBoundary_subset_surface_BCD A B N M
      (Or.inr (Or.inl (Or.inr (KlineOrder.axiomIII hY))))
  · exact (betw_ne_of_left hY rfl).elim
  · exact Or.inr (Or.inl (Or.inl (Or.inr (triangleInterior_perm'' M B C ▸
      mem_triangleInterior_of_betw_betw hDB hDB' hC_not_DB hY hNBC))))
  · exact triangleBoundary_subset_surface_BCD A B C M
      (Or.inr (Or.inl (Or.inr (KlineOrder.axiomIII
      (KlineOrder.axiomV hY (KlineOrder.axiomIII hNCD))))))
  · exact triangleBoundary_subset_surface_BCD A B C M (Or.inr (Or.inr (KlineOrder.axiomV hY hNDB)))
  · exact triangleBoundary_subset_surface_BCD A N C D
      (Or.inr (Or.inl (Or.inl (KlineOrder.axiomV (KlineOrder.axiomIII hY) hMBC))))
  · exact triangleBoundary_subset_surface_BCD A B N D
      (Or.inr (Or.inl (Or.inl (KlineOrder.axiomIII
        (KlineOrder.axiomV (KlineOrder.axiomIII hY) (KlineOrder.axiomIII hMBC))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (triangleInterior_perm'' N B C ▸
      mem_triangleInterior_of_betw_betw hDB hDB' hC_not_DB (KlineOrder.axiomIII hY) hMBC))))
  · exact triangleBoundary_subset_surface_BCD A B C D
      (Or.inr (Or.inl (Or.inl (hseg_sub hMBC hNBC))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨M, N, Or.inl ⟨hMBC, hNCD⟩, Or.inl hY⟩)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨N, M, Or.inr (Or.inr ⟨hNDB, hMBC⟩), Or.inr hY⟩)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr
      (mem_triangleInterior_of_betw_betw hBC hBC' hD_not_BC (KlineOrder.axiomIII hY) hMCD))))
  · exact triangleBoundary_subset_surface_BCD A B N D
      (Or.inr (Or.inl (Or.inr (KlineOrder.axiomV (KlineOrder.axiomIII hY) hMCD))))
  · exact triangleBoundary_subset_surface_BCD A B C N
      (Or.inr (Or.inl (Or.inr (KlineOrder.axiomIII
        (KlineOrder.axiomV (KlineOrder.axiomIII hY) (KlineOrder.axiomIII hMCD))))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨N, M, Or.inl ⟨hNBC, hMCD⟩, Or.inr hY⟩)))
  · exact triangleBoundary_subset_surface_BCD A B C D
      (Or.inr (Or.inl (Or.inr (hseg_sub hMCD hNCD))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨M, N, Or.inr (Or.inl ⟨hMCD, hNDB⟩), Or.inl hY⟩)))
  · exact triangleBoundary_subset_surface_BCD A N C D
      (Or.inr (Or.inr (KlineOrder.axiomIII
        (KlineOrder.axiomV (KlineOrder.axiomIII hY) (KlineOrder.axiomIII hMDB)))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (triangleInterior_perm'' B N D ▸
      mem_triangleInterior_of_betw_betw hCD hCD' hB_not_CD (KlineOrder.axiomIII hY) hMDB))))
  · exact triangleBoundary_subset_surface_BCD A B C N
      (Or.inr (Or.inr (KlineOrder.axiomV (KlineOrder.axiomIII hY) hMDB)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨M, N, Or.inr (Or.inr ⟨hMDB, hNBC⟩), Or.inl hY⟩)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨N, M, Or.inr (Or.inl ⟨hNCD, hMDB⟩), Or.inr hY⟩)))
  · exact triangleBoundary_subset_surface_BCD A B C D (Or.inr (Or.inr (hseg_sub hMDB hNDB)))

/-- Theorem 40: If `O ∈ tetrahedronInterior A B C D` and `P₀` is any point of the surface
or interior of tetrahedron `ABCD` with `P₀ ≠ O` and `P₀ ≠ opp O`, then `line O P₀` meets
`tetrahedronSurface A B C D` in two points `Q, R` such that `Betw Q O R`. -/
theorem exists_betw_tetrahedronSurface_of_mem_tetrahedronInterior {A B C D O P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hO : O ∈ tetrahedronInterior A B C D)
    (hP : P₀ ∈ tetrahedronSurface A B C D ∨ P₀ ∈ tetrahedronInterior A B C D)
    (hOP : O ≠ P₀) (hOP' : P₀ ≠ opp O) :
    ∃ Q ∈ tetrahedronSurface A B C D, ∃ R ∈ tetrahedronSurface A B C D,
      Q ∈ line O P₀ ∧ R ∈ line O P₀ ∧ Betw Q O R := by
  obtain ⟨E, hE_int, hAOE⟩ := exists_betw_of_mem_tetrahedronInterior hAB hAB' hC hD hO
  by_cases hP_AO : P₀ ∈ line A O
  · have hEq : line O P₀ = line A O := line_eq_of_mem_of_mem
      (betw_ne_left hAOE).symm (betw_ne_opp_mid_left hAOE)
      (right_mem_line A O) hP_AO hOP hOP'
    refine ⟨A, triangleBoundary_subset_surface_ABC A B C D (Or.inl (Or.inl rfl)),
      E, Or.inr (Or.inl (Or.inl (Or.inr hE_int))), hEq.symm ▸ left_mem_line A O, ?_, hAOE⟩
    exact hEq.symm ▸ mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAOE)))))))
  · have hBC : B ≠ C := fun h => hC (h ▸ right_mem_line A B)
    have hBC' : C ≠ opp B := fun h => hC (h ▸ opp_mem_line (right_mem_line A B))
    have hD_not_BC : D ∉ line B C := fun h => hD (line_BC_subset_plane hBC hBC' h)
    have hAC : A ≠ C := fun h => hC (h ▸ left_mem_line A B)
    have hAC' : C ≠ opp A := fun h => hC (h ▸ opp_mem_line (left_mem_line A B))
    have hD_not_AB : D ∉ line A B := fun h => hD (line_AB_subset_plane hAB hAB' h)
    have hD_not_AC : D ∉ line A C := fun h =>
      hD (line_CA_subset_plane hAC.symm (fun h' => hAC' (eq_opp_iff_opp_eq.mp h').symm)
        (line_comm A C ▸ h))
    have hCD : C ≠ D := fun h => hD_not_BC (h ▸ right_mem_line B C)
    have hCD' : D ≠ opp C := fun h => hD_not_BC (h ▸ opp_mem_line (right_mem_line B C))
    have hDB : D ≠ B := fun h => hD_not_BC (h ▸ left_mem_line B C)
    have hDB' : B ≠ opp D := fun h =>
      hD_not_BC (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line B C))
    have hX_ex : ∃ X ∈ plane B C D, P₀ ∈ line A X := by
      rcases hP with ((((hABC | hBCD) | hCDA) | hDAB) | hfaces) | hint
      · rcases hABC with (rfl | rfl | rfl) | ((h1 | h2) | h3)
        · exact (hP_AO (left_mem_line P₀ O)).elim
        · exact ⟨P₀, line_AB_subset_plane hBC hBC' (left_mem_line P₀ C), right_mem_line A P₀⟩
        · exact ⟨P₀, line_AB_subset_plane hBC hBC' (right_mem_line B P₀), right_mem_line A P₀⟩
        · exact ⟨B, line_AB_subset_plane hBC hBC' (left_mem_line B C),
            mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))))⟩
        · exact ⟨P₀, line_AB_subset_plane hBC hBC'
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))))),
            right_mem_line A P₀⟩
        · exact ⟨C, line_AB_subset_plane hBC hBC' (right_mem_line B C),
            mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl (KlineOrder.axiomIII h3)))))))⟩
      · refine ⟨P₀, ?_, right_mem_line A P₀⟩
        rcases hBCD with (rfl | rfl | rfl) | ((h1 | h2) | h3)
        · exact line_AB_subset_plane hBC hBC' (left_mem_line P₀ C)
        · exact line_AB_subset_plane hBC hBC' (right_mem_line B P₀)
        · exact line_BC_subset_plane hCD hCD' (right_mem_line C P₀)
        · exact line_AB_subset_plane hBC hBC'
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))))
        · exact line_BC_subset_plane hCD hCD'
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2)))))))
        · exact line_CA_subset_plane hDB hDB'
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))))
      · rcases hCDA with (rfl | rfl | rfl) | ((h1 | h2) | h3)
        · exact ⟨P₀, line_AB_subset_plane hBC hBC' (right_mem_line B P₀), right_mem_line A P₀⟩
        · exact ⟨P₀, line_BC_subset_plane hCD hCD' (right_mem_line C P₀), right_mem_line A P₀⟩
        · exact (hP_AO (left_mem_line P₀ O)).elim
        · exact ⟨P₀, line_BC_subset_plane hCD hCD'
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))))),
            right_mem_line A P₀⟩
        · exact ⟨D, line_BC_subset_plane hCD hCD' (right_mem_line C D),
            mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl (KlineOrder.axiomIII h2)))))))⟩
        · exact ⟨C, line_AB_subset_plane hBC hBC' (right_mem_line B C),
            mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))))⟩
      · rcases hDAB with (rfl | rfl | rfl) | ((h1 | h2) | h3)
        · exact ⟨P₀, line_BC_subset_plane hCD hCD' (right_mem_line C P₀), right_mem_line A P₀⟩
        · exact (hP_AO (left_mem_line P₀ O)).elim
        · exact ⟨P₀, line_AB_subset_plane hBC hBC' (left_mem_line P₀ C), right_mem_line A P₀⟩
        · exact ⟨D, line_BC_subset_plane hCD hCD' (right_mem_line C D),
            mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl (KlineOrder.axiomIII h1)))))))⟩
        · exact ⟨B, line_AB_subset_plane hBC hBC' (left_mem_line B C),
            mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))))⟩
        · exact ⟨P₀, line_CA_subset_plane hDB hDB'
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl (KlineOrder.axiomIII h3)))))))),
            right_mem_line A P₀⟩
      · rcases hfaces with ((hABC | hBCD) | hCDA) | hDAB
        · obtain ⟨X, hAPX, hBXC⟩ := exists_betw_of_mem_triangleInterior hAB hAB' hC hABC
          exact ⟨X, line_AB_subset_plane hBC hBC'
              (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBXC))))))),
            mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAPX))))))⟩
        · exact ⟨P₀, triangleInterior_subset_plane hBCD, right_mem_line A P₀⟩
        · obtain ⟨X, hAPX, hCXD⟩ := exists_betw_of_mem_triangleInterior hAC hAC' hD_not_AC
            ((triangleInterior_perm'' A C D).symm ▸ hCDA)
          exact ⟨X, line_BC_subset_plane hCD hCD'
              (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hCXD))))))),
            mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAPX))))))⟩
        · obtain ⟨X, hAPX, hBXD⟩ := exists_betw_of_mem_triangleInterior hAB hAB' hD_not_AB
            (triangleInterior_perm'' D A B ▸ hDAB)
          exact ⟨X, line_CA_subset_plane hDB hDB'
              (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inl (KlineOrder.axiomIII hBXD)))))))),
            mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAPX))))))⟩
      · obtain ⟨X, hX_int, hAPX⟩ := exists_betw_of_mem_tetrahedronInterior hAB hAB' hC hD hint
        exact ⟨X, triangleInterior_subset_plane hX_int,
          mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAPX))))))⟩
    obtain ⟨X, hX_BCD, hP_AX⟩ := hX_ex
    have hAE_eq : line A E = line A O := line_eq_of_mem_of_mem
      (betw_ne_left hAOE).symm (betw_ne_opp_mid_left hAOE)
      (left_mem_line A O)
      (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAOE))))))))
      (betw_ne_of_left hAOE).symm (betw_ne_opp_left hAOE)
    have hEX : E ≠ X := by
      rintro rfl
      exact hP_AO (hAE_eq ▸ hP_AX)
    have hEX' : X ≠ opp E := by
      intro h
      rw [h, ← line_opp_right] at hP_AX
      exact hP_AO (hAE_eq ▸ hP_AX)
    obtain ⟨M, hM_bd, N, hN_bd, hM_EX, hN_EX, hMEN⟩ :=
      exists_betw_triangleBoundary_of_mem_triangleInterior hBC hBC' hD_not_BC hE_int hX_BCD hEX hEX'
    have hMN : M ≠ N := (betw_ne_of_left hMEN).symm
    have hMN' : N ≠ opp M := betw_ne_opp_left hMEN
    have hA_not_BCD : A ∉ plane B C D := by
      intro hA
      have hEq := plane_eq_of_nonCollinear hBC hBC' hD_not_BC hAB hAB' hC hA
        (line_AB_subset_plane hBC hBC' (left_mem_line B C))
        (line_AB_subset_plane hBC hBC' (right_mem_line B C))
      exact hD (hEq ▸ line_BC_subset_plane hCD hCD' (right_mem_line C D))
    have hM_BCD : M ∈ plane B C D :=
      line_subset_plane hBC hBC' hD_not_BC (triangleInterior_subset_plane hE_int) hX_BCD hEX hEX'
        hM_EX
    have hN_BCD : N ∈ plane B C D :=
      line_subset_plane hBC hBC' hD_not_BC (triangleInterior_subset_plane hE_int) hX_BCD hEX hEX'
        hN_EX
    have hA_not_MN : A ∉ line M N := fun h =>
      hA_not_BCD (line_subset_plane hBC hBC' hD_not_BC hM_BCD hN_BCD hMN hMN' h)
    have hAM : A ≠ M := fun h => hA_not_MN (h ▸ left_mem_line M N)
    have hAM' : M ≠ opp A := fun h =>
      hA_not_MN (by simpa [h, opp_opp] using opp_mem_line (left_mem_line M N))
    have hN_not_AM : N ∉ line A M := fun h =>
      hA_not_MN (line_eq_of_mem_of_mem hAM hAM' (right_mem_line A M) h hMN hMN' ▸ left_mem_line A M)
    have hO_AMN : O ∈ triangleInterior A M N :=
      mem_triangleInterior_of_betw_betw hAM hAM' hN_not_AM hAOE hMEN
    have hX_MN : X ∈ line M N :=
      line_eq_of_mem_of_mem hEX hEX' hM_EX hN_EX hMN hMN' ▸ right_mem_line E X
    have hX_AMN : X ∈ plane A M N := line_BC_subset_plane hMN hMN' hX_MN
    have hA_AMN : A ∈ plane A M N := line_AB_subset_plane hAM hAM' (left_mem_line A M)
    have hAX : A ≠ X := fun h => hA_not_BCD (h ▸ hX_BCD)
    have hAX' : X ≠ opp A := fun h => hA_not_BCD (by
      have h1 : opp A ∈ plane B C D := h ▸ hX_BCD
      simpa [opp_opp] using opp_mem_plane h1)
    have hP_AMN : P₀ ∈ plane A M N := line_subset_plane hAM hAM' hN_not_AM hA_AMN hX_AMN hAX hAX'
      hP_AX
    obtain ⟨Q, hQ_bd, R, hR_bd, hQ_OP, hR_OP, hQOR⟩ :=
      exists_betw_triangleBoundary_of_mem_triangleInterior hAM hAM' hN_not_AM hO_AMN hP_AMN hOP hOP'
    have hbd_sub : triangleBoundary A M N ⊆ tetrahedronSurface A B C D := by
      intro Y hY
      rcases hY with (rfl | rfl | rfl) | ((h1 | h2) | h3)
      · exact triangleBoundary_subset_surface_ABC Y B C D (Or.inl (Or.inl rfl))
      · exact triangleBoundary_subset_surface_BCD A B C D hM_bd
      · exact triangleBoundary_subset_surface_BCD A B C D hN_bd
      · exact segment_vertex_boundary_subset_surface hAB hAB' hC hD hM_bd h1
      · exact segment_boundary_boundary_subset_surface hAB hAB' hC hD hM_bd hN_bd h2
      · exact segment_vertex_boundary_subset_surface hAB hAB' hC hD hN_bd (KlineOrder.axiomIII h3)
    exact ⟨Q, hbd_sub hQ_bd, R, hbd_sub hR_bd, hQ_OP, hR_OP, hQOR⟩

/-! ### Theorem 41: Line through a point `O` with `Betw M N O` and a face interior point -/

private theorem exists_surface_of_mem_tetrahedronInterior_line {A B C D O P₀ G : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hG : G ∈ tetrahedronInterior A B C D) (hP : P₀ ∈ tetrahedronSurface A B C D)
    (hOP : O ≠ P₀) (hOP' : P₀ ≠ opp O)
    (hG_line : G ∈ line O P₀) (hGP : G ≠ P₀) (hGP' : P₀ ≠ opp G) :
    ∃ Q ∈ tetrahedronSurface A B C D, Q ∈ line O P₀ ∧ Q ≠ P₀ ∧ Q ≠ opp P₀ := by
  have hEq : line G P₀ = line O P₀ :=
    line_eq_of_mem_of_mem hOP hOP' hG_line (right_mem_line O P₀) hGP hGP'
  obtain ⟨Q, hQ_surf, R, hR_surf, hQ_GP, hR_GP, hQGR⟩ :=
    exists_betw_tetrahedronSurface_of_mem_tetrahedronInterior hAB hAB' hC hD hG
      (Or.inl hP) hGP hGP'
  by_cases hQ : Q ≠ P₀ ∧ Q ≠ opp P₀
  · exact ⟨Q, hQ_surf, hEq ▸ hQ_GP, hQ.1, hQ.2⟩
  · rw [not_and_or, not_not, not_not] at hQ
    refine ⟨R, hR_surf, hEq ▸ hR_GP, ?_, ?_⟩
    · rcases hQ with rfl | rfl
      · exact betw_ne_of_left hQGR
      · exact fun h => betw_ne_opp_left hQGR (by simpa [opp_opp] using h)
    · rcases hQ with rfl | rfl
      · exact betw_ne_opp_left hQGR
      · exact fun h => betw_ne_of_left hQGR h

private theorem mem_triangleInterior_of_betw_boundary_interior {B C D K P₀ X : P}
    (hBC : B ≠ C) (hBC' : C ≠ opp B) (hD : D ∉ line B C)
    (hK : K ∈ triangleBoundary B C D) (hP : P₀ ∈ triangleInterior B C D)
    (hKXP : Betw K X P₀) : X ∈ triangleInterior B C D := by
  have hCD : C ≠ D := fun h => hD (h ▸ right_mem_line B C)
  have hCD' : D ≠ opp C := fun h => hD (h ▸ opp_mem_line (right_mem_line B C))
  have hDB : D ≠ B := fun h => hD (h ▸ left_mem_line B C)
  have hDB' : B ≠ opp D := fun h =>
    hD (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line B C))
  have hB_not_CD : B ∉ line C D := not_mem_line_perm₁' hBC hBC' hD
  have hC_not_DB : C ∉ line D B := not_mem_line_perm₁' hCD hCD' hB_not_CD
  rcases hK with (rfl | rfl | rfl) | ((hKBC | hKCD) | hKDB)
  · obtain ⟨Q, hBPQ, hCQD⟩ := exists_betw_of_mem_triangleInterior hBC hBC' hD hP
    exact mem_triangleInterior_of_betw_betw hBC hBC' hD (KlineOrder.axiomV hKXP hBPQ) hCQD
  · obtain ⟨Q, hCPQ, hDQB⟩ := exists_betw_of_mem_triangleInterior hCD hCD' hB_not_CD
      (triangleInterior_perm'' B K D ▸ hP)
    exact (triangleInterior_perm'' B K D).symm ▸
      mem_triangleInterior_of_betw_betw hCD hCD' hB_not_CD (KlineOrder.axiomV hKXP hCPQ) hDQB
  · obtain ⟨Q, hDPQ, hBQC⟩ := exists_betw_of_mem_triangleInterior hDB hDB' hC_not_DB
      (triangleInterior_perm'' C K B ▸ triangleInterior_perm'' B C K ▸ hP)
    exact (triangleInterior_perm'' B C K).symm ▸ (triangleInterior_perm'' C K B).symm ▸
      mem_triangleInterior_of_betw_betw hDB hDB' hC_not_DB (KlineOrder.axiomV hKXP hDPQ) hBQC
  · obtain ⟨Q, hDPQ, hBQC⟩ := exists_betw_of_mem_triangleInterior hDB hDB' hC_not_DB
      (triangleInterior_perm'' C D B ▸ triangleInterior_perm'' B C D ▸ hP)
    by_cases hKQ : K = Q
    · subst hKQ
      have hDXK : Betw D X K :=
        KlineOrder.axiomIII (KlineOrder.axiomV hKXP (KlineOrder.axiomIII hDPQ))
      exact (triangleInterior_perm'' B C D).symm ▸ (triangleInterior_perm'' C D B).symm ▸
        mem_triangleInterior_of_betw_betw hDB hDB' hC_not_DB hDXK hKBC
    · have hKQ' : Q ≠ opp K := fun h => not_betw_opp_mid hKBC (h ▸ hBQC)
      have hK_not_QP : K ∉ line Q P₀ := by
        intro hKQP
        have hQP : Q ≠ P₀ := betw_ne_right hDPQ
        have hQP' : P₀ ≠ opp Q := fun h => betw_ne_opp_right hDPQ (eq_opp_iff_opp_eq.mp h).symm
        have hK_BC : K ∈ line B C :=
          mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hKBC))))))
        have hQ_BC : Q ∈ line B C :=
          mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBQC))))))
        have hEq1 := line_eq_of_mem_of_mem hQP hQP' hKQP (left_mem_line Q P₀) hKQ hKQ'
        have hEq2 := line_eq_of_mem_of_mem hBC hBC' hK_BC hQ_BC hKQ hKQ'
        exact hD (hEq2 ▸ hEq1 ▸ mem_line_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl (KlineOrder.axiomIII hDPQ)))))))))
      obtain ⟨F, hF⟩ := exists_betw_mid hKQ hKQ'
      obtain ⟨R, hDXR, hKRQ⟩ := KlinePasch.axiomVII hK_not_QP (KlineOrder.axiomIII hDPQ)
        (KlineOrder.axiomIII hKXP) ⟨F, hF⟩
      have hBRC : Betw B R C := by
        rcases betw_or_betw_of_betw_betw_left hKBC hBQC hKQ with hBKQ | hBQK
        · exact KlineOrder.axiomV (KlineOrder.axiomIII (KlineOrder.axiomV
            (KlineOrder.axiomIII hKRQ) (KlineOrder.axiomIII hBKQ))) hBQC
        · exact KlineOrder.axiomV (KlineOrder.axiomIII (KlineOrder.axiomV
            hKRQ (KlineOrder.axiomIII hBQK))) hKBC
      exact (triangleInterior_perm'' B C D).symm ▸ (triangleInterior_perm'' C D B).symm ▸
        mem_triangleInterior_of_betw_betw hDB hDB' hC_not_DB hDXR hBRC
  · obtain ⟨Q, hBPQ, hCQD⟩ := exists_betw_of_mem_triangleInterior hBC hBC' hD hP
    by_cases hKQ : K = Q
    · subst hKQ
      have hBXK : Betw B X K :=
        KlineOrder.axiomIII (KlineOrder.axiomV hKXP (KlineOrder.axiomIII hBPQ))
      exact mem_triangleInterior_of_betw_betw hBC hBC' hD hBXK hKCD
    · have hKQ' : Q ≠ opp K := fun h => not_betw_opp_mid hKCD (h ▸ hCQD)
      have hK_not_QP : K ∉ line Q P₀ := by
        intro hKQP
        have hQP : Q ≠ P₀ := betw_ne_right hBPQ
        have hQP' : P₀ ≠ opp Q := fun h => betw_ne_opp_right hBPQ (eq_opp_iff_opp_eq.mp h).symm
        have hK_CD : K ∈ line C D :=
          mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hKCD))))))
        have hQ_CD : Q ∈ line C D :=
          mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hCQD))))))
        have hEq1 := line_eq_of_mem_of_mem hQP hQP' hKQP (left_mem_line Q P₀) hKQ hKQ'
        have hEq2 := line_eq_of_mem_of_mem hCD hCD' hK_CD hQ_CD hKQ hKQ'
        exact hB_not_CD (hEq2 ▸ hEq1 ▸ mem_line_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl (KlineOrder.axiomIII hBPQ)))))))))
      obtain ⟨F, hF⟩ := exists_betw_mid hKQ hKQ'
      obtain ⟨R, hBXR, hKRQ⟩ := KlinePasch.axiomVII hK_not_QP (KlineOrder.axiomIII hBPQ)
        (KlineOrder.axiomIII hKXP) ⟨F, hF⟩
      have hCRD : Betw C R D := by
        rcases betw_or_betw_of_betw_betw_left hKCD hCQD hKQ with hCKQ | hCQK
        · exact KlineOrder.axiomV (KlineOrder.axiomIII (KlineOrder.axiomV
            (KlineOrder.axiomIII hKRQ) (KlineOrder.axiomIII hCKQ))) hCQD
        · exact KlineOrder.axiomV (KlineOrder.axiomIII (KlineOrder.axiomV
            hKRQ (KlineOrder.axiomIII hCQK))) hKCD
      exact mem_triangleInterior_of_betw_betw hBC hBC' hD hBXR hCRD
  · obtain ⟨Q, hCPQ, hDQB⟩ := exists_betw_of_mem_triangleInterior hCD hCD' hB_not_CD
      (triangleInterior_perm'' B C D ▸ hP)
    by_cases hKQ : K = Q
    · subst hKQ
      have hCXK : Betw C X K :=
        KlineOrder.axiomIII (KlineOrder.axiomV hKXP (KlineOrder.axiomIII hCPQ))
      exact (triangleInterior_perm'' B C D).symm ▸
        mem_triangleInterior_of_betw_betw hCD hCD' hB_not_CD hCXK hKDB
    · have hKQ' : Q ≠ opp K := fun h => not_betw_opp_mid hKDB (h ▸ hDQB)
      have hK_not_QP : K ∉ line Q P₀ := by
        intro hKQP
        have hQP : Q ≠ P₀ := betw_ne_right hCPQ
        have hQP' : P₀ ≠ opp Q := fun h => betw_ne_opp_right hCPQ (eq_opp_iff_opp_eq.mp h).symm
        have hK_DB : K ∈ line D B :=
          mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hKDB))))))
        have hQ_DB : Q ∈ line D B :=
          mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hDQB))))))
        have hEq1 := line_eq_of_mem_of_mem hQP hQP' hKQP (left_mem_line Q P₀) hKQ hKQ'
        have hEq2 := line_eq_of_mem_of_mem hDB hDB' hK_DB hQ_DB hKQ hKQ'
        exact hC_not_DB (hEq2 ▸ hEq1 ▸ mem_line_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl (KlineOrder.axiomIII hCPQ)))))))))
      obtain ⟨F, hF⟩ := exists_betw_mid hKQ hKQ'
      obtain ⟨R, hCXR, hKRQ⟩ := KlinePasch.axiomVII hK_not_QP (KlineOrder.axiomIII hCPQ)
        (KlineOrder.axiomIII hKXP) ⟨F, hF⟩
      have hDRB : Betw D R B := by
        rcases betw_or_betw_of_betw_betw_left hKDB hDQB hKQ with hDKQ | hDQK
        · exact KlineOrder.axiomV (KlineOrder.axiomIII (KlineOrder.axiomV
            (KlineOrder.axiomIII hKRQ) (KlineOrder.axiomIII hDKQ))) hDQB
        · exact KlineOrder.axiomV (KlineOrder.axiomIII (KlineOrder.axiomV
            hKRQ (KlineOrder.axiomIII hDQK))) hKDB
      exact (triangleInterior_perm'' B C D).symm ▸
        mem_triangleInterior_of_betw_betw hCD hCD' hB_not_CD hCXR hDRB

private theorem exists_betw_interior_of_mem_plane {B C D O₁ P₀ : P}
    (hBC : B ≠ C) (hBC' : C ≠ opp B) (hD : D ∉ line B C)
    (hP : P₀ ∈ triangleInterior B C D) (hO₁ : O₁ ∈ plane B C D)
    (hOP : O₁ ≠ P₀) (hOP' : P₀ ≠ opp O₁) :
    (∃ D₁ ∈ triangleInterior B C D, Betw O₁ D₁ P₀) ∧
    (∃ D₂ ∈ triangleInterior B C D, Betw O₁ P₀ D₂) := by
  obtain ⟨K, hK_bd, L, hL_bd, hK_OP, hL_OP, hKPL⟩ :=
    exists_betw_triangleBoundary_of_mem_triangleInterior hBC hBC' hD hP hO₁ hOP.symm
      (fun h => hOP' (eq_opp_iff_opp_eq.mp h).symm)
  have hKL : K ≠ L := (betw_ne_of_left hKPL).symm
  have hKL' : L ≠ opp K := betw_ne_opp_left hKPL
  have hO₁_KL : O₁ ∈ line K L :=
    line_eq_of_mem_of_mem hOP.symm (fun h => hOP' (eq_opp_iff_opp_eq.mp h).symm)
      hK_OP hL_OP hKL hKL' ▸ right_mem_line P₀ O₁
  have hfrom : ∀ {U V : P}, U ∈ triangleBoundary B C D → V ∈ triangleBoundary B C D →
      Betw U P₀ V → (O₁ = U ∨ Betw O₁ U P₀ ∨ Betw U O₁ P₀) →
      (∃ D₁ ∈ triangleInterior B C D, Betw O₁ D₁ P₀) ∧
      (∃ D₂ ∈ triangleInterior B C D, Betw O₁ P₀ D₂) := by
    intro U V hU_bd hV_bd hUPV hpos
    obtain ⟨DU, hUDUP⟩ := exists_betw_mid (betw_ne_left hUPV).symm (betw_ne_opp_mid_left hUPV)
    obtain ⟨DV, hPDVV⟩ := exists_betw_mid (betw_ne_right hUPV).symm (betw_ne_opp_right hUPV)
    have hDU_int : DU ∈ triangleInterior B C D :=
      mem_triangleInterior_of_betw_boundary_interior hBC hBC' hD hU_bd hP hUDUP
    have hDV_int : DV ∈ triangleInterior B C D :=
      mem_triangleInterior_of_betw_boundary_interior hBC hBC' hD hV_bd hP
      (KlineOrder.axiomIII hPDVV)
    rcases hpos with rfl | hOUP | hUOP
    · exact ⟨⟨DU, hDU_int, hUDUP⟩, ⟨DV, hDV_int,
        KlineOrder.axiomIII (betw_trans_right (KlineOrder.axiomIII hPDVV)
          (KlineOrder.axiomIII hUPV))⟩⟩
    · refine ⟨⟨DU, hDU_int, KlineOrder.axiomIII (KlineOrder.axiomV (KlineOrder.axiomIII hUDUP)
        (KlineOrder.axiomIII hOUP))⟩, ?_⟩
      have hUPO' : Betw U P₀ (opp O₁) := KlineOrder.axiomIII (betw_opp_left hOUP)
      by_cases hV_O' : V = opp O₁
      · refine ⟨DV, hDV_int, ?_⟩
        have h1 : Betw P₀ DV (opp O₁) := hV_O' ▸ hPDVV
        simpa [opp_opp] using betw_opp_left (KlineOrder.axiomIII h1)
      · rcases betw_or_betw_of_betw_betw_right hUPO' hUPV hV_O' with hPO'V | hPVO'
        · obtain ⟨D₂, hPD2⟩ := exists_betw_mid (betw_ne_left hPO'V).symm
            (betw_ne_opp_mid_left hPO'V)
          have hD2_int : D₂ ∈ triangleInterior B C D :=
            mem_triangleInterior_of_betw_boundary_interior hBC hBC' hD hV_bd hP
              (KlineOrder.axiomIII (KlineOrder.axiomV hPD2 hPO'V))
          exact ⟨D₂, hD2_int, by simpa [opp_opp] using betw_opp_left (KlineOrder.axiomIII hPD2)⟩
        · have h1 : Betw P₀ DV (opp O₁) := KlineOrder.axiomV hPDVV hPVO'
          exact ⟨DV, hDV_int, by simpa [opp_opp] using betw_opp_left (KlineOrder.axiomIII h1)⟩
    · obtain ⟨D₁, hOD1P⟩ := exists_betw_mid hOP hOP'
      have hUD1P : Betw U D₁ P₀ :=
        KlineOrder.axiomIII (KlineOrder.axiomV (KlineOrder.axiomIII hOD1P)
          (KlineOrder.axiomIII hUOP))
      have hD1_int : D₁ ∈ triangleInterior B C D :=
        mem_triangleInterior_of_betw_boundary_interior hBC hBC' hD hU_bd hP hUD1P
      have hOPDV : Betw O₁ P₀ DV :=
        KlineOrder.axiomIII (betw_trans_right (KlineOrder.axiomIII hPDVV)
          (KlineOrder.axiomIII (betw_trans_right hUOP hUPV)))
      exact ⟨⟨D₁, hD1_int, hOD1P⟩, ⟨DV, hDV_int, hOPDV⟩⟩
  rw [mem_line_iff] at hO₁_KL
  rcases hO₁_KL with h | h | h | h | hOKL | hKOL | hKLO | hKO'L
  · exact hfrom hK_bd hL_bd hKPL (Or.inl h)
  · have hKPL' : Betw L P₀ K := KlineOrder.axiomIII hKPL
    have hOLP : Betw O₁ L P₀ := h ▸ betw_opp_left hKPL
    exact hfrom hL_bd hK_bd hKPL' (Or.inr (Or.inl hOLP))
  · exact hfrom hL_bd hK_bd (KlineOrder.axiomIII hKPL) (Or.inl h)
  · have hOKP : Betw O₁ K P₀ := h ▸ betw_opp_left (KlineOrder.axiomIII hKPL)
    exact hfrom hK_bd hL_bd hKPL (Or.inr (Or.inl hOKP))
  · exact hfrom hK_bd hL_bd hKPL (Or.inr (Or.inl (KlineOrder.axiomIII
      (betw_trans_right (KlineOrder.axiomIII hKPL) (KlineOrder.axiomIII hOKL)))))
  · rcases betw_or_betw_of_betw_betw_left hKOL hKPL hOP with hKOP | hKPO
    · exact hfrom hK_bd hL_bd hKPL (Or.inr (Or.inr hKOP))
    · exact hfrom hL_bd hK_bd (KlineOrder.axiomIII hKPL)
        (Or.inr (Or.inr (KlineOrder.axiomIII (betw_trans_right hKPO hKOL))))
  · exact hfrom hL_bd hK_bd (KlineOrder.axiomIII hKPL)
      (Or.inr (Or.inl (KlineOrder.axiomIII (betw_trans_right hKPL hKLO))))
  · rcases betw_or_betw_of_betw_betw_left hKO'L hKPL (fun h => hOP' h.symm) with hKO'P | hKPO'
    · have hOLP : Betw O₁ L P₀ := by
        have h1 : Betw (opp O₁) P₀ L := betw_trans_right hKO'P hKPL
        simpa [opp_opp] using betw_opp_left h1
      exact hfrom hL_bd hK_bd (KlineOrder.axiomIII hKPL) (Or.inr (Or.inl hOLP))
    · have hOKP : Betw O₁ K P₀ := by
        have h1 : Betw (opp O₁) P₀ K := KlineOrder.axiomIII hKPO'
        simpa [opp_opp] using betw_opp_left h1
      exact hfrom hK_bd hL_bd hKPL (Or.inr (Or.inl hOKP))

private theorem exists_surface_of_betw_MNO_BCD {A B C D M N O P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hM : M ∈ triangleInterior A B C ∨ M ∈ triangleInterior C D A ∨ M ∈ triangleInterior D A B)
    (hN : N ∈ triangleInterior B C D) (hMNO : Betw M N O)
    (hP : P₀ ∈ triangleInterior B C D) (hOP : O ≠ P₀) (hOP' : P₀ ≠ opp O) :
    ∃ Q ∈ tetrahedronSurface A B C D, Q ∈ line O P₀ ∧ Q ≠ P₀ ∧ Q ≠ opp P₀ := by
  have hBC : B ≠ C := fun h => hC (h ▸ right_mem_line A B)
  have hBC' : C ≠ opp B := fun h => hC (h ▸ opp_mem_line (right_mem_line A B))
  have hD_not_BC : D ∉ line B C := fun h => hD (line_BC_subset_plane hBC hBC' h)
  have hP_surf : P₀ ∈ tetrahedronSurface A B C D := Or.inr (Or.inl (Or.inl (Or.inr hP)))
  have hM_surf : M ∈ tetrahedronSurface A B C D := by
    rcases hM with h | h | h
    · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr h)
  have hN_surf : N ∈ tetrahedronSurface A B C D := Or.inr (Or.inl (Or.inl (Or.inr hN)))
  by_cases hP_MN : P₀ ∈ line M N
  · have hMN : M ≠ N := (betw_ne_left hMNO).symm
    have hMN' : N ≠ opp M := betw_ne_opp_mid_left hMNO
    have hO_MN : O ∈ line M N :=
      mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hMNO)))))))
    have hEq : line O P₀ = line M N := line_eq_of_mem_of_mem hMN hMN' hO_MN hP_MN hOP hOP'
    by_cases hMP : M ≠ P₀ ∧ M ≠ opp P₀
    · exact ⟨M, hM_surf, hEq.symm ▸ left_mem_line M N, hMP.1, hMP.2⟩
    · rw [not_and_or, not_not, not_not] at hMP
      refine ⟨N, hN_surf, hEq.symm ▸ right_mem_line M N, ?_, ?_⟩
      · rcases hMP with rfl | rfl
        · exact hMN.symm
        · exact fun h => hMN' (by simpa [opp_opp] using h)
      · rcases hMP with rfl | rfl
        · exact hMN'
        · exact fun h => hMN h.symm
  · have hNP : N ≠ P₀ := fun h => hP_MN (h ▸ right_mem_line M N)
    have hNP' : P₀ ≠ opp N := fun h => hP_MN (h ▸ opp_mem_line (right_mem_line M N))
    obtain ⟨_, ⟨D₂, hD2_int, hNPD2⟩⟩ :=
      exists_betw_interior_of_mem_plane hBC hBC' hD_not_BC hP (triangleInterior_subset_plane hN)
        hNP hNP'
    have hD2_not_MN : D₂ ∉ line M N := by
      intro hD2_MN
      have hMN : M ≠ N := (betw_ne_left hMNO).symm
      have hMN' : N ≠ opp M := betw_ne_opp_mid_left hMNO
      have hEq := line_eq_of_mem_of_mem hMN hMN' (right_mem_line M N) hD2_MN
        (betw_ne_of_left hNPD2).symm (betw_ne_opp_left hNPD2)
      exact hP_MN (hEq ▸ mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hNPD2)))))))
    have hD2M : D₂ ≠ M := fun h => hD2_not_MN (h ▸ left_mem_line M N)
    have hD2M' : M ≠ opp D₂ := fun h =>
      hD2_not_MN (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line M N))
    obtain ⟨F, hF⟩ := exists_betw_mid hD2M hD2M'
    obtain ⟨G, hOPG, hD2GM⟩ := KlinePasch.axiomVII hD2_not_MN hMNO hNPD2 ⟨F, hF⟩
    have hG_int : G ∈ tetrahedronInterior A B C D := by
      rcases hM with h | h | h
      · exact ⟨M, D₂, Or.inl ⟨h, hD2_int⟩, Or.inr hD2GM⟩
      · exact ⟨D₂, M, Or.inr (Or.inr (Or.inr (Or.inl ⟨hD2_int, h⟩))), Or.inl hD2GM⟩
      · exact ⟨D₂, M, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hD2_int, h⟩)))), Or.inl hD2GM⟩
    exact exists_surface_of_mem_tetrahedronInterior_line hAB hAB' hC hD hG_int hP_surf hOP hOP'
      (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hOPG))))))))
      (betw_ne_right hOPG) (fun h => betw_ne_opp_right hOPG (eq_opp_iff_opp_eq.mp h).symm)

private theorem exists_surface_of_betw_MNO_third_face {A B C D M N O P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hM : M ∈ triangleInterior A B C) (hN : N ∈ triangleInterior C D A)
    (hMNO : Betw M N O) (hP : P₀ ∈ triangleInterior B C D)
    (hOP : O ≠ P₀) (hOP' : P₀ ≠ opp O) :
    ∃ Q ∈ tetrahedronSurface A B C D, Q ∈ line O P₀ ∧ Q ≠ P₀ ∧ Q ≠ opp P₀ := by
  have hBC : B ≠ C := fun h => hC (h ▸ right_mem_line A B)
  have hBC' : C ≠ opp B := fun h => hC (h ▸ opp_mem_line (right_mem_line A B))
  have hD_not_BC : D ∉ line B C := fun h => hD (line_BC_subset_plane hBC hBC' h)
  have hAC : A ≠ C := fun h => hC (h ▸ left_mem_line A B)
  have hAC' : C ≠ opp A := fun h => hC (h ▸ opp_mem_line (left_mem_line A B))
  have hD_not_AC : D ∉ line A C := fun h =>
    hD (line_CA_subset_plane hAC.symm (fun h' => hAC' (eq_opp_iff_opp_eq.mp h').symm)
      (line_comm A C ▸ h))
  have hCD : C ≠ D := fun h => hD_not_BC (h ▸ right_mem_line B C)
  have hCD' : D ≠ opp C := fun h => hD_not_BC (h ▸ opp_mem_line (right_mem_line B C))
  have hP_surf : P₀ ∈ tetrahedronSurface A B C D := Or.inr (Or.inl (Or.inl (Or.inr hP)))
  by_cases hP_MN : P₀ ∈ line M N
  · have hMN : M ≠ N := (betw_ne_left hMNO).symm
    have hMN' : N ≠ opp M := betw_ne_opp_mid_left hMNO
    have hO_MN : O ∈ line M N :=
      mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hMNO)))))))
    have hEq : line O P₀ = line M N := line_eq_of_mem_of_mem hMN hMN' hO_MN hP_MN hOP hOP'
    by_cases hMP : M ≠ P₀ ∧ M ≠ opp P₀
    · exact ⟨M, Or.inr (Or.inl (Or.inl (Or.inl hM))), hEq.symm ▸ left_mem_line M N, hMP.1, hMP.2⟩
    · rw [not_and_or, not_not, not_not] at hMP
      refine ⟨N, Or.inr (Or.inl (Or.inr hN)), hEq.symm ▸ right_mem_line M N, ?_, ?_⟩
      · rcases hMP with rfl | rfl
        · exact hMN.symm
        · exact fun h => hMN' (by simpa [opp_opp] using h)
      · rcases hMP with rfl | rfl
        · exact hMN'
        · exact fun h => hMN h.symm
  · obtain ⟨M₁, hAMM₁, hBM₁C⟩ := exists_betw_of_mem_triangleInterior hAB hAB' hC hM
    obtain ⟨N₁, hANN₁, hCN₁D⟩ := exists_betw_of_mem_triangleInterior hAC hAC' hD_not_AC
      ((triangleInterior_perm'' A C D).symm ▸ hN)
    have hN₁_not_AM₁ : N₁ ∉ line A M₁ := by
      intro hN₁_AM₁
      have hAM₁ : A ≠ M₁ := (betw_ne_of_left hAMM₁).symm
      have hAM₁' : M₁ ≠ opp A := betw_ne_opp_left hAMM₁
      have hM₁_ABC : M₁ ∈ plane A B C := line_BC_subset_plane hBC hBC'
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBM₁C)))))))
      have hN₁_ABC : N₁ ∈ plane A B C := line_subset_plane hAB hAB' hC
        (line_AB_subset_plane hAB hAB' (left_mem_line A B)) hM₁_ABC hAM₁ hAM₁' hN₁_AM₁
      exact hD (line_subset_plane hAB hAB' hC
        (line_BC_subset_plane hBC hBC' (right_mem_line B C)) hN₁_ABC
        (betw_ne_left hCN₁D).symm (betw_ne_opp_mid_left hCN₁D)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hCN₁D)))))))))
    obtain ⟨O₁, hM₁N₁O₁, hMNO₁⟩ := pasch_outer hN₁_not_AM₁ hAMM₁ hANN₁
    have hO₁_BCD : O₁ ∈ plane B C D := line_subset_plane hBC hBC' hD_not_BC
      (line_AB_subset_plane hBC hBC'
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBM₁C))))))))
      (line_BC_subset_plane hCD hCD'
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hCN₁D))))))))
      (betw_ne_left hM₁N₁O₁).symm (betw_ne_opp_mid_left hM₁N₁O₁)
      (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hM₁N₁O₁))))))))
    have hO₁_MN : O₁ ∈ line M N :=
      mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hMNO₁)))))))
    have hO₁P : O₁ ≠ P₀ := fun h => hP_MN (h ▸ hO₁_MN)
    have hO₁P' : P₀ ≠ opp O₁ := fun h => hP_MN (h ▸ opp_mem_line hO₁_MN)
    by_cases hOO₁ : O = O₁
    · subst hOO₁
      obtain ⟨Q, hQ_bd, _, _, hQ_OP, _, hQPR⟩ :=
        exists_betw_triangleBoundary_of_mem_triangleInterior hBC hBC' hD_not_BC hP hO₁_BCD hOP.symm
          (fun h => hOP' (eq_opp_iff_opp_eq.mp h).symm)
      exact ⟨Q, triangleBoundary_subset_surface_BCD A B C D hQ_bd, line_comm P₀ O ▸ hQ_OP,
        (betw_ne_left hQPR).symm, fun h => betw_ne_opp_mid_left hQPR (eq_opp_iff_opp_eq.mp h).symm⟩
    · obtain ⟨⟨D₁, hD1_int, hO1D1P⟩, ⟨D₂, hD2_int, hO1PD2⟩⟩ :=
        exists_betw_interior_of_mem_plane hBC hBC' hD_not_BC hP hO₁_BCD hO₁P hO₁P'
      have hN_not_O1P : N ∉ line O₁ P₀ := by
        intro hN_O1P
        have hMN : M ≠ N := (betw_ne_left hMNO).symm
        have hMN' : N ≠ opp M := betw_ne_opp_mid_left hMNO
        have hEq1 := line_eq_of_mem_of_mem hMN hMN' hO₁_MN (right_mem_line M N)
          (betw_ne_right hMNO₁) (fun h => betw_ne_opp_right hMNO₁ (eq_opp_iff_opp_eq.mp h).symm)
        have hEq2 := line_eq_of_mem_of_mem hO₁P hO₁P' (left_mem_line O₁ P₀) hN_O1P
          (betw_ne_right hMNO₁) (fun h => betw_ne_opp_right hMNO₁ (eq_opp_iff_opp_eq.mp h).symm)
        exact hP_MN (hEq1 ▸ hEq2.symm ▸ right_mem_line O₁ P₀)
      rcases betw_or_betw_of_betw_betw_right hMNO hMNO₁ (Ne.symm hOO₁) with hNOO1 | hNO1O
      · have hO1D1_eq : line O₁ D₁ = line O₁ P₀ := line_eq_of_mem_of_mem hO₁P hO₁P'
          (left_mem_line O₁ P₀)
          (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hO1D1P)))))))
          (betw_ne_left hO1D1P).symm (betw_ne_opp_mid_left hO1D1P)
        obtain ⟨G, hOGP, hD1GN⟩ := pasch_inner (hO1D1_eq.symm ▸ hN_not_O1P) hO1D1P
          (KlineOrder.axiomIII hNOO1)
        have hG_int : G ∈ tetrahedronInterior A B C D :=
          ⟨D₁, N, Or.inr (Or.inr (Or.inr (Or.inl ⟨hD1_int, hN⟩))), Or.inl hD1GN⟩
        exact exists_surface_of_mem_tetrahedronInterior_line hAB hAB' hC hD hG_int hP_surf hOP hOP'
          (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hOGP)))))))
          (betw_ne_right hOGP).symm (betw_ne_opp_right hOGP)
      · have hD2_not_NO1 : D₂ ∉ line N O₁ := by
          intro hD2_NO1
          have hNO1 : N ≠ O₁ := (betw_ne_left hNO1O).symm
          have hNO1' : O₁ ≠ opp N := betw_ne_opp_mid_left hNO1O
          have hEq := line_eq_of_mem_of_mem hNO1 hNO1' (right_mem_line N O₁) hD2_NO1
            (betw_ne_of_left hO1PD2).symm (betw_ne_opp_left hO1PD2)
          have hEq2 := line_eq_of_mem_of_mem hO₁P hO₁P' (left_mem_line O₁ P₀)
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hO1PD2))))))))
            (betw_ne_of_left hO1PD2).symm (betw_ne_opp_left hO1PD2)
          exact hN_not_O1P (hEq2 ▸ hEq ▸ left_mem_line N O₁)
        have hD2N : D₂ ≠ N := fun h => hD2_not_NO1 (h ▸ left_mem_line N O₁)
        have hD2N' : N ≠ opp D₂ := fun h =>
          hD2_not_NO1 (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line N O₁))
        obtain ⟨F, hF⟩ := exists_betw_mid hD2N hD2N'
        obtain ⟨G, hOPG, hD2GN⟩ := KlinePasch.axiomVII hD2_not_NO1 hNO1O hO1PD2 ⟨F, hF⟩
        have hG_int : G ∈ tetrahedronInterior A B C D :=
          ⟨D₂, N, Or.inr (Or.inr (Or.inr (Or.inl ⟨hD2_int, hN⟩))), Or.inl hD2GN⟩
        exact exists_surface_of_mem_tetrahedronInterior_line hAB hAB' hC hD hG_int hP_surf hOP hOP'
          (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hOPG))))))))
          (betw_ne_right hOPG) (fun h => betw_ne_opp_right hOPG (eq_opp_iff_opp_eq.mp h).symm)

private theorem triangleBoundary_swap' (A B C : P) :
    triangleBoundary A B C = triangleBoundary B A C := by
  ext X
  simp only [triangleBoundary, triangleSides, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hseg : ∀ U V : P, X ∈ segment U V ↔ X ∈ segment V U :=
    fun _ _ => ⟨KlineOrder.axiomIII, KlineOrder.axiomIII⟩
  simp only [hseg B A, hseg A C, hseg C B]
  tauto

private theorem triangleInterior_swap'' (A B C : P) :
    triangleInterior A B C = triangleInterior B A C := by
  ext X
  simp only [triangleInterior, Set.mem_ofPred_eq]
  have hseg : ∀ U V : P, segment U V = segment V U := fun U V => by
    ext Y; exact ⟨KlineOrder.axiomIII, KlineOrder.axiomIII⟩
  constructor <;> rintro ⟨M, N, hMN, hX⟩
  · rcases hMN with ⟨hM, hN⟩ | ⟨hM, hN⟩ | ⟨hM, hN⟩
    · exact ⟨N, M, Or.inr (Or.inr ⟨hseg B C ▸ hN, hseg A B ▸ hM⟩), hX.symm⟩
    · exact ⟨N, M, Or.inr (Or.inl ⟨hseg C A ▸ hN, hseg B C ▸ hM⟩), hX.symm⟩
    · exact ⟨N, M, Or.inl ⟨hseg A B ▸ hN, hseg C A ▸ hM⟩, hX.symm⟩
  · rcases hMN with ⟨hM, hN⟩ | ⟨hM, hN⟩ | ⟨hM, hN⟩
    · exact ⟨N, M, Or.inr (Or.inr ⟨hseg A C ▸ hN, hseg B A ▸ hM⟩), hX.symm⟩
    · exact ⟨N, M, Or.inr (Or.inl ⟨hseg C B ▸ hN, hseg A C ▸ hM⟩), hX.symm⟩
    · exact ⟨N, M, Or.inl ⟨hseg B A ▸ hN, hseg C B ▸ hM⟩, hX.symm⟩

private theorem tetrahedronSurface_perm_ABCD (A B C D : P) :
    tetrahedronSurface A B C D = tetrahedronSurface B C D A := by
  ext X
  simp only [tetrahedronSurface, tetrahedronFaces, Set.mem_union]
  tauto

private theorem tetrahedronSurface_swap_CD (A B C D : P) :
    tetrahedronSurface A B C D = tetrahedronSurface A B D C := by
  ext X
  simp only [tetrahedronSurface, tetrahedronFaces, Set.mem_union]
  have hb1 : triangleBoundary B C D = triangleBoundary B D C := by
    rw [triangleBoundary_perm' B C D, triangleBoundary_swap' C D B,
      ← triangleBoundary_perm' B D C]
  have hb2 : triangleBoundary C D A = triangleBoundary D C A := triangleBoundary_swap' C D A
  have hb3 : triangleBoundary D A B = triangleBoundary A B D := by
    rw [triangleBoundary_perm' D A B]
  have hb4 : triangleBoundary A B C = triangleBoundary C A B := by
    rw [← triangleBoundary_perm' C A B]
  have hi1 : triangleInterior B C D = triangleInterior B D C := by
    rw [triangleInterior_perm'' B C D, triangleInterior_swap'' C D B,
      ← triangleInterior_perm'' B D C]
  have hi2 : triangleInterior C D A = triangleInterior D C A := triangleInterior_swap'' C D A
  have hi3 : triangleInterior D A B = triangleInterior A B D := triangleInterior_perm'' D A B
  have hi4 : triangleInterior A B C = triangleInterior C A B :=
    (triangleInterior_perm'' C A B).symm
  rw [hb1, hb2, hb3, hb4, hi1, hi2, hi3, hi4]
  tauto

private theorem tetrahedronSurface_perm_BCD (A B C D : P) :
    tetrahedronSurface A B C D = tetrahedronSurface A C D B := by
  ext X
  simp only [tetrahedronSurface, tetrahedronFaces, Set.mem_union]
  have hb1 : triangleBoundary B C D = triangleBoundary C D B := triangleBoundary_perm' B C D
  have hb2 : triangleBoundary C D A = triangleBoundary A C D := by
    rw [← triangleBoundary_perm' A C D]
  have hb3 : triangleBoundary D A B = triangleBoundary D B A := by
    rw [triangleBoundary_perm' D A B, triangleBoundary_swap' A B D,
      ← triangleBoundary_perm' D B A]
  have hb4 : triangleBoundary A B C = triangleBoundary B A C := triangleBoundary_swap' A B C
  have hi1 : triangleInterior B C D = triangleInterior C D B := triangleInterior_perm'' B C D
  have hi2 : triangleInterior C D A = triangleInterior A C D :=
    (triangleInterior_perm'' A C D).symm
  have hi3 : triangleInterior D A B = triangleInterior D B A := by
    rw [triangleInterior_perm'' D A B, triangleInterior_swap'' A B D,
      ← triangleInterior_perm'' D B A]
  have hi4 : triangleInterior A B C = triangleInterior B A C := triangleInterior_swap'' A B C
  -- Match the four faces directly via `A C D`, `C D B`, `D B A`, `B A C`
  rw [hb1, hb2, hi1, hi2, triangleBoundary_perm' A B C, triangleBoundary_perm' B C A,
    triangleBoundary_perm' D A B, triangleInterior_perm'' A B C, triangleInterior_perm'' B C A,
    triangleInterior_perm'' D A B]
  have h1 : triangleBoundary C A B = triangleBoundary B A C := by
    rw [triangleBoundary_perm' C A B, triangleBoundary_swap' A B C,
     triangleBoundary_perm' B A C]
  have h2 : triangleBoundary A B D = triangleBoundary D B A := by
    rw [← triangleBoundary_perm' D A B, hb3]
  have h3 : triangleInterior C A B = triangleInterior B A C := by
    rw [triangleInterior_perm'' C A B, triangleInterior_swap'' A B C,
      triangleInterior_perm'' B A C]
  have h4 : triangleInterior A B D = triangleInterior D B A := by
    rw [← triangleInterior_perm'' D A B, hi3]
  rw [h1, h2, h3, h4]
  have h5 : triangleBoundary B A C = triangleBoundary B C A := by
    rw [triangleBoundary_perm' B A C, triangleBoundary_swap' A C B,
      ← triangleBoundary_perm' B C A]
  have h6 : triangleBoundary D B A = triangleBoundary D A B := by
    rw [← hb3]
  have h7 : triangleInterior B A C = triangleInterior B C A := by
    rw [triangleInterior_perm'' B A C, triangleInterior_swap'' A C B,
      ← triangleInterior_perm'' B C A]
  have h8 : triangleInterior D B A = triangleInterior D A B := by
    rw [← hi3]
  rw [h5, h6, h7, h8, triangleBoundary_perm' B C A, triangleInterior_perm'' B C A]
  -- Wait: `A C D B` has faces `A C D`, `C D B`, `D B A`, `B A C`!
  -- Actually `B A C` is NOT `B C A`, wait: `triangleBoundary_swap'` says `B A C = A B C`!
  tauto

private theorem tetrahedron_perm_ABCD {A B C D : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C) :
    B ≠ C ∧ C ≠ opp B ∧ D ∉ line B C ∧ A ∉ plane B C D := by
  have hBC : B ≠ C := fun h => hC (h ▸ right_mem_line A B)
  have hBC' : C ≠ opp B := fun h => hC (h ▸ opp_mem_line (right_mem_line A B))
  have hD_not_BC : D ∉ line B C := fun h => hD (line_BC_subset_plane hBC hBC' h)
  have hA_not_BCD : A ∉ plane B C D := by
    intro hA
    have hEq := plane_eq_of_nonCollinear hBC hBC' hD_not_BC hAB hAB' hC hA
      (line_AB_subset_plane hBC hBC' (left_mem_line B C))
      (line_AB_subset_plane hBC hBC' (right_mem_line B C))
    have hCD : C ≠ D := fun h => hD_not_BC (h ▸ right_mem_line B C)
    have hCD' : D ≠ opp C := fun h => hD_not_BC (h ▸ opp_mem_line (right_mem_line B C))
    exact hD (hEq ▸ line_BC_subset_plane hCD hCD' (right_mem_line C D))
  exact ⟨hBC, hBC', hD_not_BC, hA_not_BCD⟩

private theorem tetrahedron_swap_CD {A B C D : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C) :
    D ∉ line A B ∧ C ∉ plane A B D := by
  have hD_not_AB : D ∉ line A B := fun h => hD (line_AB_subset_plane hAB hAB' h)
  have hC_not_ABD : C ∉ plane A B D := by
    intro hC'
    have hEq := plane_eq_of_nonCollinear hAB hAB' hD_not_AB hAB hAB' hC
      (line_AB_subset_plane hAB hAB' (left_mem_line A B))
      (line_AB_subset_plane hAB hAB' (right_mem_line A B)) hC'
    have hBD : B ≠ D := fun h => hD_not_AB (h ▸ right_mem_line A B)
    have hBD' : D ≠ opp B := fun h => hD_not_AB (h ▸ opp_mem_line (right_mem_line A B))
    exact hD (hEq ▸ line_BC_subset_plane hBD hBD' (right_mem_line B D))
  exact ⟨hD_not_AB, hC_not_ABD⟩

private theorem tetrahedron_perm_BCD {A B C D : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C) :
    A ≠ C ∧ C ≠ opp A ∧ D ∉ line A C ∧ B ∉ plane A C D := by
  have hAC : A ≠ C := fun h => hC (h ▸ left_mem_line A B)
  have hAC' : C ≠ opp A := fun h => hC (h ▸ opp_mem_line (left_mem_line A B))
  have hD_not_AC : D ∉ line A C := fun h =>
    hD (line_CA_subset_plane hAC.symm (fun h' => hAC' (eq_opp_iff_opp_eq.mp h').symm)
      (line_comm A C ▸ h))
  have hB_not_ACD : B ∉ plane A C D := by
    intro hB
    have hEq := plane_eq_of_nonCollinear hAC hAC' hD_not_AC hAB hAB' hC
      (line_AB_subset_plane hAC hAC' (left_mem_line A C)) hB
      (line_AB_subset_plane hAC hAC' (right_mem_line A C))
    have hCD : C ≠ D := fun h => hD_not_AC (h ▸ right_mem_line A C)
    have hCD' : D ≠ opp C := fun h => hD_not_AC (h ▸ opp_mem_line (right_mem_line A C))
    exact hD (hEq ▸ line_BC_subset_plane hCD hCD' (right_mem_line C D))
  exact ⟨hAC, hAC', hD_not_AC, hB_not_ACD⟩

private theorem exists_surface_of_betw_faces_BCD {A B C D M N O P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hM : M ∈ tetrahedronFaces A B C D) (hN : N ∈ tetrahedronFaces A B C D)
    (hdiff : ¬ (M ∈ triangleInterior A B C ∧ N ∈ triangleInterior A B C) ∧
             ¬ (M ∈ triangleInterior B C D ∧ N ∈ triangleInterior B C D) ∧
             ¬ (M ∈ triangleInterior C D A ∧ N ∈ triangleInterior C D A) ∧
             ¬ (M ∈ triangleInterior D A B ∧ N ∈ triangleInterior D A B))
    (hMNO : Betw M N O) (hP : P₀ ∈ triangleInterior B C D)
    (hOP : O ≠ P₀) (hOP' : P₀ ≠ opp O) :
    ∃ Q ∈ tetrahedronSurface A B C D, Q ∈ line O P₀ ∧ Q ≠ P₀ ∧ Q ≠ opp P₀ := by
  rcases hN with ((hN_ABC | hN_BCD) | hN_CDA) | hN_DAB
  · rcases hM with ((hM_ABC | hM_BCD) | hM_CDA) | hM_DAB
    · exact (hdiff.1 ⟨hM_ABC, hN_ABC⟩).elim
    · have hNMO' : Betw N M (opp O) :=
        KlineOrder.axiomIII (betw_opp_left (KlineOrder.axiomIII hMNO))
      obtain ⟨Q, hQ_s, hQ_l, hQP, hQP'⟩ := exists_surface_of_betw_MNO_BCD hAB hAB' hC hD
        (Or.inl hN_ABC) hM_BCD hNMO' hP (fun h => hOP' h.symm)
        (by simpa [opp_opp] using hOP.symm)
      exact ⟨Q, hQ_s, line_opp_left O P₀ ▸ hQ_l, hQP, hQP'⟩
    · obtain ⟨hD_AB, hC_ABD⟩ := tetrahedron_swap_CD hAB hAB' hC hD
      obtain ⟨hAD, hAD', hC_AD, hB_ADC⟩ := tetrahedron_perm_BCD hAB hAB' hD_AB hC_ABD
      have hM' : M ∈ triangleInterior A D C :=
        (triangleInterior_perm'' A D C).symm ▸ triangleInterior_swap'' C D A ▸ hM_CDA
      have hN' : N ∈ triangleInterior C B A :=
        triangleInterior_swap'' B C A ▸ triangleInterior_perm'' A B C ▸ hN_ABC
      have hP' : P₀ ∈ triangleInterior D C B :=
        triangleInterior_swap'' C D B ▸ triangleInterior_perm'' B C D ▸ hP
      -- Use `A D C B`: swap C↔D then perm B,D,C → D,C,B
      obtain ⟨Q, hQ_s, hQ_l, hQP, hQP'⟩ := exists_surface_of_betw_MNO_third_face hAD hAD' hC_AD
        hB_ADC hM' hN' hMNO hP' hOP hOP'
      have hsurf : tetrahedronSurface A D C B = tetrahedronSurface A B C D := by
        rw [← tetrahedronSurface_perm_BCD A B D C, ← tetrahedronSurface_swap_CD A B C D]
      exact ⟨Q, hsurf ▸ hQ_s, hQ_l, hQP, hQP'⟩
    · obtain ⟨hAC, hAC', hD_AC, hB_ACD⟩ := tetrahedron_perm_BCD hAB hAB' hC hD
      obtain ⟨hAD, hAD', hB_AD, hC_ADB⟩ := tetrahedron_perm_BCD hAC hAC' hD_AC hB_ACD
      have hM' : M ∈ triangleInterior A D B := triangleInterior_swap'' D A B ▸ hM_DAB
      have hN' : N ∈ triangleInterior B C A := triangleInterior_perm'' A B C ▸ hN_ABC
      have hP' : P₀ ∈ triangleInterior D B C :=
        triangleInterior_perm'' C D B ▸ triangleInterior_perm'' B C D ▸ hP
      obtain ⟨Q, hQ_s, hQ_l, hQP, hQP'⟩ := exists_surface_of_betw_MNO_third_face hAD hAD' hB_AD
        hC_ADB hM' hN' hMNO hP' hOP hOP'
      have hsurf : tetrahedronSurface A D B C = tetrahedronSurface A B C D := by
        rw [← tetrahedronSurface_perm_BCD A C D B, ← tetrahedronSurface_perm_BCD A B C D]
      exact ⟨Q, hsurf ▸ hQ_s, hQ_l, hQP, hQP'⟩
  · have hM' : M ∈ triangleInterior A B C ∨ M ∈ triangleInterior C D A ∨
        M ∈ triangleInterior D A B := by
      rcases hM with ((h | h) | h) | h
      · exact Or.inl h
      · exact (hdiff.2.1 ⟨h, hN_BCD⟩).elim
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    exact exists_surface_of_betw_MNO_BCD hAB hAB' hC hD hM' hN_BCD hMNO hP hOP hOP'
  · rcases hM with ((hM_ABC | hM_BCD) | hM_CDA) | hM_DAB
    · exact exists_surface_of_betw_MNO_third_face hAB hAB' hC hD hM_ABC hN_CDA hMNO hP hOP hOP'
    · have hNMO' : Betw N M (opp O) :=
        KlineOrder.axiomIII (betw_opp_left (KlineOrder.axiomIII hMNO))
      obtain ⟨Q, hQ_s, hQ_l, hQP, hQP'⟩ := exists_surface_of_betw_MNO_BCD hAB hAB' hC hD
        (Or.inr (Or.inl hN_CDA)) hM_BCD hNMO' hP (fun h => hOP' h.symm)
        (by simpa [opp_opp] using hOP.symm)
      exact ⟨Q, hQ_s, line_opp_left O P₀ ▸ hQ_l, hQP, hQP'⟩
    · exact (hdiff.2.2.1 ⟨hM_CDA, hN_CDA⟩).elim
    · obtain ⟨hD_AB, hC_ABD⟩ := tetrahedron_swap_CD hAB hAB' hC hD
      have hM' : M ∈ triangleInterior A B D := triangleInterior_perm'' D A B ▸ hM_DAB
      have hN' : N ∈ triangleInterior D C A := triangleInterior_swap'' C D A ▸ hN_CDA
      have hP' : P₀ ∈ triangleInterior B D C := by
        rw [triangleInterior_perm'' B C D, triangleInterior_swap'' C D B,
          ← triangleInterior_perm'' B D C] at hP
        exact hP
      obtain ⟨Q, hQ_s, hQ_l, hQP, hQP'⟩ := exists_surface_of_betw_MNO_third_face hAB hAB' hD_AB
        hC_ABD hM' hN' hMNO hP' hOP hOP'
      exact ⟨Q, tetrahedronSurface_swap_CD A B C D ▸ hQ_s, hQ_l, hQP, hQP'⟩
  · rcases hM with ((hM_ABC | hM_BCD) | hM_CDA) | hM_DAB
    · obtain ⟨hAC, hAC', hD_AC, hB_ACD⟩ := tetrahedron_perm_BCD hAB hAB' hC hD
      obtain ⟨hB_AC, hD_ACB⟩ := tetrahedron_swap_CD hAC hAC' hD_AC hB_ACD
      have hM' : M ∈ triangleInterior A C B :=
        triangleInterior_swap'' C A B ▸ triangleInterior_perm'' B C A ▸
          triangleInterior_perm'' A B C ▸ hM_ABC
      have hN' : N ∈ triangleInterior B D A :=
        triangleInterior_perm'' A B D ▸ triangleInterior_perm'' D A B ▸ hN_DAB
      have hP' : P₀ ∈ triangleInterior C B D := triangleInterior_swap'' B C D ▸ hP
      obtain ⟨Q, hQ_s, hQ_l, hQP, hQP'⟩ := exists_surface_of_betw_MNO_third_face hAC hAC' hB_AC
        hD_ACB hM' hN' hMNO hP' hOP hOP'
      have hsurf : tetrahedronSurface A C B D = tetrahedronSurface A B C D := by
        rw [← tetrahedronSurface_swap_CD A C D B, ← tetrahedronSurface_perm_BCD A B C D]
      exact ⟨Q, hsurf ▸ hQ_s, hQ_l, hQP, hQP'⟩
    · have hNMO' : Betw N M (opp O) :=
        KlineOrder.axiomIII (betw_opp_left (KlineOrder.axiomIII hMNO))
      obtain ⟨Q, hQ_s, hQ_l, hQP, hQP'⟩ := exists_surface_of_betw_MNO_BCD hAB hAB' hC hD
        (Or.inr (Or.inr hN_DAB)) hM_BCD hNMO' hP (fun h => hOP' h.symm)
        (by simpa [opp_opp] using hOP.symm)
      exact ⟨Q, hQ_s, line_opp_left O P₀ ▸ hQ_l, hQP, hQP'⟩
    · obtain ⟨hAC, hAC', hD_AC, hB_ACD⟩ := tetrahedron_perm_BCD hAB hAB' hC hD
      have hM' : M ∈ triangleInterior A C D := (triangleInterior_perm'' A C D).symm ▸ hM_CDA
      have hN' : N ∈ triangleInterior D B A :=
        (triangleInterior_perm'' D B A).symm ▸ triangleInterior_swap'' A B D ▸
          triangleInterior_perm'' D A B ▸ hN_DAB
      have hP' : P₀ ∈ triangleInterior C D B := triangleInterior_perm'' B C D ▸ hP
      obtain ⟨Q, hQ_s, hQ_l, hQP, hQP'⟩ := exists_surface_of_betw_MNO_third_face hAC hAC' hD_AC
        hB_ACD hM' hN' hMNO hP' hOP hOP'
      exact ⟨Q, tetrahedronSurface_perm_BCD A B C D ▸ hQ_s, hQ_l, hQP, hQP'⟩
    · exact (hdiff.2.2.2 ⟨hM_DAB, hN_DAB⟩).elim

/-- Theorem 41: If `O` satisfies `Betw M N O` for two points `M, N` of different faces of
tetrahedron `ABCD`, and `P₀` is an interior point of a face of `ABCD` with `O ≠ P₀` and
`P₀ ≠ opp O`, then `line O P₀` meets `tetrahedronSurface A B C D` in a point `Q` with
`Q ≠ P₀` and `Q ≠ opp P₀`. -/
theorem exists_mem_tetrahedronSurface_of_betw_faces {A B C D M N O P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hM : M ∈ tetrahedronFaces A B C D) (hN : N ∈ tetrahedronFaces A B C D)
    (hdiff : ¬ (M ∈ triangleInterior A B C ∧ N ∈ triangleInterior A B C) ∧
             ¬ (M ∈ triangleInterior B C D ∧ N ∈ triangleInterior B C D) ∧
             ¬ (M ∈ triangleInterior C D A ∧ N ∈ triangleInterior C D A) ∧
             ¬ (M ∈ triangleInterior D A B ∧ N ∈ triangleInterior D A B))
    (hMNO : Betw M N O) (hP : P₀ ∈ tetrahedronFaces A B C D)
    (hOP : O ≠ P₀) (hOP' : P₀ ≠ opp O) :
    ∃ Q ∈ tetrahedronSurface A B C D, Q ∈ line O P₀ ∧ Q ≠ P₀ ∧ Q ≠ opp P₀ := by
  have hfaces_perm : ∀ U V W Z : P, tetrahedronFaces U V W Z = tetrahedronFaces V W Z U := by
    intro U V W Z; ext X; simp only [tetrahedronFaces, Set.mem_union]; tauto
  rcases hP with ((hP_ABC | hP_BCD) | hP_CDA) | hP_DAB
  · obtain ⟨hBC, hBC', hD_BC, hA_BCD⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
    obtain ⟨hCD, hCD', hA_CD, hB_CDA⟩ := tetrahedron_perm_ABCD hBC hBC' hD_BC hA_BCD
    obtain ⟨hDA, hDA', hB_DA, hC_DAB⟩ := tetrahedron_perm_ABCD hCD hCD' hA_CD hB_CDA
    have hM' : M ∈ tetrahedronFaces D A B C := by
      rwa [hfaces_perm A B C D, hfaces_perm B C D A, hfaces_perm C D A B] at hM
    have hN' : N ∈ tetrahedronFaces D A B C := by
      rwa [hfaces_perm A B C D, hfaces_perm B C D A, hfaces_perm C D A B] at hN
    obtain ⟨Q, hQ_s, hQ_l, hQP, hQP'⟩ := exists_surface_of_betw_faces_BCD hDA hDA' hB_DA hC_DAB
      hM' hN' ⟨hdiff.2.2.2, hdiff.1, hdiff.2.1, hdiff.2.2.1⟩ hMNO hP_ABC hOP hOP'
    have hsurf : tetrahedronSurface A B C D = tetrahedronSurface D A B C := by
      rw [tetrahedronSurface_perm_ABCD A B C D, tetrahedronSurface_perm_ABCD B C D A,
        tetrahedronSurface_perm_ABCD C D A B]
    exact ⟨Q, hsurf.symm ▸ hQ_s, hQ_l, hQP, hQP'⟩
  · exact exists_surface_of_betw_faces_BCD hAB hAB' hC hD hM hN hdiff hMNO hP_BCD hOP hOP'
  · obtain ⟨hBC, hBC', hD_BC, hA_BCD⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
    have hM' : M ∈ tetrahedronFaces B C D A := by rwa [hfaces_perm A B C D] at hM
    have hN' : N ∈ tetrahedronFaces B C D A := by rwa [hfaces_perm A B C D] at hN
    obtain ⟨Q, hQ_s, hQ_l, hQP, hQP'⟩ := exists_surface_of_betw_faces_BCD hBC hBC' hD_BC hA_BCD
      hM' hN' ⟨hdiff.2.1, hdiff.2.2.1, hdiff.2.2.2, hdiff.1⟩ hMNO hP_CDA hOP hOP'
    exact ⟨Q, (tetrahedronSurface_perm_ABCD A B C D).symm ▸ hQ_s, hQ_l, hQP, hQP'⟩
  · obtain ⟨hBC, hBC', hD_BC, hA_BCD⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
    obtain ⟨hCD, hCD', hA_CD, hB_CDA⟩ := tetrahedron_perm_ABCD hBC hBC' hD_BC hA_BCD
    have hM' : M ∈ tetrahedronFaces C D A B := by
      rwa [hfaces_perm A B C D, hfaces_perm B C D A] at hM
    have hN' : N ∈ tetrahedronFaces C D A B := by
      rwa [hfaces_perm A B C D, hfaces_perm B C D A] at hN
    obtain ⟨Q, hQ_s, hQ_l, hQP, hQP'⟩ := exists_surface_of_betw_faces_BCD hCD hCD' hA_CD hB_CDA
      hM' hN' ⟨hdiff.2.2.1, hdiff.2.2.2, hdiff.1, hdiff.2.1⟩ hMNO hP_DAB hOP hOP'
    have hsurf : tetrahedronSurface A B C D = tetrahedronSurface C D A B := by
      rw [tetrahedronSurface_perm_ABCD A B C D, tetrahedronSurface_perm_ABCD B C D A]
    exact ⟨Q, hsurf.symm ▸ hQ_s, hQ_l, hQP, hQP'⟩

/-! ### Theorem 42: Line through two distinct non-opposite points of a space lies in that space -/

theorem opp_mem_space {A B C D O : P} (hO : O ∈ space A B C D) : opp O ∈ space A B C D := by
  rcases hO with ⟨M, N, hM, hN, hMN, hMN', hOline⟩
  exact ⟨M, N, hM, hN, hMN, hMN', opp_mem_line hOline⟩

private theorem space_perm_ABCD (A B C D : P) : space A B C D = space B C D A := by
  ext X
  have hf : tetrahedronFaces A B C D = tetrahedronFaces B C D A := by
    ext Y; simp only [tetrahedronFaces, Set.mem_union]; tauto
  simp only [space, Set.mem_ofPred_eq, hf]

private theorem space_swap_CD (A B C D : P) : space A B C D = space A B D C := by
  ext X
  have hf : tetrahedronFaces A B C D = tetrahedronFaces A B D C := by
    ext Y
    simp only [tetrahedronFaces, Set.mem_union]
    have hi1 : triangleInterior B C D = triangleInterior B D C := by
      rw [triangleInterior_perm'' B C D, triangleInterior_swap'' C D B,
        ← triangleInterior_perm'' B D C]
    have hi2 : triangleInterior C D A = triangleInterior D C A := triangleInterior_swap'' C D A
    have hi3 : triangleInterior D A B = triangleInterior A B D := triangleInterior_perm'' D A B
    have hi4 : triangleInterior A B C = triangleInterior C A B :=
      (triangleInterior_perm'' C A B).symm
    rw [hi1, hi2, hi3, hi4]
    tauto
  simp only [space, Set.mem_ofPred_eq, hf]

private theorem exists_mem_triangleInterior {A B C : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) :
    ∃ O : P, O ∈ triangleInterior A B C := by
  have hBC : B ≠ C := fun h => hC (h ▸ right_mem_line A B)
  have hBC' : C ≠ opp B := fun h => hC (h ▸ opp_mem_line (right_mem_line A B))
  obtain ⟨F, hBFC⟩ := exists_betw_mid hBC hBC'
  have hAF : A ≠ F := fun h => hC (by
    have hF_BC : F ∈ line B C :=
      mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBFC))))))
    have hEq := line_eq_of_mem_of_mem hBC hBC' (h ▸ hF_BC) (left_mem_line B C) hAB hAB'
    exact hEq ▸ right_mem_line B C)
  have hAF' : F ≠ opp A := fun h => hC (by
    have hF_BC : opp A ∈ line B C :=
      h ▸ mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBFC))))))
    have hA_BC : A ∈ line B C := by simpa [opp_opp] using opp_mem_line hF_BC
    have hEq := line_eq_of_mem_of_mem hBC hBC' hA_BC (left_mem_line B C) hAB hAB'
    exact hEq ▸ right_mem_line B C)
  obtain ⟨O, hAOF⟩ := exists_betw_mid hAF hAF'
  exact ⟨O, mem_triangleInterior_of_betw_betw hAB hAB' hC hAOF hBFC⟩

theorem plane_ABC_subset_space {A B C D : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) :
    plane A B C ⊆ space A B C D := by
  intro X hX
  obtain ⟨O, hO⟩ := exists_mem_triangleInterior hAB hAB' hC
  by_cases hXO : X = O ∨ X = opp O
  · obtain ⟨Q, _, R, _, _, _, hQOR⟩ := exists_betw_triangleBoundary_of_mem_triangleInterior
      hAB hAB' hC hO (line_AB_subset_plane hAB hAB' (left_mem_line A B))
      (fun h => by
        have hO_AB : O ∈ line A B := h ▸ left_mem_line A B
        obtain ⟨E, hAOE, hBEC⟩ := exists_betw_of_mem_triangleInterior hAB hAB' hC hO
        exact betw_ne_left hAOE h)
      (fun h => by
        obtain ⟨E, hAOE, _⟩ := exists_betw_of_mem_triangleInterior hAB hAB' hC hO
        exact betw_ne_opp_mid_left hAOE (eq_opp_iff_opp_eq.mp h).symm)
    obtain ⟨M, hQMO⟩ := exists_betw_mid (betw_ne_left hQOR).symm (betw_ne_opp_mid_left hQOR)
    have hM : M ∈ triangleInterior A B C := by
      have hQ_bd : Q ∈ triangleBoundary A B C := by assumption
      exact mem_triangleInterior_of_betw_boundary_interior hAB hAB' hC hQ_bd hO hQMO
    exact ⟨O, M, Or.inl (Or.inl (Or.inl hO)), Or.inl (Or.inl (Or.inl hM)),
      betw_ne_right hQMO, fun h => betw_ne_opp_right hQMO (eq_opp_iff_opp_eq.mp
        (isOpposite_iff_eq_opp.mp h)).symm,
      hXO.elim (fun h => h ▸ left_mem_line O M) (fun h => h ▸ opp_mem_line (left_mem_line O M))⟩
  · push Not at hXO
    obtain ⟨⟨M, hM, hXMO⟩, _⟩ := exists_betw_interior_of_mem_plane hAB hAB' hC hO hX hXO.1
      (fun h => hXO.2 (eq_opp_iff_opp_eq.mp h).symm)
    exact ⟨M, O, Or.inl (Or.inl (Or.inl hM)), Or.inl (Or.inl (Or.inl hO)),
      (betw_ne_right hXMO).symm, betw_not_isOpposite_right hXMO,
      mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hXMO)))))⟩

theorem plane_BCD_subset_space {A B C D : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C) :
    plane B C D ⊆ space A B C D := by
  obtain ⟨hBC, hBC', hD_BC, _⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
  rw [space_perm_ABCD]
  exact plane_ABC_subset_space hBC hBC' hD_BC

theorem plane_CDA_subset_space {A B C D : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C) :
    plane C D A ⊆ space A B C D := by
  obtain ⟨hBC, hBC', hD_BC, hA_BCD⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
  obtain ⟨hCD, hCD', hA_CD, _⟩ := tetrahedron_perm_ABCD hBC hBC' hD_BC hA_BCD
  rw [space_perm_ABCD, space_perm_ABCD]
  exact plane_ABC_subset_space hCD hCD' hA_CD

theorem plane_DAB_subset_space {A B C D : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C) :
    plane D A B ⊆ space A B C D := by
  obtain ⟨hBC, hBC', hD_BC, hA_BCD⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
  obtain ⟨hCD, hCD', hA_CD, hB_CDA⟩ := tetrahedron_perm_ABCD hBC hBC' hD_BC hA_BCD
  obtain ⟨hDA, hDA', hB_DA, _⟩ := tetrahedron_perm_ABCD hCD hCD' hA_CD hB_CDA
  rw [space_perm_ABCD, space_perm_ABCD, space_perm_ABCD]
  exact plane_ABC_subset_space hDA hDA' hB_DA

private theorem line_boundary_ABC_face_BCD_subset_space {A B C D Q P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hQ : Q ∈ triangleBoundary A B C) (hQ_not_BC : Q ∉ line B C)
    (hP : P₀ ∈ triangleInterior B C D) :
    line Q P₀ ⊆ space A B C D := by
  obtain ⟨hBC, hBC', hD_BC, hA_BCD⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
  have hQ_ABC : Q ∈ plane A B C := by
    rcases hQ with (rfl | rfl | rfl) | ((h | h) | h)
    · exact line_AB_subset_plane hAB hAB' (left_mem_line Q B)
    · exact line_AB_subset_plane hAB hAB' (right_mem_line A Q)
    · exact line_BC_subset_plane hBC hBC' (right_mem_line B Q)
    · exact line_AB_subset_plane hAB hAB'
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact line_BC_subset_plane hBC hBC'
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · have hCA : C ≠ A := (betw_ne_of_left h).symm
      have hCA' : A ≠ opp C := betw_ne_opp_left h
      exact line_CA_subset_plane hCA hCA'
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  have hQ_not_BCD : Q ∉ plane B C D := by
    intro hQ_BCD
    have hEq := plane_eq_of_nonCollinear hBC hBC' hD_BC hBC hBC' hQ_not_BC
      (line_AB_subset_plane hBC hBC' (left_mem_line B C))
      (line_AB_subset_plane hBC hBC' (right_mem_line B C)) hQ_BCD
    have hEq2 := plane_eq_of_nonCollinear hAB hAB' hC hBC hBC' hQ_not_BC
      (line_BC_subset_plane hBC hBC' (left_mem_line B C))
      (line_BC_subset_plane hBC hBC' (right_mem_line B C)) hQ_ABC
    exact hA_BCD (hEq ▸ hEq2.symm ▸ line_AB_subset_plane hAB hAB' (left_mem_line A B))
  obtain ⟨E, hBEC⟩ := exists_betw_mid hBC hBC'
  have hE_BCD : E ∈ plane B C D := line_AB_subset_plane hBC hBC'
    (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBEC)))))))
  have hQE : Q ≠ E := fun h => hQ_not_BCD (h ▸ hE_BCD)
  have hQE' : E ≠ opp Q := fun h => hQ_not_BCD (by
    have h1 : opp Q ∈ plane B C D := h ▸ hE_BCD
    simpa [opp_opp] using opp_mem_plane h1)
  have hK_int : ∀ K : P, Betw Q K E → K ∈ triangleInterior A B C := by
    intro K hQKE
    rcases hQ with (rfl | rfl | rfl) | ((h | h) | h)
    · exact mem_triangleInterior_of_betw_betw hAB hAB' hC hQKE hBEC
    · exact (hQ_not_BC (left_mem_line Q C)).elim
    · exact (hQ_not_BC (right_mem_line B Q)).elim
    · exact ⟨Q, E, Or.inl ⟨h, hBEC⟩, Or.inl hQKE⟩
    · exact (hQ_not_BC (mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))).elim
    · exact ⟨E, Q, Or.inr (Or.inl ⟨hBEC, h⟩), Or.inr hQKE⟩
  have hbetw_out : ∀ X : P, Betw Q P₀ X → X ∈ space A B C D := by
    intro X hQPX
    obtain ⟨K, hQKE⟩ := exists_betw_mid hQE hQE'
    have hE_not_QP : E ∉ line Q P₀ := by
      intro hEQP
      have hQP : Q ≠ P₀ := (betw_ne_left hQPX).symm
      have hQP' : P₀ ≠ opp Q := betw_ne_opp_mid_left hQPX
      have hEP : E ≠ P₀ := fun h => hD_BC (by
        have hP_BC : P₀ ∈ line B C := h ▸ mem_line_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBEC))))))
        obtain ⟨R, hBPR, hCRD⟩ := exists_betw_of_mem_triangleInterior hBC hBC' hD_BC hP
        have hPR : P₀ ≠ R := (betw_ne_right hBPR).symm
        have hPR' : R ≠ opp P₀ := betw_ne_opp_right hBPR
        have hEq := line_eq_of_mem_of_mem hBC hBC' (left_mem_line B C) hP_BC
          (betw_ne_left hBPR).symm (betw_ne_opp_mid_left hBPR)
        have hR_BC : R ∈ line B C := hEq ▸ mem_line_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBPR)))))))
        have hEq2 := line_eq_of_mem_of_mem hBC hBC' (right_mem_line B C) hR_BC
          (betw_ne_left hCRD).symm (betw_ne_opp_mid_left hCRD)
        exact hEq2 ▸ mem_line_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hCRD))))))))
      have hEP' : P₀ ≠ opp E := fun h => hD_BC (by
        have hP_BC : opp P₀ ∈ line B C := by
          have h1 : E ∈ line B C :=
            mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBEC))))))
          simpa [h, opp_opp] using h1
        have hP_BC' : P₀ ∈ line B C := by simpa [opp_opp] using opp_mem_line hP_BC
        obtain ⟨R, hBPR, hCRD⟩ := exists_betw_of_mem_triangleInterior hBC hBC' hD_BC hP
        have hEq := line_eq_of_mem_of_mem hBC hBC' (left_mem_line B C) hP_BC'
          (betw_ne_left hBPR).symm (betw_ne_opp_mid_left hBPR)
        have hR_BC : R ∈ line B C := hEq ▸ mem_line_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBPR)))))))
        have hEq2 := line_eq_of_mem_of_mem hBC hBC' (right_mem_line B C) hR_BC
          (betw_ne_left hCRD).symm (betw_ne_opp_mid_left hCRD)
        exact hEq2 ▸ mem_line_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hCRD))))))))
      have hEq := line_eq_of_mem_of_mem hQP hQP' hEQP (right_mem_line Q P₀) hEP hEP'
      exact hQ_not_BCD (line_subset_plane hBC hBC' hD_BC hE_BCD (triangleInterior_subset_plane hP)
        hEP hEP' (hEq ▸ left_mem_line Q P₀))
    obtain ⟨G, hKGX, hP₀GE⟩ := pasch_inner hE_not_QP hQPX hQKE
    have hG_int : G ∈ triangleInterior B C D :=
      mem_triangleInterior_of_betw_boundary_interior hBC hBC' hD_BC
        (Or.inr (Or.inl (Or.inl hBEC))) hP (KlineOrder.axiomIII hP₀GE)
    exact ⟨K, G, Or.inl (Or.inl (Or.inl (hK_int K hQKE))), Or.inl (Or.inl (Or.inr hG_int)),
      (betw_ne_left hKGX).symm,
      fun h => betw_ne_opp_mid_left hKGX (isOpposite_iff_eq_opp.mp h),
      mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hKGX)))))))⟩
  have hbetw_in : ∀ X : P, Betw Q X P₀ → X ∈ space A B C D := by
    intro X hQXP
    have hEP : E ≠ P₀ := fun h => hQ_not_BCD (by
      have hP_BC : P₀ ∈ line B C := h ▸ mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBEC))))))
      obtain ⟨R, hBPR, hCRD⟩ := exists_betw_of_mem_triangleInterior hBC hBC' hD_BC hP
      have hEq := line_eq_of_mem_of_mem hBC hBC' (left_mem_line B C) hP_BC
        (betw_ne_left hBPR).symm (betw_ne_opp_mid_left hBPR)
      have hR_BC : R ∈ line B C := hEq ▸ mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBPR)))))))
      have hEq2 := line_eq_of_mem_of_mem hBC hBC' (right_mem_line B C) hR_BC
        (betw_ne_left hCRD).symm (betw_ne_opp_mid_left hCRD)
      exact (hD_BC (hEq2 ▸ mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hCRD))))))))).elim)
    have hEP' : P₀ ≠ opp E := fun h => hQ_not_BCD (by
      have hP_BC : P₀ ∈ line B C := by
        have h1 : E ∈ line B C :=
          mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBEC))))))
        exact h ▸ opp_mem_line h1
      obtain ⟨R, hBPR, hCRD⟩ := exists_betw_of_mem_triangleInterior hBC hBC' hD_BC hP
      have hEq := line_eq_of_mem_of_mem hBC hBC' (left_mem_line B C) hP_BC
        (betw_ne_left hBPR).symm (betw_ne_opp_mid_left hBPR)
      have hR_BC : R ∈ line B C := hEq ▸ mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBPR)))))))
      have hEq2 := line_eq_of_mem_of_mem hBC hBC' (right_mem_line B C) hR_BC
        (betw_ne_left hCRD).symm (betw_ne_opp_mid_left hCRD)
      exact (hD_BC (hEq2 ▸ mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hCRD))))))))).elim)
    obtain ⟨_, ⟨N, hN_int, hEPN⟩⟩ :=
      exists_betw_interior_of_mem_plane hBC hBC' hD_BC hP hE_BCD hEP hEP'
    have hQ_not_EP : Q ∉ line E P₀ := fun h =>
      hQ_not_BCD (line_subset_plane hBC hBC' hD_BC hE_BCD (triangleInterior_subset_plane hP)
        hEP hEP' h)
    obtain ⟨F, hF⟩ := exists_betw_mid hQE hQE'
    obtain ⟨K, hNXK, hQKE⟩ := KlinePasch.axiomVII hQ_not_EP hEPN (KlineOrder.axiomIII hQXP) ⟨F, hF⟩
    exact ⟨N, K, Or.inl (Or.inl (Or.inr hN_int)), Or.inl (Or.inl (Or.inl (hK_int K hQKE))),
      (betw_ne_of_left hNXK).symm, betw_not_isOpposite_left hNXK,
      mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hNXK))))))⟩
  intro X hX
  rw [mem_line_iff] at hX
  rcases hX with rfl | rfl | rfl | rfl | hXQP | hQXP | hQPX | hQX'P
  · exact plane_ABC_subset_space hAB hAB' hC hQ_ABC
  · exact opp_mem_space (plane_ABC_subset_space hAB hAB' hC hQ_ABC)
  · exact plane_BCD_subset_space hAB hAB' hC hD (triangleInterior_subset_plane hP)
  · exact opp_mem_space (plane_BCD_subset_space hAB hAB' hC hD (triangleInterior_subset_plane hP))
  · have hQPX' : Betw Q P₀ (opp X) := KlineOrder.axiomIII (betw_opp_left hXQP)
    simpa [opp_opp] using opp_mem_space (hbetw_out (opp X) hQPX')
  · exact hbetw_in X hQXP
  · exact hbetw_out X hQPX
  · simpa [opp_opp] using opp_mem_space (hbetw_in (opp X) hQX'P)

private theorem line_surface_face_BCD_subset_space {A B C D Q P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hQ : Q ∈ tetrahedronSurface A B C D) (hP : P₀ ∈ triangleInterior B C D)
    (hQP : Q ≠ P₀) (hQP' : P₀ ≠ opp Q) : line Q P₀ ⊆ space A B C D := by
  obtain ⟨hBC, hBC', hD_BC, _⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
  by_cases hQ_BCD : Q ∈ plane B C D
  · exact (line_subset_plane hBC hBC' hD_BC hQ_BCD
    (triangleInterior_subset_plane hP) hQP hQP').trans
      (plane_BCD_subset_space hAB hAB' hC hD)
  · rcases hQ with ((((hABC | hBCD) | hCDA) | hDAB) | hfaces)
    · have hQ_not_BC : Q ∉ line B C := fun h => hQ_BCD (line_AB_subset_plane hBC hBC' h)
      exact line_boundary_ABC_face_BCD_subset_space hAB hAB' hC hD hABC hQ_not_BC hP
    · exact (hQ_BCD (by
        rcases hBCD with (rfl | rfl | rfl) | ((h | h) | h)
        · exact line_AB_subset_plane hBC hBC' (left_mem_line Q C)
        · exact line_AB_subset_plane hBC hBC' (right_mem_line B Q)
        · have hCD : C ≠ Q := fun h => hD_BC (h ▸ right_mem_line B C)
          have hCD' : Q ≠ opp C := fun h => hD_BC (h ▸ opp_mem_line (right_mem_line B C))
          exact line_BC_subset_plane hCD hCD' (right_mem_line C Q)
        · exact line_AB_subset_plane hBC hBC'
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact line_BC_subset_plane (betw_ne_of_left h).symm (betw_ne_opp_left h)
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact line_CA_subset_plane (betw_ne_of_left h).symm (betw_ne_opp_left h)
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))).elim
    · obtain ⟨hAC, hAC', hD_AC, hB_ACD⟩ := tetrahedron_perm_BCD hAB hAB' hC hD
      have hQ_ACD : Q ∈ triangleBoundary A C D := by
        rwa [← triangleBoundary_perm' A C D] at hCDA
      have hQ_not_CD : Q ∉ line C D := fun h => hQ_BCD (by
        have hCD : C ≠ D := fun h' => hD_BC (h' ▸ right_mem_line B C)
        have hCD' : D ≠ opp C := fun h' => hD_BC (h' ▸ opp_mem_line (right_mem_line B C))
        exact line_BC_subset_plane hCD hCD' h)
      have hP' : P₀ ∈ triangleInterior C D B := triangleInterior_perm'' B C D ▸ hP
      have hsub := line_boundary_ABC_face_BCD_subset_space hAC hAC' hD_AC hB_ACD hQ_ACD
        hQ_not_CD hP'
      have hsp : space A C D B = space A B C D := by
        ext X
        have hf : tetrahedronFaces A C D B = tetrahedronFaces A B C D := by
          ext Y
          simp only [tetrahedronFaces, Set.mem_union]
          have h1 : triangleInterior A C D = triangleInterior C D A := triangleInterior_perm'' A C D
          have h2 : triangleInterior C D B = triangleInterior B C D :=
            (triangleInterior_perm'' B C D).symm
          have h3 : triangleInterior D B A = triangleInterior D A B := by
            rw [triangleInterior_perm'' D B A, triangleInterior_swap'' B A D,
              ← triangleInterior_perm'' D A B]
          have h4 : triangleInterior B A C = triangleInterior A B C := triangleInterior_swap'' B A C
          rw [h1, h2, h3, h4]
          tauto
        simp only [space, Set.mem_ofPred_eq, hf]
      exact hsp ▸ hsub
    · obtain ⟨hD_AB, hC_ABD⟩ := tetrahedron_swap_CD hAB hAB' hC hD
      have hQ_ABD : Q ∈ triangleBoundary A B D := triangleBoundary_perm' D A B ▸ hDAB
      have hQ_not_BD : Q ∉ line B D := fun h => hQ_BCD (by
        have hBD : B ≠ D := fun h' => hD_BC (h' ▸ left_mem_line B C)
        have hBD' : D ≠ opp B := fun h' => hD_BC (h' ▸ opp_mem_line (left_mem_line B C))
        exact line_CA_subset_plane hBD.symm (fun h' => hBD' (eq_opp_iff_opp_eq.mp h').symm)
          (line_comm B D ▸ h))
      have hP' : P₀ ∈ triangleInterior B D C := by
        rw [triangleInterior_perm'' B C D, triangleInterior_swap'' C D B,
          ← triangleInterior_perm'' B D C] at hP
        exact hP
      exact space_swap_CD A B C D ▸
        line_boundary_ABC_face_BCD_subset_space hAB hAB' hD_AB hC_ABD hQ_ABD hQ_not_BD hP'
    · intro X hX
      exact ⟨Q, P₀, hfaces, Or.inl (Or.inl (Or.inr hP)), hQP,
        fun h => hQP' (isOpposite_iff_eq_opp.mp h), hX⟩

private theorem line_surface_face_subset_space {A B C D Q P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hQ : Q ∈ tetrahedronSurface A B C D) (hP : P₀ ∈ tetrahedronFaces A B C D)
    (hQP : Q ≠ P₀) (hQP' : P₀ ≠ opp Q) : line Q P₀ ⊆ space A B C D := by
  rcases hP with ((hP_ABC | hP_BCD) | hP_CDA) | hP_DAB
  · obtain ⟨hBC, hBC', hD_BC, hA_BCD⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
    obtain ⟨hCD, hCD', hA_CD, hB_CDA⟩ := tetrahedron_perm_ABCD hBC hBC' hD_BC hA_BCD
    obtain ⟨hDA, hDA', hB_DA, hC_DAB⟩ := tetrahedron_perm_ABCD hCD hCD' hA_CD hB_CDA
    have hQ' : Q ∈ tetrahedronSurface D A B C := by
      rwa [tetrahedronSurface_perm_ABCD A B C D, tetrahedronSurface_perm_ABCD B C D A,
        tetrahedronSurface_perm_ABCD C D A B] at hQ
    rw [space_perm_ABCD A B C D, space_perm_ABCD B C D A, space_perm_ABCD C D A B]
    exact line_surface_face_BCD_subset_space hDA hDA' hB_DA hC_DAB hQ' hP_ABC hQP hQP'
  · exact line_surface_face_BCD_subset_space hAB hAB' hC hD hQ hP_BCD hQP hQP'
  · obtain ⟨hBC, hBC', hD_BC, hA_BCD⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
    have hQ' : Q ∈ tetrahedronSurface B C D A := tetrahedronSurface_perm_ABCD A B C D ▸ hQ
    rw [space_perm_ABCD A B C D]
    exact line_surface_face_BCD_subset_space hBC hBC' hD_BC hA_BCD hQ' hP_CDA hQP hQP'
  · obtain ⟨hBC, hBC', hD_BC, hA_BCD⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
    obtain ⟨hCD, hCD', hA_CD, hB_CDA⟩ := tetrahedron_perm_ABCD hBC hBC' hD_BC hA_BCD
    have hQ' : Q ∈ tetrahedronSurface C D A B := by
      rwa [tetrahedronSurface_perm_ABCD A B C D, tetrahedronSurface_perm_ABCD B C D A] at hQ
    rw [space_perm_ABCD A B C D, space_perm_ABCD B C D A]
    exact line_surface_face_BCD_subset_space hCD hCD' hA_CD hB_CDA hQ' hP_DAB hQP hQP'

private theorem line_diff_faces_pt_face_subset_space {A B C D M N O P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hM : M ∈ tetrahedronFaces A B C D) (hN : N ∈ tetrahedronFaces A B C D)
    (hdiff : ¬ (M ∈ triangleInterior A B C ∧ N ∈ triangleInterior A B C) ∧
             ¬ (M ∈ triangleInterior B C D ∧ N ∈ triangleInterior B C D) ∧
             ¬ (M ∈ triangleInterior C D A ∧ N ∈ triangleInterior C D A) ∧
             ¬ (M ∈ triangleInterior D A B ∧ N ∈ triangleInterior D A B))
    (hO : O ∈ line M N) (hP : P₀ ∈ tetrahedronFaces A B C D)
    (hOP : O ≠ P₀) (hOP' : P₀ ≠ opp O) : line O P₀ ⊆ space A B C D := by
  have hmem_int : ∀ X : P, Betw M X N → X ∈ tetrahedronInterior A B C D := by
    intro X hMXN
    rcases hM with ((h1 | h1) | h1) | h1 <;> rcases hN with ((h2 | h2) | h2) | h2
    · exact (hdiff.1 ⟨h1, h2⟩).elim
    · exact ⟨M, N, Or.inl ⟨h1, h2⟩, Or.inl hMXN⟩
    · exact ⟨M, N, Or.inr (Or.inl ⟨h1, h2⟩), Or.inl hMXN⟩
    · exact ⟨M, N, Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)), Or.inl hMXN⟩
    · exact ⟨N, M, Or.inl ⟨h2, h1⟩, Or.inr hMXN⟩
    · exact (hdiff.2.1 ⟨h1, h2⟩).elim
    · exact ⟨M, N, Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))), Or.inl hMXN⟩
    · exact ⟨M, N, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))), Or.inl hMXN⟩
    · exact ⟨N, M, Or.inr (Or.inl ⟨h2, h1⟩), Or.inr hMXN⟩
    · exact ⟨N, M, Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))), Or.inr hMXN⟩
    · exact (hdiff.2.2.1 ⟨h1, h2⟩).elim
    · exact ⟨M, N, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))), Or.inl hMXN⟩
    · exact ⟨N, M, Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)), Or.inr hMXN⟩
    · exact ⟨N, M, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))), Or.inr hMXN⟩
    · exact ⟨N, M, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))), Or.inr hMXN⟩
    · exact (hdiff.2.2.2 ⟨h1, h2⟩).elim
  rw [mem_line_iff] at hO
  rcases hO with rfl | rfl | rfl | rfl | hOMN | hMON | hMNO | hMO'N
  · exact fun X hX => ⟨O, P₀, hM, hP, hOP, fun h => hOP' (isOpposite_iff_eq_opp.mp h), hX⟩
  · rw [← line_opp_left]
    exact fun X hX => ⟨M, P₀, hM, hP, fun h => hOP' (h.symm.trans (opp_opp M).symm),
      fun h => hOP (isOpposite_iff_eq_opp.mp h).symm, hX⟩
  · exact fun X hX => ⟨O, P₀, hN, hP, hOP, fun h => hOP' (isOpposite_iff_eq_opp.mp h), hX⟩
  · rw [← line_opp_left]
    exact fun X hX => ⟨N, P₀, hN, hP, fun h => hOP' (h.symm.trans (opp_opp N).symm),
      fun h => hOP (isOpposite_iff_eq_opp.mp h).symm, hX⟩
  · have hdiff' : ¬ (N ∈ triangleInterior A B C ∧ M ∈ triangleInterior A B C) ∧
        ¬ (N ∈ triangleInterior B C D ∧ M ∈ triangleInterior B C D) ∧
        ¬ (N ∈ triangleInterior C D A ∧ M ∈ triangleInterior C D A) ∧
        ¬ (N ∈ triangleInterior D A B ∧ M ∈ triangleInterior D A B) :=
      ⟨fun ⟨a, b⟩ => hdiff.1 ⟨b, a⟩, fun ⟨a, b⟩ => hdiff.2.1 ⟨b, a⟩,
       fun ⟨a, b⟩ => hdiff.2.2.1 ⟨b, a⟩, fun ⟨a, b⟩ => hdiff.2.2.2 ⟨b, a⟩⟩
    obtain ⟨Q, hQ_s, hQ_l, hQP, hQP'⟩ := exists_mem_tetrahedronSurface_of_betw_faces hAB hAB' hC hD
      hN hM hdiff' (KlineOrder.axiomIII hOMN) hP hOP hOP'
    have hEq := line_eq_of_mem_of_mem hOP hOP' hQ_l (right_mem_line O P₀) hQP
      (fun h => hQP' (eq_opp_iff_opp_eq.mp h).symm)
    exact hEq ▸ line_surface_face_subset_space hAB hAB' hC hD hQ_s hP hQP
      (fun h => hQP' (eq_opp_iff_opp_eq.mp h).symm)
  · obtain ⟨Q, hQ_s, hQ_l, hQP, hQP'⟩ := exists_surface_of_mem_tetrahedronInterior_line hAB hAB' hC
      hD (hmem_int O hMON) (Or.inr hP) hOP hOP' (left_mem_line O P₀) hOP hOP'
    have hEq := line_eq_of_mem_of_mem hOP hOP' hQ_l (right_mem_line O P₀) hQP
      (fun h => hQP' (eq_opp_iff_opp_eq.mp h).symm)
    exact hEq ▸ line_surface_face_subset_space hAB hAB' hC hD hQ_s hP hQP
      (fun h => hQP' (eq_opp_iff_opp_eq.mp h).symm)
  · obtain ⟨Q, hQ_s, hQ_l, hQP, hQP'⟩ := exists_mem_tetrahedronSurface_of_betw_faces hAB hAB' hC hD
      hM hN hdiff hMNO hP hOP hOP'
    have hEq := line_eq_of_mem_of_mem hOP hOP' hQ_l (right_mem_line O P₀) hQP
      (fun h => hQP' (eq_opp_iff_opp_eq.mp h).symm)
    exact hEq ▸ line_surface_face_subset_space hAB hAB' hC hD hQ_s hP hQP
      (fun h => hQP' (eq_opp_iff_opp_eq.mp h).symm)
  · obtain ⟨Q, hQ_s, hQ_l, hQP, hQP'⟩ := exists_surface_of_mem_tetrahedronInterior_line hAB hAB' hC
      hD (hmem_int (opp O) hMO'N) (Or.inr hP) hOP hOP' (opp_mem_line (left_mem_line O P₀))
      (fun h => hOP' h.symm) (by simpa [opp_opp] using hOP.symm)
    have hEq := line_eq_of_mem_of_mem hOP hOP' hQ_l (right_mem_line O P₀) hQP
      (fun h => hQP' (eq_opp_iff_opp_eq.mp h).symm)
    exact hEq ▸ line_surface_face_subset_space hAB hAB' hC hD hQ_s hP hQP
      (fun h => hQP' (eq_opp_iff_opp_eq.mp h).symm)

private theorem line_plane_BCD_face_subset_space {A B C D O P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hO : O ∈ plane B C D) (hP : P₀ ∈ tetrahedronFaces A B C D)
    (hOP : O ≠ P₀) (hOP' : P₀ ≠ opp O) : line O P₀ ⊆ space A B C D := by
  obtain ⟨hBC, hBC', hD_BC, _⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
  by_cases hP_BCD : P₀ ∈ plane B C D
  · exact (line_subset_plane hBC hBC' hD_BC hO hP_BCD hOP hOP').trans
      (plane_BCD_subset_space hAB hAB' hC hD)
  · obtain ⟨P₁, hP₁⟩ := exists_mem_triangleInterior hBC hBC' hD_BC
    by_cases hOP₁ : O = P₁ ∨ O = opp P₁
    · rcases hOP₁ with rfl | rfl
      · exact fun X hX => ⟨O, P₀, Or.inl (Or.inl (Or.inr hP₁)), hP, hOP,
          fun h => hOP' (isOpposite_iff_eq_opp.mp h), hX⟩
      · rw [← line_opp_left]
        exact fun X hX => ⟨P₁, P₀, Or.inl (Or.inl (Or.inr hP₁)), hP,
          fun h => hOP' (h.symm.trans (opp_opp P₁).symm),
          fun h => hOP (isOpposite_iff_eq_opp.mp h).symm, hX⟩
    · push Not at hOP₁
      obtain ⟨⟨P₂, hP₂, hOP2P1⟩, _⟩ := exists_betw_interior_of_mem_plane hBC hBC' hD_BC hP₁ hO
        hOP₁.1 (fun h => hOP₁.2 (eq_opp_iff_opp_eq.mp h).symm)
      have hP_not_OP1 : P₀ ∉ line O P₁ := fun h => hP_BCD (line_subset_plane hBC hBC' hD_BC hO
        (triangleInterior_subset_plane hP₁) hOP₁.1
        (fun h' => hOP₁.2 (eq_opp_iff_opp_eq.mp h').symm) h)
      intro X hX
      by_cases hXO : X = O
      · exact hXO ▸ plane_BCD_subset_space hAB hAB' hC hD hO
      by_cases hXO' : X = opp O
      · exact hXO' ▸ opp_mem_space (plane_BCD_subset_space hAB hAB' hC hD hO)
      by_cases hXP : X = P₀
      · exact hXP ▸ line_surface_face_subset_space hAB hAB' hC hD
          (Or.inr (Or.inl (Or.inl (Or.inr hP₁)))) hP
          (fun h => hP_BCD (h ▸ triangleInterior_subset_plane hP₁))
          (fun h => hP_BCD (h ▸ opp_mem_plane (triangleInterior_subset_plane hP₁)))
          (right_mem_line P₁ P₀)
      by_cases hXP' : X = opp P₀
      · exact hXP' ▸ opp_mem_space (line_surface_face_subset_space hAB hAB' hC hD
          (Or.inr (Or.inl (Or.inl (Or.inr hP₁)))) hP
          (fun h => hP_BCD (h ▸ triangleInterior_subset_plane hP₁))
          (fun h => hP_BCD (h ▸ opp_mem_plane (triangleInterior_subset_plane hP₁)))
          (right_mem_line P₁ P₀))
      have hOP1' : P₁ ≠ opp O := fun h => hOP₁.2 (eq_opp_iff_opp_eq.mp h).symm
      have hP2_OP1 : P₂ ∈ line O P₁ :=
        mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hOP2P1))))))
      have hP2_not_OP : P₂ ∉ line O P₀ := by
        intro hP2_OP
        have hEq := line_eq_of_mem_of_mem hOP hOP' (left_mem_line O P₀) hP2_OP
          (betw_ne_left hOP2P1).symm (betw_ne_opp_mid_left hOP2P1)
        have hEq2 := line_eq_of_mem_of_mem hOP₁.1 hOP1' (left_mem_line O P₁) hP2_OP1
          (betw_ne_left hOP2P1).symm (betw_ne_opp_mid_left hOP2P1)
        exact hP_not_OP1 (hEq2 ▸ hEq ▸ right_mem_line O P₀)
      have hP2X : P₂ ≠ X := fun h => hP2_not_OP (h ▸ hX)
      have hP2X' : X ≠ opp P₂ := fun h => hP2_not_OP (by
        have h1 : opp P₂ ∈ line O P₀ := h ▸ hX
        simpa [opp_opp] using opp_mem_line h1)
      have hPP1 : P₀ ≠ P₁ := fun h => hP_BCD (h ▸ triangleInterior_subset_plane hP₁)
      have hPP1' : P₁ ≠ opp P₀ := fun h => hP_BCD (by
        have h1 : opp P₀ ∈ plane B C D := h ▸ triangleInterior_subset_plane hP₁
        simpa [opp_opp] using opp_mem_plane h1)
      obtain ⟨Z, hZ_P2X, hZ_PP1, _, _⟩ := exists_inter_of_coplanar_lines hOP₁.1 hOP1' hP_not_OP1
        hP2X hP2X' hPP1 hPP1'
        (line_AB_subset_plane hOP₁.1 hOP1' hP2_OP1)
        (line_CA_subset_plane hOP.symm (fun h => hOP' (eq_opp_iff_opp_eq.mp h).symm)
          (line_comm O P₀ ▸ hX))
        (line_CA_subset_plane hOP.symm (fun h => hOP' (eq_opp_iff_opp_eq.mp h).symm)
          (left_mem_line P₀ O))
        (line_AB_subset_plane hOP₁.1 hOP1' (right_mem_line O P₁))
      have hZ_not_P2 : Z ≠ P₂ := by
        rintro rfl
        have hEq := line_eq_of_mem_of_mem hPP1 hPP1' hZ_PP1 (right_mem_line P₀ P₁)
          (betw_ne_right hOP2P1).symm (betw_ne_opp_right hOP2P1)
        have hEq2 := line_eq_of_mem_of_mem hOP₁.1 hOP1' hP2_OP1 (right_mem_line O P₁)
          (betw_ne_right hOP2P1).symm (betw_ne_opp_right hOP2P1)
        exact hP_not_OP1 (hEq2 ▸ hEq ▸ left_mem_line P₀ P₁)
      have hZ_not_P2' : P₂ ≠ opp Z := by
        intro h
        have hP2_PP1 : P₂ ∈ line P₀ P₁ := h ▸ opp_mem_line hZ_PP1
        have hEq := line_eq_of_mem_of_mem hPP1 hPP1' hP2_PP1 (right_mem_line P₀ P₁)
          (betw_ne_right hOP2P1).symm (betw_ne_opp_right hOP2P1)
        have hEq2 := line_eq_of_mem_of_mem hOP₁.1 hOP1' hP2_OP1 (right_mem_line O P₁)
          (betw_ne_right hOP2P1).symm (betw_ne_opp_right hOP2P1)
        exact hP_not_OP1 (hEq2 ▸ hEq ▸ left_mem_line P₀ P₁)
      have hdiff : ¬ (P₀ ∈ triangleInterior A B C ∧ P₁ ∈ triangleInterior A B C) ∧
          ¬ (P₀ ∈ triangleInterior B C D ∧ P₁ ∈ triangleInterior B C D) ∧
          ¬ (P₀ ∈ triangleInterior C D A ∧ P₁ ∈ triangleInterior C D A) ∧
          ¬ (P₀ ∈ triangleInterior D A B ∧ P₁ ∈ triangleInterior D A B) := by
        refine ⟨?_, fun ⟨h1, _⟩ => hP_BCD (triangleInterior_subset_plane h1), ?_, ?_⟩
        · intro ⟨_, h1⟩
          have hP1_ABC : P₁ ∈ plane A B C := triangleInterior_subset_plane h1
          have hP1_not_BC : P₁ ∉ line B C := by
            intro hP1_BC
            obtain ⟨R, hBPR, hCRD⟩ := exists_betw_of_mem_triangleInterior hBC hBC' hD_BC hP₁
            have hEq := line_eq_of_mem_of_mem hBC hBC' (left_mem_line B C) hP1_BC
              (betw_ne_left hBPR).symm (betw_ne_opp_mid_left hBPR)
            have hR_BC : R ∈ line B C := hEq ▸ mem_line_iff.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBPR)))))))
            have hEq2 := line_eq_of_mem_of_mem hBC hBC' (right_mem_line B C) hR_BC
              (betw_ne_left hCRD).symm (betw_ne_opp_mid_left hCRD)
            exact hD_BC (hEq2 ▸ mem_line_iff.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hCRD))))))))
          have hEq := plane_eq_of_nonCollinear hAB hAB' hC hBC hBC' hP1_not_BC
            (line_BC_subset_plane hBC hBC' (left_mem_line B C))
            (line_BC_subset_plane hBC hBC' (right_mem_line B C)) hP1_ABC
          have hEq2 := plane_eq_of_nonCollinear hBC hBC' hD_BC hBC hBC' hP1_not_BC
            (line_AB_subset_plane hBC hBC' (left_mem_line B C))
            (line_AB_subset_plane hBC hBC' (right_mem_line B C)) (triangleInterior_subset_plane hP₁)
          have hCD : C ≠ D := fun h => hD_BC (h ▸ right_mem_line B C)
          have hCD' : D ≠ opp C := fun h => hD_BC (h ▸ opp_mem_line (right_mem_line B C))
          exact hD (hEq ▸ hEq2.symm ▸ line_BC_subset_plane hCD hCD' (right_mem_line C D))
        · intro ⟨_, h1⟩
          have hP1_CDA : P₁ ∈ plane C D A := triangleInterior_subset_plane h1
          have hCD : C ≠ D := fun h => hD_BC (h ▸ right_mem_line B C)
          have hCD' : D ≠ opp C := fun h => hD_BC (h ▸ opp_mem_line (right_mem_line B C))
          have hB_not_CD : B ∉ line C D := not_mem_line_perm₁' hBC hBC' hD_BC
          have hP1_not_CD : P₁ ∉ line C D := by
            intro hP1_CD
            obtain ⟨R, hCPR, hDRB⟩ := exists_betw_of_mem_triangleInterior hCD hCD' hB_not_CD
              (triangleInterior_perm'' B C D ▸ hP₁)
            have hEq := line_eq_of_mem_of_mem hCD hCD' (left_mem_line C D) hP1_CD
              (betw_ne_left hCPR).symm (betw_ne_opp_mid_left hCPR)
            have hR_CD : R ∈ line C D := hEq ▸ mem_line_iff.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hCPR)))))))
            have hEq2 := line_eq_of_mem_of_mem hCD hCD' (right_mem_line C D) hR_CD
              (betw_ne_left hDRB).symm (betw_ne_opp_mid_left hDRB)
            exact hB_not_CD (hEq2 ▸ mem_line_iff.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hDRB))))))))
          obtain ⟨_, _, _, hA_not_BCD⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
          have hA_CD : A ∉ line C D := fun h => hA_not_BCD (line_BC_subset_plane hCD hCD' h)
          have hEq := plane_eq_of_nonCollinear hCD hCD' hA_CD hCD hCD' hP1_not_CD
            (line_AB_subset_plane hCD hCD' (left_mem_line C D))
            (line_AB_subset_plane hCD hCD' (right_mem_line C D)) hP1_CDA
          have hEq2 := plane_eq_of_nonCollinear hBC hBC' hD_BC hCD hCD' hP1_not_CD
            (line_AB_subset_plane hBC hBC' (right_mem_line B C))
            (line_BC_subset_plane hCD hCD' (right_mem_line C D)) (triangleInterior_subset_plane hP₁)
          have hAC : A ≠ C := fun h => hA_CD (h ▸ left_mem_line C D)
          have hAC' : C ≠ opp A := fun h =>
            hA_CD (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line C D))
          exact hA_not_BCD (hEq2 ▸ hEq.symm ▸ line_CA_subset_plane hAC hAC' (left_mem_line A C))
        · intro ⟨_, h1⟩
          have hP1_DAB : P₁ ∈ plane D A B := triangleInterior_subset_plane h1
          have hDB : D ≠ B := fun h => hD_BC (h ▸ left_mem_line B C)
          have hDB' : B ≠ opp D := fun h =>
            hD_BC (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line B C))
          have hCD : C ≠ D := fun h => hD_BC (h ▸ right_mem_line B C)
          have hCD' : D ≠ opp C := fun h => hD_BC (h ▸ opp_mem_line (right_mem_line B C))
          have hC_not_DB : C ∉ line D B :=
            not_mem_line_perm₁' hCD hCD' (not_mem_line_perm₁' hBC hBC' hD_BC)
          have hP1_not_DB : P₁ ∉ line D B := by
            intro hP1_DB
            obtain ⟨R, hDPR, hBRC⟩ := exists_betw_of_mem_triangleInterior hDB hDB' hC_not_DB
              (triangleInterior_perm'' C D B ▸ triangleInterior_perm'' B C D ▸ hP₁)
            have hEq := line_eq_of_mem_of_mem hDB hDB' (left_mem_line D B) hP1_DB
              (betw_ne_left hDPR).symm (betw_ne_opp_mid_left hDPR)
            have hR_DB : R ∈ line D B := hEq ▸ mem_line_iff.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hDPR)))))))
            have hEq2 := line_eq_of_mem_of_mem hDB hDB' (right_mem_line D B) hR_DB
              (betw_ne_left hBRC).symm (betw_ne_opp_mid_left hBRC)
            exact hC_not_DB (hEq2 ▸ mem_line_iff.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBRC))))))))
          obtain ⟨_, _, _, hA_not_BCD⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
          have hA_not_DB : A ∉ line D B := fun h => hA_not_BCD (line_CA_subset_plane hDB hDB' h)
          have hP1_DBA : P₁ ∈ plane D B A :=
            plane_swap B D A ▸ plane_perm A B D ▸ plane_perm D A B ▸ hP1_DAB
          have hEq := plane_eq_of_nonCollinear hDB hDB' hA_not_DB hDB hDB' hP1_not_DB
            (line_AB_subset_plane hDB hDB' (left_mem_line D B))
            (line_AB_subset_plane hDB hDB' (right_mem_line D B)) hP1_DBA
          have hEq2 := plane_eq_of_nonCollinear hBC hBC' hD_BC hDB hDB' hP1_not_DB
            (line_CA_subset_plane hDB hDB' (left_mem_line D B))
            (line_AB_subset_plane hBC hBC' (left_mem_line B C)) (triangleInterior_subset_plane hP₁)
          have hBA : B ≠ A := fun h => hA_not_DB (h.symm ▸ right_mem_line D B)
          have hBA' : A ≠ opp B := fun h => hA_not_DB (h ▸ opp_mem_line (right_mem_line D B))
          exact hA_not_BCD (hEq2 ▸ hEq.symm ▸ line_BC_subset_plane hBA hBA' (right_mem_line B A))
      have hEq_Z : line Z P₂ = line P₂ X := line_eq_of_mem_of_mem hP2X hP2X' hZ_P2X
        (left_mem_line P₂ X) hZ_not_P2 hZ_not_P2'
      exact line_diff_faces_pt_face_subset_space hAB hAB' hC hD hP
        (Or.inl (Or.inl (Or.inr hP₁))) hdiff hZ_PP1 (Or.inl (Or.inl (Or.inr hP₂)))
        hZ_not_P2 hZ_not_P2' (hEq_Z.symm ▸ right_mem_line P₂ X)

private theorem tetrahedronFaces_perm_ABCD (A B C D : P) :
    tetrahedronFaces A B C D = tetrahedronFaces B C D A := by
  ext Y
  simp only [tetrahedronFaces, Set.mem_union]
  tauto

private theorem line_space_face_subset_space {A B C D O P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hO : O ∈ space A B C D) (hP : P₀ ∈ tetrahedronFaces A B C D)
    (hOP : O ≠ P₀) (hOP' : P₀ ≠ opp O) : line O P₀ ⊆ space A B C D := by
  rcases hO with ⟨M, N, hM, hN, hMN, hMN', hOline⟩
  have hMN_opp : N ≠ opp M := fun h => hMN' (isOpposite_iff_eq_opp.mpr h)
  by_cases h1 : M ∈ triangleInterior A B C ∧ N ∈ triangleInterior A B C
  · have hO_ABC : O ∈ plane A B C := line_subset_plane hAB hAB' hC
      (triangleInterior_subset_plane h1.1) (triangleInterior_subset_plane h1.2) hMN hMN_opp hOline
    obtain ⟨hBC, hBC', hD_BC, hA_BCD⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
    obtain ⟨hCD, hCD', hA_CD, hB_CDA⟩ := tetrahedron_perm_ABCD hBC hBC' hD_BC hA_BCD
    obtain ⟨hDA, hDA', hB_DA, hC_DAB⟩ := tetrahedron_perm_ABCD hCD hCD' hA_CD hB_CDA
    have hP' : P₀ ∈ tetrahedronFaces D A B C := by
      rwa [tetrahedronFaces_perm_ABCD A B C D, tetrahedronFaces_perm_ABCD B C D A,
        tetrahedronFaces_perm_ABCD C D A B] at hP
    rw [space_perm_ABCD A B C D, space_perm_ABCD B C D A, space_perm_ABCD C D A B]
    exact line_plane_BCD_face_subset_space hDA hDA' hB_DA hC_DAB hO_ABC hP' hOP hOP'
  by_cases h2 : M ∈ triangleInterior B C D ∧ N ∈ triangleInterior B C D
  · obtain ⟨hBC, hBC', hD_BC, _⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
    have hO_BCD : O ∈ plane B C D := line_subset_plane hBC hBC' hD_BC
      (triangleInterior_subset_plane h2.1) (triangleInterior_subset_plane h2.2) hMN hMN_opp hOline
    exact line_plane_BCD_face_subset_space hAB hAB' hC hD hO_BCD hP hOP hOP'
  by_cases h3 : M ∈ triangleInterior C D A ∧ N ∈ triangleInterior C D A
  · obtain ⟨hBC, hBC', hD_BC, hA_BCD⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
    obtain ⟨hCD, hCD', hA_CD, _⟩ := tetrahedron_perm_ABCD hBC hBC' hD_BC hA_BCD
    have hO_CDA : O ∈ plane C D A := line_subset_plane hCD hCD' hA_CD
      (triangleInterior_subset_plane h3.1) (triangleInterior_subset_plane h3.2) hMN hMN_opp hOline
    have hP' : P₀ ∈ tetrahedronFaces B C D A := tetrahedronFaces_perm_ABCD A B C D ▸ hP
    rw [space_perm_ABCD A B C D]
    exact line_plane_BCD_face_subset_space hBC hBC' hD_BC hA_BCD hO_CDA hP' hOP hOP'
  by_cases h4 : M ∈ triangleInterior D A B ∧ N ∈ triangleInterior D A B
  · obtain ⟨hBC, hBC', hD_BC, hA_BCD⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
    obtain ⟨hCD, hCD', hA_CD, hB_CDA⟩ := tetrahedron_perm_ABCD hBC hBC' hD_BC hA_BCD
    obtain ⟨hDA, hDA', hB_DA, _⟩ := tetrahedron_perm_ABCD hCD hCD' hA_CD hB_CDA
    have hO_DAB : O ∈ plane D A B := line_subset_plane hDA hDA' hB_DA
      (triangleInterior_subset_plane h4.1) (triangleInterior_subset_plane h4.2) hMN hMN_opp hOline
    have hP' : P₀ ∈ tetrahedronFaces C D A B := by
      rwa [tetrahedronFaces_perm_ABCD A B C D, tetrahedronFaces_perm_ABCD B C D A] at hP
    rw [space_perm_ABCD A B C D, space_perm_ABCD B C D A]
    exact line_plane_BCD_face_subset_space hCD hCD' hA_CD hB_CDA hO_DAB hP' hOP hOP'
  exact line_diff_faces_pt_face_subset_space hAB hAB' hC hD hM hN
    ⟨h1, h2, h3, h4⟩ hOline hP hOP hOP'

/-- Theorem 42: If two distinct, non-opposite points lie in a space `ABCD`, then every point
of the line joining them lies in `space A B C D`. -/
theorem line_subset_space {A B C D X Y : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hX : X ∈ space A B C D) (hY : Y ∈ space A B C D)
    (hXY : X ≠ Y) (hXY' : Y ≠ opp X) : line X Y ⊆ space A B C D := by
  rcases hY with ⟨M, N, hM, hN, hMN, hMN', hYline⟩
  have hMN_opp : N ≠ opp M := fun h => hMN' (isOpposite_iff_eq_opp.mpr h)
  by_cases hYM : Y = M
  · subst hYM
    exact line_space_face_subset_space hAB hAB' hC hD hX hM hXY hXY'
  by_cases hYM' : Y = opp M
  · rw [hYM', ← line_opp_right]
    exact line_space_face_subset_space hAB hAB' hC hD hX hM
      (fun h => hXY' (hYM'.trans (congrArg opp h.symm)))
      (fun h => hXY (by rw [hYM', h, opp_opp]))
  by_cases hYN : Y = N
  · subst hYN
    exact line_space_face_subset_space hAB hAB' hC hD hX hN hXY hXY'
  by_cases hYN' : Y = opp N
  · rw [hYN', ← line_opp_right]
    exact line_space_face_subset_space hAB hAB' hC hD hX hN
      (fun h => hXY' (hYN'.trans (congrArg opp h.symm)))
      (fun h => hXY (by rw [hYN', h, opp_opp]))
  by_cases hM_XY : M ∈ line X Y
  · have hEq1 := line_eq_of_mem_of_mem hXY hXY' hM_XY (right_mem_line X Y) (Ne.symm hYM)
      (fun h => hYM' h)
    have hEq2 := line_eq_of_mem_of_mem hMN hMN_opp (left_mem_line M N) hYline (Ne.symm hYM)
      (fun h => hYM' h)
    intro Z hZ
    exact ⟨M, N, hM, hN, hMN, hMN', hEq2 ▸ hEq1.symm ▸ hZ⟩
  · intro Z hZ
    by_cases hZX : Z = X
    · exact hZX ▸ hX
    by_cases hZX' : Z = opp X
    · exact hZX' ▸ opp_mem_space hX
    by_cases hZY : Z = Y
    · exact hZY ▸ ⟨M, N, hM, hN, hMN, hMN', hYline⟩
    by_cases hZY' : Z = opp Y
    · exact hZY' ▸ opp_mem_space ⟨M, N, hM, hN, hMN, hMN', hYline⟩
    have hMY_eq : line M Y = line M N := line_eq_of_mem_of_mem hMN hMN_opp (left_mem_line M N)
      hYline (Ne.symm hYM) (fun h => hYM' h)
    have hN_MY : N ∈ line M Y := hMY_eq ▸ right_mem_line M N
    have hN_not_XY : N ∉ line X Y := by
      intro hN_XY
      have hEq := line_eq_of_mem_of_mem hXY hXY' hN_XY (right_mem_line X Y) (Ne.symm hYN)
        (fun h => hYN' h)
      have hEq2 := line_eq_of_mem_of_mem hMN hMN_opp (right_mem_line M N) hYline (Ne.symm hYN)
        (fun h => hYN' h)
      exact hM_XY (hEq ▸ hEq2.symm ▸ left_mem_line M N)
    have hZN : Z ≠ N := fun h => hN_not_XY (h ▸ hZ)
    have hZN' : N ≠ opp Z := fun h => hN_not_XY (by
      have h1 : opp Z ∈ line X Y := opp_mem_line hZ
      exact h ▸ h1)
    have hMX : M ≠ X := fun h => hM_XY (h ▸ left_mem_line X Y)
    have hMX' : X ≠ opp M := fun h => hM_XY (by
      have h1 : opp M ∈ line X Y := h ▸ left_mem_line X Y
      simpa [opp_opp] using opp_mem_line h1)
    have hMY : M ≠ Y := Ne.symm hYM
    have hMY' : Y ≠ opp M := hYM'
    obtain ⟨O, hO_ZN, hO_MX, _, _⟩ := exists_inter_of_coplanar_lines hXY hXY' hM_XY hZN hZN'
      hMX hMX'
      (line_AB_subset_plane hXY hXY' hZ)
      (line_BC_subset_plane hMY.symm (fun h => hMY' (eq_opp_iff_opp_eq.mp h).symm)
        (line_comm M Y ▸ hN_MY))
      (line_CA_subset_plane hMX hMX' (left_mem_line M X))
      (line_AB_subset_plane hXY hXY' (left_mem_line X Y))
    have hO_sp : O ∈ space A B C D :=
      line_space_face_subset_space hAB hAB' hC hD hX hM hMX.symm
        (fun h => hMX' (eq_opp_iff_opp_eq.mp h).symm) (line_comm M X ▸ hO_MX)
    have hN_not_MX : N ∉ line M X := by
      intro hN_MX
      have hEq := line_eq_of_mem_of_mem hMX hMX' (left_mem_line M X) hN_MX hMN hMN_opp
      have hY_MX : Y ∈ line M X := hEq ▸ hYline
      have hEq2 := line_eq_of_mem_of_mem hMX hMX' (right_mem_line M X) hY_MX hXY hXY'
      exact hM_XY (hEq2 ▸ left_mem_line M X)
    have hON : O ≠ N := fun h => hN_not_MX (h ▸ hO_MX)
    have hON' : N ≠ opp O := fun h => hN_not_MX (h ▸ opp_mem_line hO_MX)
    have hEq_ON : line O N = line Z N :=
      line_eq_of_mem_of_mem hZN hZN' hO_ZN (right_mem_line Z N) hON hON'
    exact line_space_face_subset_space hAB hAB' hC hD hO_sp hN hON hON'
      (hEq_ON.symm ▸ left_mem_line Z N)

/-! ### Theorem 43: Any four non-coplanar points of a space determine that space -/

private theorem space_subset_of_mem {A B C D E F G H : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hE : E ∈ space A B C D) (hF : F ∈ space A B C D)
    (hG : G ∈ space A B C D) (hH : H ∈ space A B C D) :
    space E F G H ⊆ space A B C D := by
  have htri : ∀ {U V W : P}, U ∈ space A B C D → V ∈ space A B C D → W ∈ space A B C D →
      triangleInterior U V W ⊆ space A B C D := by
    intro U V W hU hV hW X ⟨M, N, hMN, hX⟩
    have hside : ∀ {R S Y : P}, R ∈ space A B C D → S ∈ space A B C D → Y ∈ segment R S →
        Y ∈ space A B C D := fun hR hS hY =>
      line_subset_space hAB hAB' hC hD hR hS (betw_ne_of_left hY).symm (betw_ne_opp_left hY)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hY)))))))
    have hX' : Betw M X N := hX.elim id KlineOrder.axiomIII
    have hM_sp : M ∈ space A B C D := by
      rcases hMN with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hside hU hV h
      · exact hside hV hW h
      · exact hside hW hU h
    have hN_sp : N ∈ space A B C D := by
      rcases hMN with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact hside hV hW h
      · exact hside hW hU h
      · exact hside hU hV h
    exact line_subset_space hAB hAB' hC hD hM_sp hN_sp (betw_ne_of_left hX').symm
      (betw_ne_opp_left hX')
      (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hX')))))))
  intro X ⟨M, N, hM, hN, hMN, hMN', hX⟩
  have hface : ∀ Y ∈ tetrahedronFaces E F G H, Y ∈ space A B C D := by
    intro Y hY
    rcases hY with ((h | h) | h) | h
    · exact htri hE hF hG h
    · exact htri hF hG hH h
    · exact htri hG hH hE h
    · exact htri hH hE hF h
  exact line_subset_space hAB hAB' hC hD (hface M hM) (hface N hN) hMN
    (fun h => hMN' (isOpposite_iff_eq_opp.mpr h)) hX

private theorem space_eq_replace_fourth {A B C D E : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hE : E ∈ space A B C D) (hE_not : E ∉ plane A B C) :
    space A B C E = space A B C D := by
  obtain ⟨hBC, hBC', hD_BC, _⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
  have hA_sp : A ∈ space A B C D := plane_ABC_subset_space hAB hAB' hC
    (line_AB_subset_plane hAB hAB' (left_mem_line A B))
  have hB_sp : B ∈ space A B C D := plane_ABC_subset_space hAB hAB' hC
    (line_AB_subset_plane hAB hAB' (right_mem_line A B))
  have hC_sp : C ∈ space A B C D := plane_ABC_subset_space hAB hAB' hC
    (line_BC_subset_plane hBC hBC' (right_mem_line B C))
  refine Set.Subset.antisymm (space_subset_of_mem hAB hAB' hC hD hA_sp hB_sp hC_sp hE) ?_
  have hA_ABCE : A ∈ space A B C E := plane_ABC_subset_space hAB hAB' hC
    (line_AB_subset_plane hAB hAB' (left_mem_line A B))
  have hB_ABCE : B ∈ space A B C E := plane_ABC_subset_space hAB hAB' hC
    (line_AB_subset_plane hAB hAB' (right_mem_line A B))
  have hC_ABCE : C ∈ space A B C E := plane_ABC_subset_space hAB hAB' hC
    (line_BC_subset_plane hBC hBC' (right_mem_line B C))
  have hCE : C ≠ E := fun h => hE_not (line_BC_subset_plane hBC hBC' (h ▸ right_mem_line B C))
  have hCE' : E ≠ opp C := fun h =>
    hE_not (line_BC_subset_plane hBC hBC' (h ▸ opp_mem_line (right_mem_line B C)))
  have hE_ABCE : E ∈ space A B C E := plane_BCD_subset_space hAB hAB' hC hE_not
    (line_BC_subset_plane hCE hCE' (right_mem_line C E))
  have hD_from_Q : ∀ Q : P, Q ∈ tetrahedronSurface A B C D → Q ∉ plane A B C →
      Q ∈ space A B C E → D ∈ space A B C E := by
    intro Q hQ hQ_not hQ_sp
    have hfrom_plane : ∀ {U V : P}, U ≠ V → V ≠ opp U → U ∈ plane A B C → V ∈ plane A B C →
        Q ∈ plane U V D → D ∈ space A B C E := by
      intro U V hUV hUV' hU_ABC hV_ABC hQ_UVD
      have hD_not_UV : D ∉ line U V := fun h => hD (line_subset_plane hAB hAB' hC hU_ABC hV_ABC
        hUV hUV' h)
      have hQ_not_UV : Q ∉ line U V := fun h => hQ_not (line_subset_plane hAB hAB' hC hU_ABC hV_ABC
        hUV hUV' h)
      have hEq := plane_eq_of_nonCollinear hUV hUV' hD_not_UV hUV hUV' hQ_not_UV
        (line_AB_subset_plane hUV hUV' (left_mem_line U V))
        (line_AB_subset_plane hUV hUV' (right_mem_line U V)) hQ_UVD
      have hU_sp : U ∈ space A B C E := plane_ABC_subset_space hAB hAB' hC hU_ABC
      have hV_sp : V ∈ space A B C E := plane_ABC_subset_space hAB hAB' hC hV_ABC
      have hVD : V ≠ D := fun h => hD_not_UV (h ▸ right_mem_line U V)
      have hVD' : D ≠ opp V := fun h => hD_not_UV (h ▸ opp_mem_line (right_mem_line U V))
      have hD_UVQ : D ∈ plane U V Q := hEq ▸ line_BC_subset_plane hVD hVD' (right_mem_line V D)
      rcases hD_UVQ with ⟨M, N, hM, hN, hMN, hMN', hD_MN⟩
      have hside : ∀ Y ∈ triangleSides U V Q, Y ∈ space A B C E := by
        intro Y hY
        rcases hY with (h | h) | h
        · exact line_subset_space hAB hAB' hC hE_not hU_sp hV_sp
            (betw_ne_of_left h).symm (betw_ne_opp_left h)
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact line_subset_space hAB hAB' hC hE_not hV_sp hQ_sp
            (betw_ne_of_left h).symm (betw_ne_opp_left h)
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact line_subset_space hAB hAB' hC hE_not hQ_sp hU_sp
            (betw_ne_of_left h).symm (betw_ne_opp_left h)
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      exact line_subset_space hAB hAB' hC hE_not (hside M hM) (hside N hN) hMN
        (fun h => hMN' (isOpposite_iff_eq_opp.mpr h)) hD_MN
    have hCA : C ≠ A := fun h => hC (h ▸ left_mem_line A B)
    have hCA' : A ≠ opp C := fun h =>
      hC (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line A B))
    have hA_ABC : A ∈ plane A B C := line_AB_subset_plane hAB hAB' (left_mem_line A B)
    have hB_ABC : B ∈ plane A B C := line_AB_subset_plane hAB hAB' (right_mem_line A B)
    have hC_ABC : C ∈ plane A B C := line_BC_subset_plane hBC hBC' (right_mem_line B C)
    rcases hQ with ((((hABC | hBCD) | hCDA) | hDAB) | (((hABC | hBCD) | hCDA) | hDAB))
    · exact (hQ_not (by
        rcases hABC with (rfl | rfl | rfl) | ((h | h) | h)
        · exact hA_ABC
        · exact hB_ABC
        · exact hC_ABC
        · exact line_AB_subset_plane hAB hAB'
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact line_BC_subset_plane hBC hBC'
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact line_CA_subset_plane hCA hCA'
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))).elim
    · exact hfrom_plane hBC hBC' hB_ABC hC_ABC (by
        rcases hBCD with (rfl | rfl | rfl) | ((h | h) | h)
        · exact (hQ_not hB_ABC).elim
        · exact (hQ_not hC_ABC).elim
        · have hCQ : C ≠ Q := fun h => hD_BC (h ▸ right_mem_line B C)
          have hCQ' : Q ≠ opp C := fun h => hD_BC (h ▸ opp_mem_line (right_mem_line B C))
          exact line_BC_subset_plane hCQ hCQ' (right_mem_line C Q)
        · exact (hQ_not (line_BC_subset_plane hBC hBC'
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))).elim
        · exact line_BC_subset_plane (betw_ne_of_left h).symm (betw_ne_opp_left h)
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact line_CA_subset_plane (betw_ne_of_left h).symm (betw_ne_opp_left h)
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    · exact hfrom_plane hCA hCA' hC_ABC hA_ABC (by
        rw [plane_perm C A D, plane_swap A D C, ← plane_perm C D A]
        rcases hCDA with (rfl | rfl | rfl) | ((h | h) | h)
        · exact (hQ_not hC_ABC).elim
        · have hCQ : C ≠ Q := fun h => hD_BC (h ▸ right_mem_line B C)
          have hCQ' : Q ≠ opp C := fun h => hD_BC (h ▸ opp_mem_line (right_mem_line B C))
          exact line_AB_subset_plane hCQ hCQ' (right_mem_line C Q)
        · exact (hQ_not hA_ABC).elim
        · exact line_AB_subset_plane (betw_ne_of_left h).symm (betw_ne_opp_left h)
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact line_BC_subset_plane (betw_ne_of_left h).symm (betw_ne_opp_left h)
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact (hQ_not (line_CA_subset_plane hCA hCA' (mem_line_iff.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomIII h)))))))))).elim)
    · exact hfrom_plane hAB hAB' hA_ABC hB_ABC (by
        rw [plane_perm A B D, plane_perm B D A]
        rcases hDAB with (rfl | rfl | rfl) | ((h | h) | h)
        · have hQA : Q ≠ A := fun h => hD (h ▸ hA_ABC)
          have hQA' : A ≠ opp Q := fun h => hD (eq_opp_iff_opp_eq.mp h ▸ opp_mem_plane hA_ABC)
          exact line_AB_subset_plane hQA hQA' (left_mem_line Q A)
        · exact (hQ_not hA_ABC).elim
        · exact (hQ_not hB_ABC).elim
        · exact line_AB_subset_plane (betw_ne_of_left h).symm (betw_ne_opp_left h)
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact (hQ_not (line_AB_subset_plane hAB hAB'
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))).elim
        · exact line_CA_subset_plane (betw_ne_of_left h).symm (betw_ne_opp_left h)
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    · exact (hQ_not (triangleInterior_subset_plane hABC)).elim
    · exact hfrom_plane hBC hBC' hB_ABC hC_ABC (triangleInterior_subset_plane hBCD)
    · exact hfrom_plane hCA hCA' hC_ABC hA_ABC (by
        rw [plane_perm C A D, plane_swap A D C, ← plane_perm C D A]
        exact triangleInterior_subset_plane hCDA)
    · exact hfrom_plane hAB hAB' hA_ABC hB_ABC (by
        rw [plane_perm A B D, plane_perm B D A]
        exact triangleInterior_subset_plane hDAB)
  have hD_ABCE : D ∈ space A B C E := by
    rcases hE with ⟨M, N, hM, hN, hMN, hMN', hEline⟩
    have hMN_opp : N ≠ opp M := fun h => hMN' (isOpposite_iff_eq_opp.mpr h)
    by_cases h1 : M ∈ triangleInterior A B C ∧ N ∈ triangleInterior A B C
    · exact (hE_not (line_subset_plane hAB hAB' hC (triangleInterior_subset_plane h1.1)
        (triangleInterior_subset_plane h1.2) hMN hMN_opp hEline)).elim
    by_cases h2 : M ∈ triangleInterior B C D ∧ N ∈ triangleInterior B C D
    · have hE_BCD : E ∈ plane B C D := line_subset_plane hBC hBC' hD_BC
        (triangleInterior_subset_plane h2.1) (triangleInterior_subset_plane h2.2) hMN hMN_opp hEline
      have hE_not_BC : E ∉ line B C := fun h => hE_not (line_BC_subset_plane hBC hBC' h)
      have hEq := plane_eq_of_nonCollinear hBC hBC' hD_BC hBC hBC' hE_not_BC
        (line_AB_subset_plane hBC hBC' (left_mem_line B C))
        (line_AB_subset_plane hBC hBC' (right_mem_line B C)) hE_BCD
      have hCD : C ≠ D := fun h => hD_BC (h ▸ right_mem_line B C)
      have hCD' : D ≠ opp C := fun h => hD_BC (h ▸ opp_mem_line (right_mem_line B C))
      exact plane_BCD_subset_space hAB hAB' hC hE_not
        (hEq ▸ line_BC_subset_plane hCD hCD' (right_mem_line C D))
    by_cases h3 : M ∈ triangleInterior C D A ∧ N ∈ triangleInterior C D A
    · obtain ⟨_, _, _, hA_BCD⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
      obtain ⟨hCD, hCD', hA_CD, _⟩ := tetrahedron_perm_ABCD hBC hBC' hD_BC hA_BCD
      have hE_CDA : E ∈ plane C D A := line_subset_plane hCD hCD' hA_CD
        (triangleInterior_subset_plane h3.1) (triangleInterior_subset_plane h3.2) hMN hMN_opp hEline
      have hCA : C ≠ A := fun h => hC (h ▸ left_mem_line A B)
      have hCA' : A ≠ opp C := fun h =>
        hC (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line A B))
      have hE_not_CA : E ∉ line C A := fun h => hE_not (line_CA_subset_plane hCA hCA' h)
      have hDA : D ≠ A := fun h => hA_CD (h ▸ right_mem_line C D)
      have hDA' : A ≠ opp D := fun h => hA_CD (h ▸ opp_mem_line (right_mem_line C D))
      have hEq := plane_eq_of_nonCollinear hCD hCD' hA_CD hCA hCA' hE_not_CA
        (line_AB_subset_plane hCD hCD' (left_mem_line C D))
        (line_BC_subset_plane hDA hDA' (right_mem_line D A)) hE_CDA
      have hD_CAE : D ∈ plane C A E :=
        hEq ▸ line_AB_subset_plane hCD hCD' (right_mem_line C D)
      have hD_CEA : D ∈ plane C E A := by rwa [plane_perm C A E, plane_swap A E C,
        ← plane_perm C E A] at hD_CAE
      exact plane_CDA_subset_space hAB hAB' hC hE_not hD_CEA
    by_cases h4 : M ∈ triangleInterior D A B ∧ N ∈ triangleInterior D A B
    · obtain ⟨_, _, _, hA_BCD⟩ := tetrahedron_perm_ABCD hAB hAB' hC hD
      obtain ⟨hCD, hCD', hA_CD, hB_CDA⟩ := tetrahedron_perm_ABCD hBC hBC' hD_BC hA_BCD
      obtain ⟨hDA, hDA', hB_DA, _⟩ := tetrahedron_perm_ABCD hCD hCD' hA_CD hB_CDA
      have hE_DAB : E ∈ plane D A B := line_subset_plane hDA hDA' hB_DA
        (triangleInterior_subset_plane h4.1) (triangleInterior_subset_plane h4.2) hMN hMN_opp hEline
      have hE_not_AB : E ∉ line A B := fun h => hE_not (line_AB_subset_plane hAB hAB' h)
      have hEq := plane_eq_of_nonCollinear hDA hDA' hB_DA hAB hAB' hE_not_AB
        (line_AB_subset_plane hDA hDA' (right_mem_line D A))
        (line_BC_subset_plane hAB hAB' (right_mem_line A B)) hE_DAB
      have hD_ABE : D ∈ plane A B E := hEq ▸ line_AB_subset_plane hDA hDA' (left_mem_line D A)
      have hD_EAB : D ∈ plane E A B := by rwa [plane_perm A B E, plane_perm B E A] at hD_ABE
      exact plane_DAB_subset_space hAB hAB' hC hE_not hD_EAB
    obtain ⟨P₀, hP₀⟩ := exists_mem_triangleInterior hAB hAB' hC
    have hP₀_sp : P₀ ∈ space A B C E :=
      plane_ABC_subset_space hAB hAB' hC (triangleInterior_subset_plane hP₀)
    have hEP₀ : E ≠ P₀ := fun h => hE_not (h ▸ triangleInterior_subset_plane hP₀)
    have hEP₀' : P₀ ≠ opp E := fun h => hE_not (by
      have h1 : opp E ∈ plane A B C := h ▸ triangleInterior_subset_plane hP₀
      simpa [opp_opp] using opp_mem_plane h1)
    have hQ_ex : ∃ Q ∈ tetrahedronSurface A B C D, Q ∈ line E P₀ ∧ Q ≠ P₀ ∧ Q ≠ opp P₀ := by
      have hmem_int : ∀ X : P, Betw M X N → X ∈ tetrahedronInterior A B C D := by
        intro X hMXN
        rcases hM with ((a | a) | a) | a <;> rcases hN with ((b | b) | b) | b
        · exact (h1 ⟨a, b⟩).elim
        · exact ⟨M, N, Or.inl ⟨a, b⟩, Or.inl hMXN⟩
        · exact ⟨M, N, Or.inr (Or.inl ⟨a, b⟩), Or.inl hMXN⟩
        · exact ⟨M, N, Or.inr (Or.inr (Or.inl ⟨a, b⟩)), Or.inl hMXN⟩
        · exact ⟨N, M, Or.inl ⟨b, a⟩, Or.inr hMXN⟩
        · exact (h2 ⟨a, b⟩).elim
        · exact ⟨M, N, Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b⟩))), Or.inl hMXN⟩
        · exact ⟨M, N, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b⟩)))), Or.inl hMXN⟩
        · exact ⟨N, M, Or.inr (Or.inl ⟨b, a⟩), Or.inr hMXN⟩
        · exact ⟨N, M, Or.inr (Or.inr (Or.inr (Or.inl ⟨b, a⟩))), Or.inr hMXN⟩
        · exact (h3 ⟨a, b⟩).elim
        · exact ⟨M, N, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b⟩)))), Or.inl hMXN⟩
        · exact ⟨N, M, Or.inr (Or.inr (Or.inl ⟨b, a⟩)), Or.inr hMXN⟩
        · exact ⟨N, M, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, a⟩)))), Or.inr hMXN⟩
        · exact ⟨N, M, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, a⟩)))), Or.inr hMXN⟩
        · exact (h4 ⟨a, b⟩).elim
      rw [mem_line_iff] at hEline
      rcases hEline with rfl | rfl | rfl | rfl | hEMN | hMEN | hMNE | hME'N
      · exact ⟨E, Or.inr hM, left_mem_line E P₀, hEP₀, fun h => hEP₀' (eq_opp_iff_opp_eq.mp h).symm⟩
      · exact ⟨M, Or.inr hM, by simpa [opp_opp] using opp_mem_line (left_mem_line (opp M) P₀),
          fun h => hEP₀' (h.symm.trans (opp_opp M).symm),
          fun h => hEP₀ (eq_opp_iff_opp_eq.mp h)⟩
      · exact ⟨E, Or.inr hN, left_mem_line E P₀, hEP₀, fun h => hEP₀' (eq_opp_iff_opp_eq.mp h).symm⟩
      · exact ⟨N, Or.inr hN, by simpa [opp_opp] using opp_mem_line (left_mem_line (opp N) P₀),
          fun h => hEP₀' (h.symm.trans (opp_opp N).symm),
          fun h => hEP₀ (eq_opp_iff_opp_eq.mp h)⟩
      · have hdiff' : ¬ (N ∈ triangleInterior A B C ∧ M ∈ triangleInterior A B C) ∧
            ¬ (N ∈ triangleInterior B C D ∧ M ∈ triangleInterior B C D) ∧
            ¬ (N ∈ triangleInterior C D A ∧ M ∈ triangleInterior C D A) ∧
            ¬ (N ∈ triangleInterior D A B ∧ M ∈ triangleInterior D A B) :=
          ⟨fun ⟨a, b⟩ => h1 ⟨b, a⟩, fun ⟨a, b⟩ => h2 ⟨b, a⟩,
           fun ⟨a, b⟩ => h3 ⟨b, a⟩, fun ⟨a, b⟩ => h4 ⟨b, a⟩⟩
        exact exists_mem_tetrahedronSurface_of_betw_faces hAB hAB' hC hD hN hM hdiff'
          (KlineOrder.axiomIII hEMN) (Or.inl (Or.inl (Or.inl hP₀))) hEP₀ hEP₀'
      · exact exists_surface_of_mem_tetrahedronInterior_line hAB hAB' hC hD (hmem_int E hMEN)
          (Or.inr (Or.inl (Or.inl (Or.inl hP₀)))) hEP₀ hEP₀' (left_mem_line E P₀) hEP₀ hEP₀'
      · exact exists_mem_tetrahedronSurface_of_betw_faces hAB hAB' hC hD hM hN ⟨h1, h2, h3, h4⟩
          hMNE (Or.inl (Or.inl (Or.inl hP₀))) hEP₀ hEP₀'
      · exact exists_surface_of_mem_tetrahedronInterior_line hAB hAB' hC hD
          (hmem_int (opp E) hME'N) (Or.inr (Or.inl (Or.inl (Or.inl hP₀)))) hEP₀ hEP₀'
          (opp_mem_line (left_mem_line E P₀)) (fun h => hEP₀' h.symm)
          (by simpa [opp_opp] using hEP₀.symm)
    obtain ⟨Q, hQ_s, hQ_l, hQP, hQP'⟩ := hQ_ex
    have hQ_not : Q ∉ plane A B C := by
      intro hQ_ABC
      have hEq := line_eq_of_mem_of_mem hEP₀ hEP₀' hQ_l (right_mem_line E P₀) hQP
        (fun h => hQP' (eq_opp_iff_opp_eq.mp h).symm)
      exact hE_not (line_subset_plane hAB hAB' hC hQ_ABC (triangleInterior_subset_plane hP₀)
        hQP (fun h => hQP' (eq_opp_iff_opp_eq.mp h).symm) (hEq ▸ left_mem_line E P₀))
    have hQ_sp : Q ∈ space A B C E :=
      line_subset_space hAB hAB' hC hE_not hE_ABCE hP₀_sp hEP₀ hEP₀' hQ_l
    exact hD_from_Q Q hQ_s hQ_not hQ_sp
  exact space_subset_of_mem hAB hAB' hC hE_not hA_ABCE hB_ABCE hC_ABCE hD_ABCE

/-- Theorem 43: Any four non-coplanar points of a space determine that space. -/
theorem space_eq_of_nonCoplanar {A B C D E F G H : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hEF : E ≠ F) (hEF' : F ≠ opp E) (hG : G ∉ line E F) (hH : H ∉ plane E F G)
    (hE : E ∈ space A B C D) (hF : F ∈ space A B C D)
    (hG_sp : G ∈ space A B C D) (hH_sp : H ∈ space A B C D) :
    space E F G H = space A B C D := by
  have hreplace : ∀ {U V W Z X Y : P}, U ≠ V → V ≠ opp U → W ∉ line U V → Z ∉ plane U V W →
      X ∈ space U V W Z → X ∉ plane U V W →
      space U V W X = space U V W Z := fun h1 h2 h3 h4 h5 h6 =>
    space_eq_replace_fourth h1 h2 h3 h4 h5 h6
  have hstep : ∀ {U V W Z X Y S T : P},
      U ≠ V → V ≠ opp U → W ∉ line U V → Z ∉ plane U V W →
      X ≠ Y → Y ≠ opp X → S ∉ line X Y → T ∉ plane X Y S →
      X ∈ space U V W Z → Y ∈ space U V W Z → S ∈ space U V W Z → T ∈ space U V W Z →
      X ∉ plane U V W → space X Y S T = space U V W Z := by
    intro U V W Z X Y S T hUV hUV' hW hZ hXY hXY' hS hT hX hY hS_sp hT_sp hX_not
    have h1 : space U V W X = space U V W Z := space_eq_replace_fourth hUV hUV' hW hZ hX hX_not
    obtain ⟨hVW, hVW', hX_VW, hU_VWX⟩ := tetrahedron_perm_ABCD hUV hUV' hW hX_not
    have hsp1 : space V W X U = space U V W Z := (space_perm_ABCD U V W X).symm.trans h1
    -- Pick a point of `{Y, S, T}` not in `plane V W X`
    have hnot_all : ¬ (Y ∈ plane V W X ∧ S ∈ plane V W X ∧ T ∈ plane V W X) := by
      rintro ⟨hY1, hS1, hT1⟩
      have hWX : W ≠ X := fun h => hX_VW (h ▸ right_mem_line V W)
      have hWX' : X ≠ opp W := fun h => hX_VW (h ▸ opp_mem_line (right_mem_line V W))
      have hX1 : X ∈ plane V W X := line_BC_subset_plane hWX hWX' (right_mem_line W X)
      have hEq := plane_eq_of_nonCollinear hVW hVW' hX_VW hXY hXY' hS hX1 hY1 hS1
      exact hT (hEq ▸ hT1)
    -- Use `plane_eq_of_nonCollinear` + `space_eq_replace_fourth` iteratively
    have hstep2 : ∀ {P₁ P₂ P₃ : P}, P₁ ≠ P₂ → P₂ ≠ opp P₁ → P₃ ∉ line P₁ P₂ →
        X ≠ P₁ → P₁ ≠ opp X → P₂ ∉ line X P₁ → P₃ ∉ plane X P₁ P₂ →
        P₁ ∈ space V W X U → P₂ ∈ space V W X U → P₃ ∈ space V W X U →
        P₁ ∉ plane V W X → space X P₁ P₂ P₃ = space V W X U := by
      intro P₁ P₂ P₃ _ _ _ hXP1 hXP1' hP2_XP1 hP3_XP1P2 hP1 hP2 hP3 hP1_not
      have h2 : space V W X P₁ = space V W X U :=
        space_eq_replace_fourth hVW hVW' hX_VW hU_VWX hP1 hP1_not
      obtain ⟨hWX, hWX', hP1_WX, hV_WXP1⟩ := tetrahedron_perm_ABCD hVW hVW' hX_VW hP1_not
      have hsp2 : space W X P₁ V = space V W X U := (space_perm_ABCD V W X P₁).symm.trans h2
      have hP2_or_P3 : P₂ ∉ plane W X P₁ ∨ P₃ ∉ plane W X P₁ := by
        by_contra hall
        push Not at hall
        have hX2 : X ∈ plane W X P₁ := line_AB_subset_plane hWX hWX' (right_mem_line W X)
        have hP12 : P₁ ∈ plane W X P₁ := line_BC_subset_plane hXP1 hXP1' (right_mem_line X P₁)
        have hEq := plane_eq_of_nonCollinear hWX hWX' hP1_WX hXP1 hXP1' hP2_XP1 hX2 hP12 hall.1
        exact hP3_XP1P2 (hEq ▸ hall.2)
      rcases hP2_or_P3 with hP2_not | hP3_not
      · have h3 : space W X P₁ P₂ = space W X P₁ V :=
          space_eq_replace_fourth hWX hWX' hP1_WX hV_WXP1 (hsp2.symm ▸ hP2) hP2_not
        obtain ⟨_, _, _, hW_XP1P2⟩ := tetrahedron_perm_ABCD hWX hWX' hP1_WX hP2_not
        have hsp3 : space X P₁ P₂ W = space V W X U :=
          (space_perm_ABCD W X P₁ P₂).symm.trans (h3.trans hsp2)
        have h4 : space X P₁ P₂ P₃ = space X P₁ P₂ W :=
          space_eq_replace_fourth hXP1 hXP1' hP2_XP1 hW_XP1P2 (hsp3.symm ▸ hP3) hP3_XP1P2
        exact h4.trans hsp3
      · have h3 : space W X P₁ P₃ = space W X P₁ V :=
          space_eq_replace_fourth hWX hWX' hP1_WX hV_WXP1 (hsp2.symm ▸ hP3) hP3_not
        obtain ⟨_, _, _, hW_XP1P3⟩ := tetrahedron_perm_ABCD hWX hWX' hP1_WX hP3_not
        have hsp3 : space X P₁ P₃ W = space V W X U :=
          (space_perm_ABCD W X P₁ P₃).symm.trans (h3.trans hsp2)
        obtain ⟨hP3_XP1, hP2_XP1P3⟩ := tetrahedron_swap_CD hXP1 hXP1' hP2_XP1 hP3_XP1P2
        have h4 : space X P₁ P₃ P₂ = space X P₁ P₃ W :=
          space_eq_replace_fourth hXP1 hXP1' hP3_XP1 hW_XP1P3 (hsp3.symm ▸ hP2) hP2_XP1P3
        exact (space_swap_CD X P₁ P₂ P₃).trans (h4.trans hsp3)
    by_cases hY_not : Y ∉ plane V W X
    · have hYS : Y ≠ S := fun h => hS (h ▸ right_mem_line X Y)
      have hYS' : S ≠ opp Y := fun h => hS (h ▸ opp_mem_line (right_mem_line X Y))
      have hT_YS : T ∉ line Y S := fun h => hT (line_BC_subset_plane hYS hYS' h)
      exact (hstep2 hYS hYS' hT_YS hXY hXY' hS hT (hsp1.symm ▸ hY) (hsp1.symm ▸ hS_sp)
        (hsp1.symm ▸ hT_sp) hY_not).trans hsp1
    by_cases hS_not : S ∉ plane V W X
    · obtain ⟨hXS, hXS', hT_XS, hY_XST⟩ := tetrahedron_perm_BCD hXY hXY' hS hT
      obtain ⟨hY_XS, hT_XSY⟩ := tetrahedron_swap_CD hXS hXS' hT_XS hY_XST
      have hSY : S ≠ Y := fun h => hS (h.symm ▸ right_mem_line X Y)
      have hSY' : Y ≠ opp S :=
        fun h => hS (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (right_mem_line X Y))
      have hT_SY : T ∉ line S Y := fun h => hT_XSY (line_BC_subset_plane hSY hSY' h)
      have hEq := (hstep2 hSY hSY' hT_SY hXS hXS' hY_XS hT_XSY (hsp1.symm ▸ hS_sp)
        (hsp1.symm ▸ hY) (hsp1.symm ▸ hT_sp) hS_not).trans hsp1
      have hsp_eq : space X Y S T = space X S Y T := by
        ext P₀
        have hf : tetrahedronFaces X Y S T = tetrahedronFaces X S Y T := by
          ext Q; simp only [tetrahedronFaces, Set.mem_union]
          have h1 : triangleInterior X Y S = triangleInterior X S Y := by
            rw [triangleInterior_perm'' X Y S, triangleInterior_swap'' Y S X,
              ← triangleInterior_perm'' X S Y]
          have h2 : triangleInterior Y S T = triangleInterior S Y T := triangleInterior_swap'' Y S T
          have h3 : triangleInterior S T X = triangleInterior T X S := triangleInterior_perm'' S T X
          have h4 : triangleInterior T X Y = triangleInterior Y T X :=
            (triangleInterior_perm'' Y T X).symm
          rw [h1, h2, h3, h4]
          tauto
        simp only [space, Set.mem_ofPred_eq, hf]
      exact hsp_eq.trans hEq
    · have hT_not : T ∉ plane V W X := fun h => hnot_all ⟨not_not.mp hY_not, not_not.mp hS_not, h⟩
      obtain ⟨hXS, hXS', hT_XS, hY_XST⟩ := tetrahedron_perm_BCD hXY hXY' hS hT
      obtain ⟨hXT, hXT', hY_XT, hS_XTY⟩ := tetrahedron_perm_BCD hXS hXS' hT_XS hY_XST
      have hTY : T ≠ Y := fun h => hY_XT (h ▸ right_mem_line X T)
      have hTY' : Y ≠ opp T := fun h => hY_XT (h ▸ opp_mem_line (right_mem_line X T))
      have hS_TY : S ∉ line T Y := fun h => hS_XTY (line_BC_subset_plane hTY hTY' h)
      have hEq := (hstep2 hTY hTY' hS_TY hXT hXT' hY_XT hS_XTY (hsp1.symm ▸ hT_sp)
        (hsp1.symm ▸ hY) (hsp1.symm ▸ hS_sp) hT_not).trans hsp1
      have hsp_eq : space X Y S T = space X T Y S := by
        ext P₀
        have hf : tetrahedronFaces X Y S T = tetrahedronFaces X T Y S := by
          ext Q; simp only [tetrahedronFaces, Set.mem_union]
          have h1 : triangleInterior X Y S = triangleInterior Y S X := triangleInterior_perm'' X Y S
          have h2 : triangleInterior Y S T = triangleInterior T Y S :=
            (triangleInterior_perm'' T Y S).symm
          have h3 : triangleInterior S T X = triangleInterior S X T := by
            rw [triangleInterior_perm'' S T X, triangleInterior_swap'' T X S,
              ← triangleInterior_perm'' S X T]
          have h4 : triangleInterior T X Y = triangleInterior X T Y := triangleInterior_swap'' T X Y
          rw [h1, h2, h3, h4]
          tauto
        simp only [space, Set.mem_ofPred_eq, hf]
      exact hsp_eq.trans hEq
  by_cases hE_not : E ∉ plane A B C
  · exact hstep hAB hAB' hC hD hEF hEF' hG hH hE hF hG_sp hH_sp hE_not
  by_cases hF_not : F ∉ plane A B C
  · have hsp_eq : space E F G H = space F E G H := by
      ext X
      have hf : tetrahedronFaces E F G H = tetrahedronFaces F E G H := by
        ext Y; simp only [tetrahedronFaces, Set.mem_union]
        have h1 : triangleInterior E F G = triangleInterior F E G := triangleInterior_swap'' E F G
        have h2 : triangleInterior F G H = triangleInterior H F G :=
          (triangleInterior_perm'' H F G).symm
        have h3 : triangleInterior G H E = triangleInterior G E H := by
          rw [triangleInterior_perm'' G H E, triangleInterior_swap'' H E G,
            ← triangleInterior_perm'' G E H]
        have h4 : triangleInterior H E F = triangleInterior E F H := triangleInterior_perm'' H E F
        have h5 : triangleInterior E F H = triangleInterior F E H := triangleInterior_swap'' E F H
        have h6 : triangleInterior F E H = triangleInterior H F E :=
          (triangleInterior_perm'' H F E).symm
        rw [h1, h4, h5, h6]
        have h7 : triangleInterior G H E = triangleInterior E G H :=
          (triangleInterior_perm'' E G H).symm
        have h8 : triangleInterior F G H = triangleInterior G H F := triangleInterior_perm'' F G H
        have h9 : triangleInterior G H F = triangleInterior H G F := triangleInterior_swap'' G H F
        have h10 : triangleInterior H G F = triangleInterior F H G :=
          (triangleInterior_perm'' F H G).symm
        -- `F E G H` faces: `F E G`, `E G H`, `G H F`, `H F E`
        rw [h7, h8]
        tauto
      simp only [space, Set.mem_ofPred_eq, hf]
    rw [hsp_eq]
    exact hstep hAB hAB' hC hD hEF.symm (fun h => hEF' (eq_opp_iff_opp_eq.mp h).symm)
      (line_comm E F ▸ hG) (plane_swap E F G ▸ hH) hF hE hG_sp hH_sp hF_not
  by_cases hG_not : G ∉ plane A B C
  · obtain ⟨hFG, hFG', hH_FG, hE_FGH⟩ := tetrahedron_perm_ABCD hEF hEF' hG hH
    obtain ⟨hGH, hGH', hE_GH, hF_GHE⟩ := tetrahedron_perm_ABCD hFG hFG' hH_FG hE_FGH
    rw [space_perm_ABCD E F G H, space_perm_ABCD F G H E]
    exact hstep hAB hAB' hC hD hGH hGH' hE_GH hF_GHE hG_sp hH_sp hE hF hG_not
  · have hH_not : H ∉ plane A B C := by
      intro hH_ABC
      have hEq := plane_eq_of_nonCollinear hAB hAB' hC hEF hEF' hG (not_not.mp hE_not)
        (not_not.mp hF_not) (not_not.mp hG_not)
      exact hH (hEq ▸ hH_ABC)
    obtain ⟨hFG, hFG', hH_FG, hE_FGH⟩ := tetrahedron_perm_ABCD hEF hEF' hG hH
    obtain ⟨hGH, hGH', hE_GH, hF_GHE⟩ := tetrahedron_perm_ABCD hFG hFG' hH_FG hE_FGH
    obtain ⟨hHE, hHE', hF_HE, hG_HEF⟩ := tetrahedron_perm_ABCD hGH hGH' hE_GH hF_GHE
    rw [space_perm_ABCD E F G H, space_perm_ABCD F G H E, space_perm_ABCD G H E F]
    exact hstep hAB hAB' hC hD hHE hHE' hF_HE hG_HEF hH_sp hE hF hG_sp hH_not

/-! ### Theorem 44: There is but one space -/

/-- Theorem 44: Every space `space A B C D` (for non-coplanar `A, B, C, D`) contains all points. -/
theorem space_eq_univ {A B C D : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C) :
    space A B C D = Set.univ := by
  have hnc : NonCoplanar A B C D := by
    have hAC : A ≠ C := fun h => hC (h ▸ left_mem_line A B)
    have hBC : B ≠ C := fun h => hC (h ▸ right_mem_line A B)
    have hAD : A ≠ D := fun h => hD (h ▸ line_AB_subset_plane hAB hAB' (left_mem_line A B))
    have hBD : B ≠ D := fun h => hD (h ▸ line_AB_subset_plane hAB hAB' (right_mem_line A B))
    have hCD : C ≠ D := fun h => hD (h ▸ line_BC_subset_plane hBC
      (fun h' => hC (h' ▸ opp_mem_line (right_mem_line A B))) (right_mem_line B C))
    refine ⟨hAB, hAC, hAD, hBC, hBD, hCD, ?_, ?_⟩
    · rintro ⟨l, hl, hAl, hBl, hCl, _⟩
      exact not_collinear_of_not_mem_line hAB hAB' hC ⟨l, hl, hAl, hBl, hCl⟩
    · rintro ⟨π, ⟨U, V, W, hUV, hVW, hUW, hncUVW, rfl⟩, hAπ, hBπ, hCπ, hDπ⟩
      obtain ⟨hUV', hW⟩ := not_mem_line_of_not_collinear hUV hVW hUW hncUVW
      have hEq := plane_eq_of_nonCollinear hUV hUV' hW hAB hAB' hC hAπ hBπ hCπ
      exact hD (hEq ▸ hDπ)
  obtain ⟨A₀, B₀, C₀, D₀, hnc₀, hall⟩ := KlineSpace.axiomIX ⟨A, B, C, D, hnc⟩
  have hnc_ABC₀ : ¬ Collinear A₀ B₀ C₀ := by
    rintro ⟨l, hl, hA₀, hB₀, hC₀⟩
    obtain ⟨U, V, hUV, hUV', rfl⟩ := hl
    have hUV_opp : V ≠ opp U := fun h => hUV' (isOpposite_iff_eq_opp.mpr h)
    have hD₀_not : D₀ ∉ line U V := fun hD₀ =>
      hnc₀.2.2.2.2.2.2.1 ⟨line U V, ⟨U, V, hUV, hUV', rfl⟩, hA₀, hB₀, hC₀, hD₀⟩
    have hVD₀ : V ≠ D₀ := fun h' => hD₀_not (h' ▸ right_mem_line U V)
    have hVD₀' : D₀ ≠ opp V := fun h' => hD₀_not (h' ▸ opp_mem_line (right_mem_line U V))
    have hUD₀ : U ≠ D₀ := fun h' => hD₀_not (h' ▸ left_mem_line U V)
    exact hnc₀.2.2.2.2.2.2.2 ⟨plane U V D₀,
      ⟨U, V, D₀, hUV, hVD₀, hUD₀, not_collinear_of_not_mem_line hUV hUV_opp hD₀_not, rfl⟩,
      line_AB_subset_plane hUV hUV_opp hA₀,
      line_AB_subset_plane hUV hUV_opp hB₀,
      line_AB_subset_plane hUV hUV_opp hC₀,
      line_BC_subset_plane hVD₀ hVD₀' (right_mem_line V D₀)⟩
  obtain ⟨hA₀B₀', hC₀⟩ := not_mem_line_of_not_collinear hnc₀.1 hnc₀.2.2.2.1 hnc₀.2.1 hnc_ABC₀
  have hD₀ : D₀ ∉ plane A₀ B₀ C₀ := fun hD₀_pl => hnc₀.2.2.2.2.2.2.2 ⟨plane A₀ B₀ C₀,
    ⟨A₀, B₀, C₀, hnc₀.1, hnc₀.2.2.2.1, hnc₀.2.1, hnc_ABC₀, rfl⟩,
    line_AB_subset_plane hnc₀.1 hA₀B₀' (left_mem_line A₀ B₀),
    line_AB_subset_plane hnc₀.1 hA₀B₀' (right_mem_line A₀ B₀),
    line_BC_subset_plane hnc₀.2.2.2.1
      (fun h => hC₀ (h ▸ opp_mem_line (right_mem_line A₀ B₀))) (right_mem_line B₀ C₀), hD₀_pl⟩
  have huniv₀ : space A₀ B₀ C₀ D₀ = Set.univ := by
    ext X
    simp only [Set.mem_univ, iff_true]
    obtain ⟨M, N, hM, hN, hMN, hMN', hX⟩ := hall X
    exact line_subset_space hnc₀.1 hA₀B₀' hC₀ hD₀ hM hN hMN
      (fun h => hMN' (isOpposite_iff_eq_opp.mpr h)) hX
  have hEq := space_eq_of_nonCoplanar hnc₀.1 hA₀B₀' hC₀ hD₀ hAB hAB' hC hD
    (huniv₀.symm ▸ Set.mem_univ A) (huniv₀.symm ▸ Set.mem_univ B)
    (huniv₀.symm ▸ Set.mem_univ C) (huniv₀.symm ▸ Set.mem_univ D)
  exact hEq.trans huniv₀

/-! ### Theorem 45: Two planes with a common point share a second non-opposite point -/

/-- Theorem 45: If two planes have a point `O` in common, they have in common a second point `P₀`
such that `P₀ ≠ O` and `P₀ ≠ opp O`. -/
theorem exists_inter_of_planes_of_mem {A B C D E F O : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hDE : D ≠ E) (hDE' : E ≠ opp D) (hF : F ∉ line D E)
    (hO1 : O ∈ plane A B C) (hO2 : O ∈ plane D E F) :
    ∃ P₀ : P, P₀ ∈ plane A B C ∧ P₀ ∈ plane D E F ∧ P₀ ≠ O ∧ P₀ ≠ opp O := by
  by_cases hEq : plane A B C = plane D E F
  · by_cases hAO : A ≠ O ∧ A ≠ opp O
    · exact ⟨A, line_AB_subset_plane hAB hAB' (left_mem_line A B),
        hEq ▸ line_AB_subset_plane hAB hAB' (left_mem_line A B), hAO.1, hAO.2⟩
    · exact ⟨B, line_AB_subset_plane hAB hAB' (right_mem_line A B),
        hEq ▸ line_AB_subset_plane hAB hAB' (right_mem_line A B),
        fun h => by
          rcases not_and_or.mp hAO with h1 | h1
          · exact hAB (not_not.mp h1 ▸ h.symm)
          · exact hAB' (by rw [h, not_not.mp h1, opp_opp]),
        fun h => by
          rcases not_and_or.mp hAO with h1 | h1
          · exact hAB' (not_not.mp h1 ▸ h)
          · exact hAB (by rw [not_not.mp h1, h])⟩
  · -- Pick `A₁, B₁ ∈ plane A B C` so `plane O A₁ B₁ = plane A B C`
    have hA1_ex : ∃ A₁ ∈ plane A B C, A₁ ≠ O ∧ A₁ ≠ opp O := by
      by_cases h : A ≠ O ∧ A ≠ opp O
      · exact ⟨A, line_AB_subset_plane hAB hAB' (left_mem_line A B), h⟩
      · refine ⟨B, line_AB_subset_plane hAB hAB' (right_mem_line A B), ?_, ?_⟩
        · rintro rfl
          rw [not_and_or, not_not, not_not] at h
          rcases h with h | h
          · exact hAB h
          · exact hAB' (eq_opp_iff_opp_eq.mp h).symm
        · intro hB
          rw [not_and_or, not_not, not_not] at h
          rcases h with h | h
          · exact hAB' (h ▸ hB)
          · exact hAB (h.trans hB.symm)
    obtain ⟨A₁, hA1_1, hA1O, hA1O'⟩ := hA1_ex
    have hOA1 : O ≠ A₁ := hA1O.symm
    have hOA1' : A₁ ≠ opp O := hA1O'
    have hBC : B ≠ C := fun h => hC (h ▸ right_mem_line A B)
    have hBC' : C ≠ opp B := fun h => hC (h ▸ opp_mem_line (right_mem_line A B))
    have hB1_ex : ∃ B₁ ∈ plane A B C, B₁ ∉ line O A₁ := by
      by_contra hall
      push Not at hall
      have hA_l := hall A (line_AB_subset_plane hAB hAB' (left_mem_line A B))
      have hB_l := hall B (line_AB_subset_plane hAB hAB' (right_mem_line A B))
      have hC_l := hall C (line_BC_subset_plane hBC hBC' (right_mem_line B C))
      exact hC (line_eq_of_mem_of_mem hOA1 hOA1' hA_l hB_l hAB hAB' ▸ hC_l)
    obtain ⟨B₁, hB1_1, hB1_not⟩ := hB1_ex
    have hpl1 : plane O A₁ B₁ = plane A B C :=
      plane_eq_of_nonCollinear hAB hAB' hC hOA1 hOA1' hB1_not hO1 hA1_1 hB1_1
    have hEF : E ≠ F := fun h => hF (h ▸ right_mem_line D E)
    have hEF' : F ≠ opp E := fun h => hF (h ▸ opp_mem_line (right_mem_line D E))
    -- Pick `C₁ ∈ plane D E F \ plane A B C`
    have hC1_ex : ∃ C₁ ∈ plane D E F, C₁ ∉ plane A B C := by
      by_contra hall
      push Not at hall
      have hD1 := hall D (line_AB_subset_plane hDE hDE' (left_mem_line D E))
      have hE1 := hall E (line_AB_subset_plane hDE hDE' (right_mem_line D E))
      have hF1 := hall F (line_BC_subset_plane hEF hEF' (right_mem_line E F))
      exact hEq (plane_eq_of_nonCollinear hAB hAB' hC hDE hDE' hF hD1 hE1 hF1).symm
    obtain ⟨C₁, hC1_2, hC1_not1⟩ := hC1_ex
    have hOC1 : O ≠ C₁ := fun h => hC1_not1 (h ▸ hO1)
    have hOC1' : C₁ ≠ opp O := fun h => hC1_not1 (h ▸ opp_mem_plane hO1)
    -- Pick `X ∈ plane D E F \ line O C₁`
    have hX_ex : ∃ X ∈ plane D E F, X ∉ line O C₁ := by
      by_contra hall
      push Not at hall
      have hD_l := hall D (line_AB_subset_plane hDE hDE' (left_mem_line D E))
      have hE_l := hall E (line_AB_subset_plane hDE hDE' (right_mem_line D E))
      have hF_l := hall F (line_BC_subset_plane hEF hEF' (right_mem_line E F))
      exact hF (line_eq_of_mem_of_mem hOC1 hOC1' hD_l hE_l hDE hDE' ▸ hF_l)
    obtain ⟨X, hX_2, hX_not_OC1⟩ := hX_ex
    by_cases hX_1 : X ∈ plane A B C
    · exact ⟨X, hX_1, hX_2, fun h => hX_not_OC1 (h ▸ left_mem_line O C₁),
        fun h => hX_not_OC1 (h ▸ opp_mem_line (left_mem_line O C₁))⟩
    · have hC1_not : C₁ ∉ plane O A₁ B₁ := hpl1 ▸ hC1_not1
      have hX_sp : X ∈ space O A₁ B₁ C₁ :=
        (space_eq_univ hOA1 hOA1' hB1_not hC1_not).symm ▸ Set.mem_univ X
      rcases hX_sp with ⟨M, N, hM, hN, hMN, hMN', hX_MN⟩
      have hMN_opp : N ≠ opp M := fun h => hMN' (isOpposite_iff_eq_opp.mpr h)
      -- Project any face point `K` from `C₁` onto `plane O A₁ B₁`
      have hC1X : C₁ ≠ X := fun h => hX_not_OC1 (h ▸ right_mem_line O C₁)
      have hC1X' : X ≠ opp C₁ := fun h => hX_not_OC1 (h ▸ opp_mem_line (right_mem_line O C₁))
      have hdone : ∀ P₀ ∈ plane O A₁ B₁, P₀ ∈ line C₁ X →
          ∃ P₀ : P, P₀ ∈ plane A B C ∧ P₀ ∈ plane D E F ∧ P₀ ≠ O ∧ P₀ ≠ opp O := by
        intro P₀ hP0_1 hP0_C1X
        have hC1O' : O ≠ opp C₁ := fun h => hOC1' (eq_opp_iff_opp_eq.mp h).symm
        refine ⟨P₀, hpl1 ▸ hP0_1,
          line_subset_plane hDE hDE' hF hC1_2 hX_2 hC1X hC1X' hP0_C1X, ?_, ?_⟩
        · intro h
          have hEq := line_eq_of_mem_of_mem hC1X hC1X' (left_mem_line C₁ X) (h ▸ hP0_C1X)
            hOC1.symm hC1O'
          exact hX_not_OC1 (line_comm C₁ O ▸ hEq ▸ right_mem_line C₁ X)
        · intro h
          have hO_C1X : O ∈ line C₁ X := opp_opp O ▸ opp_mem_line (h ▸ hP0_C1X)
          have hEq := line_eq_of_mem_of_mem hC1X hC1X' (left_mem_line C₁ X) hO_C1X
            hOC1.symm hC1O'
          exact hX_not_OC1 (line_comm C₁ O ▸ hEq ▸ right_mem_line C₁ X)
      have hproj : ∀ K ∈ tetrahedronFaces O A₁ B₁ C₁,
          ∃ K₁ ∈ plane O A₁ B₁, K₁ ∈ line C₁ K ∧ C₁ ≠ K ∧ K ≠ opp C₁ := by
        intro K hK
        rcases hK with ((h1 | h1) | h1) | h1
        · have hK_1 : K ∈ plane O A₁ B₁ := triangleInterior_subset_plane h1
          exact ⟨K, hK_1, right_mem_line C₁ K, fun h => hC1_not (h ▸ hK_1),
            fun h => hC1_not (opp_opp C₁ ▸ opp_mem_plane (h ▸ hK_1))⟩
        · obtain ⟨hA1B1, hA1B1', hC1_A1B1, _⟩ := tetrahedron_perm_ABCD hOA1 hOA1' hB1_not hC1_not
          have hB1C1 : B₁ ≠ C₁ := fun h => hC1_A1B1 (h ▸ right_mem_line A₁ B₁)
          have hB1C1' : C₁ ≠ opp B₁ := fun h => hC1_A1B1 (h ▸ opp_mem_line (right_mem_line A₁ B₁))
          have hA1_not_B1C1 : A₁ ∉ line B₁ C₁ := not_mem_line_perm₁' hA1B1 hA1B1' hC1_A1B1
          have hC1A1 : C₁ ≠ A₁ := fun h => hC1_A1B1 (h ▸ left_mem_line A₁ B₁)
          have hC1A1' : A₁ ≠ opp C₁ := fun h =>
            hC1_A1B1 (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line A₁ B₁))
          have hB1_not_C1A1 : B₁ ∉ line C₁ A₁ := not_mem_line_perm₁' hB1C1 hB1C1' hA1_not_B1C1
          obtain ⟨K₁, hC1KK1, hA1K1B1⟩ := exists_betw_of_mem_triangleInterior hC1A1 hC1A1'
            hB1_not_C1A1 (triangleInterior_perm'' B₁ C₁ A₁ ▸ triangleInterior_perm'' A₁ B₁ C₁ ▸ h1)
          have hK1_A1B1 : K₁ ∈ line A₁ B₁ :=
            mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hA1K1B1))))))
          exact ⟨K₁, line_BC_subset_plane hA1B1 hA1B1' hK1_A1B1,
            mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC1KK1))))))),
            (betw_ne_left hC1KK1).symm, betw_ne_opp_mid_left hC1KK1⟩
        · obtain ⟨hA1B1, hA1B1', hC1_A1B1, hO_A1B1C1⟩ :=
            tetrahedron_perm_ABCD hOA1 hOA1' hB1_not hC1_not
          obtain ⟨hB1C1, hB1C1', hO_B1C1, _⟩ :=
            tetrahedron_perm_ABCD hA1B1 hA1B1' hC1_A1B1 hO_A1B1C1
          have hC1O : C₁ ≠ O := hOC1.symm
          have hC1O' : O ≠ opp C₁ := fun h => hOC1' (eq_opp_iff_opp_eq.mp h).symm
          have hB1_not_C1O : B₁ ∉ line C₁ O := not_mem_line_perm₁' hB1C1 hB1C1' hO_B1C1
          obtain ⟨K₁, hC1KK1, hOB1⟩ := exists_betw_of_mem_triangleInterior hC1O hC1O' hB1_not_C1O
            (triangleInterior_perm'' B₁ C₁ O ▸ h1)
          have hOB1_l : O ≠ B₁ := (betw_ne_of_left hOB1).symm
          have hOB1_l' : B₁ ≠ opp O := betw_ne_opp_left hOB1
          exact ⟨K₁, line_CA_subset_plane hOB1_l.symm
              (fun h => hOB1_l' (eq_opp_iff_opp_eq.mp h).symm)
              (line_comm O B₁ ▸ mem_line_iff.mpr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hOB1))))))),
            mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC1KK1))))))),
            (betw_ne_left hC1KK1).symm, betw_ne_opp_mid_left hC1KK1⟩
        · obtain ⟨hA1B1, hA1B1', hC1_A1B1, hO_A1B1C1⟩ :=
            tetrahedron_perm_ABCD hOA1 hOA1' hB1_not hC1_not
          obtain ⟨hB1C1, hB1C1', hO_B1C1, hA1_B1C1O⟩ :=
            tetrahedron_perm_ABCD hA1B1 hA1B1' hC1_A1B1 hO_A1B1C1
          obtain ⟨hC1O, hC1O', hA1_C1O, _⟩ :=
            tetrahedron_perm_ABCD hB1C1 hB1C1' hO_B1C1 hA1_B1C1O
          obtain ⟨K₁, hC1KK1, hOA1_b⟩ := exists_betw_of_mem_triangleInterior hC1O hC1O' hA1_C1O h1
          exact ⟨K₁, line_AB_subset_plane hOA1 hOA1'
              (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hOA1_b))))))),
            mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC1KK1))))))),
            (betw_ne_left hC1KK1).symm, betw_ne_opp_mid_left hC1KK1⟩
      obtain ⟨M₁, hM1_1, hM1_l, hC1M, hC1M'⟩ := hproj M hM
      obtain ⟨N₁, hN1_1, hN1_l, hC1N, hC1N'⟩ := hproj N hN
      by_cases hC1_MN : C₁ ∈ line M N
      · have hEq1 := line_eq_of_mem_of_mem hMN hMN_opp hC1_MN (left_mem_line M N) hC1M hC1M'
        have hEq2 := line_eq_of_mem_of_mem hMN hMN_opp hC1_MN hX_MN hC1X hC1X'
        exact hdone M₁ hM1_1 (hEq2 ▸ hEq1.symm ▸ hM1_l)
      · have hM_l : IsLine (line C₁ M) :=
          ⟨C₁, M, hC1M, fun h => hC1M' (isOpposite_iff_eq_opp.mp h), rfl⟩
        have hN_l : IsLine (line C₁ N) :=
          ⟨C₁, N, hC1N, fun h => hC1N' (isOpposite_iff_eq_opp.mp h), rfl⟩
        have hne : line C₁ M ≠ line C₁ N := by
          intro hEq_l
          have hN_C1M : N ∈ line C₁ M := hEq_l ▸ right_mem_line C₁ N
          have hEq2 := line_eq_of_mem_of_mem hC1M hC1M' (right_mem_line C₁ M) hN_C1M hMN hMN_opp
          exact hC1_MN (hEq2 ▸ left_mem_line C₁ M)
        have hM1N1 : M₁ ≠ N₁ := by
          rintro rfl
          rcases eq_or_eq_opp_of_mem_inter_line hM_l hN_l hne
              (left_mem_line C₁ M) (left_mem_line C₁ N) hM1_l hN1_l with h | h
          · exact hC1_not (h ▸ hM1_1)
          · exact hC1_not (opp_opp C₁ ▸ opp_mem_plane (h ▸ hM1_1))
        have hM1N1' : N₁ ≠ opp M₁ := by
          intro h
          have hM1_C1N : M₁ ∈ line C₁ N := opp_opp M₁ ▸ opp_mem_line (h ▸ hN1_l)
          rcases eq_or_eq_opp_of_mem_inter_line hM_l hN_l hne
              (left_mem_line C₁ M) (left_mem_line C₁ N) hM1_l hM1_C1N with h' | h'
          · exact hC1_not (h' ▸ hM1_1)
          · exact hC1_not (opp_opp C₁ ▸ opp_mem_plane (h' ▸ hM1_1))
        have hC1_pl : C₁ ∈ plane M N C₁ := line_CA_subset_plane hC1M hC1M' (left_mem_line C₁ M)
        have hX_pl : X ∈ plane M N C₁ := line_AB_subset_plane hMN hMN_opp hX_MN
        have hM1_pl : M₁ ∈ plane M N C₁ := line_CA_subset_plane hC1M hC1M' hM1_l
        have hN1_pl : N₁ ∈ plane M N C₁ := line_BC_subset_plane hC1N.symm
          (fun h => hC1N' (eq_opp_iff_opp_eq.mp h).symm) (line_comm C₁ N ▸ hN1_l)
        obtain ⟨P₀, hP0_C1X, hP0_M1N1, _, _⟩ := exists_inter_of_coplanar_lines hMN hMN_opp hC1_MN
          hC1X hC1X' hM1N1 hM1N1' hC1_pl hX_pl hM1_pl hN1_pl
        exact hdone P₀ (line_subset_plane hOA1 hOA1' hB1_not hM1_1 hN1_1 hM1N1 hM1N1' hP0_M1N1)
          hP0_C1X

/-- Theorem 46: Every two planes in space intersect in a straight line. -/
theorem exists_line_inter_planes {A B C D E F : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hDE : D ≠ E) (hDE' : E ≠ opp D) (hF : F ∉ line D E) :
    ∃ R S : P, R ≠ S ∧ S ≠ opp R ∧
      line R S ⊆ plane A B C ∧ line R S ⊆ plane D E F := by
  have hfrom_pt : ∀ O : P, O ∈ plane A B C → O ∈ plane D E F →
      ∃ R S : P, R ≠ S ∧ S ≠ opp R ∧ line R S ⊆ plane A B C ∧ line R S ⊆ plane D E F := by
    intro O hO1 hO2
    obtain ⟨S, hS1, hS2, hSO, hSO'⟩ :=
      exists_inter_of_planes_of_mem hAB hAB' hC hDE hDE' hF hO1 hO2
    exact ⟨O, S, hSO.symm, hSO',
      line_subset_plane hAB hAB' hC hO1 hS1 hSO.symm hSO',
      line_subset_plane hDE hDE' hF hO2 hS2 hSO.symm hSO'⟩
  by_cases hinter : ∃ O : P, O ∈ plane A B C ∧ O ∈ plane D E F
  · obtain ⟨O, hO1, hO2⟩ := hinter
    exact hfrom_pt O hO1 hO2
  · push Not at hinter
    have hA1 : A ∈ plane A B C := line_AB_subset_plane hAB hAB' (left_mem_line A B)
    have hD2 : D ∈ plane D E F := line_AB_subset_plane hDE hDE' (left_mem_line D E)
    have hAD : A ≠ D := fun h => hinter A hA1 (h ▸ hD2)
    have hAD' : ¬ IsOpposite A D := fun h =>
      hinter (opp A) (opp_mem_plane hA1) (isOpposite_iff_eq_opp.mp h ▸ hD2)
    obtain ⟨K, hADK⟩ := exists_betw_of_ne_of_not_isOpposite hAD hAD'
    have hK_not1 : K ∉ plane A B C := fun hK1 => hinter D
      (line_subset_plane hAB hAB' hC hA1 hK1 (betw_ne_of_left hADK).symm (betw_ne_opp_left hADK)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hADK)))))))) hD2
    have hK_not2 : K ∉ plane D E F := fun hK2 => hinter A hA1
      (line_subset_plane hDE hDE' hF hD2 hK2 (betw_ne_right hADK).symm (betw_ne_opp_right hADK)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hADK)))))))
    have hK_not_DE : K ∉ line D E := fun h => hK_not2 (line_AB_subset_plane hDE hDE' h)
    have hKD : K ≠ D := betw_ne_right hADK
    have hKD' : D ≠ opp K := fun h => betw_ne_opp_right hADK (eq_opp_iff_opp_eq.mp h).symm
    have hE_not_KD : E ∉ line K D :=
      fun h => hK_not_DE (mem_line_swap (line_comm K D ▸ h) hDE.symm hDE')
    have hA_KDE : A ∈ plane K D E := line_AB_subset_plane hKD hKD'
      (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (KlineOrder.axiomIII hADK)))))))))
    obtain ⟨E₁, hE1_1, hE1_γ, hE1A, hE1A'⟩ :=
      exists_inter_of_planes_of_mem hAB hAB' hC hKD hKD' hE_not_KD hA1 hA_KDE
    have hDE_γ : D ∈ plane K D E := line_AB_subset_plane hKD hKD' (right_mem_line K D)
    have hE_γ : E ∈ plane K D E := line_BC_subset_plane hDE hDE' (right_mem_line D E)
    have hAE1' : A ≠ opp E₁ := fun h => hE1A' (eq_opp_iff_opp_eq.mp h).symm
    obtain ⟨R, hR_E1A, hR_DE, _, _⟩ := exists_inter_of_coplanar_lines hKD hKD' hE_not_KD
      hE1A hAE1' hDE hDE' hE1_γ hA_KDE hDE_γ hE_γ
    have hR1 : R ∈ plane A B C := line_subset_plane hAB hAB' hC hE1_1 hA1 hE1A hAE1' hR_E1A
    have hR2 : R ∈ plane D E F := line_AB_subset_plane hDE hDE' hR_DE
    exact hfrom_pt R hR1 hR2

end Section6Space

end LeanGeom.Papers.Kline1916
