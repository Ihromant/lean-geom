import LeanGeom.Papers.Kline1916.Plane

/-!
# Kline (1916): Planes in Space and Tetrahedra (Section 6, Theorems 37–39)

Formalization of Theorems 37–39 of:
J. R. Kline, *Double Elliptic Geometry in Terms of Point and Order Alone*,
Annals of Mathematics, Vol. 18, No. 1 (Sep., 1916), pp. 31–44.

## Main Results (`[KlineSpace P]`)
- `exists_not_mem_plane` (Theorem 37)
- `exists_betw_of_mem_tetrahedronInterior` (Theorem 38)
- `not_opp_mem_tetrahedronInterior` (Theorem 39)
-/

namespace LeanGeom.Papers.Kline1916

section Section6Tetrahedra

variable {P : Type*} [KlineSpace P]

/-! ### Collinearity, plane, and triangle-interior helpers -/

theorem not_collinear_of_not_mem_line {A B C : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)
    (hC : C ∉ line A B) : ¬ Collinear A B C := by
  rintro ⟨l, ⟨U, V, hUV, hUV', rfl⟩, hA, hB, hCl⟩
  have hUV_opp : V ≠ opp U := fun h => hUV' (isOpposite_iff_eq_opp.mpr h)
  have hEq : line A B = line U V := line_eq_of_mem_of_mem hUV hUV_opp hA hB hAB hAB'
  exact hC (hEq ▸ hCl)

theorem not_mem_line_of_not_collinear {A B C : P} (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C)
    (hnc : ¬ Collinear A B C) : B ≠ opp A ∧ C ∉ line A B := by
  have hAB' : B ≠ opp A := by
    intro h
    have hAC' : C ≠ opp A := fun h' => hBC (h.trans h'.symm)
    refine hnc ⟨line A C, ⟨A, C, hAC, fun h' => hAC' (isOpposite_iff_eq_opp.mp h'), rfl⟩,
      left_mem_line A C, ?_, right_mem_line A C⟩
    exact h ▸ opp_mem_line (left_mem_line A C)
  refine ⟨hAB', fun hC => hnc ⟨line A B,
    ⟨A, B, hAB, fun h' => hAB' (isOpposite_iff_eq_opp.mp h'), rfl⟩,
    left_mem_line A B, right_mem_line A B, hC⟩⟩

theorem triangleInterior_subset_plane {A B C : P} :
    triangleInterior A B C ⊆ plane A B C := by
  intro X ⟨M, N, hMN, hX⟩
  have hX' : Betw M X N := hX.elim id KlineOrder.axiomIII
  have hM : M ∈ triangleSides A B C := by
    simp only [triangleSides, Set.mem_union]
    rcases hMN with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> tauto
  have hN : N ∈ triangleSides A B C := by
    simp only [triangleSides, Set.mem_union]
    rcases hMN with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
  exact ⟨M, N, hM, hN, (betw_ne_of_left hX').symm, betw_not_isOpposite_left hX',
    mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hX'))))))⟩

private theorem triangleInterior_perm' (A B C : P) :
    triangleInterior A B C = triangleInterior B C A := by
  ext X
  simp only [triangleInterior, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨M, N, hMN, hX⟩ <;> refine ⟨M, N, ?_, hX⟩ <;> tauto

private theorem triangleInterior_swap' (A B C : P) :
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

private theorem not_mem_line_of_mem_triangleInterior {A B C X : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hX : X ∈ triangleInterior A B C) : X ∉ line B C := by
  intro hXBC
  obtain ⟨Q, hAXQ, hBQC⟩ := exists_betw_of_mem_triangleInterior hAB hAB' hC hX
  have hBC : B ≠ C := (betw_ne_of_left hBQC).symm
  have hBC' : C ≠ opp B := betw_ne_opp_left hBQC
  have hXQ : X ≠ Q := (betw_ne_right hAXQ).symm
  have hXQ' : Q ≠ opp X := betw_ne_opp_right hAXQ
  have hQ_BC : Q ∈ line B C :=
    mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBQC))))))
  have hEq : line X Q = line B C := line_eq_of_mem_of_mem hBC hBC' hXBC hQ_BC hXQ hXQ'
  have hA_BC : A ∈ line B C := hEq ▸ mem_line_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAXQ)))))
  have hEq2 : line A B = line B C := line_eq_of_mem_of_mem hBC hBC' hA_BC (left_mem_line B C)
    hAB hAB'
  exact hC (hEq2 ▸ right_mem_line B C)

private theorem not_mem_plane_of_not_mem_plane {A B C D : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C) :
    A ∉ plane B C D := by
  intro hA
  have hBC : B ≠ C := fun h => hC (h ▸ right_mem_line A B)
  have hBC' : C ≠ opp B := fun h => hC (h ▸ opp_mem_line (right_mem_line A B))
  have hD_not_BC : D ∉ line B C := fun h => hD (line_BC_subset_plane hBC hBC' h)
  have hEq : plane A B C = plane B C D := plane_eq_of_nonCollinear hBC hBC' hD_not_BC hAB hAB' hC
    hA (line_AB_subset_plane hBC hBC' (left_mem_line B C))
    (line_AB_subset_plane hBC hBC' (right_mem_line B C))
  have hBD : B ≠ D := fun h => hD_not_BC (h ▸ left_mem_line B C)
  have hBD' : D ≠ opp B := fun h => hD_not_BC (h ▸ opp_mem_line (left_mem_line B C))
  exact hD (hEq ▸ line_CA_subset_plane hBD.symm (fun h => hBD' (eq_opp_iff_opp_eq.mp h).symm)
    (left_mem_line D B))

private theorem mem_triangleInterior_of_betw_interior_side {B C D G K P₀ : P}
    (hBC : B ≠ C) (hBC' : C ≠ opp B) (hD : D ∉ line B C)
    (hG : G ∈ triangleInterior B C D) (hBKC : Betw B K C) (hKPG : Betw K P₀ G) :
    P₀ ∈ triangleInterior B C D := by
  have hCD : C ≠ D := fun h => hD (h ▸ right_mem_line B C)
  have hCD' : D ≠ opp C := fun h => hD (h ▸ opp_mem_line (right_mem_line B C))
  have hDB : D ≠ B := fun h => hD (h ▸ left_mem_line B C)
  have hDB' : B ≠ opp D := fun h => hD (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line B C))
  have hC_not_DB : C ∉ line D B := by
    intro hCDB
    have hEq := line_eq_of_mem_of_mem hDB hDB' (right_mem_line D B) hCDB hBC hBC'
    exact hD (hEq ▸ left_mem_line D B)
  have hG_DBC : G ∈ triangleInterior D B C := by
    rwa [triangleInterior_perm', triangleInterior_perm'] at hG
  obtain ⟨Q, hDGQ, hBQC⟩ := exists_betw_of_mem_triangleInterior hDB hDB' hC_not_DB hG_DBC
  by_cases hKQ : K = Q
  · subst hKQ
    have hD_P₀_K : Betw D P₀ K :=
      KlineOrder.axiomIII (KlineOrder.axiomV hKPG (KlineOrder.axiomIII hDGQ))
    have hP₀_DBC : P₀ ∈ triangleInterior D B C :=
      mem_triangleInterior_of_betw_betw hDB hDB' hC_not_DB hD_P₀_K hBKC
    rwa [triangleInterior_perm'] at hP₀_DBC
  · have hK_not_QG : K ∉ line Q G := by
      intro hKQG
      have hQG : Q ≠ G := betw_ne_right hDGQ
      have hQG' : G ≠ opp Q := fun h => betw_ne_opp_right hDGQ (eq_opp_iff_opp_eq.mp h).symm
      have hQ_BC : Q ∈ line B C :=
        mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBQC))))))
      have hK_BC : K ∈ line B C :=
        mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBKC))))))
      have hKQ' : Q ≠ opp K := by
        rintro rfl
        exact not_betw_opp_mid hBKC hBQC
      have hEq1 := line_eq_of_mem_of_mem hQG hQG' hKQG (left_mem_line Q G) hKQ hKQ'
      have hEq2 := line_eq_of_mem_of_mem hBC hBC' hK_BC hQ_BC hKQ hKQ'
      exact hD (hEq2 ▸ hEq1 ▸ mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomIII hDGQ)))))))))
    have hKQ' : Q ≠ opp K := fun h => not_betw_opp_mid hBKC (h ▸ hBQC)
    obtain ⟨F, hF⟩ := exists_betw_mid hKQ hKQ'
    obtain ⟨R, hDPR, hKRQ⟩ := KlinePasch.axiomVII hK_not_QG (KlineOrder.axiomIII hDGQ)
      (KlineOrder.axiomIII hKPG) ⟨F, hF⟩
    have hBRC : Betw B R C := by
      rcases betw_or_betw_of_betw_betw_left hBKC hBQC hKQ with hBKQ | hBQK
      · exact KlineOrder.axiomV (KlineOrder.axiomIII (KlineOrder.axiomV
          (KlineOrder.axiomIII hKRQ) (KlineOrder.axiomIII hBKQ))) hBQC
      · exact KlineOrder.axiomV (KlineOrder.axiomIII (KlineOrder.axiomV
          hKRQ (KlineOrder.axiomIII hBQK))) hBKC
    have hP₀_DBC : P₀ ∈ triangleInterior D B C :=
      mem_triangleInterior_of_betw_betw hDB hDB' hC_not_DB hDPR hBRC
    rwa [triangleInterior_perm'] at hP₀_DBC

/-! ### Theorem 37: Existence of a point outside any plane -/

/-- Theorem 37: For any plane `plane K E F` (with `K ≠ E`, `E ≠ opp K`, `F ∉ line K E`),
there exists a point not in `plane K E F`. -/
theorem exists_not_mem_plane {K E F : P} (hKE : K ≠ E) (hKE' : E ≠ opp K)
    (hF : F ∉ line K E) : ∃ D : P, D ∉ plane K E F := by
  have hEF : E ≠ F := fun h => hF (h ▸ right_mem_line K E)
  have hKF : K ≠ F := fun h => hF (h ▸ left_mem_line K E)
  have hnc : ¬ Collinear K E F := not_collinear_of_not_mem_line hKE hKE' hF
  obtain ⟨A, B, C, D, hAB, hBC, hAC, hncABC, hD⟩ :=
    KlineSpace.axiomVIII ⟨K, E, F, hKE, hEF, hKF, hnc⟩
  obtain ⟨hAB', hC⟩ := not_mem_line_of_not_collinear hAB hBC hAC hncABC
  by_contra hall
  push Not at hall
  have hEq : plane A B C = plane K E F :=
    plane_eq_of_nonCollinear hKE hKE' hF hAB hAB' hC (hall A) (hall B) (hall C)
  exact hD (hEq ▸ hall D)

/-! ### Theorem 38: Line from a vertex through an interior point meets the opposite face -/

private theorem exists_betw_of_faces_ABC_BCD {A B C D O F G : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hF : F ∈ triangleInterior A B C) (hG : G ∈ triangleInterior B C D) (hFOG : Betw F O G) :
    ∃ P₀ ∈ triangleInterior B C D, Betw A O P₀ := by
  obtain ⟨K, hAFK, hBKC⟩ := exists_betw_of_mem_triangleInterior hAB hAB' hC hF
  have hBC : B ≠ C := (betw_ne_of_left hBKC).symm
  have hBC' : C ≠ opp B := betw_ne_opp_left hBKC
  have hD_not_BC : D ∉ line B C := fun h => hD (line_BC_subset_plane hBC hBC' h)
  have hA_not_BCD : A ∉ plane B C D := not_mem_plane_of_not_mem_plane hAB hAB' hC hD
  have hG_not_KF : G ∉ line K F := by
    intro hGKF
    have hKF : K ≠ F := betw_ne_right hAFK
    have hKF' : F ≠ opp K := fun h => betw_ne_opp_right hAFK (eq_opp_iff_opp_eq.mp h).symm
    have hDB : D ≠ B := fun h => hD_not_BC (h ▸ left_mem_line B C)
    have hDB' : B ≠ opp D := fun h =>
      hD_not_BC (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line B C))
    have hC_not_DB : C ∉ line D B := fun h =>
      hD_not_BC (line_eq_of_mem_of_mem hDB hDB' (right_mem_line D B) h hBC hBC' ▸
        left_mem_line D B)
    have hG_not_BC : G ∉ line B C :=
      not_mem_line_of_mem_triangleInterior hDB hDB' hC_not_DB
        (triangleInterior_perm' C D B ▸ triangleInterior_perm' B C D ▸ hG)
    have hKG : K ≠ G := fun h => hG_not_BC (h ▸ mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBKC)))))))
    have hKG' : G ≠ opp K := fun h => hG_not_BC (h ▸ opp_mem_line (mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBKC))))))))
    have hEq := line_eq_of_mem_of_mem hKF hKF' (left_mem_line K F) hGKF hKG hKG'
    have hA_KG : A ∈ line K G := hEq ▸ mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomIII hAFK))))))))
    have hK_BCD : K ∈ plane B C D := line_AB_subset_plane hBC hBC'
      (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBKC)))))))
    have hG_BCD : G ∈ plane B C D := triangleInterior_subset_plane hG
    exact hA_not_BCD (line_subset_plane hBC hBC' hD_not_BC hK_BCD hG_BCD hKG hKG' hA_KG)
  have hGK : G ≠ K := fun h => hG_not_KF (h ▸ left_mem_line K F)
  have hGK' : K ≠ opp G :=
    fun h => hG_not_KF (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line K F))
  obtain ⟨M, hM⟩ := exists_betw_mid hGK hGK'
  obtain ⟨P₀, hAOP, hGPK⟩ := KlinePasch.axiomVII hG_not_KF (KlineOrder.axiomIII hAFK) hFOG ⟨M, hM⟩
  exact ⟨P₀, mem_triangleInterior_of_betw_interior_side hBC hBC' hD_not_BC hG hBKC
    (KlineOrder.axiomIII hGPK), hAOP⟩

private theorem exists_betw_of_faces_ABC_ACD {A B C D O F G : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hF : F ∈ triangleInterior A B C) (hG : G ∈ triangleInterior A C D) (hFOG : Betw F O G) :
    ∃ P₀ ∈ triangleInterior B C D, Betw A O P₀ := by
  obtain ⟨K, hAFK, hBKC⟩ := exists_betw_of_mem_triangleInterior hAB hAB' hC hF
  have hAC : A ≠ C := fun h => hC (h ▸ left_mem_line A B)
  have hAC' : C ≠ opp A := fun h => hC (h ▸ opp_mem_line (left_mem_line A B))
  have hD_not_AC : D ∉ line A C := fun h =>
    hD (line_CA_subset_plane hAC.symm (fun h' => hAC' (eq_opp_iff_opp_eq.mp h').symm)
      (line_comm A C ▸ h))
  obtain ⟨L, hAGL, hCLD⟩ := exists_betw_of_mem_triangleInterior hAC hAC' hD_not_AC hG
  have hB_not_ACD : B ∉ plane A C D := by
    intro hB
    have hEq := plane_eq_of_nonCollinear hAC hAC' hD_not_AC hAB hAB' hC
      (line_AB_subset_plane hAC hAC' (left_mem_line A C)) hB
      (line_AB_subset_plane hAC hAC' (right_mem_line A C))
    have hAD : A ≠ D := fun h => hD_not_AC (h ▸ left_mem_line A C)
    have hAD' : D ≠ opp A := fun h => hD_not_AC (h ▸ opp_mem_line (left_mem_line A C))
    exact hD (hEq ▸ line_CA_subset_plane hAD.symm (fun h => hAD' (eq_opp_iff_opp_eq.mp h).symm)
      (left_mem_line D A))
  have hK_not_ACD : K ∉ plane A C D := by
    intro hK
    have hC_ACD : C ∈ plane A C D := line_AB_subset_plane hAC hAC' (right_mem_line A C)
    have hCK : C ≠ K := betw_ne_right hBKC
    have hCK' : K ≠ opp C := fun h => betw_ne_opp_right hBKC (eq_opp_iff_opp_eq.mp h).symm
    exact hB_not_ACD (line_subset_plane hAC hAC' hD_not_AC hC_ACD hK hCK hCK'
      (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (KlineOrder.axiomIII hBKC))))))))))
  have hG_not_KF : G ∉ line K F := by
    intro hGKF
    have hKF : K ≠ F := betw_ne_right hAFK
    have hKF' : F ≠ opp K := fun h => betw_ne_opp_right hAFK (eq_opp_iff_opp_eq.mp h).symm
    have hAG : A ≠ G := (betw_ne_left hAGL).symm
    have hAG' : G ≠ opp A := betw_ne_opp_mid_left hAGL
    have hA_KF : A ∈ line K F := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomIII hAFK))))))))
    have hEq := line_eq_of_mem_of_mem hKF hKF' hA_KF hGKF hAG hAG'
    have hA_ACD : A ∈ plane A C D := line_AB_subset_plane hAC hAC' (left_mem_line A C)
    have hG_ACD : G ∈ plane A C D := triangleInterior_subset_plane hG
    exact hK_not_ACD (line_subset_plane hAC hAC' hD_not_AC hA_ACD hG_ACD hAG hAG'
      (hEq ▸ left_mem_line K F))
  have hGK : G ≠ K := fun h => hG_not_KF (h ▸ left_mem_line K F)
  have hGK' : K ≠ opp G := fun h =>
    hG_not_KF (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line K F))
  obtain ⟨M₁, hM₁⟩ := exists_betw_mid hGK hGK'
  obtain ⟨M, hAOM, hGMK⟩ := KlinePasch.axiomVII hG_not_KF (KlineOrder.axiomIII hAFK) hFOG ⟨M₁, hM₁⟩
  have hK_not_LG : K ∉ line L G := by
    intro hKLG
    have hLG : L ≠ G := betw_ne_right hAGL
    have hLG' : G ≠ opp L := fun h => betw_ne_opp_right hAGL (eq_opp_iff_opp_eq.mp h).symm
    have hL_ACD : L ∈ plane A C D := line_BC_subset_plane
      (betw_ne_of_left hCLD).symm (betw_ne_opp_left hCLD)
      (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hCLD)))))))
    have hG_ACD : G ∈ plane A C D := triangleInterior_subset_plane hG
    exact hK_not_ACD (line_subset_plane hAC hAC' hD_not_AC hL_ACD hG_ACD hLG hLG' hKLG)
  have hKL : K ≠ L := fun h => hK_not_LG (h ▸ left_mem_line L G)
  have hKL' : L ≠ opp K := fun h =>
    hK_not_LG (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line L G))
  obtain ⟨M₂, hM₂⟩ := exists_betw_mid hKL hKL'
  obtain ⟨P₀, hAMP, hKPL⟩ := KlinePasch.axiomVII hK_not_LG (KlineOrder.axiomIII hAGL) hGMK ⟨M₂, hM₂⟩
  exact ⟨P₀, ⟨K, L, Or.inl ⟨hBKC, hCLD⟩, Or.inl hKPL⟩, KlineOrder.axiomV hAOM hAMP⟩

/-- Theorem 38: If `O ∈ tetrahedronInterior A B C D`, then there exists
`P₀ ∈ triangleInterior B C D` such that `Betw A O P₀`. -/
theorem exists_betw_of_mem_tetrahedronInterior {A B C D O : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hO : O ∈ tetrahedronInterior A B C D) :
    ∃ P₀ ∈ triangleInterior B C D, Betw A O P₀ := by
  have hAC : A ≠ C := fun h => hC (h ▸ left_mem_line A B)
  have hAC' : C ≠ opp A := fun h => hC (h ▸ opp_mem_line (left_mem_line A B))
  have hAD : A ≠ D := fun h => hD (h ▸ line_AB_subset_plane hAB hAB' (left_mem_line A B))
  have hAD' : D ≠ opp A := fun h =>
    hD (h ▸ opp_mem_plane (line_AB_subset_plane hAB hAB' (left_mem_line A B)))
  have hD_not_AB : D ∉ line A B := fun h => hD (line_AB_subset_plane hAB hAB' h)
  have hD_not_AC : D ∉ line A C := fun h =>
    hD (line_CA_subset_plane hAC.symm (fun h' => hAC' (eq_opp_iff_opp_eq.mp h').symm)
      (line_comm A C ▸ h))
  have hC_not_AB : C ∉ line A B := hC
  have hB_not_AC : B ∉ line A C := by
    intro hBAC
    have hEq := line_eq_of_mem_of_mem hAC hAC' (left_mem_line A C) hBAC hAB hAB'
    exact hC (hEq ▸ right_mem_line A C)
  have hC_not_AD : C ∉ line A D := by
    intro hCAD
    have hEq := line_eq_of_mem_of_mem hAD hAD' (left_mem_line A D) hCAD hAC hAC'
    exact hD_not_AC (hEq ▸ right_mem_line A D)
  have hB_not_ACD : B ∉ plane A C D := by
    intro hB
    have hEq := plane_eq_of_nonCollinear hAC hAC' hD_not_AC hAB hAB' hC
      (line_AB_subset_plane hAC hAC' (left_mem_line A C)) hB
      (line_AB_subset_plane hAC hAC' (right_mem_line A C))
    exact hD (hEq ▸ line_CA_subset_plane hAD.symm (fun h => hAD' (eq_opp_iff_opp_eq.mp h).symm)
      (left_mem_line D A))
  have hC_not_ABD : C ∉ plane A B D := by
    intro hC'
    have hEq := plane_eq_of_nonCollinear hAB hAB' hD_not_AB hAB hAB' hC
      (line_AB_subset_plane hAB hAB' (left_mem_line A B))
      (line_AB_subset_plane hAB hAB' (right_mem_line A B)) hC'
    exact hD (hEq ▸ line_CA_subset_plane hAD.symm (fun h => hAD' (eq_opp_iff_opp_eq.mp h).symm)
      (left_mem_line D A))
  rcases hO with ⟨F, G, hFG, hO⟩
  have hFOG : Betw F O G := hO.elim id KlineOrder.axiomIII
  rcases hFG with ⟨hF, hG⟩ | ⟨hF, hG⟩ | ⟨hF, hG⟩ | ⟨hF, hG⟩ | ⟨hF, hG⟩ | ⟨hF, hG⟩
  · exact exists_betw_of_faces_ABC_BCD hAB hAB' hC hD hF hG hFOG
  · exact exists_betw_of_faces_ABC_ACD hAB hAB' hC hD hF
      (triangleInterior_perm' A C D ▸ triangleInterior_perm' C D A ▸ hG) hFOG
  · have hD_not_ACB : D ∉ plane A C B := by
      rwa [plane_perm A B C, plane_perm B C A, plane_swap C A B] at hD
    have hF' : F ∈ triangleInterior A C B := by
      rwa [triangleInterior_perm' A B C, triangleInterior_perm' B C A,
        triangleInterior_swap' C A B] at hF
    have hG' : G ∈ triangleInterior A B D := by
      rwa [triangleInterior_perm' D A B] at hG
    obtain ⟨P₀, hP₀, hAOP⟩ :=
      exists_betw_of_faces_ABC_ACD hAC hAC' hB_not_AC hD_not_ACB hF' hG' hFOG
    exact ⟨P₀, triangleInterior_swap' C B D ▸ hP₀, hAOP⟩
  · obtain ⟨P₀, hP₀, hAOP⟩ := exists_betw_of_faces_ABC_BCD hAC hAC' hD_not_AC hB_not_ACD
      (triangleInterior_perm' A C D ▸ triangleInterior_perm' C D A ▸ hG)
      (triangleInterior_perm' B C D ▸ hF) (KlineOrder.axiomIII hFOG)
    exact ⟨P₀, triangleInterior_perm' B C D ▸ hP₀, hAOP⟩
  · have hB_not_AD : B ∉ line A D := fun h => hD_not_AB
      (line_eq_of_mem_of_mem hAD hAD' (left_mem_line A D) h hAB hAB' ▸ right_mem_line A D)
    have hDB : D ≠ B := fun h => hB_not_AD (h ▸ right_mem_line A D)
    have hDB' : B ≠ opp D := fun h => hB_not_AD (h ▸ opp_mem_line (right_mem_line A D))
    have hC_not_ADB : C ∉ plane A D B := by
      intro hC'
      have hEq := plane_eq_of_nonCollinear hAD hAD' hB_not_AD hAB hAB' hC
        (line_AB_subset_plane hAD hAD' (left_mem_line A D))
        (line_BC_subset_plane hDB hDB' (right_mem_line D B)) hC'
      exact hD (hEq ▸ line_AB_subset_plane hAD hAD' (right_mem_line A D))
    obtain ⟨P₀, hP₀, hAOP⟩ := exists_betw_of_faces_ABC_BCD hAD hAD' hB_not_AD hC_not_ADB
      (triangleInterior_swap' D A B ▸ hG)
      (triangleInterior_perm' C D B ▸ triangleInterior_perm' B C D ▸ hF)
      (KlineOrder.axiomIII hFOG)
    exact ⟨P₀, triangleInterior_perm' D B C ▸ hP₀, hAOP⟩
  · obtain ⟨P₀, hP₀, hAOP⟩ := exists_betw_of_faces_ABC_ACD hAC hAC' hD_not_AC hB_not_ACD
      (triangleInterior_perm' A C D ▸ triangleInterior_perm' C D A ▸ hF)
      (triangleInterior_swap' A D B ▸ triangleInterior_perm' D A B ▸ hG) hFOG
    exact ⟨P₀, triangleInterior_perm' B C D ▸ hP₀, hAOP⟩

/-! ### Theorem 39: A point and its opposite do not both lie in the same tetrahedron -/

/-- Theorem 39: A point and its opposite cannot both lie in the interior of the same
tetrahedron. -/
theorem not_opp_mem_tetrahedronInterior {A B C D O : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B) (hD : D ∉ plane A B C)
    (hO : O ∈ tetrahedronInterior A B C D) : opp O ∉ tetrahedronInterior A B C D := by
  intro hO'
  obtain ⟨F, hF_int, hAOF⟩ := exists_betw_of_mem_tetrahedronInterior hAB hAB' hC hD hO
  obtain ⟨G, hG_int, hAO'G⟩ := exists_betw_of_mem_tetrahedronInterior hAB hAB' hC hD hO'
  have hBC : B ≠ C := fun h => hC (h ▸ right_mem_line A B)
  have hBC' : C ≠ opp B := fun h => hC (h ▸ opp_mem_line (right_mem_line A B))
  have hD_not_BC : D ∉ line B C := fun h => hD (line_BC_subset_plane hBC hBC' h)
  have hA_not_BCD : A ∉ plane B C D := not_mem_plane_of_not_mem_plane hAB hAB' hC hD
  have hAO : A ≠ O := (betw_ne_left hAOF).symm
  have hAO' : O ≠ opp A := betw_ne_opp_mid_left hAOF
  have hF_AO : F ∈ line A O :=
    mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAOF)))))))
  have hG_AO : G ∈ line A O :=
    mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (betw_opp_mid_swap hAO'G))))))))
  by_cases hFG : F = G
  · subst hFG
    exact not_betw_opp_mid hAOF hAO'G
  by_cases hFG' : F = opp G
  · subst hFG'
    exact not_opp_mem_triangleInterior hBC hBC' hD_not_BC hG_int hF_int
  have hEq : line F G = line A O :=
    line_eq_of_mem_of_mem hAO hAO' hF_AO hG_AO hFG (fun h => hFG' (eq_opp_iff_opp_eq.mp h).symm)
  exact hA_not_BCD (line_subset_plane hBC hBC' hD_not_BC
    (triangleInterior_subset_plane hF_int) (triangleInterior_subset_plane hG_int)
    hFG (fun h => hFG' (eq_opp_iff_opp_eq.mp h).symm) (hEq ▸ left_mem_line A O))

end Section6Tetrahedra

end LeanGeom.Papers.Kline1916
