import LeanGeom.Papers.Kline1916.Triangles

/-!
# Kline (1916): Planes and Coplanar Lines (Section 5, Theorems 33–36)

Formalization of Theorems 33–36 of:
J. R. Kline, *Double Elliptic Geometry in Terms of Point and Order Alone*,
Annals of Mathematics, Vol. 18, No. 1 (Sep., 1916), pp. 31–44.

## Main Results (`[KlinePlane P]`)
- `exists_mem_triangleBoundary_of_mem_plane` (Theorem 33)
- `plane_eq_of_nonCollinear` (Theorem 34)
- `line_subset_plane` (Theorem 35)
- `exists_inter_of_coplanar_lines` (Theorem 36)
-/

namespace LeanGeom.Papers.Kline1916

section Section5Plane

variable {P : Type*} [KlinePlane P]

/-! ### Helper lemmas for triangles and symmetry -/

private theorem not_mem_line_perm₁ {A B C : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)
    (hC : C ∉ line A B) : A ∉ line B C := by
  intro hABC
  have hBC : B ≠ C := fun h => hC (h ▸ right_mem_line A B)
  have hBC' : C ≠ opp B := fun h => hC (h ▸ opp_mem_line (right_mem_line A B))
  have hEq := line_eq_of_mem_of_mem hBC hBC' hABC (left_mem_line B C) hAB hAB'
  exact hC (hEq ▸ right_mem_line B C)

private theorem not_mem_line_perm₂ {A B C : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)
    (hC : C ∉ line A B) : B ∉ line C A := by
  have hBC : B ≠ C := fun h => hC (h ▸ right_mem_line A B)
  have hBC' : C ≠ opp B := fun h => hC (h ▸ opp_mem_line (right_mem_line A B))
  exact not_mem_line_perm₁ hBC hBC' (not_mem_line_perm₁ hAB hAB' hC)

private theorem not_mem_line_swap {A B C : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)
    (hC : C ∉ line A B) : B ∉ line A C := by
  rw [line_comm]
  exact not_mem_line_perm₂ hAB hAB' hC

private theorem segment_comm (A B : P) : segment A B = segment B A := by
  ext X
  exact ⟨KlineOrder.axiomIII, KlineOrder.axiomIII⟩

private theorem triangleSides_perm (A B C : P) :
    triangleSides A B C = triangleSides B C A := by
  ext X
  simp only [triangleSides, Set.mem_union]
  tauto

private theorem triangleBoundary_perm (A B C : P) :
    triangleBoundary A B C = triangleBoundary B C A := by
  ext X
  simp only [triangleBoundary, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    triangleSides_perm A B C]
  tauto

private theorem triangleInterior_perm (A B C : P) :
    triangleInterior A B C = triangleInterior B C A := by
  ext X
  simp only [triangleInterior, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨M, N, hMN, hX⟩ <;> refine ⟨M, N, ?_, hX⟩ <;> tauto

private theorem triangleBoundary_swap (A B C : P) :
    triangleBoundary A B C = triangleBoundary B A C := by
  ext X
  simp only [triangleBoundary, triangleSides, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, segment_comm B A, segment_comm A C, segment_comm C B]
  tauto

private theorem mem_triangleBoundary_of_mem_sides {A B C X : P}
    (hX : X ∈ triangleSides A B C) : X ∈ triangleBoundary A B C :=
  Or.inr hX

private theorem mem_triangleBoundary_left (A B C : P) : A ∈ triangleBoundary A B C :=
  Or.inl (Or.inl rfl)

private theorem mem_triangleBoundary_mid (A B C : P) : B ∈ triangleBoundary A B C :=
  Or.inl (Or.inr (Or.inl rfl))

private theorem mem_triangleBoundary_right (A B C : P) : C ∈ triangleBoundary A B C :=
  Or.inl (Or.inr (Or.inr rfl))

/-! ### Theorem 33: Line through a plane point and a side point meets the perimeter again -/

private theorem exists_mem_boundary_of_mem_line_AB {A B C O P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hO : O ∈ line A B) (hP : P₀ ∈ triangleSides A B C)
    (hOP : O ≠ P₀) (hOP' : P₀ ≠ opp O) :
    ∃ Q ∈ triangleBoundary A B C, Q ∈ line O P₀ ∧ Q ≠ P₀ := by
  rcases hP with (hPAB | hPBC) | hPCA
  · have hEq : line O P₀ = line A B := line_eq_of_mem_of_mem hAB hAB' hO
      (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hPAB))))))) hOP hOP'
    exact ⟨A, mem_triangleBoundary_left A B C, hEq.symm ▸ left_mem_line A B,
      (betw_ne_left hPAB).symm⟩
  · have hP_not_AB : P₀ ∉ line A B := by
      intro hPAB
      have hBC : B ≠ C := (betw_ne_of_left hPBC).symm
      have hBC' : C ≠ opp B := betw_ne_opp_left hPBC
      have hne : line A B ≠ line B C := fun h => hC (h ▸ right_mem_line B C)
      have hAB_l : IsLine (line A B) :=
        ⟨A, B, hAB, fun h => hAB' (isOpposite_iff_eq_opp.mp h), rfl⟩
      have hBC_l : IsLine (line B C) :=
        ⟨B, C, hBC, fun h => hBC' (isOpposite_iff_eq_opp.mp h), rfl⟩
      have hP_BC : P₀ ∈ line B C := mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hPBC))))))
      rcases eq_or_eq_opp_of_mem_inter_line hAB_l hBC_l hne
          (right_mem_line A B) (left_mem_line B C) hPAB hP_BC with rfl | rfl
      · exact betw_ne_left hPBC rfl
      · exact betw_ne_opp_mid_left hPBC rfl
    rw [mem_line_iff] at hO
    rcases hO with rfl | rfl | rfl | rfl | hOAB | hAOB | hABO | hAO'B
    · exact ⟨O, mem_triangleBoundary_left O B C, left_mem_line O P₀, hOP⟩
    · exact ⟨A, mem_triangleBoundary_left A B C,
        by simpa [opp_opp] using opp_mem_line (left_mem_line (opp A) P₀),
        fun h => hP_not_AB (h ▸ left_mem_line A B)⟩
    · exact ⟨O, mem_triangleBoundary_mid A O C, left_mem_line O P₀, hOP⟩
    · exact ⟨B, mem_triangleBoundary_mid A B C,
        by simpa [opp_opp] using opp_mem_line (left_mem_line (opp B) P₀),
        fun h => hP_not_AB (h ▸ right_mem_line A B)⟩
    · obtain ⟨G, hPGO, hAGC⟩ := pasch_inner (line_comm A B ▸ hC)
        (KlineOrder.axiomIII hOAB) hPBC
      exact ⟨G, mem_triangleBoundary_of_mem_sides (Or.inr (KlineOrder.axiomIII hAGC)),
        line_comm P₀ O ▸ mem_line_iff.mpr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hPGO)))))),
        betw_ne_left hPGO⟩
    · exact ⟨O, mem_triangleBoundary_of_mem_sides (Or.inl (Or.inl hAOB)),
        left_mem_line O P₀, hOP⟩
    · have hBAO' : Betw B A (opp O) := betw_opp_right hABO
      obtain ⟨G, hPGO', hAGC⟩ := pasch_inner (line_comm A B ▸ hC) hBAO' hPBC
      exact ⟨G, mem_triangleBoundary_of_mem_sides (Or.inr (KlineOrder.axiomIII hAGC)),
        line_opp_left O P₀ ▸ line_comm P₀ (opp O) ▸ mem_line_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hPGO')))))),
        betw_ne_left hPGO'⟩
    · exact ⟨opp O, mem_triangleBoundary_of_mem_sides (Or.inl (Or.inl hAO'B)),
        opp_mem_line (left_mem_line O P₀), hOP'.symm⟩
  · have hP_not_AB : P₀ ∉ line A B := by
      intro hPAB
      have hAC : A ≠ C := betw_ne_of_left hPCA
      have hAC' : C ≠ opp A := fun h => betw_ne_opp_left hPCA (eq_opp_iff_opp_eq.mp h).symm
      have hne : line A B ≠ line A C := fun h => hC (h ▸ right_mem_line A C)
      have hAB_l : IsLine (line A B) :=
        ⟨A, B, hAB, fun h => hAB' (isOpposite_iff_eq_opp.mp h), rfl⟩
      have hAC_l : IsLine (line A C) :=
        ⟨A, C, hAC, fun h => hAC' (isOpposite_iff_eq_opp.mp h), rfl⟩
      have hP_AC : P₀ ∈ line A C := mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomIII hPCA)))))))
      rcases eq_or_eq_opp_of_mem_inter_line hAB_l hAC_l hne
          (left_mem_line A B) (left_mem_line A C) hPAB hP_AC with rfl | rfl
      · exact betw_ne_right hPCA rfl
      · exact betw_ne_opp_right hPCA (opp_opp A).symm
    rw [mem_line_iff] at hO
    rcases hO with rfl | rfl | rfl | rfl | hOAB | hAOB | hABO | hAO'B
    · exact ⟨O, mem_triangleBoundary_left O B C, left_mem_line O P₀, hOP⟩
    · exact ⟨A, mem_triangleBoundary_left A B C,
        by simpa [opp_opp] using opp_mem_line (left_mem_line (opp A) P₀),
        fun h => hP_not_AB (h ▸ left_mem_line A B)⟩
    · exact ⟨O, mem_triangleBoundary_mid A O C, left_mem_line O P₀, hOP⟩
    · exact ⟨B, mem_triangleBoundary_mid A B C,
        by simpa [opp_opp] using opp_mem_line (left_mem_line (opp B) P₀),
        fun h => hP_not_AB (h ▸ right_mem_line A B)⟩
    · have hABO' : Betw A B (opp O) := betw_opp_right (KlineOrder.axiomIII hOAB)
      obtain ⟨G, hPGO', hBGC⟩ := pasch_inner hC hABO' (KlineOrder.axiomIII hPCA)
      exact ⟨G, mem_triangleBoundary_of_mem_sides (Or.inl (Or.inr hBGC)),
        line_opp_left O P₀ ▸ line_comm P₀ (opp O) ▸ mem_line_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hPGO')))))),
        betw_ne_left hPGO'⟩
    · exact ⟨O, mem_triangleBoundary_of_mem_sides (Or.inl (Or.inl hAOB)),
        left_mem_line O P₀, hOP⟩
    · obtain ⟨G, hPGO, hBGC⟩ := pasch_inner hC hABO (KlineOrder.axiomIII hPCA)
      exact ⟨G, mem_triangleBoundary_of_mem_sides (Or.inl (Or.inr hBGC)),
        line_comm P₀ O ▸ mem_line_iff.mpr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hPGO)))))),
        betw_ne_left hPGO⟩
    · exact ⟨opp O, mem_triangleBoundary_of_mem_sides (Or.inl (Or.inl hAO'B)),
        opp_mem_line (left_mem_line O P₀), hOP'.symm⟩

private theorem exists_mem_boundary_of_mem_interior_AB {A B C O P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hO : O ∈ triangleInterior A B C) (hP : P₀ ∈ segment A B) :
    ∃ Q ∈ triangleBoundary A B C, Q ∈ line O P₀ ∧ Q ≠ P₀ := by
  have hCA : C ≠ A := fun h => hC (h ▸ left_mem_line A B)
  have hCA' : A ≠ opp C := fun h =>
    hC (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line A B))
  have hB_CA : B ∉ line C A := not_mem_line_perm₂ hAB hAB' hC
  have hO' : O ∈ triangleInterior C A B := by
    rwa [triangleInterior_perm, triangleInterior_perm] at hO
  obtain ⟨R, hCOR, hARB⟩ := exists_betw_of_mem_triangleInterior hCA hCA' hB_CA hO'
  by_cases hPR : P₀ = R
  · subst hPR
    exact ⟨C, mem_triangleBoundary_right A B C,
      mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hCOR))))),
      fun h => hC (h ▸ mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hP)))))))⟩
  · rcases betw_or_betw_of_betw_betw_left hP hARB hPR with hAPR | hARP
    · have hBRP : Betw B R P₀ := KlineOrder.axiomIII (betw_trans_right hAPR hARB)
      have hBR_eq : line B R = line A B := line_eq_of_mem_of_mem hAB hAB'
        (right_mem_line A B)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hARB)))))))
        (betw_ne_right hARB) (fun h => betw_ne_opp_right hARB (eq_opp_iff_opp_eq.mp h).symm)
      have hCB : C ≠ B := fun h => hC (h ▸ right_mem_line A B)
      have hCB' : B ≠ opp C := fun h =>
        hC (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (right_mem_line A B))
      obtain ⟨F, hF⟩ := exists_betw_mid hCB hCB'
      obtain ⟨Q, hPOQ, hCQB⟩ := KlinePasch.axiomVII (hBR_eq.symm ▸ hC)
        hBRP (KlineOrder.axiomIII hCOR) ⟨F, hF⟩
      exact ⟨Q, mem_triangleBoundary_of_mem_sides (Or.inl (Or.inr (KlineOrder.axiomIII hCQB))),
        line_comm P₀ O ▸ mem_line_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hPOQ))))))),
        betw_ne_of_left hPOQ⟩
    · have hAR_eq : line A R = line A B := line_eq_of_mem_of_mem hAB hAB'
        (left_mem_line A B)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hARB)))))))
        (betw_ne_left hARB).symm (betw_ne_opp_mid_left hARB)
      obtain ⟨F, hF⟩ := exists_betw_mid hCA hCA'
      obtain ⟨Q, hPOQ, hCQA⟩ := KlinePasch.axiomVII (hAR_eq.symm ▸ hC)
        hARP (KlineOrder.axiomIII hCOR) ⟨F, hF⟩
      exact ⟨Q, mem_triangleBoundary_of_mem_sides (Or.inr hCQA),
        line_comm P₀ O ▸ mem_line_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hPOQ))))))),
        betw_ne_of_left hPOQ⟩

private theorem exists_mem_boundary_of_mem_interior {A B C O P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hO : O ∈ triangleInterior A B C) (hP : P₀ ∈ triangleSides A B C) :
    ∃ Q ∈ triangleBoundary A B C, Q ∈ line O P₀ ∧ Q ≠ P₀ := by
  rcases hP with (hPAB | hPBC) | hPCA
  · exact exists_mem_boundary_of_mem_interior_AB hAB hAB' hC hO hPAB
  · have hBC : B ≠ C := (betw_ne_of_left hPBC).symm
    have hBC' : C ≠ opp B := betw_ne_opp_left hPBC
    have hA_BC : A ∉ line B C := not_mem_line_perm₁ hAB hAB' hC
    obtain ⟨Q, hQ, hQline, hQP⟩ := exists_mem_boundary_of_mem_interior_AB hBC hBC' hA_BC
      (triangleInterior_perm A B C ▸ hO) hPBC
    exact ⟨Q, triangleBoundary_perm A B C ▸ hQ, hQline, hQP⟩
  · have hCA : C ≠ A := (betw_ne_of_left hPCA).symm
    have hCA' : A ≠ opp C := betw_ne_opp_left hPCA
    have hB_CA : B ∉ line C A := not_mem_line_perm₂ hAB hAB' hC
    obtain ⟨Q, hQ, hQline, hQP⟩ := exists_mem_boundary_of_mem_interior_AB hCA hCA' hB_CA
      (triangleInterior_perm B C A ▸ triangleInterior_perm A B C ▸ hO) hPCA
    exact ⟨Q, triangleBoundary_perm A B C ▸ triangleBoundary_perm B C A ▸ hQ, hQline, hQP⟩

private theorem exists_mem_boundary_of_betw_NOD {A B C M N D O P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hAMB : Betw A M B) (hANC : Betw A N C) (hBCD : Betw B C D)
    (hMND : Betw M N D) (hMNO : Betw M N O) (hNOD : Betw N O D)
    (hP : P₀ ∈ triangleSides A B C) :
    ∃ Q ∈ triangleBoundary A B C, Q ∈ line O P₀ ∧ Q ≠ P₀ := by
  have hMOD : Betw M O D := by
    have hOD : O ≠ D := (betw_ne_right hNOD).symm
    rcases betw_or_betw_of_betw_betw_mid hMNO hMND hOD.symm with h | h
    · exact h
    · exact (not_betw_cyc hNOD (KlineOrder.axiomIII (betw_trans_right hMND h))).elim
  rcases hP with (hPAB | hPBC) | hPCA
  · by_cases hPM : P₀ = M
    · subst hPM
      exact ⟨N, mem_triangleBoundary_of_mem_sides (Or.inr (KlineOrder.axiomIII hANC)),
        line_comm P₀ O ▸ mem_line_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hMNO)))))),
        betw_ne_left hMNO⟩
    · rcases betw_or_betw_of_betw_betw_left hPAB hAMB hPM with hAPM | hAMP
      · have hA_not_MN : A ∉ line M N := by
          intro hAMN
          have hMN : M ≠ N := (betw_ne_left hMNO).symm
          have hMN' : N ≠ opp M := betw_ne_opp_mid_left hMNO
          have hAM : A ≠ M := (betw_ne_left hAMB).symm
          have hAM' : M ≠ opp A := betw_ne_opp_mid_left hAMB
          have hEq := line_eq_of_mem_of_mem hMN hMN' hAMN (left_mem_line M N) hAM hAM'
          have hN_AB : N ∈ line A B := by
            have hAM_AB := line_eq_of_mem_of_mem hAB hAB' (left_mem_line A B)
              (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAMB))))))) hAM hAM'
            exact hAM_AB ▸ hEq ▸ right_mem_line M N
          have hAN_AB := line_eq_of_mem_of_mem hAB hAB' (left_mem_line A B) hN_AB
            (betw_ne_left hANC).symm (betw_ne_opp_mid_left hANC)
          exact hC (hAN_AB ▸ mem_line_iff.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hANC))))))))
        obtain ⟨G, hPGO, hNGA⟩ := pasch_inner hA_not_MN hMNO (KlineOrder.axiomIII hAPM)
        exact ⟨G, mem_triangleBoundary_of_mem_sides
            (Or.inr (KlineOrder.axiomIII (KlineOrder.axiomV (KlineOrder.axiomIII hNGA) hANC))),
          line_comm P₀ O ▸ mem_line_iff.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hPGO)))))),
          betw_ne_left hPGO⟩
      · have hMPB : Betw M P₀ B := betw_trans_right hAMP hPAB
        have hD_not_BM : D ∉ line B M := by
          have hBM_eq : line B M = line A B := line_eq_of_mem_of_mem hAB hAB'
            (right_mem_line A B)
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAMB)))))))
            (betw_ne_right hAMB) (fun h => betw_ne_opp_right hAMB (eq_opp_iff_opp_eq.mp h).symm)
          rw [hBM_eq]
          intro hDAB
          have hBD_eq : line B D = line A B := line_eq_of_mem_of_mem hAB hAB'
            (right_mem_line A B) hDAB (betw_ne_of_left hBCD).symm (betw_ne_opp_left hBCD)
          exact hC (hBD_eq ▸ mem_line_iff.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBCD)))))))
        obtain ⟨D₁, hMDD₁, hPCD₁⟩ := pasch_outer hD_not_BM (KlineOrder.axiomIII hMPB) hBCD
        have hMOD₁ : Betw M O D₁ := KlineOrder.axiomV hMOD hMDD₁
        have hNOD₁ : Betw N O D₁ := betw_trans_right hMNO hMOD₁
        have hN_not_D₁C : N ∉ line D₁ C := by
          intro hND₁C
          have hD₁C : D₁ ≠ C := betw_ne_right hPCD₁
          have hD₁C' : C ≠ opp D₁ := fun h => betw_ne_opp_right hPCD₁ (eq_opp_iff_opp_eq.mp h).symm
          have hD₁N : D₁ ≠ N := betw_ne_of_left hNOD₁
          have hD₁N' : N ≠ opp D₁ := fun h => betw_ne_opp_left hNOD₁ (eq_opp_iff_opp_eq.mp h).symm
          have hEq := line_eq_of_mem_of_mem hD₁C hD₁C' (left_mem_line D₁ C) hND₁C hD₁N hD₁N'
          have hD₁N_MN : line D₁ N = line M N := by
            have hMN : M ≠ N := (betw_ne_left hMND).symm
            have hMN' : N ≠ opp M := betw_ne_opp_mid_left hMND
            have hD₁_MN : D₁ ∈ line M N := by
              have hMND₁ : Betw M N D₁ := KlineOrder.axiomV hMND hMDD₁
              exact mem_line_iff.mpr (Or.inr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hMND₁)))))))
            exact line_eq_of_mem_of_mem hMN hMN' hD₁_MN (right_mem_line M N) hD₁N hD₁N'
          have hC_MN : C ∈ line M N := hD₁N_MN ▸ hEq ▸ right_mem_line D₁ C
          have hCN_AC : line C N = line A C := by
            have hAC : A ≠ C := (betw_ne_of_left hANC).symm
            have hAC' : C ≠ opp A := betw_ne_opp_left hANC
            exact line_eq_of_mem_of_mem hAC hAC' (right_mem_line A C)
              (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hANC)))))))
              (betw_ne_right hANC) (fun h => betw_ne_opp_right hANC (eq_opp_iff_opp_eq.mp h).symm)
          have hMN_AC : line M N = line A C := by
            have hMN : M ≠ N := (betw_ne_left hMND).symm
            have hMN' : N ≠ opp M := betw_ne_opp_mid_left hMND
            exact (line_eq_of_mem_of_mem hMN hMN' hC_MN (right_mem_line M N)
              (betw_ne_right hANC)
              (fun h => betw_ne_opp_right hANC (eq_opp_iff_opp_eq.mp h).symm)).symm.trans hCN_AC
          have hM_AC : M ∈ line A C := hMN_AC ▸ left_mem_line M N
          have hAM_eq : line A M = line A B := line_eq_of_mem_of_mem hAB hAB' (left_mem_line A B)
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAMB)))))))
            (betw_ne_left hAMB).symm (betw_ne_opp_mid_left hAMB)
          have hAC : A ≠ C := (betw_ne_of_left hANC).symm
          have hAC' : C ≠ opp A := betw_ne_opp_left hANC
          have hAM_AC : line A M = line A C := line_eq_of_mem_of_mem hAC hAC' (left_mem_line A C)
            hM_AC (betw_ne_left hAMB).symm (betw_ne_opp_mid_left hAMB)
          exact hC (hAM_eq ▸ hAM_AC.symm ▸ right_mem_line A C)
        obtain ⟨Q, hOQP, hCQN⟩ := pasch_inner hN_not_D₁C
          (KlineOrder.axiomIII hPCD₁) (KlineOrder.axiomIII hNOD₁)
        exact ⟨Q, mem_triangleBoundary_of_mem_sides
            (Or.inr (KlineOrder.axiomV hCQN (KlineOrder.axiomIII hANC))),
          mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hOQP)))))),
          (betw_ne_right hOQP).symm⟩
  · have hPCD : Betw P₀ C D := betw_trans_right hPBC hBCD
    have hN_not_DC : N ∉ line D C := by
      have hBC : B ≠ C := (betw_ne_of_left hPBC).symm
      have hBC' : C ≠ opp B := betw_ne_opp_left hPBC
      have hDC_eq : line D C = line B C := line_eq_of_mem_of_mem hBC hBC'
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBCD))))))))
        (right_mem_line B C) (betw_ne_right hBCD)
        (fun h => betw_ne_opp_right hBCD (eq_opp_iff_opp_eq.mp h).symm)
      rw [hDC_eq]
      intro hNBC
      have hNC_eq : line N C = line B C := line_eq_of_mem_of_mem hBC hBC' hNBC (right_mem_line B C)
        (betw_ne_right hANC).symm (betw_ne_opp_right hANC)
      have hA_BC : A ∈ line B C := hNC_eq ▸ mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hANC)))))
      exact not_mem_line_perm₁ hAB hAB' hC hA_BC
    obtain ⟨Q, hOQP, hCQN⟩ := pasch_inner hN_not_DC
      (KlineOrder.axiomIII hPCD) (KlineOrder.axiomIII hNOD)
    exact ⟨Q, mem_triangleBoundary_of_mem_sides
        (Or.inr (KlineOrder.axiomV hCQN (KlineOrder.axiomIII hANC))),
      mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hOQP)))))),
      (betw_ne_right hOQP).symm⟩
  · have hAPC : Betw A P₀ C := KlineOrder.axiomIII hPCA
    by_cases hPN : P₀ = N
    · subst hPN
      exact ⟨M, mem_triangleBoundary_of_mem_sides (Or.inl (Or.inl hAMB)),
        line_comm P₀ O ▸ mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hMNO))))),
        (betw_ne_left hMNO).symm⟩
    · rcases betw_or_betw_of_betw_betw_left hAPC hANC hPN with hAPN | hANP
      · have hA_not_MN : A ∉ line M N := by
          intro hAMN
          have hMN : M ≠ N := (betw_ne_left hMNO).symm
          have hMN' : N ≠ opp M := betw_ne_opp_mid_left hMNO
          have hAM : A ≠ M := (betw_ne_left hAMB).symm
          have hAM' : M ≠ opp A := betw_ne_opp_mid_left hAMB
          have hEq := line_eq_of_mem_of_mem hMN hMN' hAMN (left_mem_line M N) hAM hAM'
          have hAM_AB := line_eq_of_mem_of_mem hAB hAB' (left_mem_line A B)
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAMB))))))) hAM hAM'
          have hN_AB : N ∈ line A B := hAM_AB ▸ hEq ▸ right_mem_line M N
          have hAN_AB := line_eq_of_mem_of_mem hAB hAB' (left_mem_line A B) hN_AB
            (betw_ne_left hANC).symm (betw_ne_opp_mid_left hANC)
          exact hC (hAN_AB ▸ mem_line_iff.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hANC))))))))
        have hAM : A ≠ M := (betw_ne_left hAMB).symm
        have hAM' : M ≠ opp A := betw_ne_opp_mid_left hAMB
        obtain ⟨F, hF⟩ := exists_betw_mid hAM hAM'
        obtain ⟨Q, hOPQ, hAQM⟩ := KlinePasch.axiomVII hA_not_MN hMNO
          (KlineOrder.axiomIII hAPN) ⟨F, hF⟩
        exact ⟨Q, mem_triangleBoundary_of_mem_sides (Or.inl (Or.inl (KlineOrder.axiomV hAQM hAMB))),
          mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hOPQ))))))),
          betw_ne_right hOPQ⟩
      · have hNPC : Betw N P₀ C := betw_trans_right hANP hAPC
        have hC_not_ND : C ∉ line N D := by
          intro hCND
          have hND : N ≠ D := (betw_ne_of_left hNOD).symm
          have hND' : D ≠ opp N := betw_ne_opp_left hNOD
          have hNC : N ≠ C := (betw_ne_of_left hNPC).symm
          have hNC' : C ≠ opp N := betw_ne_opp_left hNPC
          have hEq := line_eq_of_mem_of_mem hND hND' (left_mem_line N D) hCND hNC hNC'
          have hBC : B ≠ C := (betw_ne_left hBCD).symm
          have hBC' : C ≠ opp B := betw_ne_opp_mid_left hBCD
          have hCD_BC : line C D = line B C := line_eq_of_mem_of_mem hBC hBC' (right_mem_line B C)
            (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBCD))))))))
            (betw_ne_right hBCD).symm (betw_ne_opp_right hBCD)
          have hN_BC : N ∈ line B C := by
            have hCD_ND := line_eq_of_mem_of_mem hND hND' hCND (right_mem_line N D)
              (betw_ne_right hBCD).symm (betw_ne_opp_right hBCD)
            exact hCD_BC ▸ hCD_ND ▸ left_mem_line N D
          have hNC_BC := line_eq_of_mem_of_mem hBC hBC' hN_BC (right_mem_line B C) hNC hNC'
          exact not_mem_line_perm₁ hAB hAB' hC (hNC_BC ▸ mem_line_iff.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hANC))))))
        obtain ⟨K, hDCK, hOPK⟩ := pasch_outer hC_not_ND hNOD hNPC
        by_cases hKB : K = B
        · subst hKB
          exact ⟨K, mem_triangleBoundary_mid A K C,
            mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hOPK))))))),
            betw_ne_right hOPK⟩
        · rcases betw_or_betw_of_betw_betw_right hDCK (KlineOrder.axiomIII hBCD) (Ne.symm hKB) with
            hCKB | hCBK
          · exact ⟨K, mem_triangleBoundary_of_mem_sides
            (Or.inl (Or.inr (KlineOrder.axiomIII hCKB))),
              mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hOPK))))))),
              betw_ne_right hOPK⟩
          · have hDBK : Betw D B K := by
              rcases betw_or_betw_of_betw_betw_mid hDCK (KlineOrder.axiomIII hBCD)
                (Ne.symm hKB) with
                hDKB | hDBK
              · exact (not_betw_cyc hCBK (KlineOrder.axiomIII (betw_trans_right hDCK hDKB))).elim
              · exact hDBK
            have hM_not_DB : M ∉ line D B := by
              have hBC : B ≠ C := (betw_ne_left hBCD).symm
              have hBC' : C ≠ opp B := betw_ne_opp_mid_left hBCD
              have hDB_BC : line D B = line B C := line_eq_of_mem_of_mem hBC hBC'
                (mem_line_iff.mpr (Or.inr
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBCD))))))))
                (left_mem_line B C) (betw_ne_of_left hBCD)
                (fun h => betw_ne_opp_left hBCD (eq_opp_iff_opp_eq.mp h).symm)
              rw [hDB_BC]
              intro hMBC
              have hBM_eq := line_eq_of_mem_of_mem hBC hBC' (left_mem_line B C) hMBC
                (betw_ne_right hAMB)
                (fun h => betw_ne_opp_right hAMB (eq_opp_iff_opp_eq.mp h).symm)
              exact not_mem_line_perm₁ hAB hAB' hC (hBM_eq ▸ mem_line_iff.mpr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inl (KlineOrder.axiomIII hAMB)))))))))
            obtain ⟨G, hOGK, hBGM⟩ := pasch_inner hM_not_DB hDBK (KlineOrder.axiomIII hMOD)
            have hOK_eq : line O K = line O P₀ := line_eq_of_mem_of_mem
              (betw_ne_left hOPK).symm (betw_ne_opp_mid_left hOPK)
              (left_mem_line O P₀)
              (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hOPK))))))))
              (betw_ne_of_left hOPK).symm (betw_ne_opp_left hOPK)
            exact ⟨G, mem_triangleBoundary_of_mem_sides
                (Or.inl (Or.inl (KlineOrder.axiomIII
                (KlineOrder.axiomV hBGM (KlineOrder.axiomIII hAMB))))),
              hOK_eq ▸ mem_line_iff.mpr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hOGK)))))),
              fun h => hC (by
                have hG_AB : G ∈ line A B := mem_line_iff.mpr
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    (KlineOrder.axiomIII (KlineOrder.axiomV hBGM (KlineOrder.axiomIII hAMB)))))))))
                rw [h] at hG_AB
                have hAP_AB := line_eq_of_mem_of_mem hAB hAB' (left_mem_line A B) hG_AB
                  (betw_ne_left hAPC).symm (betw_ne_opp_mid_left hAPC)
                exact hAP_AB ▸ mem_line_iff.mpr
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAPC))))))))⟩

private theorem exists_mem_boundary_of_betw_MNO {A B C M N O P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hAMB : Betw A M B) (hANC : Betw A N C) (hMNO : Betw M N O)
    (hP : P₀ ∈ triangleSides A B C) (hOP : O ≠ P₀) (hOP' : P₀ ≠ opp O) :
    ∃ Q ∈ triangleBoundary A B C, Q ∈ line O P₀ ∧ Q ≠ P₀ := by
  obtain ⟨D, hBCD, hMND⟩ := pasch_outer hC hAMB hANC
  by_cases hOD : O = D
  · subst hOD
    have hBC : B ≠ C := (betw_ne_left hBCD).symm
    have hBC' : C ≠ opp B := betw_ne_opp_mid_left hBCD
    have hO_BC : O ∈ line B C := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBCD)))))))
    obtain ⟨Q, hQ, hQline, hQP⟩ := exists_mem_boundary_of_mem_line_AB hBC hBC'
      (not_mem_line_perm₁ hAB hAB' hC) hO_BC (triangleSides_perm A B C ▸ hP) hOP hOP'
    exact ⟨Q, triangleBoundary_perm A B C ▸ hQ, hQline, hQP⟩
  · rcases betw_or_betw_of_betw_betw_right hMNO hMND (Ne.symm hOD) with hNOD | hNDO
    · exact exists_mem_boundary_of_betw_NOD hAB hAB' hC hAMB hANC hBCD hMND hMNO hNOD hP
    · have hO'ND : Betw (opp O) N D := betw_opp_left (KlineOrder.axiomIII hNDO)
      have hNO'D' : Betw N (opp O) (opp D) := betw_opp_right hO'ND
      by_cases hO'M : opp O = M
      · exact ⟨M, mem_triangleBoundary_of_mem_sides (Or.inl (Or.inl hAMB)),
          hO'M ▸ opp_mem_line (left_mem_line O P₀), fun h => hOP' (h.symm.trans hO'M.symm)⟩
      · rcases betw_or_betw_of_betw_betw_right (KlineOrder.axiomIII hMND)
            (KlineOrder.axiomIII hO'ND) hO'M with hNMO' | hNO'M
        · have hCBD' : Betw C B (opp D) := betw_opp_right hBCD
          have hNMD' : Betw N M (opp D) := betw_opp_right hMND
          have hMO'D' : Betw M (opp O) (opp D) := betw_trans_right hNMO' hNO'D'
          have hAC : A ≠ C := (betw_ne_of_left hANC).symm
          have hAC' : C ≠ opp A := betw_ne_opp_left hANC
          have hB_AC : B ∉ line A C := not_mem_line_swap hAB hAB' hC
          have hP' : P₀ ∈ triangleSides A C B := by
            rcases hP with (h | h) | h
            · exact Or.inr (KlineOrder.axiomIII h)
            · exact Or.inl (Or.inr (KlineOrder.axiomIII h))
            · exact Or.inl (Or.inl (KlineOrder.axiomIII h))
          obtain ⟨Q, hQ, hQline, hQP⟩ := exists_mem_boundary_of_betw_NOD hAC hAC' hB_AC
            hANC hAMB hCBD' hNMD' hNMO' hMO'D' hP'
          have hQ' : Q ∈ triangleBoundary A B C := by
            rw [triangleBoundary_perm A C B, triangleBoundary_swap C B A,
              ← triangleBoundary_perm A B C] at hQ
            exact hQ
          exact ⟨Q, hQ', line_opp_left O P₀ ▸ hQline, hQP⟩
        · have hO'_int : opp O ∈ triangleInterior A B C :=
            ⟨N, M, Or.inr (Or.inr ⟨KlineOrder.axiomIII hANC, hAMB⟩), Or.inl hNO'M⟩
          obtain ⟨Q, hQ, hQline, hQP⟩ := exists_mem_boundary_of_mem_interior hAB hAB' hC hO'_int hP
          exact ⟨Q, hQ, line_opp_left O P₀ ▸ hQline, hQP⟩

private theorem exists_mem_boundary_of_diff_sides {A B C M N O P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hMAB : Betw A M B) (hNAC : Betw A N C) (hOline : O ∈ line M N)
    (hP : P₀ ∈ triangleSides A B C) (hOP : O ≠ P₀) (hOP' : P₀ ≠ opp O) :
    ∃ Q ∈ triangleBoundary A B C, Q ∈ line O P₀ ∧ Q ≠ P₀ := by
  rw [mem_line_iff] at hOline
  rcases hOline with rfl | rfl | rfl | rfl | hOMN | hMON | hMNO | hMO'N
  · exact ⟨O, mem_triangleBoundary_of_mem_sides (Or.inl (Or.inl hMAB)), left_mem_line O P₀, hOP⟩
  · exact ⟨M, mem_triangleBoundary_of_mem_sides (Or.inl (Or.inl hMAB)),
      by simpa [opp_opp] using opp_mem_line (left_mem_line (opp M) P₀),
      by simpa [opp_opp] using hOP'.symm⟩
  · exact ⟨O, mem_triangleBoundary_of_mem_sides (Or.inr (KlineOrder.axiomIII hNAC)),
      left_mem_line O P₀, hOP⟩
  · exact ⟨N, mem_triangleBoundary_of_mem_sides (Or.inr (KlineOrder.axiomIII hNAC)),
      by simpa [opp_opp] using opp_mem_line (left_mem_line (opp N) P₀),
      by simpa [opp_opp] using hOP'.symm⟩
  · have hAC : A ≠ C := (betw_ne_of_left hNAC).symm
    have hAC' : C ≠ opp A := betw_ne_opp_left hNAC
    have hB_AC : B ∉ line A C := not_mem_line_swap hAB hAB' hC
    have hP' : P₀ ∈ triangleSides A C B := by
      rcases hP with (h | h) | h
      · exact Or.inr (KlineOrder.axiomIII h)
      · exact Or.inl (Or.inr (KlineOrder.axiomIII h))
      · exact Or.inl (Or.inl (KlineOrder.axiomIII h))
    obtain ⟨Q, hQ, hQline, hQP⟩ := exists_mem_boundary_of_betw_MNO hAC hAC' hB_AC
      hNAC hMAB (KlineOrder.axiomIII hOMN) hP' hOP hOP'
    have hQ' : Q ∈ triangleBoundary A B C := by
      rw [triangleBoundary_perm A C B, triangleBoundary_swap C B A,
        ← triangleBoundary_perm A B C] at hQ
      exact hQ
    exact ⟨Q, hQ', hQline, hQP⟩
  · exact exists_mem_boundary_of_mem_interior hAB hAB' hC
      ⟨N, M, Or.inr (Or.inr ⟨KlineOrder.axiomIII hNAC, hMAB⟩), Or.inr hMON⟩ hP
  · exact exists_mem_boundary_of_betw_MNO hAB hAB' hC hMAB hNAC hMNO hP hOP hOP'
  · obtain ⟨Q, hQ, hQline, hQP⟩ := exists_mem_boundary_of_mem_interior hAB hAB' hC
      ⟨N, M, Or.inr (Or.inr ⟨KlineOrder.axiomIII hNAC, hMAB⟩), Or.inr hMO'N⟩ hP
    exact ⟨Q, hQ, line_opp_left O P₀ ▸ hQline, hQP⟩

/-- Theorem 33: If `O ∈ plane A B C` (with `A ≠ B`, `B ≠ opp A`, `C ∉ line A B`) and
`P₀ ∈ triangleSides A B C` with `O ≠ P₀` and `P₀ ≠ opp O`, then `line O P₀` meets
`triangleBoundary A B C` in a point `Q ≠ P₀`. -/
theorem exists_mem_triangleBoundary_of_mem_plane {A B C O P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hO : O ∈ plane A B C) (hP : P₀ ∈ triangleSides A B C)
    (hOP : O ≠ P₀) (hOP' : P₀ ≠ opp O) :
    ∃ Q ∈ triangleBoundary A B C, Q ∈ line O P₀ ∧ Q ≠ P₀ := by
  rcases hO with ⟨M, N, hM, hN, hMN, hMN', hOline⟩
  have hMN_opp : N ≠ opp M := fun h => hMN' (isOpposite_iff_eq_opp.mpr h)
  have hBA : B ≠ A := hAB.symm
  have hBA' : A ≠ opp B := fun h => hAB' (eq_opp_iff_opp_eq.mp h).symm
  have hC_BA : C ∉ line B A := line_comm A B ▸ hC
  have hBC : B ≠ C := fun h => hC (h ▸ right_mem_line A B)
  have hBC' : C ≠ opp B := fun h => hC (h ▸ opp_mem_line (right_mem_line A B))
  have hA_BC : A ∉ line B C := not_mem_line_perm₁ hAB hAB' hC
  have hCA : C ≠ A := fun h => hC (h ▸ left_mem_line A B)
  have hCA' : A ≠ opp C := fun h =>
    hC (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line A B))
  have hB_CA : B ∉ line C A := not_mem_line_perm₂ hAB hAB' hC
  have hP_BAC : P₀ ∈ triangleSides B A C := by
    rcases hP with (h | h) | h
    · exact Or.inl (Or.inl (KlineOrder.axiomIII h))
    · exact Or.inr (KlineOrder.axiomIII h)
    · exact Or.inl (Or.inr (KlineOrder.axiomIII h))
  have hP_CAB : P₀ ∈ triangleSides C A B :=
    triangleSides_perm B C A ▸ triangleSides_perm A B C ▸ hP
  have hP_CBA : P₀ ∈ triangleSides C B A := by
    rcases hP with (h | h) | h
    · exact Or.inl (Or.inr (KlineOrder.axiomIII h))
    · exact Or.inl (Or.inl (KlineOrder.axiomIII h))
    · exact Or.inr (KlineOrder.axiomIII h)
  have hCB : C ≠ B := hBC.symm
  have hCB' : B ≠ opp C := fun h => hBC' (eq_opp_iff_opp_eq.mp h).symm
  have hA_CB : A ∉ line C B := line_comm B C ▸ hA_BC
  rcases hM with (hMAB | hMBC) | hMCA <;> rcases hN with (hNAB | hNBC) | hNCA
  · have hEq := line_eq_of_mem_of_mem hAB hAB'
      (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hMAB)))))))
      (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hNAB))))))) hMN hMN_opp
    exact exists_mem_boundary_of_mem_line_AB hAB hAB' hC (hEq ▸ hOline) hP hOP hOP'
  · obtain ⟨Q, hQ, hQline, hQP⟩ := exists_mem_boundary_of_diff_sides hBA hBA' hC_BA
      (KlineOrder.axiomIII hMAB) hNBC hOline hP_BAC hOP hOP'
    exact ⟨Q, triangleBoundary_swap A B C ▸ hQ, hQline, hQP⟩
  · exact exists_mem_boundary_of_diff_sides hAB hAB' hC hMAB (KlineOrder.axiomIII hNCA) hOline
      hP hOP hOP'
  · obtain ⟨Q, hQ, hQline, hQP⟩ := exists_mem_boundary_of_diff_sides hBA hBA' hC_BA
      (KlineOrder.axiomIII hNAB) hMBC (line_comm M N ▸ hOline) hP_BAC hOP hOP'
    exact ⟨Q, triangleBoundary_swap A B C ▸ hQ, hQline, hQP⟩
  · have hEq := line_eq_of_mem_of_mem hBC hBC'
      (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hMBC)))))))
      (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hNBC))))))) hMN hMN_opp
    obtain ⟨Q, hQ, hQline, hQP⟩ := exists_mem_boundary_of_mem_line_AB hBC hBC' hA_BC
      (hEq ▸ hOline) (triangleSides_perm A B C ▸ hP) hOP hOP'
    exact ⟨Q, triangleBoundary_perm A B C ▸ hQ, hQline, hQP⟩
  · obtain ⟨Q, hQ, hQline, hQP⟩ := exists_mem_boundary_of_diff_sides hCB hCB' hA_CB
      (KlineOrder.axiomIII hMBC) hNCA hOline hP_CBA hOP hOP'
    have hQ' : Q ∈ triangleBoundary A B C := by
      rw [triangleBoundary_swap C B A, ← triangleBoundary_perm A B C] at hQ
      exact hQ
    exact ⟨Q, hQ', hQline, hQP⟩
  · exact exists_mem_boundary_of_diff_sides hAB hAB' hC hNAB (KlineOrder.axiomIII hMCA)
      (line_comm M N ▸ hOline) hP hOP hOP'
  · obtain ⟨Q, hQ, hQline, hQP⟩ := exists_mem_boundary_of_diff_sides hCB hCB' hA_CB
      (KlineOrder.axiomIII hNBC) hMCA (line_comm M N ▸ hOline) hP_CBA hOP hOP'
    have hQ' : Q ∈ triangleBoundary A B C := by
      rw [triangleBoundary_swap C B A, ← triangleBoundary_perm A B C] at hQ
      exact hQ
    exact ⟨Q, hQ', hQline, hQP⟩
  · have hEq := line_eq_of_mem_of_mem hCA hCA'
      (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hMCA)))))))
      (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hNCA))))))) hMN hMN_opp
    obtain ⟨Q, hQ, hQline, hQP⟩ := exists_mem_boundary_of_mem_line_AB hCA hCA' hB_CA
      (hEq ▸ hOline) hP_CAB hOP hOP'
    exact ⟨Q, triangleBoundary_perm A B C ▸ triangleBoundary_perm B C A ▸ hQ, hQline, hQP⟩

/-! ### Plane closure lemmas (preparing Theorems 34–36) -/

theorem opp_mem_plane {A B C O : P} (hO : O ∈ plane A B C) : opp O ∈ plane A B C := by
  rcases hO with ⟨M, N, hM, hN, hMN, hMN', hOline⟩
  exact ⟨M, N, hM, hN, hMN, hMN', opp_mem_line hOline⟩

theorem plane_perm (A B C : P) : plane A B C = plane B C A := by
  ext O
  simp only [plane, Set.mem_ofPred_eq, triangleSides_perm A B C]

theorem plane_swap (A B C : P) : plane A B C = plane B A C := by
  ext O
  simp only [plane, Set.mem_ofPred_eq]
  have hS : triangleSides A B C = triangleSides B A C := by
    ext X
    simp only [triangleSides, Set.mem_union, segment_comm B A, segment_comm A C, segment_comm C B]
    tauto
  rw [hS]

theorem line_AB_subset_plane {A B C : P} (hAB : A ≠ B) (hAB' : B ≠ opp A) :
    line A B ⊆ plane A B C := by
  intro X hX
  obtain ⟨M, hM⟩ := exists_betw_mid hAB hAB'
  obtain ⟨N, hN⟩ := exists_betw_mid (betw_ne_left hM).symm (betw_ne_opp_mid_left hM)
  have hNB : Betw A N B := KlineOrder.axiomV hN hM
  have hEq : line M N = line A B := line_eq_of_mem_of_mem hAB hAB'
    (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hM)))))))
    (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hNB)))))))
    (betw_ne_right hN) (fun h => betw_ne_opp_right hN (eq_opp_iff_opp_eq.mp h).symm)
  exact ⟨M, N, Or.inl (Or.inl hM), Or.inl (Or.inl hNB), betw_ne_right hN,
    fun h => betw_ne_opp_right hN (eq_opp_iff_opp_eq.mp (isOpposite_iff_eq_opp.mp h)).symm,
    hEq.symm ▸ hX⟩

theorem line_BC_subset_plane {A B C : P} (hBC : B ≠ C) (hBC' : C ≠ opp B) :
    line B C ⊆ plane A B C := by
  rw [plane_perm]
  exact line_AB_subset_plane hBC hBC'

theorem line_CA_subset_plane {A B C : P} (hCA : C ≠ A) (hCA' : A ≠ opp C) :
    line C A ⊆ plane A B C := by
  rw [plane_perm, plane_perm]
  exact line_AB_subset_plane hCA hCA'

private theorem mem_plane_of_betw_vertex_side {A B C P₀ X : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hP : Betw B P₀ C) (hAPX : Betw A P₀ X) : X ∈ plane A B C := by
  have hAC : A ≠ C := fun h => hC (h ▸ left_mem_line A B)
  have hAC' : C ≠ opp A := fun h => hC (h ▸ opp_mem_line (left_mem_line A B))
  obtain ⟨K, hAKC⟩ := exists_betw_mid hAC hAC'
  have hC_not_AP : C ∉ line A P₀ := by
    intro hCAP
    have hAP : A ≠ P₀ := (betw_ne_left hAPX).symm
    have hAP' : P₀ ≠ opp A := betw_ne_opp_mid_left hAPX
    have hCP : C ≠ P₀ := betw_ne_right hP
    have hCP' : P₀ ≠ opp C := fun h => betw_ne_opp_right hP (eq_opp_iff_opp_eq.mp h).symm
    have hEq := line_eq_of_mem_of_mem hAP hAP' hCAP (right_mem_line A P₀) hCP hCP'
    have hBC : B ≠ C := (betw_ne_of_left hP).symm
    have hBC' : C ≠ opp B := betw_ne_opp_left hP
    have hCP_BC := line_eq_of_mem_of_mem hBC hBC' (right_mem_line B C)
      (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hP))))))) hCP hCP'
    exact not_mem_line_perm₁ hAB hAB' hC (hCP_BC ▸ hEq ▸ left_mem_line A P₀)
  obtain ⟨G, hKGX, hP₀GC⟩ := pasch_inner hC_not_AP hAPX hAKC
  have hBGC : Betw B G C :=
    KlineOrder.axiomIII (KlineOrder.axiomV (KlineOrder.axiomIII hP₀GC) (KlineOrder.axiomIII hP))
  exact ⟨K, G, Or.inr (KlineOrder.axiomIII hAKC), Or.inl (Or.inr hBGC),
    (betw_ne_left hKGX).symm,
    fun h => betw_ne_opp_mid_left hKGX (isOpposite_iff_eq_opp.mp h),
    mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hKGX)))))))⟩

private theorem line_vertex_side_subset_plane {A B C P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hP : Betw B P₀ C) : line A P₀ ⊆ plane A B C := by
  intro X hX
  have hBC : B ≠ C := (betw_ne_of_left hP).symm
  have hBC' : C ≠ opp B := betw_ne_opp_left hP
  rw [mem_line_iff] at hX
  rcases hX with rfl | rfl | rfl | rfl | hXAP | hAXP | hAPX | hAX'P
  · exact line_AB_subset_plane hAB hAB' (left_mem_line X B)
  · exact opp_mem_plane (line_AB_subset_plane hAB hAB' (left_mem_line A B))
  · exact line_BC_subset_plane hBC hBC'
      (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hP)))))))
  · exact opp_mem_plane (line_BC_subset_plane hBC hBC'
      (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hP))))))))
  · have hAPX' : Betw A P₀ (opp X) := KlineOrder.axiomIII (betw_opp_left hXAP)
    simpa [opp_opp] using opp_mem_plane (mem_plane_of_betw_vertex_side hAB hAB' hC hP hAPX')
  · obtain ⟨M, N, hMN, hXMN⟩ := mem_triangleInterior_of_betw_betw hAB hAB' hC hAXP hP
    have hXMN' : Betw M X N := hXMN.elim id KlineOrder.axiomIII
    have hM_side : M ∈ triangleSides A B C := by
      simp only [triangleSides, Set.mem_union]
      rcases hMN with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> tauto
    have hN_side : N ∈ triangleSides A B C := by
      simp only [triangleSides, Set.mem_union]
      rcases hMN with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
    exact ⟨M, N, hM_side, hN_side, (betw_ne_of_left hXMN').symm,
      betw_not_isOpposite_left hXMN',
      mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hXMN'))))))⟩
  · exact mem_plane_of_betw_vertex_side hAB hAB' hC hP hAPX
  · obtain ⟨M, N, hMN, hXMN⟩ := mem_triangleInterior_of_betw_betw hAB hAB' hC hAX'P hP
    have hXMN' : Betw M (opp X) N := hXMN.elim id KlineOrder.axiomIII
    have hM_side : M ∈ triangleSides A B C := by
      simp only [triangleSides, Set.mem_union]
      rcases hMN with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> tauto
    have hN_side : N ∈ triangleSides A B C := by
      simp only [triangleSides, Set.mem_union]
      rcases hMN with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
    exact ⟨M, N, hM_side, hN_side, (betw_ne_of_left hXMN').symm,
      betw_not_isOpposite_left hXMN',
      mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hXMN')))))))⟩

private theorem not_opp_mem_triangleSides {A B C P₀ Q : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hP : P₀ ∈ triangleSides A B C) (hQ : Q ∈ triangleSides A B C) : Q ≠ opp P₀ := by
  rintro rfl
  have hBC : B ≠ C := fun h => hC (h ▸ right_mem_line A B)
  have hBC' : C ≠ opp B := fun h => hC (h ▸ opp_mem_line (right_mem_line A B))
  have hCA : C ≠ A := fun h => hC (h ▸ left_mem_line A B)
  have hCA' : A ≠ opp C := fun h =>
    hC (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line A B))
  have hAB_l : IsLine (line A B) := ⟨A, B, hAB, fun h => hAB' (isOpposite_iff_eq_opp.mp h), rfl⟩
  have hBC_l : IsLine (line B C) := ⟨B, C, hBC, fun h => hBC' (isOpposite_iff_eq_opp.mp h), rfl⟩
  have hCA_l : IsLine (line C A) := ⟨C, A, hCA, fun h => hCA' (isOpposite_iff_eq_opp.mp h), rfl⟩
  have hne1 : line A B ≠ line B C := fun h => hC (h ▸ right_mem_line B C)
  have hne2 : line A B ≠ line C A := fun h => hC (h ▸ left_mem_line C A)
  have hne3 : line B C ≠ line C A :=
    fun h => not_mem_line_perm₁ hAB hAB' hC (h ▸ right_mem_line C A)
  rcases hP with (hPAB | hPBC) | hPCA <;> rcases hQ with (hQAB | hQBC) | hQCA
  · exact not_betw_opp_mid hPAB hQAB
  · have h1 : opp P₀ ∈ line A B := opp_mem_line (mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hPAB)))))))
    have h2 : opp P₀ ∈ line B C := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hQBC))))))
    rcases eq_or_eq_opp_of_mem_inter_line hAB_l hBC_l hne1
        (right_mem_line A B) (left_mem_line B C) h1 h2 with h | h
    · exact betw_ne_left hQBC h
    · exact betw_ne_opp_mid_left hQBC h
  · have h1 : opp P₀ ∈ line A B := opp_mem_line (mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hPAB)))))))
    have h2 : opp P₀ ∈ line C A := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hQCA))))))
    rcases eq_or_eq_opp_of_mem_inter_line hAB_l hCA_l hne2
        (left_mem_line A B) (right_mem_line C A) h1 h2 with h | h
    · exact betw_ne_right hQCA h.symm
    · exact betw_ne_opp_right hQCA (eq_opp_iff_opp_eq.mpr h.symm)
  · have h1 : P₀ ∈ line A B := by
      simpa [opp_opp] using opp_mem_line (mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hQAB)))))))
    have h2 : P₀ ∈ line B C := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hPBC))))))
    rcases eq_or_eq_opp_of_mem_inter_line hAB_l hBC_l hne1
        (right_mem_line A B) (left_mem_line B C) h1 h2 with h | h
    · exact betw_ne_left hPBC h
    · exact betw_ne_opp_mid_left hPBC h
  · exact not_betw_opp_mid hPBC hQBC
  · have h1 : opp P₀ ∈ line B C := opp_mem_line (mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hPBC)))))))
    have h2 : opp P₀ ∈ line C A := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hQCA))))))
    rcases eq_or_eq_opp_of_mem_inter_line hBC_l hCA_l hne3
        (right_mem_line B C) (left_mem_line C A) h1 h2 with h | h
    · exact betw_ne_left hQCA h
    · exact betw_ne_opp_mid_left hQCA h
  · have h1 : P₀ ∈ line A B := by
      simpa [opp_opp] using opp_mem_line (mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hQAB)))))))
    have h2 : P₀ ∈ line C A := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hPCA))))))
    rcases eq_or_eq_opp_of_mem_inter_line hAB_l hCA_l hne2
        (left_mem_line A B) (right_mem_line C A) h1 h2 with h | h
    · exact betw_ne_right hPCA h.symm
    · exact betw_ne_opp_right hPCA (eq_opp_iff_opp_eq.mp h).symm
  · have h1 : P₀ ∈ line B C := by
      simpa [opp_opp] using opp_mem_line (mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hQBC)))))))
    have h2 : P₀ ∈ line C A := mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hPCA))))))
    rcases eq_or_eq_opp_of_mem_inter_line hBC_l hCA_l hne3
        (right_mem_line B C) (left_mem_line C A) h1 h2 with h | h
    · exact betw_ne_left hPCA h
    · exact betw_ne_opp_mid_left hPCA h
  · exact not_betw_opp_mid hPCA hQCA

theorem line_subset_plane_of_mem_sides {A B C O P₀ : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hO : O ∈ plane A B C) (hP : P₀ ∈ triangleSides A B C)
    (hOP : O ≠ P₀) (hOP' : P₀ ≠ opp O) : line O P₀ ⊆ plane A B C := by
  obtain ⟨Q, hQ, hQline, hQP⟩ := exists_mem_triangleBoundary_of_mem_plane hAB hAB' hC hO hP hOP hOP'
  have hBC : B ≠ C := fun h => hC (h ▸ right_mem_line A B)
  have hBC' : C ≠ opp B := fun h => hC (h ▸ opp_mem_line (right_mem_line A B))
  have hCA : C ≠ A := fun h => hC (h ▸ left_mem_line A B)
  have hCA' : A ≠ opp C := fun h =>
    hC (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line A B))
  rcases hQ with (hQ | hQ | hQ) | hQside
  · rw [hQ] at hQline hQP
    have hAP' : P₀ ≠ opp A := by
      rcases hP with (h | h) | h
      · exact betw_ne_opp_mid_left h
      · intro hEq
        exact not_mem_line_perm₁ hAB hAB' hC (by
          have h1 : opp A ∈ line B C := hEq ▸ mem_line_iff.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          simpa [opp_opp] using opp_mem_line h1)
      · exact fun hEq => betw_ne_opp_right h (eq_opp_iff_opp_eq.mp hEq).symm
    have hEq : line A P₀ = line O P₀ :=
      line_eq_of_mem_of_mem hOP hOP' hQline (right_mem_line O P₀) hQP hAP'
    rw [← hEq]
    rcases hP with (h | h) | h
    · have h1 := line_eq_of_mem_of_mem hAB hAB' (left_mem_line A B)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))) hQP hAP'
      exact h1 ▸ line_AB_subset_plane hAB hAB'
    · exact line_vertex_side_subset_plane hAB hAB' hC h
    · have h1 := line_eq_of_mem_of_mem hCA hCA' (right_mem_line C A)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))) hQP hAP'
      exact h1 ▸ line_CA_subset_plane hCA hCA'
  · rw [hQ] at hQline hQP
    have hBP' : P₀ ≠ opp B := by
      rcases hP with (h | h) | h
      · exact fun hEq => betw_ne_opp_right h (eq_opp_iff_opp_eq.mp hEq).symm
      · exact betw_ne_opp_mid_left h
      · intro hEq
        exact not_mem_line_perm₂ hAB hAB' hC (by
          have h1 : opp B ∈ line C A := hEq ▸ mem_line_iff.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          simpa [opp_opp] using opp_mem_line h1)
    have hEq : line B P₀ = line O P₀ :=
      line_eq_of_mem_of_mem hOP hOP' hQline (right_mem_line O P₀) hQP hBP'
    rw [← hEq]
    rcases hP with (h | h) | h
    · have h1 := line_eq_of_mem_of_mem hAB hAB' (right_mem_line A B)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))) hQP hBP'
      exact h1 ▸ line_AB_subset_plane hAB hAB'
    · have h1 := line_eq_of_mem_of_mem hBC hBC' (left_mem_line B C)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))) hQP hBP'
      exact h1 ▸ line_BC_subset_plane hBC hBC'
    · rw [plane_perm]
      exact line_vertex_side_subset_plane hBC hBC' (not_mem_line_perm₁ hAB hAB' hC) h
  · rw [hQ] at hQline hQP
    have hCP' : P₀ ≠ opp C := by
      rcases hP with (h | h) | h
      · intro hEq
        exact hC (by
          have h1 : opp C ∈ line A B := hEq ▸ mem_line_iff.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          simpa [opp_opp] using opp_mem_line h1)
      · exact fun hEq => betw_ne_opp_right h (eq_opp_iff_opp_eq.mp hEq).symm
      · exact betw_ne_opp_mid_left h
    have hEq : line C P₀ = line O P₀ :=
      line_eq_of_mem_of_mem hOP hOP' hQline (right_mem_line O P₀) hQP hCP'
    rw [← hEq]
    rcases hP with (h | h) | h
    · rw [plane_perm, plane_perm]
      exact line_vertex_side_subset_plane hCA hCA' (not_mem_line_perm₂ hAB hAB' hC) h
    · have h1 := line_eq_of_mem_of_mem hBC hBC' (right_mem_line B C)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))) hQP hCP'
      exact h1 ▸ line_BC_subset_plane hBC hBC'
    · have h1 := line_eq_of_mem_of_mem hCA hCA' (left_mem_line C A)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))) hQP hCP'
      exact h1 ▸ line_CA_subset_plane hCA hCA'
  · have hQP' : P₀ ≠ opp Q := fun h =>
      not_opp_mem_triangleSides hAB hAB' hC hP hQside (eq_opp_iff_opp_eq.mp h).symm
    have hEq : line Q P₀ = line O P₀ :=
      line_eq_of_mem_of_mem hOP hOP' hQline (right_mem_line O P₀) hQP hQP'
    intro X hX
    exact ⟨Q, P₀, hQside, hP, hQP, fun h => hQP' (isOpposite_iff_eq_opp.mp h), hEq.symm ▸ hX⟩

/-! ### Theorem 35: Line through two distinct non-opposite points of a plane lies in the plane -/

private theorem exists_three_mem_segment {A B : P} (hAB : A ≠ B) (hAB' : B ≠ opp A) :
    ∃ P₁ P₂ P₃ : P, P₁ ∈ segment A B ∧ P₂ ∈ segment A B ∧ P₃ ∈ segment A B ∧
      P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ := by
  obtain ⟨P₁, h1⟩ := exists_betw_mid hAB hAB'
  obtain ⟨P₂, h2⟩ := exists_betw_mid (betw_ne_left h1).symm (betw_ne_opp_mid_left h1)
  obtain ⟨P₃, h3⟩ := exists_betw_mid (betw_ne_left h2).symm (betw_ne_opp_mid_left h2)
  have h2B : Betw A P₂ B := KlineOrder.axiomV h2 h1
  have h31 : Betw A P₃ P₁ := KlineOrder.axiomV h3 h2
  have h3B : Betw A P₃ B := KlineOrder.axiomV h31 h1
  exact ⟨P₁, P₂, P₃, h1, h2B, h3B, betw_ne_right h2, betw_ne_right h31, betw_ne_right h3⟩

private theorem exists_inter_of_triangle_betw {P₀ X Y Q Z : P}
    (hXY : X ≠ Y) (hXY' : Y ≠ opp X) (hP₀ : P₀ ∉ line X Y)
    (hQ : Betw P₀ Q Y ∨ Betw P₀ Y Q) (hZ : Betw X Z Y ∨ Betw X Y Z) :
    ∃ O : P, O ∈ line P₀ X ∧ Z ∈ line O Q := by
  rcases hQ with hPQY | hPYQ <;> rcases hZ with hXZY | hXYZ
  · obtain ⟨O, hXPO, hZQO⟩ := pasch_outer (line_comm X Y ▸ hP₀)
      (KlineOrder.axiomIII hXZY) (KlineOrder.axiomIII hPQY)
    exact ⟨O, line_comm X P₀ ▸ mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hXPO))))))),
      line_comm Q O ▸ mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hZQO)))))⟩
  · have hP₀X : P₀ ≠ X := fun h => hP₀ (h ▸ left_mem_line X Y)
    have hP₀X' : X ≠ opp P₀ := fun h =>
      hP₀ (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line X Y))
    obtain ⟨F, hF⟩ := exists_betw_mid hP₀X hP₀X'
    obtain ⟨O, hZQO, hP₀OX⟩ := KlinePasch.axiomVII hP₀ hXYZ (KlineOrder.axiomIII hPQY) ⟨F, hF⟩
    exact ⟨O, mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hP₀OX)))))),
      line_comm Q O ▸ mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hZQO)))))⟩
  · have hP₀Y : P₀ ≠ Y := fun h => hP₀ (h ▸ right_mem_line X Y)
    have hP₀Y' : Y ≠ opp P₀ := fun h =>
      hP₀ (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (right_mem_line X Y))
    have hX_not : X ∉ line P₀ Y := not_mem_line_perm₁ hXY hXY' hP₀ |> fun h => line_comm Y P₀ ▸ h
    have hXP₀ : X ≠ P₀ := fun h => hP₀ (h.symm ▸ left_mem_line X Y)
    have hXP₀' : P₀ ≠ opp X := fun h => hP₀ (h ▸ opp_mem_line (left_mem_line X Y))
    obtain ⟨F, hF⟩ := exists_betw_mid hXP₀ hXP₀'
    obtain ⟨O, hQZO, hXOP₀⟩ := KlinePasch.axiomVII hX_not hPYQ (KlineOrder.axiomIII hXZY) ⟨F, hF⟩
    exact ⟨O, mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomIII hXOP₀))))))),
      line_comm Q O ▸ mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hQZO))))))⟩
  · have hX_not : opp X ∉ line Y P₀ := by
      intro h
      exact not_mem_line_perm₁ hXY hXY' hP₀ (by simpa [opp_opp] using opp_mem_line h)
    obtain ⟨O, hZOQ', hP₀OX'⟩ := pasch_inner hX_not (betw_opp_right hPYQ)
      (KlineOrder.axiomIII (betw_opp_left hXYZ))
    exact ⟨O, line_opp_right P₀ X ▸ mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hP₀OX')))))),
      line_opp_right O Q ▸ mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hZOQ')))))⟩

private theorem exists_inter_of_triangle_lines {P₀ X Y Q Z : P}
    (hXY : X ≠ Y) (hXY' : Y ≠ opp X) (hP₀ : P₀ ∉ line X Y)
    (hQ : Q ∈ line P₀ Y) (hQP₀ : Q ≠ P₀) (hQP₀' : Q ≠ opp P₀)
    (hQY : Q ≠ Y) (hQY' : Q ≠ opp Y)
    (hZ : Z ∈ line X Y) (hZX : Z ≠ X) (hZX' : Z ≠ opp X)
    (hZY : Z ≠ Y) (hZY' : Z ≠ opp Y) :
    ∃ O : P, O ∈ line P₀ X ∧ Z ∈ line O Q := by
  rw [mem_line_iff] at hQ hZ
  have hQ' : (Betw P₀ Q Y ∨ Betw P₀ Y Q) ∨ (Betw P₀ (opp Q) Y ∨ Betw P₀ Y (opp Q)) := by
    rcases hQ with h | h | h | h | h | h | h | h
    · exact (hQP₀ h).elim
    · exact (hQP₀' h).elim
    · exact (hQY h).elim
    · exact (hQY' h).elim
    · exact Or.inr (Or.inr (betw_opp_right (KlineOrder.axiomIII h)))
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hZ' : (Betw X Z Y ∨ Betw X Y Z) ∨ (Betw X (opp Z) Y ∨ Betw X Y (opp Z)) := by
    rcases hZ with h | h | h | h | h | h | h | h
    · exact (hZX h).elim
    · exact (hZX' h).elim
    · exact (hZY h).elim
    · exact (hZY' h).elim
    · exact Or.inr (Or.inr (betw_opp_right (KlineOrder.axiomIII h)))
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
  rcases hQ' with hQ₁ | hQ₂ <;> rcases hZ' with hZ₁ | hZ₂
  · exact exists_inter_of_triangle_betw hXY hXY' hP₀ hQ₁ hZ₁
  · obtain ⟨O, hO, hZ''⟩ := exists_inter_of_triangle_betw hXY hXY' hP₀ hQ₁ hZ₂
    exact ⟨O, hO, by simpa [opp_opp] using opp_mem_line hZ''⟩
  · obtain ⟨O, hO, hZ''⟩ := exists_inter_of_triangle_betw hXY hXY' hP₀ hQ₂ hZ₁
    exact ⟨O, hO, line_opp_right O Q ▸ hZ''⟩
  · obtain ⟨O, hO, hZ''⟩ := exists_inter_of_triangle_betw hXY hXY' hP₀ hQ₂ hZ₂
    exact ⟨O, hO, line_opp_right O Q ▸ (by simpa [opp_opp] using opp_mem_line hZ'')⟩

private theorem line_subset_plane_of_not_mem_AB {A B C X Y : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hX : X ∈ plane A B C) (hY : Y ∈ plane A B C)
    (hXY : X ≠ Y) (hXY' : Y ≠ opp X)
    (hY_not_AB : Y ∉ line A B) (hYC : Y ≠ C) (hYC' : Y ≠ opp C) :
    line X Y ⊆ plane A B C := by
  have hAB_l : IsLine (line A B) := ⟨A, B, hAB, fun h => hAB' (isOpposite_iff_eq_opp.mp h), rfl⟩
  have hXY_l : IsLine (line X Y) := ⟨X, Y, hXY, fun h => hXY' (isOpposite_iff_eq_opp.mp h), rfl⟩
  have hYC_opp : C ≠ opp Y := fun h => hYC' (eq_opp_iff_opp_eq.mp h).symm
  have hYC_l : IsLine (line Y C) := ⟨Y, C, hYC, fun h => hYC_opp (isOpposite_iff_eq_opp.mp h), rfl⟩
  have hne1 : line A B ≠ line X Y := fun h => hY_not_AB (h ▸ right_mem_line X Y)
  have hne2 : line A B ≠ line Y C := fun h => hC (h ▸ right_mem_line Y C)
  have huniq : ∀ l : Set P, IsLine l → line A B ≠ l → ∀ U V : P,
      U ∈ segment A B → V ∈ segment A B → U ∈ l → V ∈ l → U = V := by
    intro l hl hne U V hU hV hUl hVl
    have hU_AB : U ∈ line A B :=
      mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hU))))))
    have hV_AB : V ∈ line A B :=
      mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hV))))))
    rcases eq_or_eq_opp_of_mem_inter_line hAB_l hl hne hU_AB hUl hV_AB hVl with h | h
    · exact h.symm
    · exact (not_opp_mem_triangleSides hAB hAB' hC (Or.inl (Or.inl hU))
        (Or.inl (Or.inl hV)) h).elim
  obtain ⟨P₁, P₂, P₃, h1, h2, h3, h12, h13, h23⟩ := exists_three_mem_segment hAB hAB'
  have hP₀_ex : ∃ P₀ ∈ segment A B, P₀ ∉ line X Y ∧ P₀ ∉ line Y C := by
    by_cases h1a : P₁ ∉ line X Y ∧ P₁ ∉ line Y C
    · exact ⟨P₁, h1, h1a⟩
    by_cases h2a : P₂ ∉ line X Y ∧ P₂ ∉ line Y C
    · exact ⟨P₂, h2, h2a⟩
    by_cases h3a : P₃ ∉ line X Y ∧ P₃ ∉ line Y C
    · exact ⟨P₃, h3, h3a⟩
    rw [not_and_or, not_not, not_not] at h1a h2a h3a
    rcases h1a with h1x | h1y <;> rcases h2a with h2x | h2y <;> rcases h3a with h3x | h3y
    · exact (h12 (huniq _ hXY_l hne1 P₁ P₂ h1 h2 h1x h2x)).elim
    · exact (h12 (huniq _ hXY_l hne1 P₁ P₂ h1 h2 h1x h2x)).elim
    · exact (h13 (huniq _ hXY_l hne1 P₁ P₃ h1 h3 h1x h3x)).elim
    · exact (h23 (huniq _ hYC_l hne2 P₂ P₃ h2 h3 h2y h3y)).elim
    · exact (h23 (huniq _ hXY_l hne1 P₂ P₃ h2 h3 h2x h3x)).elim
    · exact (h13 (huniq _ hYC_l hne2 P₁ P₃ h1 h3 h1y h3y)).elim
    · exact (h12 (huniq _ hYC_l hne2 P₁ P₂ h1 h2 h1y h2y)).elim
    · exact (h12 (huniq _ hYC_l hne2 P₁ P₂ h1 h2 h1y h2y)).elim
  obtain ⟨P₀, hP₀_seg, hP₀_not_XY, hP₀_not_YC⟩ := hP₀_ex
  have hP₀_side : P₀ ∈ triangleSides A B C := Or.inl (Or.inl hP₀_seg)
  have hYP₀ : Y ≠ P₀ := fun h => hP₀_not_XY (h ▸ right_mem_line X Y)
  have hYP₀' : P₀ ≠ opp Y := fun h => hP₀_not_XY (h ▸ opp_mem_line (right_mem_line X Y))
  obtain ⟨Q, hQ_bd, hQ_line, hQP₀⟩ :=
    exists_mem_triangleBoundary_of_mem_plane hAB hAB' hC hY hP₀_side hYP₀ hYP₀'
  have hQ_side : Q ∈ triangleSides A B C := by
    rcases hQ_bd with (rfl | rfl | rfl) | hQside
    · have hAP₀' : P₀ ≠ opp Q := betw_ne_opp_mid_left hP₀_seg
      have hEq1 := line_eq_of_mem_of_mem hYP₀ hYP₀' hQ_line (right_mem_line Y P₀) hQP₀ hAP₀'
      have hEq2 := line_eq_of_mem_of_mem hAB hAB' (left_mem_line Q B)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hP₀_seg))))))) hQP₀ hAP₀'
      exact (hY_not_AB (hEq2 ▸ hEq1 ▸ left_mem_line Y P₀)).elim
    · have hBP₀' : P₀ ≠ opp Q := fun h => betw_ne_opp_right hP₀_seg (eq_opp_iff_opp_eq.mp h).symm
      have hEq1 := line_eq_of_mem_of_mem hYP₀ hYP₀' hQ_line (right_mem_line Y P₀) hQP₀ hBP₀'
      have hEq2 := line_eq_of_mem_of_mem hAB hAB' (right_mem_line A Q)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hP₀_seg))))))) hQP₀ hBP₀'
      exact (hY_not_AB (hEq2 ▸ hEq1 ▸ left_mem_line Y P₀)).elim
    · exact (hP₀_not_YC (mem_line_swap hQ_line hYC.symm hYC_opp)).elim
    · exact hQside
  by_cases hQY : Q = Y
  · subst hQY
    exact line_subset_plane_of_mem_sides hAB hAB' hC hX hQ_side hXY hXY'
  by_cases hQY' : Q = opp Y
  · have hY_eq : Y = opp Q := eq_opp_iff_opp_eq.mpr hQY'.symm
    rw [hY_eq, ← line_opp_right]
    exact line_subset_plane_of_mem_sides hAB hAB' hC hX hQ_side
      (fun h => hXY' (hY_eq.trans (congrArg opp h.symm)))
      (fun h => hXY (by rw [hY_eq, h, opp_opp]))
  intro Z hZ
  by_cases hZX : Z = X
  · exact hZX ▸ hX
  by_cases hZX' : Z = opp X
  · exact hZX' ▸ opp_mem_plane hX
  by_cases hZY : Z = Y
  · exact hZY ▸ hY
  by_cases hZY' : Z = opp Y
  · exact hZY' ▸ opp_mem_plane hY
  have hQP₀' : Q ≠ opp P₀ := not_opp_mem_triangleSides hAB hAB' hC hP₀_side hQ_side
  obtain ⟨O, hO_line, hZ_OQ⟩ := exists_inter_of_triangle_lines hXY hXY' hP₀_not_XY
    (line_comm Y P₀ ▸ hQ_line) hQP₀ hQP₀' hQY hQY' hZ hZX hZX' hZY hZY'
  have hXP₀ : X ≠ P₀ := fun h => hP₀_not_XY (h ▸ left_mem_line X Y)
  have hXP₀' : P₀ ≠ opp X := fun h => hP₀_not_XY (h ▸ opp_mem_line (left_mem_line X Y))
  have hO_plane : O ∈ plane A B C :=
    line_subset_plane_of_mem_sides hAB hAB' hC hX hP₀_side hXP₀ hXP₀' (line_comm P₀ X ▸ hO_line)
  have hQ_not_P₀X : Q ∉ line P₀ X := by
    intro hQ_P₀X
    have hP₀X_l : IsLine (line P₀ X) := ⟨P₀, X, hXP₀.symm,
      fun h => hXP₀' (eq_opp_iff_opp_eq.mp (isOpposite_iff_eq_opp.mp h)).symm, rfl⟩
    have hP₀Y_l : IsLine (line P₀ Y) := ⟨P₀, Y, hYP₀.symm,
      fun h => hYP₀' (eq_opp_iff_opp_eq.mp (isOpposite_iff_eq_opp.mp h)).symm, rfl⟩
    have hne : line P₀ X ≠ line P₀ Y := by
      intro hEq
      have hX_P₀Y : X ∈ line P₀ Y := hEq ▸ right_mem_line P₀ X
      have hEq2 := line_eq_of_mem_of_mem hYP₀.symm
        (fun h => hYP₀' (eq_opp_iff_opp_eq.mp h).symm) hX_P₀Y (right_mem_line P₀ Y) hXY hXY'
      exact hP₀_not_XY (hEq2 ▸ left_mem_line P₀ Y)
    rcases eq_or_eq_opp_of_mem_inter_line hP₀X_l hP₀Y_l hne
        (left_mem_line P₀ X) (left_mem_line P₀ Y) hQ_P₀X (line_comm Y P₀ ▸ hQ_line) with h | h
    · exact hQP₀ h
    · exact hQP₀' h
  have hOQ : O ≠ Q := fun h => hQ_not_P₀X (h ▸ hO_line)
  have hOQ' : Q ≠ opp O := fun h => hQ_not_P₀X (h ▸ opp_mem_line hO_line)
  exact line_subset_plane_of_mem_sides hAB hAB' hC hO_plane hQ_side hOQ hOQ' hZ_OQ

/-- Theorem 35: If two distinct, non-opposite points lie in a plane, then the line joining them
lies in that plane. -/
theorem line_subset_plane {A B C X Y : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hX : X ∈ plane A B C) (hY : Y ∈ plane A B C)
    (hXY : X ≠ Y) (hXY' : Y ≠ opp X) : line X Y ⊆ plane A B C := by
  have hBC : B ≠ C := fun h => hC (h ▸ right_mem_line A B)
  have hBC' : C ≠ opp B := fun h => hC (h ▸ opp_mem_line (right_mem_line A B))
  have hCA : C ≠ A := fun h => hC (h ▸ left_mem_line A B)
  have hCA' : A ≠ opp C := fun h =>
    hC (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line A B))
  by_cases h1 : X ∈ line A B ∧ Y ∈ line A B
  · rw [line_eq_of_mem_of_mem hAB hAB' h1.1 h1.2 hXY hXY']
    exact line_AB_subset_plane hAB hAB'
  by_cases h2 : X ∈ line B C ∧ Y ∈ line B C
  · rw [line_eq_of_mem_of_mem hBC hBC' h2.1 h2.2 hXY hXY']
    exact line_BC_subset_plane hBC hBC'
  by_cases h3 : X ∈ line C A ∧ Y ∈ line C A
  · rw [line_eq_of_mem_of_mem hCA hCA' h3.1 h3.2 hXY hXY']
    exact line_CA_subset_plane hCA hCA'
  by_cases hY_AB : Y ∈ line A B
  · have hX_not_AB : X ∉ line A B := fun h => h1 ⟨h, hY_AB⟩
    by_cases hXC : X = C ∨ X = opp C
    · have hX_BC : X ∈ line B C :=
        hXC.elim (fun h => h ▸ right_mem_line B C) (fun h => h ▸ opp_mem_line (right_mem_line B C))
      have hX_CA : X ∈ line C A :=
        hXC.elim (fun h => h ▸ left_mem_line C A) (fun h => h ▸ opp_mem_line (left_mem_line C A))
      have hY_not_BC : Y ∉ line B C := fun h => h2 ⟨hX_BC, h⟩
      have hY_not_CA : Y ∉ line C A := fun h => h3 ⟨hX_CA, h⟩
      have hYA : Y ≠ A := fun h => hY_not_CA (h ▸ right_mem_line C A)
      have hYA' : Y ≠ opp A := fun h => hY_not_CA (h ▸ opp_mem_line (right_mem_line C A))
      rw [plane_perm] at hX hY ⊢
      exact line_subset_plane_of_not_mem_AB hBC hBC' (not_mem_line_perm₁ hAB hAB' hC)
        hX hY hXY hXY' hY_not_BC hYA hYA'
    · push Not at hXC
      rw [line_comm]
      exact line_subset_plane_of_not_mem_AB hAB hAB' hC hY hX hXY.symm
        (fun h => hXY' (eq_opp_iff_opp_eq.mp h).symm) hX_not_AB hXC.1 hXC.2
  · by_cases hYC : Y = C ∨ Y = opp C
    · have hY_BC : Y ∈ line B C :=
        hYC.elim (fun h => h ▸ right_mem_line B C) (fun h => h ▸ opp_mem_line (right_mem_line B C))
      have hY_CA : Y ∈ line C A :=
        hYC.elim (fun h => h ▸ left_mem_line C A) (fun h => h ▸ opp_mem_line (left_mem_line C A))
      have hX_not_BC : X ∉ line B C := fun h => h2 ⟨h, hY_BC⟩
      have hX_not_CA : X ∉ line C A := fun h => h3 ⟨h, hY_CA⟩
      have hXA : X ≠ A := fun h => hX_not_CA (h ▸ right_mem_line C A)
      have hXA' : X ≠ opp A := fun h => hX_not_CA (h ▸ opp_mem_line (right_mem_line C A))
      rw [plane_perm] at hX hY ⊢
      rw [line_comm]
      exact line_subset_plane_of_not_mem_AB hBC hBC' (not_mem_line_perm₁ hAB hAB' hC)
        hY hX hXY.symm (fun h => hXY' (eq_opp_iff_opp_eq.mp h).symm) hX_not_BC hXA hXA'
    · push Not at hYC
      exact line_subset_plane_of_not_mem_AB hAB hAB' hC hX hY hXY hXY' hY_AB hYC.1 hYC.2

/-! ### Theorem 34: Three non-collinear points of a plane determine the same plane -/

private theorem plane_subset_of_mem {A B C D E F : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hD : D ∈ plane A B C) (hE : E ∈ plane A B C) (hF : F ∈ plane A B C) :
    plane D E F ⊆ plane A B C := by
  intro X ⟨M, N, hM, hN, hMN, hMN', hX⟩
  have hmem_side : ∀ U ∈ triangleSides D E F, U ∈ plane A B C := by
    intro U hU
    rcases hU with (h | h) | h
    · exact line_subset_plane hAB hAB' hC hD hE (betw_ne_of_left h).symm (betw_ne_opp_left h)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact line_subset_plane hAB hAB' hC hE hF (betw_ne_of_left h).symm (betw_ne_opp_left h)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact line_subset_plane hAB hAB' hC hF hD (betw_ne_of_left h).symm (betw_ne_opp_left h)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  exact line_subset_plane hAB hAB' hC (hmem_side M hM) (hmem_side N hN) hMN
    (fun h => hMN' (isOpposite_iff_eq_opp.mpr h)) hX

private theorem plane_eq_replace_third {A B C D : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hD : D ∈ plane A B C) (hD_not : D ∉ line A B) :
    plane A B D = plane A B C := by
  refine Set.Subset.antisymm (plane_subset_of_mem hAB hAB' hC
    (line_AB_subset_plane hAB hAB' (left_mem_line A B))
    (line_AB_subset_plane hAB hAB' (right_mem_line A B)) hD) ?_
  have hA_ABD : A ∈ plane A B D := line_AB_subset_plane hAB hAB' (left_mem_line A B)
  have hB_ABD : B ∈ plane A B D := line_AB_subset_plane hAB hAB' (right_mem_line A B)
  have hD_ABD : D ∈ plane A B D := by
    have hBD : B ≠ D := fun h => hD_not (h ▸ right_mem_line A B)
    have hBD' : D ≠ opp B := fun h => hD_not (h ▸ opp_mem_line (right_mem_line A B))
    exact line_BC_subset_plane hBD hBD' (right_mem_line B D)
  obtain ⟨P₀, hP₀⟩ := exists_betw_mid hAB hAB'
  have hP₀_ABD : P₀ ∈ plane A B D := line_AB_subset_plane hAB hAB'
    (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hP₀)))))))
  have hDP₀ : D ≠ P₀ := fun h => hD_not (h ▸ mem_line_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hP₀)))))))
  have hDP₀' : P₀ ≠ opp D := fun h => hD_not (by
    have h1 : opp D ∈ line A B := h ▸ mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hP₀))))))
    simpa [opp_opp] using opp_mem_line h1)
  obtain ⟨Q, hQ_bd, hQ_line, hQP₀⟩ := exists_mem_triangleBoundary_of_mem_plane hAB hAB' hC hD
    (Or.inl (Or.inl hP₀)) hDP₀ hDP₀'
  have hQ_ABD : Q ∈ plane A B D :=
    line_subset_plane hAB hAB' hD_not hD_ABD hP₀_ABD hDP₀ hDP₀' hQ_line
  have hC_ABD : C ∈ plane A B D := by
    rcases hQ_bd with (rfl | rfl | rfl) | ((hQAB | hQBC) | hQCA)
    · have hEq := line_eq_of_mem_of_mem hDP₀ hDP₀' hQ_line (right_mem_line D P₀) hQP₀
        (betw_ne_opp_mid_left hP₀)
      have hEq2 := line_eq_of_mem_of_mem hAB hAB' (left_mem_line Q B)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hP₀)))))))
        hQP₀ (betw_ne_opp_mid_left hP₀)
      exact (hD_not (hEq2 ▸ hEq ▸ left_mem_line D P₀)).elim
    · have hBP₀' : P₀ ≠ opp Q := fun h => betw_ne_opp_right hP₀ (eq_opp_iff_opp_eq.mp h).symm
      have hEq := line_eq_of_mem_of_mem hDP₀ hDP₀' hQ_line (right_mem_line D P₀) hQP₀ hBP₀'
      have hEq2 := line_eq_of_mem_of_mem hAB hAB' (right_mem_line A Q)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hP₀))))))) hQP₀ hBP₀'
      exact (hD_not (hEq2 ▸ hEq ▸ left_mem_line D P₀)).elim
    · exact hQ_ABD
    · have hQP₀' : P₀ ≠ opp Q := fun h =>
        not_opp_mem_triangleSides hAB hAB' hC (Or.inl (Or.inl hP₀)) (Or.inl (Or.inl hQAB))
          (eq_opp_iff_opp_eq.mp h).symm
      have hEq := line_eq_of_mem_of_mem hDP₀ hDP₀' hQ_line (right_mem_line D P₀) hQP₀ hQP₀'
      have hEq2 := line_eq_of_mem_of_mem hAB hAB'
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hQAB)))))))
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hP₀))))))) hQP₀ hQP₀'
      exact (hD_not (hEq2 ▸ hEq ▸ left_mem_line D P₀)).elim
    · exact line_subset_plane hAB hAB' hD_not hB_ABD hQ_ABD
        (betw_ne_left hQBC).symm (betw_ne_opp_mid_left hQBC)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hQBC))))))))
    · exact line_subset_plane hAB hAB' hD_not hA_ABD hQ_ABD
        (betw_ne_right hQCA) (fun h => betw_ne_opp_right hQCA (eq_opp_iff_opp_eq.mp h).symm)
        (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (KlineOrder.axiomIII hQCA)))))))))
  exact plane_subset_of_mem hAB hAB' hD_not hA_ABD hB_ABD hC_ABD

/-- Theorem 34: Any three non-collinear points of a plane determine the same plane. -/
theorem plane_eq_of_nonCollinear {A B C D E F : P}
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hC : C ∉ line A B)
    (hDE : D ≠ E) (hDE' : E ≠ opp D) (hF : F ∉ line D E)
    (hD : D ∈ plane A B C) (hE : E ∈ plane A B C) (hF_pl : F ∈ plane A B C) :
    plane D E F = plane A B C := by
  have step : ∀ {U V W X Y Z : P}, U ≠ V → V ≠ opp U → W ∉ line U V →
      X ≠ Y → Y ≠ opp X → Z ∉ line X Y →
      X ∈ plane U V W → Y ∈ plane U V W → Z ∈ plane U V W →
      X ∉ line U V → plane X Y Z = plane U V W := by
    intro U V W X Y Z hUV hUV' hW hXY hXY' hZ hX_pl hY_pl hZ_pl hX_not
    have h1 : plane U V X = plane U V W := plane_eq_replace_third hUV hUV' hW hX_pl hX_not
    have hUX : U ≠ X := fun h => hX_not (h ▸ left_mem_line U V)
    have hUX' : X ≠ opp U := fun h => hX_not (h ▸ opp_mem_line (left_mem_line U V))
    have hV_not : V ∉ line U X := not_mem_line_swap hUV hUV' hX_not
    have hUXV : plane U X V = plane U V W := by rw [plane_perm, plane_perm, plane_swap, h1]
    have hY_UXV : Y ∈ plane U X V := hUXV.symm ▸ hY_pl
    have hZ_UXV : Z ∈ plane U X V := hUXV.symm ▸ hZ_pl
    by_cases hY_UX : Y ∈ line U X
    · have hZ_not : Z ∉ line U X := by
        intro hZ_UX
        have hEq := line_eq_of_mem_of_mem hUX hUX' (right_mem_line U X) hY_UX hXY hXY'
        exact hZ (hEq ▸ hZ_UX)
      have h2 : plane U X Z = plane U X V := plane_eq_replace_third hUX hUX' hV_not hZ_UXV hZ_not
      have hXZ : X ≠ Z := fun h => hZ (h ▸ left_mem_line X Y)
      have hXZ' : Z ≠ opp X := fun h => hZ (h ▸ opp_mem_line (left_mem_line X Y))
      have hU_not : U ∉ line X Z := not_mem_line_perm₁ hUX hUX' hZ_not
      have hY_not : Y ∉ line X Z := not_mem_line_swap hXY hXY' hZ
      have hXZU : plane X Z U = plane U X V := by rw [← plane_perm, h2]
      have h3 : plane X Z Y = plane X Z U :=
        plane_eq_replace_third hXZ hXZ' hU_not (hXZU.symm ▸ hY_UXV) hY_not
      rw [plane_perm, plane_perm, plane_swap]
      exact h3.trans (hXZU.trans hUXV)
    · have h2 : plane U X Y = plane U X V := plane_eq_replace_third hUX hUX' hV_not hY_UXV hY_UX
      have hU_not : U ∉ line X Y := not_mem_line_perm₁ hUX hUX' hY_UX
      have hXYU : plane X Y U = plane U X V := by rw [← plane_perm, h2]
      have h3 : plane X Y Z = plane X Y U :=
        plane_eq_replace_third hXY hXY' hU_not (hXYU.symm ▸ hZ_UXV) hZ
      exact h3.trans (hXYU.trans hUXV)
  by_cases hD_AB : D ∈ line A B
  · by_cases hE_AB : E ∈ line A B
    · have hF_not : F ∉ line A B := by
        intro hF_AB
        exact hF (line_eq_of_mem_of_mem hAB hAB' hD_AB hE_AB hDE hDE' ▸ hF_AB)
      have hFD : F ≠ D := fun h => hF (h ▸ left_mem_line D E)
      have hFD' : D ≠ opp F := fun h =>
        hF (eq_opp_iff_opp_eq.mp h ▸ opp_mem_line (left_mem_line D E))
      have hE_not : E ∉ line F D := not_mem_line_perm₂ hDE hDE' hF
      rw [plane_perm, plane_perm]
      exact step hAB hAB' hC hFD hFD' hE_not hF_pl hD hE hF_not
    · rw [plane_swap D E F]
      exact step hAB hAB' hC hDE.symm (fun h => hDE' (eq_opp_iff_opp_eq.mp h).symm)
        (line_comm D E ▸ hF) hE hD hF_pl hE_AB
  · exact step hAB hAB' hC hDE hDE' hF hD hE hF_pl hD_AB

/-! ### Theorem 36: Any two lines in a plane intersect in a point and its opposite -/

/-- Theorem 36: Every two lines in a plane intersect in two points, which are each other's
opposites. -/
theorem exists_inter_of_coplanar_lines {U V W A B C D : P}
    (hUV : U ≠ V) (hUV' : V ≠ opp U) (hW : W ∉ line U V)
    (hAB : A ≠ B) (hAB' : B ≠ opp A) (hCD : C ≠ D) (hCD' : D ≠ opp C)
    (hA : A ∈ plane U V W) (hB : B ∈ plane U V W)
    (hC : C ∈ plane U V W) (hD : D ∈ plane U V W) :
    ∃ H : P, H ∈ line A B ∧ H ∈ line C D ∧ opp H ∈ line A B ∧ opp H ∈ line C D := by
  by_contra hnone
  push Not at hnone
  have hdisj : ∀ X : P, X ∈ line A B → X ∉ line C D := fun X h1 h2 =>
    hnone X h1 h2 (opp_mem_line h1) (opp_mem_line h2)
  have hDB : D ≠ B := fun h => hdisj B (right_mem_line A B) (h ▸ right_mem_line C D)
  have hDB' : ¬ IsOpposite D B := fun h =>
    hdisj B (right_mem_line A B) (isOpposite_iff_eq_opp.mp h ▸ opp_mem_line (right_mem_line C D))
  obtain ⟨E, hDBE⟩ := exists_betw_of_ne_of_not_isOpposite hDB hDB'
  have hE_pl : E ∈ plane U V W := line_subset_plane hUV hUV' hW hD hB hDB
    (fun h => hDB' (isOpposite_iff_eq_opp.mpr h))
    (mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hDBE))))))))
  have hE_not_CD : E ∉ line C D := by
    intro hECD
    have hEq := line_eq_of_mem_of_mem hCD hCD' (right_mem_line C D) hECD
      (betw_ne_of_left hDBE).symm (betw_ne_opp_left hDBE)
    exact hdisj B (right_mem_line A B) (hEq ▸ mem_line_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hDBE)))))))
  have hE_not_AB : E ∉ line A B := by
    intro hEAB
    have hEq := line_eq_of_mem_of_mem hAB hAB' (right_mem_line A B) hEAB
      (betw_ne_right hDBE).symm (betw_ne_opp_right hDBE)
    exact hdisj D (hEq ▸ mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hDBE))))))
      (right_mem_line C D)
  have hpl_eq : plane C D E = plane U V W :=
    plane_eq_of_nonCollinear hUV hUV' hW hCD hCD' hE_not_CD hC hD hE_pl
  have hA_CDE : A ∈ plane C D E := hpl_eq.symm ▸ hA
  have hB_side : B ∈ triangleSides C D E := Or.inl (Or.inr hDBE)
  obtain ⟨Q, hQ_bd, hQ_AB, hQB⟩ :=
    exists_mem_triangleBoundary_of_mem_plane hCD hCD' hE_not_CD hA_CDE hB_side hAB hAB'
  have hQ_EC : Betw E Q C := by
    rcases hQ_bd with (rfl | rfl | rfl) | ((hQCD | hQDE) | hQEC)
    · exact (hdisj Q hQ_AB (left_mem_line Q D)).elim
    · exact (hdisj Q hQ_AB (right_mem_line C Q)).elim
    · exact (hE_not_AB hQ_AB).elim
    · exact (hdisj Q hQ_AB (mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hQCD)))))))).elim
    · have hDE : D ≠ E := (betw_ne_of_left hDBE).symm
      have hDE' : E ≠ opp D := betw_ne_opp_left hDBE
      have hAB_l : IsLine (line A B) := ⟨A, B, hAB, fun h => hAB' (isOpposite_iff_eq_opp.mp h), rfl⟩
      have hDE_l : IsLine (line D E) := ⟨D, E, hDE, fun h => hDE' (isOpposite_iff_eq_opp.mp h), rfl⟩
      have hne : line A B ≠ line D E := fun h => hE_not_AB (h ▸ right_mem_line D E)
      have hB_DE : B ∈ line D E := mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hDBE))))))
      have hQ_DE : Q ∈ line D E := mem_line_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hQDE))))))
      rcases eq_or_eq_opp_of_mem_inter_line hAB_l hDE_l hne
          (right_mem_line A B) hB_DE hQ_AB hQ_DE with h | h
      · exact (hQB h).elim
      · exact (not_betw_opp_mid hDBE (h ▸ hQDE)).elim
    · exact hQEC
  have hC_not_ED : C ∉ line E D := by
    rw [line_comm]
    exact not_mem_line_perm₁ hCD hCD' hE_not_CD
  obtain ⟨H, hDCH, hBQH⟩ := pasch_outer hC_not_ED (KlineOrder.axiomIII hDBE) hQ_EC
  have hBQ_eq : line B Q = line A B := line_eq_of_mem_of_mem hAB hAB'
    (right_mem_line A B) hQ_AB (betw_ne_left hBQH).symm (betw_ne_opp_mid_left hBQH)
  have hH_AB : H ∈ line A B := hBQ_eq ▸ mem_line_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBQH)))))))
  have hH_CD : H ∈ line C D := line_comm D C ▸ mem_line_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hDCH)))))))
  exact hdisj H hH_AB hH_CD
end Section5Plane

end LeanGeom.Papers.Kline1916
