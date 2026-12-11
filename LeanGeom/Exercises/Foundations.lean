import LeanGeom.Examples.Foundations
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Nat.Pairing

/-!
# Standalone Exercises for Chapters 1–2

Layer 4 exercises from Chapters 1 and 2 of *Liner Geometry*:
- Exercise 1.1.7 (`axioms_independent`)
- Exercise 1.2.5 (`exists_infinite_lineFinite`)
- Exercises 1.3.7 & 1.3.9 (`isDense_four_points_ratPlane`, `density_ratPlane`)
- Exercise 1.4.5 (`exists_liner_no_hyperplanes`)
- Exercise 1.6.9 (`L_iff_forall_isLineMonoidIdem`)
- Exercise 2.1.7 (`exists_not_hasKExchange_three`)
- Exercise 2.2.6 (`exists_omegaLong_rank_three_not_in_finite_hull`)
- Exercise 2.3.9 (`exists_plane_ne_univ_rank_three`)
- Exercise 2.5.3 (`exists_independent_union_not_independent`)
- Exercise 2.5.4 converse (`exists_subliner_independent_not_independent`)
- Exercise 2.5.18 (`exists_flat_rank_lt_add_relRank`)
- Exercise 2.5.20 (`exists_relRank_eq_one_not_hyperplane`)
-/

open Set Cardinal

universe u

namespace Liner

/-! ## Exercises 1.1.7, 1.2.5, 1.4.5 -/

/-- Exercise 1.1.7: Independence of `(IL)`, `(RL)`, and `(EL)`. -/
theorem axioms_independent :
    (∃ (Y : Type) (L : Y → Y → Y → Prop),
      (∀ x y, L x x y ∧ L x y y) ∧
      (∀ {a b x y}, L a x b → L a y b → x ≠ y → L x a y ∧ L x b y) ∧
      ¬ (∀ {x y}, L x y x → x = y)) ∧
    (∃ (Y : Type) (L : Y → Y → Y → Prop),
      (∀ {x y}, L x y x → x = y) ∧
      (∀ {a b x y}, L a x b → L a y b → x ≠ y → L x a y ∧ L x b y) ∧
      ¬ (∀ x y, L x x y ∧ L x y y)) ∧
    (∃ (Y : Type) (L : Y → Y → Y → Prop),
      (∀ {x y}, L x y x → x = y) ∧
      (∀ x y, L x x y ∧ L x y y) ∧
      ¬ (∀ {a b x y}, L a x b → L a y b → x ≠ y → L x a y ∧ L x b y)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Fin 2, fun _ _ _ => True, fun _ _ => ⟨trivial, trivial⟩,
      fun _ _ _ => ⟨trivial, trivial⟩, fun h => ?_⟩
    exact absurd (@h 0 1 trivial) (by decide)
  · refine ⟨Fin 2, fun _ _ _ => False, fun h => h.elim,
      fun h _ _ => h.elim, fun h => (h 0 0).1⟩
  · refine ⟨Fin 3, fun x y z => y = x ∨ y = z ∨ (x = 0 ∧ y = 1 ∧ z = 2), ?_, ?_, ?_⟩
    · rintro x y (rfl | rfl | ⟨h0, _, h2⟩)
      · rfl
      · rfl
      · exact absurd (h0.symm.trans h2) (by decide)
    · intro x y
      exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · intro hEL
      have h := @hEL 0 2 1 2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (Or.inr (Or.inl rfl)) (by decide)
      rcases h.1 with h1 | h1 | ⟨h1, _, _⟩ <;> exact absurd h1 (by decide)

/-- Exercise 1.2.5: An infinite line-finite liner (all lines have size 2 on `ℕ`). -/
theorem exists_infinite_lineFinite :
    ∃ (Y : Type) (_ : Liner Y), Infinite Y ∧ LineFinite Y := by
  let inst : Liner ℕ :=
    { L := fun x y z => y = x ∨ y = z
      identity := by rintro x y (rfl | rfl) <;> rfl
      refl := fun _ _ => ⟨Or.inl rfl, Or.inr rfl⟩
      exchange := by
        rintro a b x y (rfl | rfl) (rfl | rfl) hne
        · exact (hne rfl).elim
        · exact ⟨Or.inl rfl, Or.inr rfl⟩
        · exact ⟨Or.inr rfl, Or.inl rfl⟩
        · exact (hne rfl).elim }
  refine ⟨ℕ, inst, inferInstance, ?_⟩
  rintro S ⟨x, y, _, rfl⟩
  have hEq : line x y = ({x, y} : Set ℕ) := by
    ext z; rfl
  rw [hEq]
  exact (Set.finite_singleton y).insert x

/-- Exercise 1.4.5: A liner containing no hyperplanes (the empty liner). -/
theorem exists_liner_no_hyperplanes :
    ∃ (Y : Type) (_ : Liner Y), ∀ A B : Set Y, ¬ IsHyperplane A B := by
  let inst : Liner Empty :=
    { L := fun x _ _ => x.elim
      identity := fun {x} _ => x.elim
      refl := fun x _ => x.elim
      exchange := fun {a} _ => a.elim }
  refine ⟨Empty, inst, fun A B h => ?_⟩
  rcases exists_of_ssubset h.2.2.1 with ⟨x, _, _⟩
  exact x.elim

/-! ## Exercises 1.3.7 & 1.3.9: Density of the rational plane `ℚ × ℚ` -/

section RatPlane
local instance : Liner (ℚ × ℚ) := ratPlaneLiner

/-- **Exercise 1.3.7.** The 4-element set `{(0, 0), (6, 0), (0, 6), (2, 2)}` is dense
    in the rational plane `ℚ × ℚ`. -/
theorem isDense_four_points_ratPlane :
    IsDense ({(0, 0), (6, 0), (0, 6), (2, 2)} : Set (ℚ × ℚ)) := by
  rw [IsDense, closure, Set.eq_univ_iff_forall]
  intro p
  rw [Set.mem_sInter]
  rintro C ⟨hC, hsub⟩
  have h00 : ((0 : ℚ), (0 : ℚ)) ∈ C := hsub (by simp)
  have h60 : ((6 : ℚ), (0 : ℚ)) ∈ C := hsub (by simp)
  have h06 : ((0 : ℚ), (6 : ℚ)) ∈ C := hsub (by simp)
  have h22 : ((2 : ℚ), (2 : ℚ)) ∈ C := hsub (by simp)
  have h33 : ((3 : ℚ), (3 : ℚ)) ∈ C :=
    mem_closed_of_inter_ratPlane hC h00 h22 h60 h06 (by norm_num) (by norm_num) (by norm_num)
  have h30 : ((3 : ℚ), (0 : ℚ)) ∈ C :=
    mem_closed_of_inter_ratPlane hC h06 h22 h00 h60 (by norm_num) (by norm_num) (by norm_num)
  have h03 : ((0 : ℚ), (3 : ℚ)) ∈ C :=
    mem_closed_of_inter_ratPlane hC h60 h22 h00 h06 (by norm_num) (by norm_num) (by norm_num)
  have h32_3 : ((3 / 2 : ℚ), (3 : ℚ)) ∈ C :=
    mem_closed_of_inter_ratPlane hC h30 h22 h03 h33 (by norm_num) (by norm_num) (by norm_num)
  have h24 : ((2 : ℚ), (4 : ℚ)) ∈ C :=
    mem_closed_of_inter_ratPlane hC h00 h32_3 h60 h06 (by norm_num) (by norm_num) (by norm_num)
  have h66 : ((6 : ℚ), (6 : ℚ)) ∈ C :=
    mem_closed_of_inter_ratPlane hC h03 h24 h00 h33 (by norm_num) (by norm_num) (by norm_num)
  have h36 : ((3 : ℚ), (6 : ℚ)) ∈ C :=
    mem_closed_of_inter_ratPlane hC h06 h66 h30 h33 (by norm_num) (by norm_num) (by norm_num)
  have h63 : ((6 : ℚ), (3 : ℚ)) ∈ C :=
    mem_closed_of_inter_ratPlane hC h60 h66 h03 h33 (by norm_num) (by norm_num) (by norm_num)
  have hx_add3 : ∀ x : ℚ, (x, (0 : ℚ)) ∈ C → (x + 3, (0 : ℚ)) ∈ C := fun x hx => by
    have hmid : ((x + 3) / 2, (3 : ℚ)) ∈ C :=
      mem_closed_of_inter_ratPlane hC h36 hx h03 h33 (by norm_num) (by ring) (by ring)
    exact mem_closed_of_inter_ratPlane hC h06 hmid h00 h30 (by norm_num) (by ring) (by ring)
  have hx_sub3 : ∀ x : ℚ, (x, (0 : ℚ)) ∈ C → (x - 3, (0 : ℚ)) ∈ C := fun x hx => by
    have hmid : (x / 2, (3 : ℚ)) ∈ C :=
      mem_closed_of_inter_ratPlane hC h06 hx h03 h33 (by norm_num) (by ring) (by ring)
    exact mem_closed_of_inter_ratPlane hC h36 hmid h00 h30 (by norm_num) (by ring) (by ring)
  have hx_shift : ∀ (k : ℤ) (x : ℚ), (x, (0 : ℚ)) ∈ C → (x + 3 * k, (0 : ℚ)) ∈ C := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      have := hx_add3 (x + 3 * (n : ℚ)) (ih x hx)
      push_cast at this ⊢; convert this using 2; ring
    | pred n ih =>
      intro x hx
      have := hx_sub3 (x + 3 * (-(n : ℤ) : ℚ)) (ih x hx)
      push_cast at this ⊢; convert this using 2; ring
  have hy_add3 : ∀ y : ℚ, ((0 : ℚ), y) ∈ C → ((0 : ℚ), y + 3) ∈ C := fun y hy => by
    have hmid : ((3 : ℚ), (y + 3) / 2) ∈ C :=
      mem_closed_of_inter_ratPlane hC h63 hy h30 h33 (by norm_num) (by ring) (by ring)
    exact mem_closed_of_inter_ratPlane hC h60 hmid h00 h03 (by norm_num) (by ring) (by ring)
  have hy_sub3 : ∀ y : ℚ, ((0 : ℚ), y) ∈ C → ((0 : ℚ), y - 3) ∈ C := fun y hy => by
    have hmid : ((3 : ℚ), y / 2) ∈ C :=
      mem_closed_of_inter_ratPlane hC h60 hy h30 h33 (by norm_num) (by ring) (by ring)
    exact mem_closed_of_inter_ratPlane hC h63 hmid h00 h03 (by norm_num) (by ring) (by ring)
  have hy_shift : ∀ (k : ℤ) (y : ℚ), ((0 : ℚ), y) ∈ C → ((0 : ℚ), y + 3 * k) ∈ C := by
    intro k
    induction k with
    | zero => intro y hy; simpa using hy
    | succ n ih =>
      intro y hy
      have := hy_add3 (y + 3 * (n : ℚ)) (ih y hy)
      push_cast at this ⊢; convert this using 2; ring
    | pred n ih =>
      intro y hy
      have := hy_sub3 (y + 3 * (-(n : ℤ) : ℚ)) (ih y hy)
      push_cast at this ⊢; convert this using 2; ring
  have hx_all : ∀ x : ℚ, (x, (0 : ℚ)) ∈ C := by
    intro x
    by_cases hx0 : x = 0
    · exact hx0 ▸ h00
    · set a : ℤ := x.num
      set b : ℕ := x.den
      have hb_pos : (0 : ℚ) < b := by exact_mod_cast x.den_pos
      have hx_eq : x = (a : ℚ) / (b : ℚ) := (Rat.num_div_den x).symm
      have h6a : ((6 * a : ℚ), (0 : ℚ)) ∈ C := by
        have := hx_shift (2 * a) 0 h00
        push_cast at this; convert this using 2; ring
      have h3a3 : ((3 * a : ℚ), (3 : ℚ)) ∈ C :=
        mem_closed_of_inter_ratPlane hC h06 h6a h03 h33 (by norm_num) (by ring) (by ring)
      have h9b3 : ((0 : ℚ), (9 * b + 3 : ℚ)) ∈ C := by
        have := hy_shift (3 * (b : ℤ)) 3 h03
        push_cast at this; convert this using 2; ring
      have hsum : (3 * (a : ℚ) + (a : ℚ) / (b : ℚ), (0 : ℚ)) ∈ C :=
        mem_closed_of_inter_ratPlane hC h9b3 h3a3 h00 h30
          (by intro h; linarith)
          (by field_simp; ring)
          (by ring)
      have hfin := hx_shift (-a) (3 * (a : ℚ) + (a : ℚ) / (b : ℚ)) hsum
      rw [hx_eq]
      convert hfin using 2
      push_cast; ring
  have hy_all : ∀ y : ℚ, ((0 : ℚ), y) ∈ C := by
    intro y
    by_cases hy0 : y = 0
    · exact hy0 ▸ h00
    · set a : ℤ := y.num
      set b : ℕ := y.den
      have hb_pos : (0 : ℚ) < b := by exact_mod_cast y.den_pos
      have hy_eq : y = (a : ℚ) / (b : ℚ) := (Rat.num_div_den y).symm
      have h6a : ((0 : ℚ), (6 * a : ℚ)) ∈ C := by
        have := hy_shift (2 * a) 0 h00
        push_cast at this; convert this using 2; ring
      have h3_3a : ((3 : ℚ), (3 * a : ℚ)) ∈ C :=
        mem_closed_of_inter_ratPlane hC h60 h6a h30 h33 (by norm_num) (by ring) (by ring)
      have h9b3 : ((9 * b + 3 : ℚ), (0 : ℚ)) ∈ C := by
        have := hx_shift (3 * (b : ℤ)) 3 h30
        push_cast at this; convert this using 2; ring
      have hsum : ((0 : ℚ), 3 * (a : ℚ) + (a : ℚ) / (b : ℚ)) ∈ C :=
        mem_closed_of_inter_ratPlane hC h9b3 h3_3a h00 h03
          (by intro h; linarith)
          (by field_simp; ring)
          (by ring)
      have hfin := hy_shift (-a) (3 * (a : ℚ) + (a : ℚ) / (b : ℚ)) hsum
      rw [hy_eq]
      convert hfin using 2
      push_cast; ring
  rcases p with ⟨x, y⟩
  by_cases hx0 : x = 0
  · exact hx0 ▸ hy_all y
  by_cases hy0 : y = 0
  · exact hy0 ▸ hx_all x
  exact mem_closed_of_inter_ratPlane hC (hx_all (2 * x)) (hy_all (2 * y))
    (hx_all (3 * x)) (hy_all (3 * y / 2))
    (by intro h; apply mul_ne_zero hx0 hy0; linarith)
    (by ring) (by ring)

/-- **Exercise 1.3.9.** The density of the rational plane `ℚ × ℚ` is `4`. -/
theorem density_ratPlane : density (ℚ × ℚ) = 4 := by
  unfold density
  apply le_antisymm
  · have h4 : #({(0, 0), (6, 0), (0, 6), (2, 2)} : Set (ℚ × ℚ)) ≤ 4 := by
      calc #({(0, 0), (6, 0), (0, 6), (2, 2)} : Set (ℚ × ℚ))
          ≤ #({(6, 0), (0, 6), (2, 2)} : Set (ℚ × ℚ)) + 1 := Cardinal.mk_insert_le
        _ ≤ (#({(0, 6), (2, 2)} : Set (ℚ × ℚ)) + 1) + 1 :=
            add_le_add Cardinal.mk_insert_le le_rfl
        _ ≤ ((#({(2, 2)} : Set (ℚ × ℚ)) + 1) + 1) + 1 :=
            add_le_add (add_le_add Cardinal.mk_insert_le le_rfl) le_rfl
        _ = 4 := by
            rw [Cardinal.mk_singleton]
            norm_num
    have hle : sInf {κ : Cardinal.{0} | ∃ D : Set (ℚ × ℚ), IsDense D ∧ #D = κ} ≤
        #({(0, 0), (6, 0), (0, 6), (2, 2)} : Set (ℚ × ℚ)) :=
      csInf_le (OrderBot.bddBelow _) ⟨_, isDense_four_points_ratPlane, rfl⟩
    exact hle.trans h4
  · refine le_csInf ⟨#({(0, 0), (6, 0), (0, 6), (2, 2)} : Set (ℚ × ℚ)),
      _, isDense_four_points_ratPlane, rfl⟩ ?_
    rintro κ ⟨D, hD, rfl⟩
    by_contra hlt
    rw [not_le] at hlt
    have hle3 : #D ≤ 3 := cardinal_le_nat_of_lt_succ (by simpa using hlt)
    have hclosed : IsClosed D := isClosed_of_mk_le_three hle3
    have hDeq : D = Set.univ := by
      have h1 : closure D ⊆ D := sInter_subset_of_mem ⟨hclosed, Subset.rfl⟩
      rw [hD] at h1
      exact Subset.antisymm (subset_univ D) h1
    have h4 : #({(0, 0), (6, 0), (0, 6), (2, 2)} : Set (ℚ × ℚ)) = 4 := by
      rw [Cardinal.mk_insert (by simp), Cardinal.mk_insert (by simp),
        Cardinal.mk_insert (by simp), Cardinal.mk_singleton]
      norm_num
    have hbad : (4 : Cardinal.{0}) ≤ 3 := by
      rw [← h4]
      exact (Cardinal.mk_le_mk_of_subset (hDeq ▸ subset_univ _)).trans hle3
    norm_num at hbad

end RatPlane

section GenericLiner
variable {X : Type u} [Liner X]

/-! ## Exercise 1.6.9: Recovering `L` from the idempotents of `ℐ_X^l` -/

/-- The diagonal relation on a subset `S ⊆ X`. -/
def diagRel (S : Set X) : Set (X × X) :=
  {p : X × X | p.1 ∈ S ∧ p.1 = p.2}

/-- An element `E ∈ ℐ_X^l` is an idempotent if `E ∘ E = E`. -/
def IsLineMonoidIdem (E : Set (X × X)) : Prop :=
  InLineBijectionMonoid E ∧ relComp E E = E

omit [Liner X] in
lemma relComp_diagRel (S T : Set X) :
    relComp (diagRel S) (diagRel T) = diagRel (S ∩ T) := by
  ext ⟨x, y⟩
  simp only [relComp, diagRel, mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨z, ⟨hxT, rfl⟩, ⟨hxS, rfl⟩⟩
    exact ⟨⟨hxS, hxT⟩, rfl⟩
  · rintro ⟨⟨hxS, hxT⟩, rfl⟩
    exact ⟨x, ⟨hxT, rfl⟩, ⟨hxS, rfl⟩⟩

omit [Liner X] in
lemma relComp_diagRel_eq_left_iff (S T : Set X) :
    relComp (diagRel S) (diagRel T) = diagRel S ↔ S ⊆ T := by
  rw [relComp_diagRel]
  constructor
  · intro h x hxS
    have hmem : (x, x) ∈ diagRel (S ∩ T) := h ▸ ⟨hxS, rfl⟩
    exact hmem.1.2
  · intro hST
    rw [inter_eq_left.mpr hST]

lemma isLineMonoidIdem_diagRel_singleton (x : X) :
    IsLineMonoidIdem (diagRel ({x} : Set X)) := by
  refine ⟨Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩), ?_⟩
  · rintro a y₁ y₂ ⟨_, h1⟩ ⟨_, h2⟩; exact h1.symm.trans h2
  · rintro x₁ x₂ b ⟨_, h1⟩ ⟨_, h2⟩; exact h1.trans h2.symm
  · rintro _ ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩ _ ⟨⟨c, d⟩, ⟨hc, _⟩, rfl⟩
    exact (mem_singleton_iff.mp ha).trans (mem_singleton_iff.mp hc).symm
  · rintro _ ⟨⟨a, b⟩, ⟨ha, hab⟩, rfl⟩ _ ⟨⟨c, d⟩, ⟨hc, hcd⟩, rfl⟩
    exact hab.symm.trans ((mem_singleton_iff.mp ha).trans
      ((mem_singleton_iff.mp hc).symm.trans hcd))
  · rw [relComp_diagRel, inter_self]

lemma isLineMonoidIdem_diagRel_line {S : Set X} (hS : IsLine S) :
    IsLineMonoidIdem (diagRel S) := by
  have hfst : Prod.fst '' diagRel S = S := by
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩; exact ha
    · intro hx; exact ⟨(x, x), ⟨hx, rfl⟩, rfl⟩
  have hsnd : Prod.snd '' diagRel S = S := by
    ext y
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hab⟩, rfl⟩; exact hab ▸ ha
    · intro hy; exact ⟨(y, y), ⟨hy, rfl⟩, rfl⟩
  refine ⟨Or.inl ⟨?_, ?_, hfst.symm ▸ hS, hsnd.symm ▸ hS⟩, ?_⟩
  · rintro a y₁ y₂ ⟨_, h1⟩ ⟨_, h2⟩; exact h1.symm.trans h2
  · rintro x₁ x₂ b ⟨_, h1⟩ ⟨_, h2⟩; exact h1.trans h2.symm
  · rw [relComp_diagRel, inter_self]

lemma eq_diagRel_of_isLineMonoidIdem {E : Set (X × X)} (hE : IsLineMonoidIdem E) :
    E = diagRel (Prod.fst '' E) ∧
    (IsLine (Prod.fst '' E) ∨ (Prod.fst '' E).Subsingleton ∨ Prod.fst '' E = Set.univ) := by
  have hdiag : ∀ x y : X, (x, y) ∈ E → x = y := by
    intro x y hxy
    rcases hE.1 with ⟨hfun, hinj, _, _⟩ | ⟨hfun, hinj, _, _⟩ | rfl
    · have hcomp : (x, y) ∈ relComp E E := hE.2.symm ▸ hxy
      rcases hcomp with ⟨z, hxz, hzy⟩
      have hzy' : z = y := hfun x z y hxz hxy
      exact hinj x y y hxy (hzy' ▸ hzy)
    · have hcomp : (x, y) ∈ relComp E E := hE.2.symm ▸ hxy
      rcases hcomp with ⟨z, hxz, hzy⟩
      have hzy' : z = y := hfun x z y hxz hxy
      exact hinj x y y hxy (hzy' ▸ hzy)
    · exact hxy
  have hEeq : E = diagRel (Prod.fst '' E) := by
    ext ⟨x, y⟩
    constructor
    · intro hxy
      exact ⟨⟨(x, y), hxy, rfl⟩, hdiag x y hxy⟩
    · rintro ⟨⟨⟨a, b⟩, hab, h1⟩, h2⟩
      dsimp only at h1 h2
      subst h1; subst h2
      rw [← hdiag a b hab] at hab
      exact hab
  refine ⟨hEeq, ?_⟩
  rcases hE.1 with ⟨_, _, hL, _⟩ | ⟨_, _, hsub, _⟩ | rfl
  · exact Or.inl hL
  · exact Or.inr (Or.inl hsub)
  · refine Or.inr (Or.inr ?_)
    ext x
    simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_ofPred_eq,
      mem_univ, iff_true]
    exact ⟨x, rfl⟩

/-- **Exercise 1.6.9.** The line relation `L` of `X` is uniquely recovered from the idempotent
    semilattice of `ℐ_X^l`. -/
theorem L_iff_forall_isLineMonoidIdem (x y z : X) :
    L x y z ↔ ∀ E : Set (X × X), IsLineMonoidIdem E →
      relComp (diagRel {x}) E = diagRel {x} →
      relComp (diagRel {z}) E = diagRel {z} →
      relComp (diagRel {y}) E = diagRel {y} := by
  constructor
  · intro hxyz E hE hxE hzE
    rcases eq_diagRel_of_isLineMonoidIdem hE with ⟨hEeq, hdom⟩
    rw [hEeq, relComp_diagRel_eq_left_iff] at hxE hzE ⊢
    have hx : x ∈ Prod.fst '' E := hxE rfl
    have hz : z ∈ Prod.fst '' E := hzE rfl
    have hflat : IsFlat (Prod.fst '' E) := by
      rcases hdom with hL | hsub | huniv
      · exact isFlat_of_isLine hL
      · intro a ha b hb
        rw [hsub ha hb, line_self]
        exact singleton_subset_iff.mpr hb
      · rw [huniv]; intro _ _ _ _ _ _; trivial
    exact singleton_subset_iff.mpr (hflat x hx z hz hxyz)
  · intro hall
    by_cases hxz : x = z
    · subst hxz
      have h := hall (diagRel {x}) (isLineMonoidIdem_diagRel_singleton x)
        (by rw [relComp_diagRel, inter_self]) (by rw [relComp_diagRel, inter_self])
      rw [relComp_diagRel_eq_left_iff] at h
      have hyx : y = x := mem_singleton_iff.mp (h rfl)
      exact hyx ▸ refl_left x x
    · have h := hall (diagRel (line x z)) (isLineMonoidIdem_diagRel_line ⟨x, z, hxz, rfl⟩)
        ((relComp_diagRel_eq_left_iff {x} (line x z)).mpr
        (singleton_subset_iff.mpr (refl_left x z)))
        ((relComp_diagRel_eq_left_iff {z} (line x z)).mpr
        (singleton_subset_iff.mpr (refl_right x z)))
      rw [relComp_diagRel_eq_left_iff] at h
      exact h rfl

end GenericLiner

/-! ## Exercises 2.1.7, 2.2.6, 2.3.9, 2.5.3, 2.5.4, 2.5.18, 2.5.20 -/

/-- Exercise 2.1.7: A 6-element liner without the 3-Exchange Property. -/
theorem exists_not_hasKExchange_three :
    ∃ (Y : Type) (_ : Liner Y), ¬ HasKExchange Y 3 := by
  let : Liner (Fin 6) := deltaLiner
  refine ⟨Fin 6, deltaLiner, fun h3 => ?_⟩
  have hcard : #({0, 1} : Set (Fin 6)) < (3 : Cardinal.{0}) := by
    calc #({0, 1} : Set (Fin 6)) ≤ #({1} : Set (Fin 6)) + 1 := Cardinal.mk_insert_le
      _ = 2 := by rw [Cardinal.mk_singleton, one_add_one_eq_two]
      _ < 3 := by exact_mod_cast Nat.lt_succ_self 2
  have h2_not : (2 : Fin 6) ∉ flatHull ({0, 1} : Set (Fin 6)) := by
    rw [flatHull_pair]
    change ¬ deltaL 0 2 1
    simp [deltaL, sameTriple, inTriple]
  have h2_in : (2 : Fin 6) ∈ flatHull (insert (3 : Fin 6) {0, 1}) := by
    have h0 : (0 : Fin 6) ∈ flatHull (insert 3 {0, 1}) := subset_flatHull _ (by simp)
    have h1 : (1 : Fin 6) ∈ flatHull (insert 3 {0, 1}) := subset_flatHull _ (by simp)
    have h3m : (3 : Fin 6) ∈ flatHull (insert 3 {0, 1}) := subset_flatHull _ (by simp)
    have h4 : (4 : Fin 6) ∈ flatHull (insert 3 {0, 1}) :=
      isFlat_flatHull _ 0 h0 3 h3m (by change deltaL 0 4 3; simp [deltaL, sameTriple, inTriple])
    have h5 : (5 : Fin 6) ∈ flatHull (insert 3 {0, 1}) :=
      isFlat_flatHull _ 1 h1 3 h3m (by change deltaL 1 5 3; simp [deltaL, sameTriple, inTriple])
    exact isFlat_flatHull _ 4 h4 5 h5 (by change deltaL 4 2 5; simp [deltaL, sameTriple, inTriple])
  have h3_in : (3 : Fin 6) ∈ flatHull (insert (2 : Fin 6) {0, 1}) :=
    h3 {0, 1} hcard 3 2 h2_in h2_not
  have hsub : insert (2 : Fin 6) ({0, 1} : Set (Fin 6)) ⊆ {0, 1, 2} := by
    rintro z (rfl | rfl | rfl) <;> simp
  have h3_012 : (3 : Fin 6) ∈ ({0, 1, 2} : Set (Fin 6)) :=
    flatHull_minimal delta_isFlat_012 hsub h3_in
  simp at h3_012

section Exercise_2_2_6

/-- Canonical ternary line relation on the Euclidean plane `ℝ × ℝ`. -/
private def realPlaneL (p q r : ℝ × ℝ) : Prop :=
  (p = r → q = p) ∧ (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

private lemma realPlaneL_exchange_left {a b x y : ℝ × ℝ}
    (h1 : realPlaneL a x b) (h2 : realPlaneL a y b) (hne : x ≠ y) :
    realPlaneL x a y := by
  refine ⟨fun h => (hne h).elim, ?_⟩
  have hab : a ≠ b := by
    rintro rfl
    exact hne ((h1.1 rfl).trans (h2.1 rfl).symm)
  have hdx : (b.1 - a.1) * ((a.1 - x.1) * (y.2 - x.2) - (a.2 - x.2) * (y.1 - x.1)) = 0 := by
    linear_combination (x.1 - a.1) * h2.2 - (y.1 - a.1) * h1.2
  have hdy : (b.2 - a.2) * ((a.1 - x.1) * (y.2 - x.2) - (a.2 - x.2) * (y.1 - x.1)) = 0 := by
    linear_combination (x.2 - a.2) * h2.2 - (y.2 - a.2) * h1.2
  have hzero : (a.1 - x.1) * (y.2 - x.2) - (a.2 - x.2) * (y.1 - x.1) = 0 := by
    by_cases hx : b.1 - a.1 = 0
    · have hy : b.2 - a.2 ≠ 0 :=
        fun hy => hab (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
      exact (mul_eq_zero.mp hdy).resolve_left hy
    · exact (mul_eq_zero.mp hdx).resolve_left hx
  linarith

@[instance_reducible]
private def realPlaneLiner : Liner (ℝ × ℝ) where
  L := realPlaneL
  identity h := (h.1 rfl).symm
  refl x y := ⟨⟨fun _ => rfl, by ring⟩, ⟨fun h => h.symm, by ring⟩⟩
  exchange {a b x y} h1 h2 hne := by
    have h1' : realPlaneL b x a :=
      ⟨fun h => (h1.1 h.symm).trans h.symm, by linear_combination -h1.2⟩
    have h2' : realPlaneL b y a :=
      ⟨fun h => (h2.1 h.symm).trans h.symm, by linear_combination -h2.2⟩
    exact ⟨realPlaneL_exchange_left h1 h2 hne, realPlaneL_exchange_left h1' h2' hne⟩

local instance : Liner (ℝ × ℝ) := realPlaneLiner

private lemma exists_point_on_line_not_mem {p q : ℝ × ℝ} (hpq : p ≠ q)
    {S : Set (ℝ × ℝ)} (hS : S.Countable) :
    ∃ z : ℝ × ℝ, z ∈ line p q ∧ z ∉ S := by
  let f : ℝ → ℝ × ℝ := fun t => (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2))
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ h
    have h1 : p.1 + t₁ * (q.1 - p.1) = p.1 + t₂ * (q.1 - p.1) := congrArg Prod.fst h
    have h2 : p.2 + t₁ * (q.2 - p.2) = p.2 + t₂ * (q.2 - p.2) := congrArg Prod.snd h
    by_cases hx : q.1 - p.1 = 0
    · have hy : q.2 - p.2 ≠ 0 :=
        fun hy => hpq (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
      have hmul : (t₁ - t₂) * (q.2 - p.2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hy)
    · have hmul : (t₁ - t₂) * (q.1 - p.1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hx)
  have hpre : (f ⁻¹' S).Countable := hS.preimage hf_inj
  have hne : f ⁻¹' S ≠ Set.univ := by
    intro hEq
    have hle : #(Set.univ : Set ℝ) ≤ ℵ₀ := hEq ▸ Cardinal.mk_le_aleph0_iff.mpr hpre.to_subtype
    rw [Cardinal.mk_univ, Cardinal.mk_real] at hle
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
  have hex : ∃ t : ℝ, t ∉ f ⁻¹' S := by
    by_contra hall
    push Not at hall
    exact hne (Set.eq_univ_of_forall hall)
  rcases hex with ⟨t, ht⟩
  exact ⟨f t, ⟨fun h => (hpq h).elim, by dsimp only [f]; ring⟩, ht⟩

private lemma inter_lines_subsingleton {a b c d : ℝ × ℝ}
    (hne : line a b ≠ line c d) :
    (line a b ∩ line c d).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  exact hne ((line_eq_of_mem hx.1 hy.1 hxy).symm.trans (line_eq_of_mem hx.2 hy.2 hxy))

private noncomputable def badSet (X : Set (ℝ × ℝ)) (p q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  X ∪ ⋃ u ∈ X, ⋃ v ∈ X,
    if _ : line u v ≠ line p q then line u v ∩ line p q else ∅

private lemma countable_badSet {X : Set (ℝ × ℝ)} (hX : X.Countable) (p q : ℝ × ℝ) :
    (badSet X p q).Countable := by
  refine hX.union (hX.biUnion fun u _ => hX.biUnion fun v _ => ?_)
  split_ifs with h
  · exact (inter_lines_subsingleton h).countable
  · exact Set.countable_empty

private def u0 : ℝ × ℝ := (0, 0)
private def v0 : ℝ × ℝ := (1, 0)
private def w0 : ℝ × ℝ := (0, 1)
private def xPt (n : ℕ) : ℝ × ℝ := ((n + 2 : ℕ), 0)
private def yPt (n : ℕ) : ℝ × ℝ := (0, (n + 2 : ℕ))

private lemma xPt_ne_yPt (n : ℕ) : xPt n ≠ yPt n := by
  intro h
  have h1 : ((n + 2 : ℕ) : ℝ) = 0 := congrArg Prod.fst h
  exact Nat.cast_ne_zero.mpr (by omega) h1

private lemma sum_eq_of_mem_xyLine {k : ℕ} {z : ℝ × ℝ} (hz : z ∈ line (xPt k) (yPt k)) :
    z.1 + z.2 = (k : ℝ) + 2 := by
  have h := hz.2
  simp only [xPt, yPt, Nat.cast_add, Nat.cast_ofNat] at h
  have hpos : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hmul : ((k : ℝ) + 2) * (z.1 + z.2 - ((k : ℝ) + 2)) = 0 := by linarith
  linarith [(mul_eq_zero.mp hmul).resolve_left hpos]

private def E0 : Set (ℝ × ℝ) :=
  {u0, v0, w0} ∪ range xPt ∪ range yPt

private lemma countable_E0 : E0.Countable :=
  (((Set.countable_singleton w0).insert v0).insert u0).union (Set.countable_range xPt)
    |>.union (Set.countable_range yPt)

private noncomputable def aStep (n : ℕ) (prev : Fin n → ℝ × ℝ) : ℝ × ℝ :=
  Classical.choose (exists_point_on_line_not_mem (xPt_ne_yPt n)
    (countable_badSet (countable_E0.union (Set.countable_range prev)) (xPt n) (yPt n)))

private noncomputable def aPrefix : (n : ℕ) → Fin n → ℝ × ℝ
  | 0 => Fin.elim0
  | n + 1 => Fin.snoc (aPrefix n) (aStep n (aPrefix n))

private noncomputable def aPt (n : ℕ) : ℝ × ℝ :=
  aPrefix (n + 1) (Fin.last n)

private lemma aPrefix_eq_aPt : ∀ (m : ℕ) (i : Fin m), aPrefix m i = aPt i.1 := by
  intro m
  induction m with
  | zero => intro i; exact i.elim0
  | succ m ih =>
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rfl
    · rw [aPrefix, Fin.snoc_castSucc]
      exact ih j

private lemma aPt_spec (n : ℕ) :
    aPt n ∈ line (xPt n) (yPt n) ∧
    aPt n ∉ badSet (E0 ∪ range (aPrefix n)) (xPt n) (yPt n) := by
  have hEq : aPt n = aStep n (aPrefix n) := by
    simp only [aPt, aPrefix, Fin.snoc_last]
  rw [hEq]
  exact Classical.choose_spec (exists_point_on_line_not_mem (xPt_ne_yPt n)
    (countable_badSet (countable_E0.union (Set.countable_range (aPrefix n))) (xPt n) (yPt n)))

private lemma aPt_not_mem_E0 (n : ℕ) : aPt n ∉ E0 :=
  fun h => (aPt_spec n).2 (Or.inl (Or.inl h))

private lemma aPt_inj : Function.Injective aPt := by
  intro i j hij
  have hi := sum_eq_of_mem_xyLine (aPt_spec i).1
  have hj := sum_eq_of_mem_xyLine (hij ▸ (aPt_spec j).1)
  have hcast : (i : ℝ) = (j : ℝ) := by linarith
  exact_mod_cast hcast

private lemma aPt_not_mem_line_prev {i j : ℕ} (hij : i < j) {q : ℝ × ℝ}
    (hq : q ∈ E0 ∪ range (aPrefix j)) :
    aPt j ∉ line (aPt i) q := by
  intro hmem
  have hai_mem : aPt i ∈ E0 ∪ range (aPrefix j) :=
    Or.inr ⟨⟨i, hij⟩, aPrefix_eq_aPt j ⟨i, hij⟩⟩
  have hline_ne : line (aPt i) q ≠ line (xPt j) (yPt j) := by
    intro hEq
    have hai_xy : aPt i ∈ line (xPt j) (yPt j) := hEq ▸ refl_left (aPt i) q
    have h1 := sum_eq_of_mem_xyLine (aPt_spec i).1
    have h2 := sum_eq_of_mem_xyLine hai_xy
    have hlt : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    linarith
  apply (aPt_spec j).2
  refine Or.inr (mem_biUnion hai_mem (mem_biUnion hq ?_))
  rw [dite_eq_left hline_ne]
  exact ⟨hmem, (aPt_spec j).1⟩

private noncomputable def X0 : Set (ℝ × ℝ) := E0 ∪ range aPt
private def F0 (n : ℕ) : Set (ℝ × ℝ) := {p | ∃ i ≤ n, p = aPt i}

private lemma countable_X0 : X0.Countable :=
  countable_E0.union (Set.countable_range aPt)

private lemma inv_stage0 :
    ∀ n, ∀ p ∈ F0 n, ∀ q ∈ F0 n, p ≠ q → ∀ r ∈ X0, r ∈ line p q → r ∈ F0 n := by
  rintro n p ⟨i, hi, rfl⟩ q ⟨j, hj, rfl⟩ hpq r hr hmem
  by_cases hri : r = aPt i
  · exact ⟨i, hi, hri⟩
  by_cases hrj : r = aPt j
  · exact ⟨j, hj, hrj⟩
  have hij : i ≠ j := fun h => hpq (h ▸ rfl)
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hpq.symm (line_comm (aPt i) (aPt j) ▸ hmem) hrj hri hij.symm
      (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hij.symm)
  rcases hr with hrE | ⟨k, rfl⟩
  · exfalso
    have haj_in : aPt j ∈ line (aPt i) r := by
      have hEq := line_eq_of_mem (refl_left (aPt i) (aPt j)) hmem (Ne.symm hri)
      exact hEq ▸ refl_right (aPt i) (aPt j)
    exact aPt_not_mem_line_prev hlt (Or.inl hrE) haj_in
  · by_cases hkn : k ≤ n
    · exact ⟨k, hkn, rfl⟩
    · exfalso
      have hjk : j < k := lt_of_le_of_lt hj (Nat.lt_of_not_ge hkn)
      have hik : i < k := hlt.trans hjk
      have hq : aPt j ∈ E0 ∪ range (aPrefix k) := Or.inr ⟨⟨j, hjk⟩, aPrefix_eq_aPt k ⟨j, hjk⟩⟩
      exact aPt_not_mem_line_prev hik hq hmem

private noncomputable def enum0 : ℕ → ℝ × ℝ
  | 0 => u0
  | 1 => v0
  | 2 => w0
  | n + 3 =>
    match n % 3 with
    | 0 => xPt (n / 3)
    | 1 => yPt (n / 3)
    | _ => aPt (n / 3)

private lemma range_enum0 : range enum0 = X0 := by
  ext p
  constructor
  · rintro ⟨m, rfl⟩
    match m with
    | 0 => exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
    | 1 => exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
    | 2 => exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
    | n + 3 =>
      dsimp only [enum0]
      split
      · exact Or.inl (Or.inl (Or.inr ⟨n / 3, rfl⟩))
      · exact Or.inl (Or.inr ⟨n / 3, rfl⟩)
      · exact Or.inr ⟨n / 3, rfl⟩
  · rintro ((((rfl | rfl | rfl) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · refine ⟨3 * k + 3, ?_⟩
      dsimp only [enum0]
      have h1 : (3 * k) % 3 = 0 := by omega
      have h2 : (3 * k) / 3 = k := by omega
      simp [h1, h2]
    · refine ⟨3 * k + 1 + 3, ?_⟩
      dsimp only [enum0]
      have h1 : (3 * k + 1) % 3 = 1 := by omega
      have h2 : (3 * k + 1) / 3 = k := by omega
      simp [h1, h2]
    · refine ⟨3 * k + 2 + 3, ?_⟩
      dsimp only [enum0]
      have h1 : (3 * k + 2) % 3 = 2 := by omega
      have h2 : (3 * k + 2) / 3 = k := by omega
      simp [h1, h2]

private structure StageState (t : ℕ) where
  pts : ℕ → ℝ × ℝ
  X : Set (ℝ × ℝ)
  F : ℕ → Set (ℝ × ℝ)
  hX0 : X0 ⊆ X
  hX_count : X.Countable
  hpts : ∀ s < t, pts s ∈ X
  hF_mono : ∀ n, F n ⊆ F (n + 1)
  hF_sub : ∀ n, F n ⊆ X
  hF_miss : ∀ n, aPt (n + 1) ∉ F n
  hInv : ∀ n, ∀ p ∈ F n, ∀ q ∈ F n, p ≠ q → ∀ r ∈ X, r ∈ line p q → r ∈ F n

private noncomputable def lookupPt {t : ℕ} (st : StageState t) (idx : ℕ) : ℝ × ℝ :=
  if idx % 2 = 0 then enum0 (idx / 2)
  else if idx / 2 < t then st.pts (idx / 2)
  else u0

private lemma lookupPt_mem {t : ℕ} (st : StageState t) (idx : ℕ) : lookupPt st idx ∈ st.X := by
  unfold lookupPt
  split_ifs with h1 h2
  · exact st.hX0 (range_enum0 ▸ ⟨idx / 2, rfl⟩)
  · exact st.hpts (idx / 2) h2
  · exact st.hX0 (Or.inl (Or.inl (Or.inl (Or.inl rfl))))

private lemma step_inv {t : ℕ} (st : StageState t) {p q z : ℝ × ℝ}
    (hp : p ∈ st.X) (hq : q ∈ st.X) (hpq : p ≠ q)
    (hz_line : z ∈ line p q) (hz_not : z ∉ badSet st.X p q) :
    ∃ F' : ℕ → Set (ℝ × ℝ),
      (∀ n, st.F n ⊆ F' n) ∧
      (∀ n, F' n ⊆ insert z st.X) ∧
      (∀ n, F' n ⊆ F' (n + 1)) ∧
      (∀ n, aPt (n + 1) ∉ F' n) ∧
      (∀ n, ∀ a ∈ F' n, ∀ b ∈ F' n, a ≠ b → ∀ r ∈ insert z st.X, r ∈ line a b → r ∈ F' n) := by
  classical
  have hzX : z ∉ st.X := fun h => hz_not (Or.inl h)
  have hz_not_line : ∀ u ∈ st.X, ∀ v ∈ st.X, line u v ≠ line p q → z ∉ line u v := by
    intro u hu v hv hne hzu
    apply hz_not
    refine Or.inr (mem_biUnion hu (mem_biUnion hv ?_))
    rw [dite_eq_left hne]
    exact ⟨hzu, hz_line⟩
  have hF_mono_le : ∀ {m n}, m ≤ n → st.F m ⊆ st.F n := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (st.hF_mono _)
  by_cases hex : ∃ m, p ∈ st.F m ∧ q ∈ st.F m
  · let n₀ := Nat.find hex
    have hn₀ : p ∈ st.F n₀ ∧ q ∈ st.F n₀ := Nat.find_spec hex
    let F' : ℕ → Set (ℝ × ℝ) := fun m => if n₀ ≤ m then insert z (st.F m) else st.F m
    refine ⟨F', ?_, ?_, ?_, ?_, ?_⟩
    · intro m; dsimp only [F']; split_ifs <;> [exact subset_insert z _; exact Subset.rfl]
    · intro m; dsimp only [F']
      split_ifs
      · exact insert_subset_insert (st.hF_sub m)
      · exact (st.hF_sub m).trans (subset_insert z _)
    · intro m; dsimp only [F']
      split_ifs with h1 h2 h2
      · exact insert_subset_insert (st.hF_mono m)
      · omega
      · exact (st.hF_mono m).trans (subset_insert z _)
      · exact st.hF_mono m
    · intro m hmem; dsimp only [F'] at hmem
      split_ifs at hmem with h1
      · rcases hmem with hEq | hF
        · exact hzX (hEq ▸ st.hX0 (Or.inr ⟨m + 1, rfl⟩))
        · exact st.hF_miss m hF
      · exact st.hF_miss m hmem
    · intro m a ha b hb hab r hr hmem
      dsimp only [F'] at ha hb ⊢
      split_ifs at ha hb ⊢ with hm
      · rcases hr with rfl | hrX
        · exact Or.inl rfl
        · rcases ha with rfl | haF <;> rcases hb with rfl | hbF
          · exact (hab rfl).elim
          · right
            by_contra hrF
            have hrb : r ≠ b := fun h => hrF (h ▸ hbF)
            have hline_ne : line b r ≠ line p q := by
              intro hEq
              have hr_pq : r ∈ line p q := hEq ▸ refl_right b r
              exact hrF (st.hInv m p (hF_mono_le hm hn₀.1) q (hF_mono_le hm hn₀.2) hpq r hrX hr_pq)
            have hz_in : a ∈ line b r :=
              (line_eq_of_mem (refl_right a b) hmem hrb.symm).symm ▸ refl_left a b
            exact hz_not_line b (st.hF_sub m hbF) r hrX hline_ne hz_in
          · right
            by_contra hrF
            have hra : r ≠ a := fun h => hrF (h ▸ haF)
            have hline_ne : line a r ≠ line p q := by
              intro hEq
              have hr_pq : r ∈ line p q := hEq ▸ refl_right a r
              exact hrF (st.hInv m p (hF_mono_le hm hn₀.1) q (hF_mono_le hm hn₀.2) hpq r hrX hr_pq)
            have hz_in : b ∈ line a r :=
              (line_eq_of_mem (refl_left a b) hmem hra.symm).symm ▸ refl_right a b
            exact hz_not_line a (st.hF_sub m haF) r hrX hline_ne hz_in
          · exact Or.inr (st.hInv m a haF b hbF hab r hrX hmem)
      · rcases hr with rfl | hrX
        · exfalso
          have hline_ne : line a b ≠ line p q := by
            intro hEq
            have hp_ab : p ∈ line a b := hEq.symm ▸ refl_left p q
            have hq_ab : q ∈ line a b := hEq.symm ▸ refl_right p q
            exact Nat.find_min hex (Nat.lt_of_not_ge hm)
              ⟨st.hInv m a ha b hb hab p hp hp_ab, st.hInv m a ha b hb hab q hq hq_ab⟩
          exact hz_not_line a (st.hF_sub m ha) b (st.hF_sub m hb) hline_ne hmem
        · exact st.hInv m a ha b hb hab r hrX hmem
  · refine ⟨st.F, fun _ => Subset.rfl, fun m => (st.hF_sub m).trans (subset_insert z _),
      st.hF_mono, st.hF_miss, ?_⟩
    intro m a ha b hb hab r hr hmem
    rcases hr with rfl | hrX
    · exfalso
      have hline_ne : line a b ≠ line p q := by
        intro hEq
        have hp_ab : p ∈ line a b := hEq.symm ▸ refl_left p q
        have hq_ab : q ∈ line a b := hEq.symm ▸ refl_right p q
        exact hex ⟨m, st.hInv m a ha b hb hab p hp hp_ab, st.hInv m a ha b hb hab q hq hq_ab⟩
      exact hz_not_line a (st.hF_sub m ha) b (st.hF_sub m hb) hline_ne hmem
    · exact st.hInv m a ha b hb hab r hrX hmem

private noncomputable def stageStep (t : ℕ) (st : StageState t) : StageState (t + 1) := by
  classical
  let ab := (Nat.unpair t).1
  let p := lookupPt st (Nat.unpair ab).1
  let q := lookupPt st (Nat.unpair ab).2
  exact if hpq : p ≠ q then
    let hz := exists_point_on_line_not_mem hpq (countable_badSet st.hX_count p q)
    let z := Classical.choose hz
    let hzs := Classical.choose_spec hz
    let hstep := step_inv st (lookupPt_mem st _) (lookupPt_mem st _) hpq hzs.1 hzs.2
    { pts := fun s => if s = t then z else st.pts s
      X := insert z st.X
      F := Classical.choose hstep
      hX0 := st.hX0.trans (subset_insert z _)
      hX_count := st.hX_count.insert z
      hpts := fun s hs => by
        split_ifs with hst
        · exact mem_insert z _
        · exact mem_insert_of_mem z (st.hpts s (by omega))
      hF_mono := (Classical.choose_spec hstep).2.2.1
      hF_sub := (Classical.choose_spec hstep).2.1
      hF_miss := (Classical.choose_spec hstep).2.2.2.1
      hInv := (Classical.choose_spec hstep).2.2.2.2 }
  else
    { pts := fun s => if s = t then u0 else st.pts s
      X := st.X
      F := st.F
      hX0 := st.hX0
      hX_count := st.hX_count
      hpts := fun s hs => by
        split_ifs with hst
        · exact st.hX0 (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
        · exact st.hpts s (by omega)
      hF_mono := st.hF_mono
      hF_sub := st.hF_sub
      hF_miss := st.hF_miss
      hInv := st.hInv }

private noncomputable def stageRec : (t : ℕ) → StageState t
  | 0 =>
    { pts := fun _ => u0
      X := X0
      F := F0
      hX0 := Subset.rfl
      hX_count := countable_X0
      hpts := fun _ h => (Nat.not_lt_zero _ h).elim
      hF_mono := fun n p ⟨i, hi, hp⟩ => ⟨i, Nat.le_succ_of_le hi, hp⟩
      hF_sub := fun n p ⟨i, _, hp⟩ => Or.inr ⟨i, hp.symm⟩
      hF_miss := fun n ⟨i, hi, hEq⟩ => by
        have h := aPt_inj hEq
        omega
      hInv := inv_stage0 }
  | t + 1 => stageStep t (stageRec t)

private lemma stageRec_X_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (stageRec t₁).X ⊆ (stageRec t₂).X := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih =>
    refine ih.trans ?_
    dsimp only [stageRec, stageStep]
    split_ifs
    · exact subset_insert _ _
    · exact Subset.rfl

private lemma stageRec_F_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (n : ℕ) :
    (stageRec t₁).F n ⊆ (stageRec t₂).F n := by
  induction h with
  | refl => exact Subset.rfl
  | @step m _ ih =>
    refine ih.trans ?_
    dsimp only [stageRec, stageStep]
    split_ifs with hpq
    · let p := lookupPt (stageRec m) (Nat.unpair (Nat.unpair m).1).1
      let q := lookupPt (stageRec m) (Nat.unpair (Nat.unpair m).1).2
      have hzs := Classical.choose_spec
        (exists_point_on_line_not_mem hpq (countable_badSet (stageRec m).hX_count p q))
      exact (Classical.choose_spec (step_inv (stageRec m) (lookupPt_mem _ _) (lookupPt_mem _ _)
        hpq hzs.1 hzs.2)).1 n
    · exact Subset.rfl

private lemma stageRec_pts_eq {s t₁ t₂ : ℕ} (hs : s < t₁) (h : t₁ ≤ t₂) :
    (stageRec t₂).pts s = (stageRec t₁).pts s := by
  induction h with
  | refl => rfl
  | @step m hm ih =>
    rw [← ih]
    dsimp only [stageRec, stageStep]
    have hsm : s ≠ m := Nat.ne_of_lt (lt_of_lt_of_le hs hm)
    split_ifs <;> simp [hsm]

private lemma stageRec_step_spec (t : ℕ)
    (hpq : lookupPt (stageRec t) (Nat.unpair (Nat.unpair t).1).1 ≠
           lookupPt (stageRec t) (Nat.unpair (Nat.unpair t).1).2) :
    (stageRec (t + 1)).pts t ∈
      line (lookupPt (stageRec t) (Nat.unpair (Nat.unpair t).1).1)
           (lookupPt (stageRec t) (Nat.unpair (Nat.unpair t).1).2) ∧
    (stageRec (t + 1)).pts t ∉ (stageRec t).X := by
  dsimp only [stageRec, stageStep]
  rw [dite_eq_left hpq]
  simp only [ite_true]
  have hspec := Classical.choose_spec
    (exists_point_on_line_not_mem hpq
      (countable_badSet (stageRec t).hX_count
        (lookupPt (stageRec t) (Nat.unpair (Nat.unpair t).1).1)
        (lookupPt (stageRec t) (Nat.unpair (Nat.unpair t).1).2)))
  exact ⟨hspec.1, fun h => hspec.2 (Or.inl h)⟩

/-- **Exercise 2.2.6.** An `ℵ₀`-long subliner of `ℝ × ℝ` containing a rank-3 subset `A`
    such that `¬ A ⊆ flatHull B` for every finite `B ⊆ A`. -/
theorem exists_omegaLong_rank_three_not_in_finite_hull :
    ∃ (Y : Type) (_ : Liner Y) (A : Set Y),
      IsLong Y ℵ₀ ∧ rank A = 3 ∧ ∀ B : Set Y, B.Finite → B ⊆ A → ¬ A ⊆ flatHull B := by
  let Y : Set (ℝ × ℝ) := ⋃ t : ℕ, (stageRec t).X
  have hX0_sub_Y : X0 ⊆ Y := fun p hp => mem_iUnion.mpr ⟨0, (stageRec 0).hX0 hp⟩
  have hpts_sub_Y : ∀ s : ℕ, (stageRec (s + 1)).pts s ∈ Y := fun s =>
    mem_iUnion.mpr ⟨s + 1, (stageRec (s + 1)).hpts s (Nat.lt_succ_self s)⟩
  -- Every element of `Y` is indexed by some `idx : ℕ`
  have hY_idx : ∀ p ∈ Y, ∃ idx : ℕ, ∀ t : ℕ, idx < t → lookupPt (stageRec t) idx = p := by
    intro p hp
    rcases mem_iUnion.mp hp with ⟨t, hpt⟩
    induction t with
    | zero =>
      have hp0 : p ∈ range enum0 := range_enum0.symm ▸ hpt
      rcases hp0 with ⟨i, rfl⟩
      refine ⟨2 * i, fun m _ => ?_⟩
      unfold lookupPt
      have h1 : (2 * i) % 2 = 0 := by omega
      have h2 : (2 * i) / 2 = i := by omega
      simp [h1, h2]
    | succ t ih =>
      by_cases hprev : p ∈ (stageRec t).X
      · exact ih hprev
      · have hpeq : p = (stageRec (t + 1)).pts t := by
          dsimp only [stageRec, stageStep] at hpt ⊢
          split_ifs at hpt ⊢ with hpq
          · simp only [ite_true]
            exact (mem_insert_iff.mp hpt).resolve_right hprev
          · exact (hprev hpt).elim
        refine ⟨2 * t + 1, fun m hm => ?_⟩
        unfold lookupPt
        have h1 : (2 * t + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * t + 1) / 2 = t := by omega
        have h3 : t < m := by omega
        simp only [h1, ite_false, h2, h3, ite_true]
        rw [hpeq]
        exact stageRec_pts_eq (Nat.lt_succ_self t) (Nat.succ_le_of_lt h3)
  let A : Set Y := {p : Y | p.1 ∈ range aPt}
  refine ⟨Y, instSubliner Y, A, ?_, ?_, ?_⟩
  · -- `IsLong Y ℵ₀`
    rintro S ⟨p, q, hpq, rfl⟩
    have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
    rcases hY_idx p.1 p.2 with ⟨a, ha⟩
    rcases hY_idx q.1 q.2 with ⟨b, hb⟩
    let T : ℕ := max a b + 1
    let g : ℕ → line p q := fun k =>
      let t := Nat.pair (Nat.pair a b) (k + T)
      have ht_a : a < t := by
        have h1 : k + T ≤ t := Nat.right_le_pair _ _
        omega
      have ht_b : b < t := by
        have h1 : k + T ≤ t := Nat.right_le_pair _ _
        omega
      have hlookup_a : lookupPt (stageRec t) (Nat.unpair (Nat.unpair t).1).1 = p.1 := by
        rw [Nat.unpair_pair, Nat.unpair_pair]
        exact ha t ht_a
      have hlookup_b : lookupPt (stageRec t) (Nat.unpair (Nat.unpair t).1).2 = q.1 := by
        rw [Nat.unpair_pair, Nat.unpair_pair]
        exact hb t ht_b
      have hspec := stageRec_step_spec t (by rw [hlookup_a, hlookup_b]; exact hpq')
      ⟨⟨(stageRec (t + 1)).pts t, hpts_sub_Y t⟩, by
        change (stageRec (t + 1)).pts t ∈ line p.1 q.1
        rw [← hlookup_a, ← hlookup_b]
        exact hspec.1⟩
    have hg_inj : Function.Injective g := by
      intro k₁ k₂ hEq
      by_contra hne
      wlog hlt : k₁ < k₂ generalizing k₁ k₂
      · exact this hEq.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne))
      let t₁ := Nat.pair (Nat.pair a b) (k₁ + T)
      let t₂ := Nat.pair (Nat.pair a b) (k₂ + T)
      have ht_lt : t₁ < t₂ := Nat.pair_lt_pair_right _ (by omega)
      have hval : (stageRec (t₁ + 1)).pts t₁ = (stageRec (t₂ + 1)).pts t₂ :=
        congrArg (fun x : line p q => x.1.1) hEq
      have ht₂_a : a < t₂ := by have := Nat.right_le_pair (Nat.pair a b) (k₂ + T); omega
      have ht₂_b : b < t₂ := by have := Nat.right_le_pair (Nat.pair a b) (k₂ + T); omega
      have hlookup_a : lookupPt (stageRec t₂) (Nat.unpair (Nat.unpair t₂).1).1 = p.1 := by
        rw [Nat.unpair_pair, Nat.unpair_pair]; exact ha t₂ ht₂_a
      have hlookup_b : lookupPt (stageRec t₂) (Nat.unpair (Nat.unpair t₂).1).2 = q.1 := by
        rw [Nat.unpair_pair, Nat.unpair_pair]; exact hb t₂ ht₂_b
      have hnot := (stageRec_step_spec t₂ (by rw [hlookup_a, hlookup_b]; exact hpq')).2
      have hmem : (stageRec (t₁ + 1)).pts t₁ ∈ (stageRec t₂).X :=
        stageRec_X_mono (Nat.succ_le_of_lt ht_lt)
        ((stageRec (t₁ + 1)).hpts t₁ (Nat.lt_succ_self t₁))
      exact hnot (hval ▸ hmem)
    exact Cardinal.aleph0_le_mk_iff.mpr (Infinite.of_injective g hg_inj)
  · -- `rank A = 3`
    apply le_antisymm
    · let uY : Y := ⟨u0, hX0_sub_Y (Or.inl (Or.inl (Or.inl (Or.inl rfl))))⟩
      let vY : Y := ⟨v0, hX0_sub_Y (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))⟩
      let wY : Y := ⟨w0, hX0_sub_Y (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl)))))⟩
      have hA_sub : A ⊆ flatHull ({uY, vY, wY} : Set Y) := by
        rintro ⟨p, hpY⟩ ⟨n, rfl⟩
        let xY : Y := ⟨xPt n, hX0_sub_Y (Or.inl (Or.inl (Or.inr ⟨n, rfl⟩)))⟩
        let yY : Y := ⟨yPt n, hX0_sub_Y (Or.inl (Or.inr ⟨n, rfl⟩))⟩
        have hx_hull : xY ∈ flatHull ({uY, vY, wY} : Set Y) :=
          isFlat_flatHull _ uY (subset_flatHull _ (by simp)) vY (subset_flatHull _ (by simp))
            ⟨fun h => absurd (congrArg Prod.fst h) (by norm_num [uY, vY, u0, v0]),
              by simp [uY, vY, xY, u0, v0, xPt]⟩
        have hy_hull : yY ∈ flatHull ({uY, vY, wY} : Set Y) :=
          isFlat_flatHull _ uY (subset_flatHull _ (by simp)) wY (subset_flatHull _ (by simp))
            ⟨fun h => absurd (congrArg Prod.snd h) (by norm_num [uY, wY, u0, w0]),
              by simp [uY, wY, yY, u0, w0, yPt]⟩
        exact isFlat_flatHull _ xY hx_hull yY hy_hull (aPt_spec n).1
      calc rank A ≤ #({uY, vY, wY} : Set Y) := rank_le_mk_of_subset_flatHull hA_sub
        _ ≤ #({vY, wY} : Set Y) + 1 := Cardinal.mk_insert_le
        _ ≤ (#({wY} : Set Y) + 1) + 1 := add_le_add Cardinal.mk_insert_le le_rfl
        _ = 3 := by rw [Cardinal.mk_singleton]; norm_num
    · by_contra hlt
      rw [not_le] at hlt
      have hle2 : rank A ≤ 2 := cardinal_le_nat_of_lt_succ (by simpa using hlt)
      rcases exists_set_mk_eq_rank A with ⟨C, hAC, hCcard⟩
      rw [← hCcard] at hle2
      have hA0 : (⟨aPt 0, hX0_sub_Y (Or.inr ⟨0, rfl⟩)⟩ : Y) ∈ A := ⟨0, rfl⟩
      have hA1 : (⟨aPt 1, hX0_sub_Y (Or.inr ⟨1, rfl⟩)⟩ : Y) ∈ A := ⟨1, rfl⟩
      have hA2 : (⟨aPt 2, hX0_sub_Y (Or.inr ⟨2, rfl⟩)⟩ : Y) ∈ A := ⟨2, rfl⟩
      have hC_sub_line : ∃ p q : Y, flatHull C ⊆ line p q := by
        by_cases hC0 : C = ∅
        · exfalso
          rw [hC0, flatHull_empty] at hAC
          exact hAC hA0
        · rcases nonempty_iff_ne_empty.mpr hC0 with ⟨p, hpC⟩
          by_cases hC1 : C \ {p} = ∅
          · refine ⟨p, p, ?_⟩
            have hCeq : C = {p} := Subset.antisymm
              (fun z hz => by_contra fun hzp => by
                have : z ∈ C \ {p} := ⟨hz, hzp⟩; rw [hC1] at this; exact this)
              (singleton_subset_iff.mpr hpC)
            rw [hCeq, flatHull_singleton, line_self]
          · rcases nonempty_iff_ne_empty.mpr hC1 with ⟨q, hqC, hqp⟩
            refine ⟨p, q, ?_⟩
            have hCeq : C = {p, q} := by
              refine Subset.antisymm (fun z hz => ?_) (pair_subset hpC hqC)
              by_contra hzq
              simp only [mem_insert_iff, mem_singleton_iff, not_or] at hzq
              have h3 : #({p, q, z} : Set Y) = 3 := by
                rw [Cardinal.mk_insert (by simp [Ne.symm hqp, Ne.symm hzq.1]),
                  Cardinal.mk_insert (by simp [Ne.symm hzq.2]), Cardinal.mk_singleton]
                norm_num
              have hbad : (3 : Cardinal.{0}) ≤ 2 :=
                h3 ▸ (Cardinal.mk_le_mk_of_subset
                (by rintro w (rfl | rfl | rfl) <;> assumption)).trans hle2
              norm_num at hbad
            rw [hCeq, flatHull_pair]
      rcases hC_sub_line with ⟨p, q, hCline⟩
      have h0 : aPt 0 ∈ line p.1 q.1 := hCline (hAC hA0)
      have h1 : aPt 1 ∈ line p.1 q.1 := hCline (hAC hA1)
      have h2 : aPt 2 ∈ line p.1 q.1 := hCline (hAC hA2)
      have h01 : aPt 0 ≠ aPt 1 := fun h => absurd (aPt_inj h) (by decide)
      have h2_in : aPt 2 ∈ line (aPt 0) (aPt 1) := (line_eq_of_mem h0 h1 h01).symm ▸ h2
      have hq1 : aPt 1 ∈ E0 ∪ range (aPrefix 2) :=
        Or.inr ⟨⟨1, by decide⟩, aPrefix_eq_aPt 2 ⟨1, by decide⟩⟩
      exact aPt_not_mem_line_prev (by decide : 0 < 2) hq1 h2_in
  · -- `∀ B, B.Finite → B ⊆ A → ¬ A ⊆ flatHull B`
    intro B hB hBA hAB
    classical
    have hexN : ∃ N : ℕ, ∀ b ∈ B, ∃ i ≤ N, b.1 = aPt i := by
      let Fb : Finset Y := hB.toFinset
      have hFb : ∀ b ∈ Fb, ∃ i : ℕ, b.1 = aPt i := fun b hb => by
        rcases hBA (hB.mem_toFinset.mp hb) with ⟨i, hi⟩
        exact ⟨i, hi.symm⟩
      choose idx hidx using fun b : Fb => hFb b.1 b.2
      refine ⟨Fb.attach.sup idx, fun b hb => ?_⟩
      have hb' : b ∈ Fb := hB.mem_toFinset.mpr hb
      exact ⟨idx ⟨b, hb'⟩, Finset.le_sup (f := idx) (Finset.mem_attach Fb ⟨b, hb'⟩), hidx ⟨b, hb'⟩⟩
    rcases hexN with ⟨N, hN⟩
    let FN : Set Y := {p : Y | ∃ t : ℕ, p.1 ∈ (stageRec t).F N}
    have hFN_flat : IsFlat FN := by
      intro p ⟨tp, hp⟩ q ⟨tq, hq⟩ r hr
      by_cases hpq : p = q
      · subst hpq
        rw [line_self, mem_singleton_iff] at hr
        exact hr ▸ ⟨tp, hp⟩
      · rcases mem_iUnion.mp r.2 with ⟨tr, htr⟩
        let T := max (max tp tq) tr
        have hpT : p.1 ∈ (stageRec T).F N :=
          stageRec_F_mono (le_trans (le_max_left tp tq) (le_max_left _ tr)) N hp
        have hqT : q.1 ∈ (stageRec T).F N :=
          stageRec_F_mono (le_trans (le_max_right tp tq) (le_max_left _ tr)) N hq
        have hrT : r.1 ∈ (stageRec T).X := stageRec_X_mono (le_max_right _ tr) htr
        exact ⟨T, (stageRec T).hInv N p.1 hpT q.1 hqT (fun h => hpq (Subtype.ext h)) r.1 hrT hr⟩
    have hB_sub : B ⊆ FN := by
      intro b hb
      rcases hN b hb with ⟨i, hi, hbi⟩
      exact ⟨0, ⟨i, hi, hbi⟩⟩
    have hmiss : (⟨aPt (N + 1), hX0_sub_Y (Or.inr ⟨N + 1, rfl⟩)⟩ : Y) ∈ FN :=
      flatHull_minimal hFN_flat hB_sub (hAB ⟨N + 1, rfl⟩)
    rcases hmiss with ⟨t, ht⟩
    exact (stageRec t).hF_miss N ht

end Exercise_2_2_6

/-- Exercise 2.3.9: A liner `X` containing a plane `A ≠ univ` with `rank A = 3 = rank univ`. -/
theorem exists_plane_ne_univ_rank_three :
    ∃ (Y : Type) (_ : Liner Y) (A : Set Y),
      IsPlane A ∧ A ≠ Set.univ ∧ rank A = 3 ∧ rank (Set.univ : Set Y) = 3 := by
  let : Liner (Fin 6) := deltaLiner
  refine ⟨Fin 6, deltaLiner, {0, 1, 2}, ⟨delta_isFlat_012, delta_rank_012⟩, ?_,
    delta_rank_012, delta_rank_univ⟩
  intro hEq
  have h3 : (3 : Fin 6) ∈ ({0, 1, 2} : Set (Fin 6)) := hEq ▸ trivial
  simp at h3

/-- Exercise 2.5.3: Two independent sets whose union is not independent. -/
theorem exists_independent_union_not_independent :
    ∃ (Y : Type) (_ : Liner Y) (A B : Set Y),
      IsIndependent A ∧ IsIndependent B ∧ ¬ IsIndependent (A ∪ B) := by
  let : Liner (Fin 3) := line3Liner
  refine ⟨Fin 3, line3Liner, {0, 1}, {2}, ?_, ?_, ?_⟩
  · intro a ha hmem
    rcases ha with rfl | rfl
    · have hsub : ({0, 1} : Set (Fin 3)) \ {0} ⊆ {1} := by
        rintro x ⟨rfl | rfl, hne⟩
        · exact (hne rfl).elim
        · rfl
      have h0 := flatHull_mono hsub hmem
      rw [flatHull_singleton] at h0; exact absurd h0 (by decide)
    · have hsub : ({0, 1} : Set (Fin 3)) \ {1} ⊆ {0} := by
        rintro x ⟨rfl | rfl, hne⟩
        · rfl
        · exact (hne rfl).elim
      have h1 := flatHull_mono hsub hmem
      rw [flatHull_singleton] at h1; exact absurd h1 (by decide)
  · intro a ha hmem
    rw [mem_singleton_iff] at ha; subst ha
    rw [sdiff_self, flatHull_empty] at hmem
    exact hmem
  · intro hind
    have h2 : (2 : Fin 3) ∈ ({0, 1} ∪ {2} : Set (Fin 3)) := Or.inr rfl
    apply hind 2 h2
    have hsub : ({0, 1} : Set (Fin 3)) ⊆ ({0, 1} ∪ {2}) \ {2} := by
      rintro x (rfl | rfl) <;> refine ⟨Or.inl (by simp), by decide⟩
    exact flatHull_mono hsub (by rw [flatHull_pair]; intro h; exact absurd h (by decide))

/-- Exercise 2.5.4 (converse is false): A subliner `Y` and `A ⊆ Y` independent in `Y`
    but not independent in `X`. -/
theorem exists_subliner_independent_not_independent :
    ∃ (X : Type) (_ : Liner X) (Y : Set X) (A : Set Y),
      IsIndependent A ∧ ¬ IsIndependent (Subtype.val '' A) := by
  let : Liner (Fin 6) := deltaLiner
  let Y : Set (Fin 6) := {0, 1, 2, 3}
  refine ⟨Fin 6, deltaLiner, Y, Set.univ, ?_, ?_⟩
  · have h45 : ∀ w : Y, w.1 ≠ 4 ∧ w.1 ≠ 5 := by
      intro w
      rcases w.2 with h | h | h | h <;> rw [h] <;> decide
    have hflat : ∀ S : Set Y, IsFlat S := by
      intro S u hu v hv z hz
      by_cases hzu : z = u
      · exact hzu ▸ hu
      by_cases hzv : z = v
      · exact hzv ▸ hv
      rcases hz with h | h | ⟨hne, htriple⟩
      · exact (hzu (Subtype.ext h)).elim
      · exact (hzv (Subtype.ext h)).elim
      · exfalso
        have hzu' : z.1 ≠ u.1 := fun h => hzu (Subtype.ext h)
        have hzv' : z.1 ≠ v.1 := fun h => hzv (Subtype.ext h)
        simp only [sameTriple, inTriple, (h45 u).1, (h45 u).2, (h45 v).1, (h45 v).2,
          (h45 z).1, (h45 z).2, or_false] at htriple
        rcases htriple with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, _, h3⟩
        · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
            first | exact hne (h1.trans h3.symm) | exact hzu' (h2.trans h1.symm)
                  | exact hzv' (h2.trans h3.symm)
        · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
            first | exact hne (h1.trans h3.symm) | exact hzu' (h2.trans h1.symm)
                  | exact hzv' (h2.trans h3.symm)
        · exact hne (h1.trans h3.symm)
    intro a _ hmem
    rw [flatHull_eq_self (hflat _)] at hmem
    exact hmem.2 rfl
  · intro hInd
    have h2Y : (2 : Fin 6) ∈ Subtype.val '' (Set.univ : Set Y) :=
      ⟨⟨2, by simp [Y]⟩, trivial, rfl⟩
    apply hInd 2 h2Y
    have hsub : ({0, 1, 3} : Set (Fin 6)) ⊆ (Subtype.val '' (Set.univ : Set Y)) \ {2} := by
      rintro x (rfl | rfl | rfl)
      · exact ⟨⟨⟨0, by simp [Y]⟩, trivial, rfl⟩, by decide⟩
      · exact ⟨⟨⟨1, by simp [Y]⟩, trivial, rfl⟩, by decide⟩
      · exact ⟨⟨⟨3, by simp [Y]⟩, trivial, rfl⟩, by decide⟩
    exact flatHull_mono hsub (by rw [delta_flatHull_013]; trivial)

/-- Exercise 2.5.18: Two flats `A ⊆ B` with `rank B < rank A + relRank A B`. -/
theorem exists_flat_rank_lt_add_relRank :
    ∃ (Y : Type) (_ : Liner Y) (A B : Set Y),
      IsFlat A ∧ IsFlat B ∧ A ⊆ B ∧ rank B < rank A + relRank A B := by
  let : Liner (Fin 6) := deltaLiner
  have hne : ({0, 1, 2} : Set (Fin 6)) ≠ Set.univ := by
    intro hEq
    have h3 : (3 : Fin 6) ∈ ({0, 1, 2} : Set (Fin 6)) := hEq ▸ trivial
    simp at h3
  have hrel : relRank ({0, 1, 2} : Set (Fin 6)) (Set.univ : Set (Fin 6)) = 1 :=
    delta_relRank_eq_one delta_isFlat_012 (by simp) (by simp) hne
  refine ⟨Fin 6, deltaLiner, {0, 1, 2}, Set.univ, delta_isFlat_012,
    fun _ _ _ _ _ _ => trivial, subset_univ _, ?_⟩
  rw [delta_rank_univ, delta_rank_012, hrel]
  exact_mod_cast Nat.lt_succ_self 3

/-- Exercise 2.5.20: A liner `X` and a flat `B` with `relRank B univ = 1` that is not a
    hyperplane in `univ`. -/
theorem exists_relRank_eq_one_not_hyperplane :
    ∃ (Y : Type) (_ : Liner Y) (B : Set Y),
      IsFlat B ∧ relRank B (Set.univ : Set Y) = 1 ∧ ¬ IsHyperplane B (Set.univ : Set Y) := by
  let : Liner (Fin 6) := deltaLiner
  have hflat01 : IsFlat ({0, 1} : Set (Fin 6)) := by
    intro a ha b hb z hz
    rcases hz with rfl | rfl | ⟨hab, h⟩
    · exact ha
    · exact hb
    · exfalso
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        rcases h with ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ <;> omega
  have hne : ({0, 1} : Set (Fin 6)) ≠ Set.univ := by
    intro hEq
    have h2 : (2 : Fin 6) ∈ ({0, 1} : Set (Fin 6)) := hEq ▸ trivial
    simp at h2
  refine ⟨Fin 6, deltaLiner, {0, 1}, hflat01,
    delta_relRank_eq_one hflat01 (by simp) (by simp) hne, ?_⟩
  rintro ⟨_, _, _, hmax⟩
  have h01_sub : ({0, 1} : Set (Fin 6)) ⊆ {0, 1, 2} := by
    rintro x (rfl | rfl) <;> simp
  rcases hmax ({0, 1, 2} : Set (Fin 6)) delta_isFlat_012 h01_sub (subset_univ _) with hEq | hEq
  · have h2 : (2 : Fin 6) ∈ ({0, 1} : Set (Fin 6)) := by rw [← hEq]; simp
    simp at h2
  · have h3 : (3 : Fin 6) ∈ ({0, 1, 2} : Set (Fin 6)) := hEq ▸ trivial
    simp at h3

end Liner
