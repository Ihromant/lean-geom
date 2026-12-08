import LeanGeom.Liner.Foundations
import Mathlib.Tactic.NormNum

/-!
# Chapter 3 Helpers

Shared cardinal, line, plane, constructor, and `LinerEquiv` transfer lemmas
used across `LeanGeom.Liner.Axioms.*`.
-/

open Set Cardinal

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-! ### Cardinal helpers -/

omit [Liner X] in
lemma mk_pair_le_two (a b : X) : #({a, b} : Set X) ≤ 2 := by
  simpa only [Cardinal.mk_singleton, one_add_one_eq_two] using
    Cardinal.mk_insert_le (a := a) (s := ({b} : Set X))

omit [Liner X] in
lemma mk_pair_eq_two {a b : X} (hab : a ≠ b) : #({a, b} : Set X) = 2 := by
  rw [Cardinal.mk_insert (fun h => hab (mem_singleton_iff.mp h)), Cardinal.mk_singleton]
  exact one_add_one_eq_two

omit [Liner X] in
lemma mk_triple_le_three (a b c : X) : #({a, b, c} : Set X) ≤ 3 :=
  Cardinal.mk_insert_le.trans <| (add_le_add (mk_pair_le_two b c) le_rfl).trans (by norm_num)

omit [Liner X] in
lemma mk_triple_eq_three {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    #({a, b, c} : Set X) = 3 := by
  rw [Cardinal.mk_insert (by simp [hab, hac]), mk_pair_eq_two hbc]; norm_num

omit [Liner X] in
lemma mk_quad_le_four (a b c d : X) : #({a, b, c, d} : Set X) ≤ 4 :=
  Cardinal.mk_insert_le.trans <| (add_le_add (mk_triple_le_three b c d) le_rfl).trans (by norm_num)

omit [Liner X] in
lemma mk_quad_eq_four {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    #({a, b, c, d} : Set X) = 4 := by
  rw [Cardinal.mk_insert (by simp [hab, hac, had]), mk_triple_eq_three hbc hbd hcd]; norm_num

omit [Liner X] in
lemma cardinal_eq_nat_of_le_of_lt {c : Cardinal.{u}} {n : ℕ}
    (hle : (n : Cardinal.{u}) ≤ c) (hlt : c < ((n + 1 : ℕ) : Cardinal.{u})) :
    c = (n : Cardinal.{u}) :=
  le_antisymm (cardinal_le_nat_of_lt_succ hlt) hle

omit [Liner X] in
lemma cardinal_eq_succ_of_lt_of_le {c : Cardinal.{u}} {n : ℕ}
    (hlt : (n : Cardinal.{u}) < c) (hle : c ≤ ((n + 1 : ℕ) : Cardinal.{u})) :
    c = ((n + 1 : ℕ) : Cardinal.{u}) :=
  le_antisymm hle (by
    simpa only [Nat.cast_add, Nat.cast_one] using
      cardinal_add_one_le_of_lt Cardinal.natCast_lt_aleph0 hlt)

omit [Liner X] in
lemma exists_pair_ne_of_two_le_mk {S : Set X} (h2 : (2 : Cardinal.{u}) ≤ #S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
  by_contra h; push Not at h
  exact not_lt_of_ge (h2.trans (Cardinal.mk_le_one_iff_set_subsingleton.mpr h)) (by norm_num)

omit [Liner X] in
lemma exists_third_ne_of_two_lt_mk {S : Set X} (h2 : (2 : Cardinal.{u}) < #S) (a b : X) :
    ∃ c ∈ S, c ≠ a ∧ c ≠ b := by
  classical
  by_contra h; push Not at h
  have hsub : S ⊆ ({a, b} : Set X) := fun z hz =>
    if hza : z = a then Or.inl hza else Or.inr (h z hz hza)
  exact not_lt_of_ge ((Cardinal.mk_le_mk_of_subset hsub).trans (mk_pair_le_two a b)) h2

omit [Liner X] in
lemma exists_pair_eq_of_two_le_mk_lt_three {A : Set X}
    (h2 : (2 : Cardinal.{u}) ≤ #A) (h3 : #A < 3) :
    ∃ a₁ a₂ : X, a₁ ≠ a₂ ∧ A = {a₁, a₂} := by
  rcases exists_pair_ne_of_two_le_mk h2 with ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩
  refine ⟨a₁, a₂, ha₁₂, ?_⟩
  ext z
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hzA
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hza₁, hza₂⟩
    have hsub : ({a₁, a₂, z} : Set X) ⊆ A := by
      intro w hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have h3le : (3 : Cardinal.{u}) ≤ #A :=
      mk_triple_eq_three ha₁₂ hza₁.symm hza₂.symm ▸ Cardinal.mk_le_mk_of_subset hsub
    exact not_lt_of_ge h3le h3
  · rintro (rfl | rfl) <;> assumption

omit [Liner X] in
lemma not_mem_of_inter_eq_empty {A B : Set X} (h : A ∩ B = ∅) {x : X}
    (hxA : x ∈ A) (hxB : x ∈ B) : False := by
  have : x ∈ (∅ : Set X) := h ▸ ⟨hxA, hxB⟩
  exact this

omit [Liner X] in
lemma mk_eq_of_rel_bijection {A B : Set X} (R : X → X → Prop)
    (hAB : ∀ a ∈ A, ∃! b, b ∈ B ∧ R a b)
    (hBA : ∀ b ∈ B, ∃! a, a ∈ A ∧ R a b) : #A = #B :=
  Cardinal.mk_congr
    { toFun := fun a => ⟨Classical.choose (hAB a.1 a.2).exists,
        (Classical.choose_spec (hAB a.1 a.2).exists).1⟩
      invFun := fun b => ⟨Classical.choose (hBA b.1 b.2).exists,
        (Classical.choose_spec (hBA b.1 b.2).exists).1⟩
      left_inv := fun a => Subtype.ext <|
        (hBA _ (Classical.choose_spec (hAB a.1 a.2).exists).1).unique
          (Classical.choose_spec (hBA _ (Classical.choose_spec (hAB a.1 a.2).exists).1).exists)
          ⟨a.2, (Classical.choose_spec (hAB a.1 a.2).exists).2⟩
      right_inv := fun b => Subtype.ext <|
        (hAB _ (Classical.choose_spec (hBA b.1 b.2).exists).1).unique
          (Classical.choose_spec (hAB _ (Classical.choose_spec (hBA b.1 b.2).exists).1).exists)
          ⟨b.2, (Classical.choose_spec (hBA b.1 b.2).exists).2⟩ }

/-! ### Basic line & plane helpers -/

lemma IsLine.line_eq {L : Set X} (hL : IsLine L) {a b : X}
    (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) : line a b = L := by
  rcases hL with ⟨u, v, _, rfl⟩
  exact line_eq_of_mem ha hb hab

lemma IsLine.eq_of_mem_two {L₁ L₂ : Set X} (hL₁ : IsLine L₁) (hL₂ : IsLine L₂)
    {a b : X} (ha₁ : a ∈ L₁) (hb₁ : b ∈ L₁) (ha₂ : a ∈ L₂) (hb₂ : b ∈ L₂) (hab : a ≠ b) :
    L₁ = L₂ :=
  (hL₁.line_eq ha₁ hb₁ hab).symm.trans (hL₂.line_eq ha₂ hb₂ hab)

lemma mem_line_right_of_mem {a b c : X} (hc : c ∈ line a b) (hac : a ≠ c) :
    b ∈ line a c := by
  rw [line_eq_of_mem (refl_left a b) hc hac]
  exact refl_right a b

lemma mem_line_left_of_mem {a b c : X} (hc : c ∈ line a b) (hbc : b ≠ c) :
    a ∈ line b c :=
  mem_line_right_of_mem (line_comm a b ▸ hc) hbc

lemma mem_line_left_of_mem' {a b c : X} (hc : c ∈ line a b) (hcb : c ≠ b) :
    a ∈ line c b :=
  line_comm b c ▸ mem_line_left_of_mem hc hcb.symm

lemma IsLine.exists_ne {L : Set X} (hL : IsLine L) (x : X) :
    ∃ y ∈ L, y ≠ x := by
  rcases hL with ⟨a, b, hab, rfl⟩
  by_cases hax : a = x
  · exact ⟨b, refl_right a b, fun h => hab (hax.trans h.symm)⟩
  · exact ⟨a, refl_left a b, hax⟩

lemma IsLine.exists_two_ne {L : Set X} (hL : IsLine L) :
    ∃ a ∈ L, ∃ b ∈ L, a ≠ b := by
  rcases hL with ⟨a, b, hab, rfl⟩
  exact ⟨a, refl_left a b, b, refl_right a b, hab⟩

lemma isFlat_univ : IsFlat (Set.univ : Set X) :=
  fun _ _ _ _ _ _ => mem_univ _

lemma isFlat_line (a b : X) : IsFlat (line a b) :=
  flatHull_pair a b ▸ isFlat_flatHull ({a, b} : Set X)

lemma IsLine.exists_mem_not_mem_of_ne {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)
    (hne : L ≠ Λ) : ∃ x ∈ L, x ∉ Λ := by
  by_contra h; push Not at h
  rcases hL.exists_two_ne with ⟨a, ha, b, hb, hab⟩
  exact hne (hL.eq_of_mem_two hΛ ha hb (h a ha) (h b hb) hab)

lemma IsLine.two_le_mk {L : Set X} (hL : IsLine L) : (2 : Cardinal.{u}) ≤ #L := by
  rcases hL with ⟨a, b, hab, rfl⟩
  exact mk_pair_eq_two hab ▸ Cardinal.mk_le_mk_of_subset (pair_subset_line a b)

lemma exists_third_point_of_three_le_mk {a b : X} (h3 : (3 : Cardinal.{u}) ≤ #(line a b)) :
    ∃ c ∈ line a b, c ≠ a ∧ c ≠ b := by
  classical
  by_contra h; push Not at h
  have hsub : line a b ⊆ ({a, b} : Set X) := fun z hz =>
    if hza : z = a then Or.inl hza else Or.inr (h z hz hza)
  exact not_lt_of_ge
    (h3.trans ((Cardinal.mk_le_mk_of_subset hsub).trans (mk_pair_le_two a b))) (by norm_num)

lemma IsLong.exists_third_point (h3 : IsLong X 3) {a b : X} (hab : a ≠ b) :
    ∃ c ∈ line a b, c ≠ a ∧ c ≠ b :=
  exists_third_point_of_three_le_mk (h3 (line a b) ⟨a, b, hab, rfl⟩)

lemma exists_third_point_of_line_ne_pair {o p : X} (hne : line o p ≠ {o, p}) :
    ∃ q ∈ line o p, q ≠ o ∧ q ≠ p := by
  classical
  by_contra h; push Not at h
  exact hne <| Subset.antisymm
    (fun z hz => if hzo : z = o then Or.inl hzo else Or.inr (h z hz hzo))
    (pair_subset_line o p)

lemma line_self_inter_eq_empty {p : X} {S : Set X} (hp : p ∉ S) :
    line p p ∩ S = ∅ := by
  rw [line_self]
  ext q; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
  rintro ⟨rfl, hq⟩; exact hp hq

lemma isFlat_insert_of_line_eq_pair {F : Set X} (hF : IsFlat F) {x : X}
    (hall : ∀ a ∈ F, line a x = {a, x}) : IsFlat (insert x F) := by
  intro u hu v hv z hz
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · rw [line_self] at hz; exact Or.inl (mem_singleton_iff.mp hz)
  · rw [line_comm, hall v hv] at hz
    rcases hz with rfl | rfl
    · exact Or.inr hv
    · exact Or.inl rfl
  · rw [hall u hu] at hz
    rcases hz with rfl | rfl
    · exact Or.inr hu
    · exact Or.inl rfl
  · exact Or.inr (hF u hu v hv hz)

lemma mem_lineUnion {S T : Set X} {z : X} :
    z ∈ lineUnion S T ↔ ∃ s ∈ S, ∃ t ∈ T, z ∈ line s t := by
  simp only [lineUnion, mem_iUnion, exists_prop]

/-- Helper: `lineUnion A (line a b) ⊆ flatHull (insert b A)` when `a ∈ A`. -/
lemma lineUnion_line_subset_flatHull_insert {A : Set X} {a b : X} (ha : a ∈ A) :
    lineUnion A (line a b) ⊆ flatHull (insert b A) := by
  intro z hz
  simp only [lineUnion, mem_iUnion] at hz
  rcases hz with ⟨x, hx, y, hy, hzxy⟩
  have hx' : x ∈ flatHull (insert b A) := subset_flatHull _ (Or.inr hx)
  have ha' : a ∈ flatHull (insert b A) := subset_flatHull _ (Or.inr ha)
  have hb' : b ∈ flatHull (insert b A) := subset_flatHull _ (Or.inl rfl)
  have hy' : y ∈ flatHull (insert b A) := isFlat_flatHull _ a ha' b hb' hy
  exact isFlat_flatHull _ x hx' y hy' hzxy

lemma Concurrent.of_inter_nonempty_ne {L₁ L₂ : Set X} (hL₁ : IsLine L₁) (hL₂ : IsLine L₂)
    (hne : L₁ ≠ L₂) (hinter : (L₁ ∩ L₂).Nonempty) : Concurrent L₁ L₂ := by
  rcases hinter with ⟨o, ho₁, ho₂⟩
  refine ⟨hL₁, hL₂, o, ⟨ho₁, ho₂⟩, fun y ⟨hy₁, hy₂⟩ => ?_⟩
  by_contra hyo
  exact hne (hL₁.eq_of_mem_two hL₂ ho₁ hy₁ ho₂ hy₂ (Ne.symm hyo))

/-- Every flat `F` of rank `≥ 3` contains a line `Λ` and a point `x ∈ F \ Λ`. -/
lemma exists_line_and_point_not_mem_of_three_le_rank {F : Set X} (hF : IsFlat F)
    (h3 : (3 : Cardinal.{u}) ≤ rank F) :
    ∃ Λ : Set X, IsLine Λ ∧ Λ ⊆ F ∧ ∃ x ∈ F, x ∉ Λ := by
  rcases exists_pair_ne_of_two_le_mk (le_trans (by norm_num) (h3.trans (rank_le_mk F))) with
    ⟨a, haF, b, hbF, hab⟩
  have hΛ : IsLine (line a b) := ⟨a, b, hab, rfl⟩
  have hΛF : line a b ⊆ F := hF a haF b hbF
  refine ⟨line a b, hΛ, hΛF, ?_⟩
  by_contra h; push Not at h
  rw [Subset.antisymm h hΛF, ((isLine_iff_isFlat_and_rank_eq_two _).mp hΛ).2] at h3
  exact not_lt_of_ge h3 (by norm_num)

/-- Every plane `P` contains a line `Λ` and a point `x ∈ P \ Λ`. -/
lemma exists_line_and_point_not_mem_of_isPlane {P : Set X} (hP : IsPlane P) :
    ∃ Λ : Set X, IsLine Λ ∧ Λ ⊆ P ∧ ∃ x ∈ P, x ∉ Λ :=
  exists_line_and_point_not_mem_of_three_le_rank hP.1 (le_of_eq hP.2.symm)

lemma IsRanked.isKRanked (h : IsRanked X) (κ : Cardinal.{u}) : IsKRanked X κ :=
  fun A B hA hB hAB hr hf _ => h A B hA hB hAB hr hf

lemma plane_eq_flatHull_insert_of_isKRanked_three (h3rk : IsKRanked X 3)
    {P L : Set X} (hP : IsPlane P) (hL : IsLine L) (hLP : L ⊆ P)
    {p : X} (hpP : p ∈ P) (hpL : p ∉ L) :
    P = flatHull (insert p L) := by
  have hPl : IsPlane (flatHull (insert p L)) := isPlane_flatHull_insert hL hpL
  exact (h3rk (flatHull (insert p L)) P hPl.1 hP.1
    (flatHull_minimal hP.1 (insert_subset hpP hLP))
    (by rw [hPl.2, hP.2])
    (by rw [hPl.2]; exact Cardinal.lt_aleph0.mpr ⟨3, rfl⟩)
    (by rw [hPl.2])).symm

/-! ### Liner constructors -/

/-- Construct a liner where every line has size 3 from a commutative, involutive
    third-point operation. -/
@[instance_reducible]
def ofThirdPoint {Y : Type u} (third : Y → Y → Y)
    (hcomm : ∀ a b, third a b = third b a)
    (hinvol : ∀ {a b}, a ≠ b → third a (third a b) = b)
    (hne_left : ∀ {a b}, a ≠ b → third a b ≠ a) : Liner Y where
  L x y z := y = x ∨ y = z ∨ (x ≠ z ∧ y = third x z)
  identity {x y} h := by
    rcases h with rfl | rfl | ⟨hne, _⟩
    · rfl
    · rfl
    · exact (hne rfl).elim
  refl _ _ := ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  exchange {a b x y} h1 h2 hne := by
    have hne_right : ∀ {u v}, u ≠ v → third u v ≠ v := fun h => by
      rw [hcomm]; exact hne_left h.symm
    rcases h1 with rfl | rfl | ⟨hab, rfl⟩ <;> rcases h2 with rfl | rfl | ⟨hab', rfl⟩
    · exact (hne rfl).elim
    · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨(hne_left hab').symm, (hinvol hab').symm⟩)⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
    · exact (hne rfl).elim
    · exact ⟨Or.inr (Or.inr ⟨(hne_right hab').symm, by
        rw [hcomm a x, hinvol hab'.symm]⟩), Or.inl rfl⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨hne_left hab, by
        rw [hcomm (third y b) y, hinvol hab]⟩)⟩
    · exact ⟨Or.inr (Or.inr ⟨hne_right hab, by
        rw [hcomm a y, hcomm (third y a) y, hinvol hab.symm]⟩),
        Or.inr (Or.inl rfl)⟩
    · exact (hne rfl).elim

/-- Construct a liner from a symmetric, transitive strict-collinearity predicate `P`. -/
@[instance_reducible]
def ofStrictCollinear {Y : Type u} (P : Y → Y → Y → Prop)
    (hperm : ∀ {x y z}, P x y z → P x z y ∧ P y x z)
    (htrans : ∀ {a b x y}, a ≠ b → x ≠ y → P a x b → P a y b → P x a y ∧ P x b y) : Liner Y where
  L x y z := y = x ∨ y = z ∨ (x ≠ z ∧ P x y z)
  identity {x y} h := by
    rcases h with rfl | rfl | ⟨hne, _⟩
    · rfl
    · rfl
    · exact (hne rfl).elim
  refl _ _ := ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  exchange {a b x y} h1 h2 hne := by
    rcases h1 with rfl | rfl | ⟨hab, h1⟩ <;> rcases h2 with rfl | rfl | ⟨_, h2⟩
    · exact (hne rfl).elim
    · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨hne, (hperm h2).1⟩)⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
    · exact (hne rfl).elim
    · exact ⟨Or.inr (Or.inr ⟨hne, (hperm (hperm h2).1).2⟩), Or.inl rfl⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨hne, (hperm (hperm h1).2).1⟩)⟩
    · exact ⟨Or.inr (Or.inr ⟨hne, (hperm h1).2⟩), Or.inr (Or.inl rfl)⟩
    · rcases htrans hab hne h1 h2 with ⟨hxa, hxb⟩
      exact ⟨Or.inr (Or.inr ⟨hne, hxa⟩), Or.inr (Or.inr ⟨hne, hxb⟩)⟩

lemma ofThirdPoint_mk_line {Y : Type u} (third : Y → Y → Y)
    (hcomm : ∀ a b, third a b = third b a)
    (hinvol : ∀ {a b}, a ≠ b → third a (third a b) = b)
    (hne_left : ∀ {a b}, a ≠ b → third a b ≠ a)
    {a b : Y} (hab : a ≠ b) :
    #(@line Y (ofThirdPoint third hcomm hinvol hne_left) a b) = 3 := by
  have hne_right : third a b ≠ b := by rw [hcomm]; exact hne_left hab.symm
  have hline : @line Y (ofThirdPoint third hcomm hinvol hne_left) a b = {a, b, third a b} := by
    ext z; simp only [line, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    change (z = a ∨ z = b ∨ (a ≠ b ∧ z = third a b)) ↔ _
    tauto
  rw [hline]
  exact mk_triple_eq_three hab (hne_left hab).symm hne_right.symm

end Liner
