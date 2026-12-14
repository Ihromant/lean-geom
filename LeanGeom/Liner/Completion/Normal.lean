import LeanGeom.Liner.Foundations
import LeanGeom.Liner.Axioms
import LeanGeom.Liner.Spread
import LeanGeom.Liner.Playfair

/-!
# Projective and Normal Completions of Liners (Chapter 8, §8.1)

Definitions of completions, projective completions, and normal completions, together with
the basic properties from §8.1:
- Definition 8.1.1 (`IsCompletion`, `IsProjectiveCompletion`, `HasProjectiveCompletion`)
- Exercise 8.1.3 (`eq_univ_of_isProjectiveCompletion_of_rank_le_one`)
- Proposition 8.1.5 (`isLine_preimage_of_isCompletion`)
- Definition 8.1.7 (`IsNormalCompletion`)
- Proposition 8.1.8 (`isNormalCompletion_of_rank_le_three`)
- Lemma 8.1.9 (`preimage_flatHull_eq_of_isProjectiveCompletion`)
- Theorem 8.1.10 (`isNormalCompletion_of_isLong_three`)
- Fano plane (`FanoPt`, `fanoLiner`, `fano_isSteiner`, `fano_isProjective`, `fano_isPlaneLiner`)
- Proposition 8.1.11 (`isPlane_preimage_inl_of_isPlane_spreadCompletion`,
  `isNormalCompletion_spreadCompletion`)
- Theorem 8.1.12 (`small_proclus_plane_structure`)
- Corollary 8.1.13 (`isNormalCompletion_of_isProclus_plane`)
-/

open Cardinal

namespace Liner

section Completion

variable {Y : Type u} [Liner Y]

/-- Definition 8.1.1 (1): A completion of a subliner `X ⊆ Y` is a 3-long liner `Y` such that
`flatHull (Y \ X) ≠ Y`. -/
def IsCompletion (X : Set Y) : Prop :=
  IsLong Y 3 ∧ flatHull (Set.univ \ X) ≠ Set.univ

/-- Definition 8.1.1 (2): A projective completion of a subliner `X ⊆ Y` is a projective
completion of `X`, with the extra requirement that `Y \ X ≠ ∅` when `X` is a line. -/
def IsProjectiveCompletion (X : Set Y) : Prop :=
  IsCompletion X ∧ IsProjective Y ∧
    (rank (Set.univ : Set X) = 2 → (Set.univ \ X).Nonempty)

/-- Existence of a projective completion for an abstract liner `X`. -/
def HasProjectiveCompletion (X : Type u) [Liner X] : Prop :=
  ∃ (Y : Type u) (_ : Liner Y) (S : Set Y),
    Nonempty (LinerEquiv X S) ∧ IsProjectiveCompletion S

/-- Definition 8.1.7: A completion `Y` of `X` is normal if for every plane `P ⊆ Y` not
contained in `flatHull (Y \ X)`, the intersection `P ∩ X` is a plane in `X`. -/
def IsNormalCompletion (X : Set Y) : Prop :=
  IsCompletion X ∧
    ∀ P : Set Y, IsPlane P → ¬ P ⊆ flatHull (Set.univ \ X) →
      IsPlane ((Subtype.val : X → Y) ⁻¹' P)

/-- Preimage of a line in `Y` is the corresponding line in the subliner `X`. -/
lemma line_subliner_eq_preimage {X : Set Y} (a b : X) :
    (line a b : Set X) = (Subtype.val : X → Y) ⁻¹' line a.1 b.1 :=
  rfl

/-- The preimage of a flat in `Y` is a flat in any subliner `X`. -/
lemma isFlat_preimage_of_isFlat {X : Set Y} {F : Set Y} (hF : IsFlat F) :
    IsFlat ((Subtype.val : X → Y) ⁻¹' F) := by
  intro a ha b hb z hz
  exact hF a.1 ha b.1 hb hz

/-- The image of a subliner flat hull is contained in the ambient flat hull. -/
lemma image_flatHull_subset_flatHull_image {X : Set Y} (A : Set X) :
    Subtype.val '' flatHull A ⊆ flatHull (Subtype.val '' A) := by
  rw [Set.image_subset_iff]
  exact flatHull_minimal (isFlat_preimage_of_isFlat (isFlat_flatHull _))
    (fun a ha => subset_flatHull _ ⟨a, ha, rfl⟩)

/-- Proposition 8.1.5: In a completion `Y` of `X`, for every line `L ⊆ Y` with
`L ⊈ flatHull (Y \ X)`, the intersection `L ∩ X` is a line in `X`. -/
theorem isLine_preimage_of_isCompletion {X : Set Y} (hC : IsCompletion X)
    {L : Set Y} (hL : IsLine L) (hLnot : ¬ L ⊆ flatHull (Set.univ \ X)) :
    IsLine ((Subtype.val : X → Y) ⁻¹' L) := by
  obtain ⟨x, hxL, hxnot⟩ := Set.not_subset.mp hLnot
  have hxX : x ∈ X := by
    by_contra h
    exact hxnot (subset_flatHull _ ⟨Set.mem_univ x, h⟩)
  have hsub : (L ∩ flatHull (Set.univ \ X)).Subsingleton := by
    intro u hu v hv
    by_contra huv
    have hEq : line u v = L := hL.line_eq hu.1 hv.1 huv
    exact hLnot (hEq ▸ isFlat_flatHull _ u hu.2 v hv.2)
  have h2lt : (2 : Cardinal.{u}) < #L :=
    lt_of_lt_of_le (by norm_num) (hC.1 L hL)
  have hex : ∃ y ∈ L, y ≠ x ∧ y ∉ flatHull (Set.univ \ X) := by
    by_cases hne : (L ∩ flatHull (Set.univ \ X)).Nonempty
    · obtain ⟨z, hzL, hzH⟩ := hne
      obtain ⟨y, hyL, hyx, hyz⟩ := exists_third_ne_of_two_lt_mk h2lt x z
      refine ⟨y, hyL, hyx, fun hyH => hyz (hsub ⟨hyL, hyH⟩ ⟨hzL, hzH⟩)⟩
    · obtain ⟨y, hyL, hyx⟩ := hL.exists_ne x
      refine ⟨y, hyL, hyx, fun hyH => hne ⟨y, hyL, hyH⟩⟩
  obtain ⟨y, hyL, hyx, hynot⟩ := hex
  have hyX : y ∈ X := by
    by_contra h
    exact hynot (subset_flatHull _ ⟨Set.mem_univ y, h⟩)
  refine ⟨⟨x, hxX⟩, ⟨y, hyX⟩, fun h => hyx (congrArg Subtype.val h).symm, ?_⟩
  rw [line_subliner_eq_preimage, hL.line_eq hxL hyL hyx.symm]

/-- In any completion `Y` of `X`, the ambient flat hull of `X` is all of `Y`. -/
lemma flatHull_eq_univ_of_isCompletion {X : Set Y} (hC : IsCompletion X) :
    flatHull X = Set.univ := by
  have hne : (Set.univ \ flatHull (Set.univ \ X)).Nonempty := by
    rw [Set.sdiff_nonempty]
    intro hsub
    exact hC.2 (Set.univ_subset_iff.mp hsub)
  obtain ⟨o, _, honot⟩ := hne
  have hoX : o ∈ X := by
    by_contra h
    exact honot (subset_flatHull _ ⟨Set.mem_univ o, h⟩)
  ext y
  simp only [Set.mem_univ, iff_true]
  by_cases hyo : y = o
  · exact hyo ▸ subset_flatHull X hoX
  · have hL : IsLine (line o y) := ⟨o, y, Ne.symm hyo, rfl⟩
    have hLnot : ¬ line o y ⊆ flatHull (Set.univ \ X) :=
      fun h => honot (h (pair_subset_line o y (Or.inl rfl)))
    have hLX := isLine_preimage_of_isCompletion hC hL hLnot
    obtain ⟨x, hxL, hxo⟩ := hLX.exists_ne ⟨o, hoX⟩
    have hxo' : o ≠ x.1 := fun h => hxo (Subtype.ext h.symm)
    have hyox : y ∈ line o x.1 := mem_line_right_of_mem hxL hxo'
    exact isFlat_flatHull X o (subset_flatHull X hoX) x.1 (subset_flatHull X x.2) hyox

/-- In any completion `Y` of `X`, `rank Y ≤ rank X`. -/
lemma rank_univ_le_rank_subliner_of_isCompletion {X : Set Y} (hC : IsCompletion X) :
    rank (Set.univ : Set Y) ≤ rank (Set.univ : Set X) := by
  obtain ⟨B, hBspan, hBmk⟩ := exists_set_mk_eq_rank (Set.univ : Set X)
  have hXsub : X ⊆ flatHull (Subtype.val '' B) := by
    intro x hx
    have hxB : (⟨x, hx⟩ : X) ∈ flatHull B := hBspan (Set.mem_univ _)
    exact image_flatHull_subset_flatHull_image B ⟨⟨x, hx⟩, hxB, rfl⟩
  have huniv : (Set.univ : Set Y) ⊆ flatHull (Subtype.val '' B) := by
    rw [← flatHull_eq_univ_of_isCompletion hC]
    exact flatHull_minimal (isFlat_flatHull _) hXsub
  calc rank (Set.univ : Set Y) ≤ #(Subtype.val '' B) := rank_le_mk_of_subset_flatHull huniv
    _ = #B := Cardinal.mk_image_eq Subtype.val_injective
    _ = rank (Set.univ : Set X) := hBmk

/-- Exercise 8.1.3: If `Y` is a completion of `X` and `rank X ≤ 1`, then `X = Set.univ`. -/
theorem eq_univ_of_isCompletion_of_rank_le_one {X : Set Y} (hC : IsCompletion X)
    (hrk : rank (Set.univ : Set X) ≤ 1) : X = Set.univ := by
  have hXne : X.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hdiff : (Set.univ : Set Y) \ X = Set.univ := by simp [hemp]
    exact hC.2 (by rw [hdiff, flatHull_eq_self isFlat_univ])
  have hXsub : X.Subsingleton := by
    obtain ⟨B, hBspan, hBmk⟩ := exists_set_mk_eq_rank (Set.univ : Set X)
    have hB1 : #B ≤ 1 := hBmk ▸ hrk
    have : Subsingleton B := Cardinal.le_one_iff_subsingleton.mp hB1
    have hBsub : B.Subsingleton := fun a ha b hb =>
      congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : B) ⟨b, hb⟩)
    have hBflat : IsFlat B := by
      rcases hBsub.eq_empty_or_singleton with rfl | ⟨b, rfl⟩
      · exact isFlat_empty
      · exact isFlat_singleton b
    rw [flatHull_eq_self hBflat] at hBspan
    intro x hx y hy
    exact congrArg Subtype.val (hBsub (hBspan (Set.mem_univ ⟨x, hx⟩))
      (hBspan (Set.mem_univ ⟨y, hy⟩)))
  obtain ⟨o, ho⟩ := hXne
  have hXeq : X = {o} := Set.eq_singleton_iff_unique_mem.mpr ⟨ho, fun x hx => hXsub hx ho⟩
  have hflatX : IsFlat X := hXeq ▸ isFlat_singleton o
  rw [← flatHull_eq_self hflatX, flatHull_eq_univ_of_isCompletion hC]

/-- Exercise 8.1.3 (projective completion form). -/
theorem eq_univ_of_isProjectiveCompletion_of_rank_le_one {X : Set Y}
    (hPC : IsProjectiveCompletion X) (hrk : rank (Set.univ : Set X) ≤ 1) : X = Set.univ :=
  eq_univ_of_isCompletion_of_rank_le_one hPC.1 hrk

/-- Proposition 8.1.8: Any projective completion `Y` of a liner `X` of rank `≤ 3` is normal. -/
theorem isNormalCompletion_of_rank_le_three {X : Set Y} (hPC : IsProjectiveCompletion X)
    (hrk : rank (Set.univ : Set X) ≤ 3) : IsNormalCompletion X := by
  refine ⟨hPC.1, fun P hP _ => ?_⟩
  have hP3 : rank P = 3 := hP.2
  have hle : rank P ≤ rank (Set.univ : Set Y) := rank_mono (Set.subset_univ P)
  have hYle : rank (Set.univ : Set Y) ≤ rank (Set.univ : Set X) :=
    rank_univ_le_rank_subliner_of_isCompletion hPC.1
  have hY3 : rank (Set.univ : Set Y) = 3 := le_antisymm (hYle.trans hrk) (hP3 ▸ hle)
  have hX3 : rank (Set.univ : Set X) = 3 := le_antisymm hrk (hY3 ▸ hYle)
  have hR : IsRanked Y := (isRanked_and_hasExchange_of_isProjective hPC.2.1).1
  have hPuniv : P = Set.univ :=
    hR P Set.univ hP.1 isFlat_univ (Set.subset_univ P) (hP3.trans hY3.symm)
      (by rw [hP3]; simp)
  rw [hPuniv, Set.preimage_univ]
  exact ⟨isFlat_univ, hX3⟩

/-- Lemma 8.1.9: Let `Y` be a projective completion of a 3-long liner `X`, and `A` be a flat in
`X` with `A ⊈ flatHull (Y \ X)`. Then `flatHull_Y A ∩ X = A`. -/
theorem preimage_flatHull_eq_of_isProjectiveCompletion {X : Set Y}
    (hPC : IsProjectiveCompletion X) (h3X : IsLong X 3)
    {A : Set X} (hA : IsFlat A) (hAnot : ¬ Subtype.val '' A ⊆ flatHull (Set.univ \ X)) :
    (Subtype.val : X → Y) ⁻¹' flatHull (Subtype.val '' A) = A := by
  refine Set.Subset.antisymm ?_ (fun a ha => subset_flatHull (Subtype.val '' A) ⟨a, ha, rfl⟩)
  obtain ⟨oY, ⟨o, hoA, rfl⟩, honot⟩ := Set.not_subset.mp hAnot
  let oA : Set Y := ⋃ a ∈ A, line o.1 a.1
  have hsub_oA : Subtype.val '' A ⊆ oA := by
    rintro _ ⟨a, haA, rfl⟩
    exact Set.mem_biUnion haA (pair_subset_line o.1 a.1 (Or.inr rfl))
  have hpre_oA : (Subtype.val : X → Y) ⁻¹' oA ⊆ A := by
    intro w hw
    simp only [Set.mem_preimage, oA, Set.mem_iUnion] at hw
    obtain ⟨a, haA, hwa⟩ := hw
    exact hA o hoA a haA hwa
  suffices hflat : IsFlat oA by
    intro w hw
    exact hpre_oA (flatHull_minimal hflat hsub_oA hw)
  intro u hu v hv w hw
  by_cases hwu : w = u
  · exact hwu ▸ hu
  by_cases hwv : w = v
  · exact hwv ▸ hv
  by_cases hwo : w = o.1
  · exact hwo ▸ Set.mem_biUnion hoA (pair_subset_line o.1 o.1 (Or.inl rfl))
  simp only [oA, Set.mem_iUnion] at hu hv
  obtain ⟨x, hxA, hux⟩ := hu
  obtain ⟨y, hyA, hvy⟩ := hv
  by_cases huy : u ∈ line o.1 y.1
  · exact Set.mem_biUnion hyA (isFlat_line o.1 y.1 u huy v hvy hw)
  by_cases hvx : v ∈ line o.1 x.1
  · exact Set.mem_biUnion hxA (isFlat_line o.1 x.1 u hux v hvx hw)
  have hox : o.1 ≠ x.1 := by
    intro h
    rw [← h, line_self, Set.mem_singleton_iff] at hux
    exact huy (hux ▸ pair_subset_line o.1 y.1 (Or.inl rfl))
  have hoy : o.1 ≠ y.1 := by
    intro h
    rw [← h, line_self, Set.mem_singleton_iff] at hvy
    exact hvx (hvy ▸ pair_subset_line o.1 x.1 (Or.inl rfl))
  have hyox : y.1 ∉ line o.1 x.1 := by
    intro hy_mem
    exact hvx (isFlat_line o.1 x.1 o.1 (pair_subset_line _ _ (Or.inl rfl)) y.1 hy_mem hvy)
  have hLow : IsLine (line o.1 w) := ⟨o.1, w, Ne.symm hwo, rfl⟩
  have hLow_not : ¬ line o.1 w ⊆ flatHull (Set.univ \ X) :=
    fun h => honot (h (pair_subset_line o.1 w (Or.inl rfl)))
  have hLowX := isLine_preimage_of_isCompletion hPC.1 hLow hLow_not
  obtain ⟨z, hzL, hzo⟩ := hLowX.exists_ne o
  have hzo' : o.1 ≠ z.1 := fun h => hzo (Subtype.ext h.symm)
  have hzox : z.1 ∉ line o.1 x.1 := by
    intro hzx
    have hwox : w ∈ line o.1 x.1 :=
      isFlat_line o.1 x.1 o.1 (pair_subset_line _ _ (Or.inl rfl)) z.1 hzx
        (mem_line_right_of_mem hzL hzo')
    have huv_eq : line u w = line o.1 x.1 := line_eq_of_mem hux hwox (Ne.symm hwu)
    exact hvx (huv_eq ▸ mem_line_right_of_mem hw (Ne.symm hwu))
  have hzoy : z.1 ∉ line o.1 y.1 := by
    intro hzy
    have hwoy : w ∈ line o.1 y.1 :=
      isFlat_line o.1 y.1 o.1 (pair_subset_line _ _ (Or.inl rfl)) z.1 hzy
        (mem_line_right_of_mem hzL hzo')
    have hvw_eq : line v w = line o.1 y.1 := line_eq_of_mem hvy hwoy (Ne.symm hwv)
    exact huy (hvw_eq ▸ mem_line_left_of_mem hw (Ne.symm hwv))
  have hP : IsPlane (flatHull (insert y.1 (line o.1 x.1))) :=
    isPlane_flatHull_insert ⟨o.1, x.1, hox, rfl⟩ hyox
  have hoxP : line o.1 x.1 ⊆ flatHull (insert y.1 (line o.1 x.1)) :=
    (Set.subset_insert y.1 _).trans (subset_flatHull _)
  have hoyP : line o.1 y.1 ⊆ flatHull (insert y.1 (line o.1 x.1)) :=
    isFlat_flatHull _ o.1 (hoxP (pair_subset_line _ _ (Or.inl rfl)))
      y.1 (subset_flatHull _ (Set.mem_insert _ _))
  have hzP : z.1 ∈ flatHull (insert y.1 (line o.1 x.1)) := by
    have huP : u ∈ flatHull (insert y.1 (line o.1 x.1)) := hoxP hux
    have hvP : v ∈ flatHull (insert y.1 (line o.1 x.1)) := hoyP hvy
    have hwP : w ∈ flatHull (insert y.1 (line o.1 x.1)) := isFlat_flatHull _ u huP v hvP hw
    exact isFlat_flatHull _ o.1 (hoxP (pair_subset_line _ _ (Or.inl rfl))) w hwP hzL
  have hLoxX : IsLine ((Subtype.val : X → Y) ⁻¹' line o.1 x.1) :=
    isLine_preimage_of_isCompletion hPC.1 ⟨o.1, x.1, hox, rfl⟩
      (fun h => honot (h (pair_subset_line _ _ (Or.inl rfl))))
  have h3ox : (2 : Cardinal.{u}) < #((Subtype.val : X → Y) ⁻¹' line o.1 x.1) :=
    lt_of_lt_of_le (by norm_num) (h3X _ hLoxX)
  have hHsub : (line o.1 y.1 ∩ flatHull (Set.univ \ X)).Subsingleton := by
    intro a ha b hb
    by_contra hab
    exact honot (line_eq_of_mem ha.1 hb.1 hab ▸
      isFlat_flatHull _ a ha.2 b hb.2 <| pair_subset_line _ _ (Or.inl rfl))
  have hinter : ∀ p : X, p.1 ∈ line o.1 x.1 → (line p.1 z.1 ∩ line o.1 y.1).Nonempty := by
    intro p hp
    have hpz : p.1 ≠ z.1 := fun h => hzox (h ▸ hp)
    have hlpzP : line p.1 z.1 ⊆ flatHull (insert y.1 (line o.1 x.1)) :=
      isFlat_flatHull _ p.1 (hoxP hp) z.1 hzP
    exact hPC.2.1.inter_nonempty_of_subset_plane hP ⟨p.1, z.1, hpz, rfl⟩
      ⟨o.1, y.1, hoy, rfl⟩ hlpzP hoyP
  obtain ⟨p₁, hp₁, hp₁o⟩ := hLoxX.exists_ne o
  obtain ⟨p₂, hp₂, hp₂o, hp₂p₁⟩ := exists_third_ne_of_two_lt_mk h3ox o p₁
  obtain ⟨q₁, hq₁pz, hq₁oy⟩ := hinter p₁ hp₁
  obtain ⟨q₂, hq₂pz, hq₂oy⟩ := hinter p₂ hp₂
  have hqne : q₁ ≠ q₂ := by
    intro hEq
    subst hEq
    have hqz : q₁ ≠ z.1 := fun h => hzoy (h ▸ hq₁oy)
    have hp₁qz : p₁.1 ∈ line q₁ z.1 := mem_line_left_of_mem' hq₁pz hqz
    have hp₂qz : p₂.1 ∈ line q₁ z.1 := mem_line_left_of_mem' hq₂pz hqz
    have hpne : p₁.1 ≠ p₂.1 := fun h => hp₂p₁ (Subtype.ext h.symm)
    have hle : line q₁ z.1 = line o.1 x.1 := by
      rw [← line_eq_of_mem hp₁qz hp₂qz hpne, line_eq_of_mem (X := Y) hp₁ hp₂ hpne]
    exact hzox (hle ▸ pair_subset_line q₁ z.1 (Or.inr rfl))
  have hex_good : ∃ p : X, p.1 ∈ line o.1 x.1 ∧ p ≠ o ∧
      ∃ q : X, q.1 ∈ line p.1 z.1 ∧ q.1 ∈ line o.1 y.1 := by
    by_cases hq₁H : q₁ ∈ flatHull (Set.univ \ X)
    · have hq₂not : q₂ ∉ flatHull (Set.univ \ X) :=
        fun hq₂H => hqne (hHsub ⟨hq₁oy, hq₁H⟩ ⟨hq₂oy, hq₂H⟩)
      have hq₂X : q₂ ∈ X := by
        by_contra h
        exact hq₂not (subset_flatHull _ ⟨Set.mem_univ q₂, h⟩)
      exact ⟨p₂, hp₂, hp₂o, ⟨q₂, hq₂X⟩, hq₂pz, hq₂oy⟩
    · have hq₁X : q₁ ∈ X := by
        by_contra h
        exact hq₁H (subset_flatHull _ ⟨Set.mem_univ q₁, h⟩)
      exact ⟨p₁, hp₁, hp₁o, ⟨q₁, hq₁X⟩, hq₁pz, hq₁oy⟩
  obtain ⟨p, hpox, hpo, q, hqpz, hqoy⟩ := hex_good
  have hpA : p ∈ A := hA o hoA x hxA hpox
  have hqA : q ∈ A := hA o hoA y hyA hqoy
  have hpq : p.1 ≠ q.1 := by
    intro hEq
    have hpo' : o.1 ≠ p.1 := fun h => hpo (Subtype.ext h.symm)
    have hEq' : line o.1 x.1 = line o.1 y.1 := by
      rw [← line_eq_of_mem (pair_subset_line o.1 x.1 (Or.inl rfl)) hpox hpo',
        line_eq_of_mem (pair_subset_line o.1 y.1 (Or.inl rfl)) (hEq ▸ hqoy) hpo']
    exact hyox (hEq' ▸ pair_subset_line o.1 y.1 (Or.inr rfl))
  have hzpq : z ∈ line p q := mem_line_right_of_mem (X := Y) hqpz hpq
  have hzA : z ∈ A := hA p hpA q hqA hzpq
  exact Set.mem_biUnion hzA (mem_line_right_of_mem hzL hzo')

/-- Theorem 8.1.10: Any projective completion `Y` of a 3-long liner `X` is normal. -/
theorem isNormalCompletion_of_isLong_three {X : Set Y}
    (hPC : IsProjectiveCompletion X) (h3X : IsLong X 3) : IsNormalCompletion X := by
  refine ⟨hPC.1, fun P hP hPnot => ?_⟩
  obtain ⟨o, hoP, honot⟩ := Set.not_subset.mp hPnot
  have hoX : o ∈ X := by
    by_contra h
    exact honot (subset_flatHull _ ⟨Set.mem_univ o, h⟩)
  have hex_a : ∃ a ∈ P, a ≠ o := by
    by_contra h
    push Not at h
    have hPsub : P ⊆ {o} := fun a ha => Set.mem_singleton_iff.mpr (h a ha)
    have hle : rank P ≤ 1 := (rank_mono hPsub).trans (rank_singleton o).le
    rw [hP.2] at hle
    exact absurd hle (by norm_num)
  obtain ⟨a, haP, hao⟩ := hex_a
  have hex_b : ∃ b ∈ P, b ∉ line o a := by
    by_contra h
    push Not at h
    have hle : rank P ≤ 2 :=
      (rank_mono h).trans ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨o, a, Ne.symm hao, rfl⟩).2.le
    rw [hP.2] at hle
    exact absurd hle (by norm_num)
  obtain ⟨b, hbP, hboa⟩ := hex_b
  have hbo : b ≠ o := fun h => hboa (h ▸ pair_subset_line o a (Or.inl rfl))
  have hLoaX := isLine_preimage_of_isCompletion hPC.1 ⟨o, a, Ne.symm hao, rfl⟩
    (fun h => honot (h (pair_subset_line o a (Or.inl rfl))))
  have hLobX := isLine_preimage_of_isCompletion hPC.1 ⟨o, b, Ne.symm hbo, rfl⟩
    (fun h => honot (h (pair_subset_line o b (Or.inl rfl))))
  obtain ⟨x, hxoa, hxo⟩ := hLoaX.exists_ne ⟨o, hoX⟩
  obtain ⟨y, hyob, hyo⟩ := hLobX.exists_ne ⟨o, hoX⟩
  have hxo' : o ≠ x.1 := fun h => hxo (Subtype.ext h.symm)
  have hyo' : o ≠ y.1 := fun h => hyo (Subtype.ext h.symm)
  have hox_eq : line o x.1 = line o a :=
    line_eq_of_mem (pair_subset_line o a (Or.inl rfl)) hxoa hxo'
  have hoy_eq : line o y.1 = line o b :=
    line_eq_of_mem (pair_subset_line o b (Or.inl rfl)) hyob hyo'
  have hyox : y.1 ∉ line o x.1 := by
    intro h
    have hbob : b ∈ line o a := by
      rw [← hox_eq]
      exact isFlat_line o x.1 o (pair_subset_line _ _ (Or.inl rfl)) y.1 h
        (hoy_eq ▸ pair_subset_line o b (Or.inr rfl))
    exact hboa hbob
  let o' : X := ⟨o, hoX⟩
  let A : Set X := flatHull (insert y (line o' x))
  have hAplane : IsPlane A := isPlane_flatHull_insert ⟨o', x, Ne.symm hxo, rfl⟩ hyox
  have hAnot : ¬ Subtype.val '' A ⊆ flatHull (Set.univ \ X) := by
    intro h
    have ho'A : o' ∈ A := subset_flatHull _ (Set.mem_insert_of_mem y
      (pair_subset_line _ _ (Or.inl rfl)))
    exact honot (h ⟨o', ho'A, rfl⟩)
  have hAeq : (Subtype.val : X → Y) ⁻¹' flatHull (Subtype.val '' A) = A :=
    preimage_flatHull_eq_of_isProjectiveCompletion hPC h3X hAplane.1 hAnot
  have h3rk : IsKRanked Y 3 := (isRanked_and_hasExchange_of_isProjective hPC.2.1).1.isKRanked 3
  have hxP : x.1 ∈ P := hP.1 o hoP a haP hxoa
  have hyP : y.1 ∈ P := hP.1 o hoP b hbP hyob
  have hPeq : P = flatHull ({o, x.1, y.1} : Set Y) :=
    plane_eq_flatHull_triple h3rk hP hoP hxP hxo' hyP hyox
  have hsub1 : ({o, x.1, y.1} : Set Y) ⊆ Subtype.val '' A := by
    rintro p (rfl | rfl | rfl)
    · exact ⟨o', subset_flatHull _ (Set.mem_insert_of_mem _
        (pair_subset_line _ _ (Or.inl rfl))), rfl⟩
    · exact ⟨x, subset_flatHull _ (Set.mem_insert_of_mem _
        (pair_subset_line _ _ (Or.inr rfl))), rfl⟩
    · exact ⟨y, subset_flatHull _ (Set.mem_insert _ _), rfl⟩
  have hsub2 : Subtype.val '' A ⊆ P := by
    rw [Set.image_subset_iff]
    refine flatHull_minimal (isFlat_preimage_of_isFlat hP.1) ?_
    rintro p (rfl | hp)
    · exact hyP
    · exact hP.1 o hoP x.1 hxP hp
  have hflatAeq : flatHull (Subtype.val '' A) = P :=
    Set.Subset.antisymm (flatHull_minimal hP.1 hsub2) (hPeq ▸ flatHull_mono hsub1)
  rw [← hflatAeq, hAeq]
  exact hAplane

end Completion

/-!
# Normality of Spread Completions and Proclus Planes (Chapter 8, §8.1)

- Proposition 8.1.11 (`isPlane_preimage_inl_of_isPlane_spreadCompletion`,
  `isNormalCompletion_spreadCompletion`)
- Corollary 8.1.13 (`isNormalCompletion_of_isProclus_plane`)
-/

section SpreadNormal

variable {X : Type u} [Liner X]

/-- In `SpreadCompletion X`, the `Sum.inl`-preimage of any flat is a flat in `X`. -/
lemma isFlat_preimage_inl_of_isFlat (h3rk : IsKRanked X 3)
    {F : Set (SpreadCompletion X)}
    (hF : @IsFlat (SpreadCompletion X) (spreadCompletionLiner h3rk) F) :
    IsFlat ((Sum.inl : X → SpreadCompletion X) ⁻¹' F) := by
  let := spreadCompletionLiner h3rk
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy
    rw [line_self]
    exact Set.singleton_subset_iff.mpr hx
  · have hL : IsLine (line (Sum.inl x : SpreadCompletion X) (Sum.inl y)) :=
      ⟨Sum.inl x, Sum.inl y, Sum.inl_injective.ne hxy, rfl⟩
    have hLsub : line (Sum.inl x : SpreadCompletion X) (Sum.inl y) ⊆ F :=
      hF (Sum.inl x) hx (Sum.inl y) hy
    have hne : (Sum.inl ⁻¹' line (Sum.inl x : SpreadCompletion X) (Sum.inl y)).Nonempty :=
      ⟨x, Set.mem_preimage.mpr (pair_subset_line (Sum.inl x : SpreadCompletion X) (Sum.inl y)
        (Or.inl rfl))⟩
    have hLX : IsLine (Sum.inl ⁻¹' line (Sum.inl x : SpreadCompletion X) (Sum.inl y)) :=
      (spreadCompletion_line_inter_carrier h3rk hL hne).1
    have hxL : x ∈ Sum.inl ⁻¹' line (Sum.inl x : SpreadCompletion X) (Sum.inl y) :=
      Set.mem_preimage.mpr (pair_subset_line (Sum.inl x : SpreadCompletion X) (Sum.inl y)
        (Or.inl rfl))
    have hyL : y ∈ Sum.inl ⁻¹' line (Sum.inl x : SpreadCompletion X) (Sum.inl y) :=
      Set.mem_preimage.mpr (pair_subset_line (Sum.inl x : SpreadCompletion X) (Sum.inl y)
        (Or.inr rfl))
    rw [hLX.line_eq hxL hyL hxy]
    exact Set.preimage_mono hLsub

/-- If a flat `F` in `SpreadCompletion X` meets `X`, then `F ⊆ spreadBar (Sum.inl ⁻¹' F)`. -/
lemma subset_spreadBar_preimage_inl (h3rk : IsKRanked X 3)
    {F : Set (SpreadCompletion X)}
    (hF : @IsFlat (SpreadCompletion X) (spreadCompletionLiner h3rk) F)
    (hne : (Sum.inl ⁻¹' F).Nonempty) :
    F ⊆ spreadBar (Sum.inl ⁻¹' F) := by
  let := spreadCompletionLiner h3rk
  obtain ⟨x, hxF⟩ := hne
  intro p hpF
  cases p with
  | inl a => exact Or.inl ⟨a, hpF, rfl⟩
  | inr d =>
    refine Or.inr ⟨d, ?_, rfl⟩
    have hL : IsLine (line (Sum.inl x : SpreadCompletion X) (Sum.inr d)) :=
      ⟨Sum.inl x, Sum.inr d, Sum.inl_ne_inr, rfl⟩
    have hLsub : line (Sum.inl x : SpreadCompletion X) (Sum.inr d) ⊆ F :=
      hF (Sum.inl x) hxF (Sum.inr d) hpF
    have hLne : (Sum.inl ⁻¹' line (Sum.inl x : SpreadCompletion X) (Sum.inr d)).Nonempty :=
      ⟨x, pair_subset_line (Sum.inl x) (Sum.inr d) (Or.inl rfl)⟩
    have hspec := spreadCompletion_line_inter_carrier h3rk hL hLne
    have hdmem : Sum.inr d ∈ line (Sum.inl x : SpreadCompletion X) (Sum.inr d) :=
      pair_subset_line (Sum.inl x) (Sum.inr d) (Or.inr rfl)
    obtain ⟨hspread, hLeq⟩ := hspec.2 d hdmem
    let L : Set X := Sum.inl ⁻¹' line (Sum.inl x : SpreadCompletion X) (Sum.inr d)
    have hL' : IsLine (insert (Sum.inr (Boundary.ofSpreading hspread) : SpreadCompletion X)
        (Sum.inl '' L)) :=
      spreadCompletion_line_of_isSpreadingLine h3rk hspread
    obtain ⟨a, haL, b, hbL, hab⟩ := hspec.1.exists_two_ne
    have hEqLines : insert (Sum.inr (Boundary.ofSpreading hspread) : SpreadCompletion X)
        (Sum.inl '' L) = line (Sum.inl x : SpreadCompletion X) (Sum.inr d) :=
      hL'.eq_of_mem_two hL (Or.inr ⟨a, haL, rfl⟩) (Or.inr ⟨b, hbL, rfl⟩)
        haL hbL (Sum.inl_injective.ne hab)
    have hd_eq : d = Boundary.ofSpreading hspread := by
      have hmem : (Sum.inr (Boundary.ofSpreading hspread) : SpreadCompletion X) ∈
          insert (Sum.inr d) (Sum.inl '' L) :=
        (hEqLines.trans hLeq).subset (Set.mem_insert _ _)
      rcases hmem with h | ⟨_, _, h⟩
      · exact (Sum.inr.inj h).symm
      · exact absurd h Sum.inl_ne_inr
    refine ⟨L, ?_, Set.preimage_mono hLsub⟩
    rw [hd_eq]
    exact Boundary.mem_ofSpreading hspread

/-- Proposition 8.1.11 (plane intersection form): For any 3-ranked liner `X` and any plane `P`
in its spread completion `SpreadCompletion X` meeting `X`, `Sum.inl ⁻¹' P` is a plane in `X`. -/
theorem isPlane_preimage_inl_of_isPlane_spreadCompletion (h3rk : IsKRanked X 3)
    {P : Set (SpreadCompletion X)}
    (hP : @IsPlane (SpreadCompletion X) (spreadCompletionLiner h3rk) P)
    (hne : (Sum.inl ⁻¹' P).Nonempty) :
    IsPlane ((Sum.inl : X → SpreadCompletion X) ⁻¹' P) := by
  let := spreadCompletionLiner h3rk
  have hflat : IsFlat (Sum.inl ⁻¹' P) := isFlat_preimage_inl_of_isFlat h3rk hP.1
  refine ⟨hflat, le_antisymm ?_ ?_⟩
  · -- Upper bound: `rank (Sum.inl ⁻¹' P) ≤ 3`
    obtain ⟨S, hPS, hSmk⟩ := exists_set_mk_eq_rank P
    have h2le : (2 : Cardinal.{u}) ≤ #S := by rw [hSmk, hP.2]; norm_num
    have h2lt : (2 : Cardinal.{u}) < #S := by rw [hSmk, hP.2]; norm_num
    obtain ⟨s₁, hs₁, s₂, hs₂, hs₁₂⟩ := exists_pair_ne_of_two_le_mk h2le
    obtain ⟨s₃, hs₃, hs₃₁, hs₃₂⟩ := exists_third_ne_of_two_lt_mk h2lt s₁ s₂
    have hSeq : S = {s₁, s₂, s₃} := by
      apply Set.Subset.antisymm _ (by rintro z (rfl | rfl | rfl) <;> assumption)
      intro z hz
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      have h4 : ({s₁, s₂, s₃, z} : Set (SpreadCompletion X)) ⊆ S := by
        rintro w (rfl | rfl | rfl | rfl) <;> assumption
      have h4mk : #({s₁, s₂, s₃, z} : Set (SpreadCompletion X)) = 4 :=
        mk_quad_eq_four hs₁₂ (Ne.symm hs₃₁) (Ne.symm hnot.1) (Ne.symm hs₃₂)
          (Ne.symm hnot.2.1) (Ne.symm hnot.2.2)
      have hle : (4 : Cardinal.{u}) ≤ 3 := by
        calc (4 : Cardinal.{u}) = #({s₁, s₂, s₃, z} : Set (SpreadCompletion X)) := h4mk.symm
          _ ≤ #S := Cardinal.mk_le_mk_of_subset h4
          _ = 3 := hSmk.trans hP.2
      exact absurd hle (by norm_num)
    have hSinl : ∃ a₀ : X, Sum.inl a₀ ∈ S := by
      by_contra h
      push Not at h
      have hSbd : S ⊆ Sum.inr '' (Set.univ : Set (Boundary X)) := by
        intro s hs
        cases s with
        | inl a => exact absurd hs (h a)
        | inr d => exact ⟨d, Set.mem_univ d, rfl⟩
      obtain ⟨x, hxP⟩ := hne
      have hxbd : (Sum.inl x : SpreadCompletion X) ∈ Sum.inr '' (Set.univ : Set (Boundary X)) :=
        flatHull_minimal (isFlat_boundary h3rk) hSbd (hPS hxP)
      rcases hxbd with ⟨_, _, hEq⟩
      exact Sum.inl_ne_inr hEq.symm
    obtain ⟨a₀, ha₀S⟩ := hSinl
    have htriple : ∃ b c : SpreadCompletion X, S ⊆ {Sum.inl a₀, b, c} := by
      rw [hSeq] at ha₀S ⊢
      rcases ha₀S with rfl | rfl | rfl
      · exact ⟨s₂, s₃, Set.Subset.rfl⟩
      · exact ⟨s₁, s₃, by rintro z (rfl | rfl | rfl) <;> simp⟩
      · exact ⟨s₁, s₂, by rintro z (rfl | rfl | rfl) <;> simp⟩
    obtain ⟨b, c, hSsub⟩ := htriple
    have hpt : ∀ p : SpreadCompletion X, ∃ q : X,
        p ∈ spreadBar (flatHull ({a₀, q} : Set X)) := by
      intro p
      cases p with
      | inl x =>
        exact ⟨x, Or.inl ⟨x, subset_flatHull _ (Or.inr rfl), rfl⟩⟩
      | inr d =>
        obtain ⟨L, ⟨hLd, ha₀L⟩, _⟩ := d.existsUnique_line a₀
        have hL : IsLine L := d.isSpread.1 L hLd
        obtain ⟨q, hqL, hqa₀⟩ := hL.exists_ne a₀
        refine ⟨q, Or.inr ⟨d, ⟨L, hLd, ?_⟩, rfl⟩⟩
        rw [flatHull_pair, hL.line_eq ha₀L hqL hqa₀.symm]
    obtain ⟨b₁, hb₁⟩ := hpt b
    obtain ⟨c₁, hc₁⟩ := hpt c
    let P₀ : Set X := flatHull ({a₀, b₁, c₁} : Set X)
    have hSbar : S ⊆ spreadBar P₀ := by
      intro s hs
      have hmem := hSsub hs
      rcases hmem with rfl | rfl | rfl
      · exact Or.inl ⟨a₀, subset_flatHull _ (Or.inl rfl), rfl⟩
      · have hsub : flatHull ({a₀, b₁} : Set X) ⊆ P₀ :=
          flatHull_mono (by rintro z (rfl | rfl) <;> simp)
        rcases hb₁ with ⟨x, hx, rfl⟩ | ⟨d, ⟨L, hLd, hLsub⟩, rfl⟩
        · exact Or.inl ⟨x, hsub hx, rfl⟩
        · exact Or.inr ⟨d, ⟨L, hLd, hLsub.trans hsub⟩, rfl⟩
      · have hsub : flatHull ({a₀, c₁} : Set X) ⊆ P₀ :=
          flatHull_mono (by rintro z (rfl | rfl) <;> simp)
        rcases hc₁ with ⟨x, hx, rfl⟩ | ⟨d, ⟨L, hLd, hLsub⟩, rfl⟩
        · exact Or.inl ⟨x, hsub hx, rfl⟩
        · exact Or.inr ⟨d, ⟨L, hLd, hLsub.trans hsub⟩, rfl⟩
    have hPbar : P ⊆ spreadBar P₀ := hPS.trans (flatHull_minimal (isFlat_spreadBar h3rk
      (isFlat_flatHull _)) hSbar)
    have hpre : Sum.inl ⁻¹' P ⊆ P₀ := by
      intro x hx
      rcases hPbar hx with ⟨y, hy, hEq⟩ | ⟨_, _, hEq⟩
      · exact Sum.inl.inj hEq ▸ hy
      · exact absurd hEq Sum.inr_ne_inl
    calc rank (Sum.inl ⁻¹' P) ≤ rank P₀ := rank_mono hpre
      _ = rank ({a₀, b₁, c₁} : Set X) := rank_flatHull _
      _ ≤ #({a₀, b₁, c₁} : Set X) := rank_le_mk _
      _ ≤ 3 := mk_triple_le_three a₀ b₁ c₁
  · -- Lower bound: `3 ≤ rank (Sum.inl ⁻¹' P)`
    obtain ⟨B, hBspan, hBmk⟩ := exists_set_mk_eq_rank (Sum.inl ⁻¹' P)
    have hPsub : P ⊆ flatHull (Sum.inl '' B : Set (SpreadCompletion X)) := by
      have h1 : P ⊆ spreadBar (Sum.inl ⁻¹' P) := subset_spreadBar_preimage_inl h3rk hP.1 hne
      rw [← spreadCompletion_flatHull_inl_image h3rk hflat] at h1
      have h2 : Sum.inl '' (Sum.inl ⁻¹' P) ⊆
        flatHull (Sum.inl '' B : Set (SpreadCompletion X)) := by
        have hBsub : Sum.inl ⁻¹' P ⊆ flatHull B := hBspan
        calc Sum.inl '' (Sum.inl ⁻¹' P) ⊆ Sum.inl '' flatHull B := Set.image_mono hBsub
          _ ⊆ spreadBar (flatHull B) := fun _ hx => Or.inl hx
          _ = flatHull (Sum.inl '' flatHull B : Set (SpreadCompletion X)) :=
            (spreadCompletion_flatHull_inl_image h3rk (isFlat_flatHull B)).symm
          _ ⊆ flatHull (Sum.inl '' B : Set (SpreadCompletion X)) := by
            refine flatHull_minimal (isFlat_flatHull _) ?_
            rw [Set.image_subset_iff]
            exact flatHull_minimal (isFlat_preimage_inl_of_isFlat h3rk (isFlat_flatHull _))
              (fun b hb => subset_flatHull _ ⟨b, hb, rfl⟩)
      exact h1.trans (flatHull_minimal (isFlat_flatHull _) h2)
    calc (3 : Cardinal.{u}) = rank P := hP.2.symm
      _ ≤ #(Sum.inl '' B : Set (SpreadCompletion X)) := rank_le_mk_of_subset_flatHull hPsub
      _ = #B := Cardinal.mk_image_eq Sum.inl_injective
      _ = rank (Sum.inl ⁻¹' P) := hBmk

end SpreadNormal

section FanoPlane

/-- The 7 points of the Fano plane, lifted to universe `u`. -/
abbrev FanoPt : Type u := ULift.{u} (Fin 7)

/-- Third point on a Fano line on `Fin 7`. -/
def fanoThirdFin (i j : Fin 7) : Fin 7 :=
  match i, j with
  | 0, 1 | 1, 0 => 2
  | 0, 2 | 2, 0 => 1
  | 1, 2 | 2, 1 => 0
  | 0, 3 | 3, 0 => 4
  | 0, 4 | 4, 0 => 3
  | 3, 4 | 4, 3 => 0
  | 0, 5 | 5, 0 => 6
  | 0, 6 | 6, 0 => 5
  | 5, 6 | 6, 5 => 0
  | 1, 3 | 3, 1 => 5
  | 1, 5 | 5, 1 => 3
  | 3, 5 | 5, 3 => 1
  | 1, 4 | 4, 1 => 6
  | 1, 6 | 6, 1 => 4
  | 4, 6 | 6, 4 => 1
  | 2, 3 | 3, 2 => 6
  | 2, 6 | 6, 2 => 3
  | 3, 6 | 6, 3 => 2
  | 2, 4 | 4, 2 => 5
  | 2, 5 | 5, 2 => 4
  | 4, 5 | 5, 4 => 2
  | x, _ => x

/-- Third point on a Fano line via XOR on `{1, ..., 7} ⊆ Fin 8`. -/
def fanoThird (a b : FanoPt.{u}) : FanoPt.{u} :=
  ⟨fanoThirdFin a.down b.down⟩

private lemma fanoThird_comm (a b : FanoPt.{u}) : fanoThird a b = fanoThird b a := by
  have h : ∀ i j : Fin 7, fanoThirdFin i j = fanoThirdFin j i := by decide
  exact congrArg ULift.up (h a.down b.down)

private lemma fanoThird_invol {a b : FanoPt.{u}} (hab : a ≠ b) :
    fanoThird a (fanoThird a b) = b := by
  have h : ∀ i j : Fin 7, i ≠ j → fanoThirdFin i (fanoThirdFin i j) = j := by decide
  exact congrArg ULift.up (h a.down b.down (fun heq => hab (ULift.ext heq)))

private lemma fanoThird_ne_left {a b : FanoPt.{u}} (hab : a ≠ b) : fanoThird a b ≠ a := by
  have h : ∀ i j : Fin 7, i ≠ j → fanoThirdFin i j ≠ i := by decide
  intro heq
  exact h a.down b.down (fun h' => hab (ULift.ext h')) (congrArg ULift.down heq)

/-- The Fano plane as a `Liner` on `FanoPt.{u}`. -/
@[instance_reducible]
def fanoLiner : Liner FanoPt.{u} :=
  ofThirdPoint fanoThird fanoThird_comm fanoThird_invol fanoThird_ne_left

private lemma fano_line_eq {u v : FanoPt.{u}} (huv : u ≠ v) :
    @line FanoPt.{u} fanoLiner u v = {u, v, fanoThird u v} := by
  ext x
  have h1 : fanoThird u v ≠ u := fanoThird_ne_left huv
  have h2 : fanoThird u v ≠ v := by rw [fanoThird_comm]; exact fanoThird_ne_left huv.symm
  unfold line fanoLiner ofThirdPoint
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    huv, ne_eq, not_false_eq_true, true_and]

lemma fano_isSteiner : @IsSteiner FanoPt.{u} fanoLiner := by
  let := fanoLiner
  rw [IsSteiner, isKBalancedWith_two_iff]
  rintro S ⟨a, b, hab, rfl⟩
  exact ofThirdPoint_mk_line fanoThird fanoThird_comm fanoThird_invol fanoThird_ne_left hab

lemma fano_isProjective : @IsProjective FanoPt.{u} fanoLiner := by
  let := fanoLiner
  have hS := fano_isSteiner.{u}
  apply ((projective_steiner_tfae hS).out 1 4).mpr
  intro x y z hxy hxz hyz
  have hmid : ∀ u v : FanoPt.{u}, u ≠ v → midpoint hS u v = fanoThird u v := by
    intro u v huv
    apply midpoint_eq_of_mem hS
    · rw [fano_line_eq huv]; exact Or.inr (Or.inr rfl)
    · exact fanoThird_ne_left huv
    · rw [fanoThird_comm]; exact fanoThird_ne_left huv.symm
  rw [hmid x y hxy, hmid x z hxz, hmid y z hyz]
  have hne_t : fanoThird x y ≠ fanoThird x z := by
    intro hEq
    have := congrArg (fanoThird x) hEq
    rw [fanoThird_invol hxy, fanoThird_invol hxz] at this
    exact hyz this
  rw [hmid _ _ hne_t]
  rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
  have hx : x ≠ y := fun h => hxy (congrArg ULift.up h)
  have hy : x ≠ z := fun h => hxz (congrArg ULift.up h)
  have hz : y ≠ z := fun h => hyz (congrArg ULift.up h)
  have hcheck : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
      fanoThirdFin (fanoThirdFin i j) (fanoThirdFin i k) = fanoThirdFin j k := by
    decide
  exact congrArg ULift.up (hcheck x y z hx hy hz)

lemma fano_isPlaneLiner : @IsPlaneLiner FanoPt.{u} fanoLiner := by
  let := fanoLiner
  have hS := fano_isSteiner.{u}
  have hP := fano_isProjective.{u}
  have h3 := (projective_steiner_tfae hS).out 1 3 |>.mp hP
  have h01 : (⟨0⟩ : FanoPt.{u}) ≠ ⟨1⟩ := by decide
  have h3not : (⟨3⟩ : FanoPt.{u}) ∉ line (⟨0⟩ : FanoPt.{u}) ⟨1⟩ := by
    rw [fano_line_eq h01]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, fanoThird, fanoThirdFin]
    decide
  have hPl : IsPlane (flatHull (insert (⟨3⟩ : FanoPt.{u}) (line (⟨0⟩ : FanoPt.{u}) ⟨1⟩))) :=
    isPlane_flatHull_insert ⟨(⟨0⟩ : FanoPt.{u}), (⟨1⟩ : FanoPt.{u}), h01, rfl⟩ h3not
  let P : Set FanoPt.{u} := flatHull (insert (⟨3⟩ : FanoPt.{u}) (line (⟨0⟩ : FanoPt.{u}) ⟨1⟩))
  have hmk7 : #P = 7 := h3 P hPl.1 hPl.2
  have huniv7 : #(Set.univ : Set FanoPt.{u}) = 7 := by
    rw [Cardinal.mk_univ, Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin]
    simp
  have hEq : P = Set.univ := by
    by_contra hne
    have ⟨x, hx⟩ : ∃ x : FanoPt.{u}, x ∉ P := by
      by_contra h; push Not at h; exact hne (Set.eq_univ_of_forall h)
    have h8 : #(insert x P : Set FanoPt.{u}) = 8 := by
      rw [Cardinal.mk_insert hx, hmk7]; norm_num
    have hle : (8 : Cardinal.{u}) ≤ 7 :=
      h8 ▸ huniv7 ▸ Cardinal.mk_le_mk_of_subset (Set.subset_univ _)
    exact absurd hle (by norm_num)
  change rank (Set.univ : Set FanoPt.{u}) = 3
  rw [← hEq]
  exact hPl.2

private lemma triple_eq_of_mem {α : Type*} {a b c p q r : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : a ∈ ({p, q, r} : Set α)) (hb : b ∈ ({p, q, r} : Set α))
    (hc : c ∈ ({p, q, r} : Set α)) :
    ({a, b, c} : Set α) = {p, q, r} := by
  ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> first | contradiction | tauto

private lemma fano_distinct_collinear_five {x y z : Fin 7}
    (hx : x ≠ 4 ∧ x ≠ 6) (hy : y ≠ 4 ∧ y ≠ 6) (hz : z ≠ 4 ∧ z ≠ 6)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (y = fanoThirdFin x z) ↔
      ({x, y, z} : Set (Fin 7)) = {0, 1, 2} ∨ ({x, y, z} : Set (Fin 7)) = {3, 1, 5} := by
  constructor
  · rintro rfl
    have hfwd : ∀ a c : Fin 7,
        a ≠ 4 → a ≠ 6 → c ≠ 4 → c ≠ 6 → a ≠ c →
        fanoThirdFin a c ≠ 4 → fanoThirdFin a c ≠ 6 →
        ((a = 0 ∨ a = 1 ∨ a = 2) ∧
          (fanoThirdFin a c = 0 ∨ fanoThirdFin a c = 1 ∨ fanoThirdFin a c = 2) ∧
          (c = 0 ∨ c = 1 ∨ c = 2)) ∨
        ((a = 3 ∨ a = 1 ∨ a = 5) ∧
          (fanoThirdFin a c = 3 ∨ fanoThirdFin a c = 1 ∨ fanoThirdFin a c = 5) ∧
          (c = 3 ∨ c = 1 ∨ c = 5)) := by decide
    rcases hfwd x z hx.1 hx.2 hz.1 hz.2 hxz hy.1 hy.2 with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · exact Or.inl (triple_eq_of_mem hxy hyz hxz ha hb hc)
    · exact Or.inr (triple_eq_of_mem hxy hyz hxz ha hb hc)
  · rintro (hEq | hEq)
    · have ha : x ∈ ({0, 1, 2} : Set (Fin 7)) := hEq ▸ Or.inl rfl
      have hb : y ∈ ({0, 1, 2} : Set (Fin 7)) := hEq ▸ Or.inr (Or.inl rfl)
      have hc : z ∈ ({0, 1, 2} : Set (Fin 7)) := hEq ▸ Or.inr (Or.inr rfl)
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> first | contradiction | rfl
    · have ha : x ∈ ({3, 1, 5} : Set (Fin 7)) := hEq ▸ Or.inl rfl
      have hb : y ∈ ({3, 1, 5} : Set (Fin 7)) := hEq ▸ Or.inr (Or.inl rfl)
      have hc : z ∈ ({3, 1, 5} : Set (Fin 7)) := hEq ▸ Or.inr (Or.inr rfl)
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> first | contradiction | rfl

private lemma fano_distinct_collinear_six {x y z : Fin 7}
    (hx : x ≠ 4) (hy : y ≠ 4) (hz : z ≠ 4)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (y = fanoThirdFin x z) ↔
      ({x, y, z} : Set (Fin 7)) = {0, 1, 2} ∨ ({x, y, z} : Set (Fin 7)) = {3, 1, 5} ∨
      ({x, y, z} : Set (Fin 7)) = {3, 2, 6} ∨ ({x, y, z} : Set (Fin 7)) = {0, 5, 6} := by
  constructor
  · rintro rfl
    have hfwd : ∀ a c : Fin 7,
        a ≠ 4 → c ≠ 4 → a ≠ c → fanoThirdFin a c ≠ 4 →
        ((a = 0 ∨ a = 1 ∨ a = 2) ∧
          (fanoThirdFin a c = 0 ∨ fanoThirdFin a c = 1 ∨ fanoThirdFin a c = 2) ∧
          (c = 0 ∨ c = 1 ∨ c = 2)) ∨
        ((a = 3 ∨ a = 1 ∨ a = 5) ∧
          (fanoThirdFin a c = 3 ∨ fanoThirdFin a c = 1 ∨ fanoThirdFin a c = 5) ∧
          (c = 3 ∨ c = 1 ∨ c = 5)) ∨
        ((a = 3 ∨ a = 2 ∨ a = 6) ∧
          (fanoThirdFin a c = 3 ∨ fanoThirdFin a c = 2 ∨ fanoThirdFin a c = 6) ∧
          (c = 3 ∨ c = 2 ∨ c = 6)) ∨
        ((a = 0 ∨ a = 5 ∨ a = 6) ∧
          (fanoThirdFin a c = 0 ∨ fanoThirdFin a c = 5 ∨ fanoThirdFin a c = 6) ∧
          (c = 0 ∨ c = 5 ∨ c = 6)) := by decide
    rcases hfwd x z hx hz hxz hy with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · exact Or.inl (triple_eq_of_mem hxy hyz hxz ha hb hc)
    · exact Or.inr (Or.inl (triple_eq_of_mem hxy hyz hxz ha hb hc))
    · exact Or.inr (Or.inr (Or.inl (triple_eq_of_mem hxy hyz hxz ha hb hc)))
    · exact Or.inr (Or.inr (Or.inr (triple_eq_of_mem hxy hyz hxz ha hb hc)))
  · rintro (hEq | hEq | hEq | hEq)
    · have ha : x ∈ ({0, 1, 2} : Set (Fin 7)) := hEq ▸ Or.inl rfl
      have hb : y ∈ ({0, 1, 2} : Set (Fin 7)) := hEq ▸ Or.inr (Or.inl rfl)
      have hc : z ∈ ({0, 1, 2} : Set (Fin 7)) := hEq ▸ Or.inr (Or.inr rfl)
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> first | contradiction | rfl
    · have ha : x ∈ ({3, 1, 5} : Set (Fin 7)) := hEq ▸ Or.inl rfl
      have hb : y ∈ ({3, 1, 5} : Set (Fin 7)) := hEq ▸ Or.inr (Or.inl rfl)
      have hc : z ∈ ({3, 1, 5} : Set (Fin 7)) := hEq ▸ Or.inr (Or.inr rfl)
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> first | contradiction | rfl
    · have ha : x ∈ ({3, 2, 6} : Set (Fin 7)) := hEq ▸ Or.inl rfl
      have hb : y ∈ ({3, 2, 6} : Set (Fin 7)) := hEq ▸ Or.inr (Or.inl rfl)
      have hc : z ∈ ({3, 2, 6} : Set (Fin 7)) := hEq ▸ Or.inr (Or.inr rfl)
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> first | contradiction | rfl
    · have ha : x ∈ ({0, 5, 6} : Set (Fin 7)) := hEq ▸ Or.inl rfl
      have hb : y ∈ ({0, 5, 6} : Set (Fin 7)) := hEq ▸ Or.inr (Or.inl rfl)
      have hc : z ∈ ({0, 5, 6} : Set (Fin 7)) := hEq ▸ Or.inr (Or.inr rfl)
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> first | contradiction | rfl

end FanoPlane

section SmallProclus

variable {X : Type u} [Liner X]

private lemma isProjective_of_univ_eq_insert_line {L : Set X} (hL : IsLine L)
    {a : X} (haL : a ∉ L) (huniv : Set.univ = insert a L) : IsProjective X := by
  have hNP : IsNearPencil X := by
    refine ⟨L, hL, a, ?_⟩
    rw [huniv]
    ext x
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hn⟩ => h.resolve_right hn, fun h => ⟨Or.inl h, h ▸ haL⟩⟩
  exact (isNearPencil_iff_isProjective_and_isPlaneLiner_and_not_isLong_three.mp hNP).1

private lemma line_eq_triple {x y z u v : X} (hL : line x y = {x, y, z})
    (hu : u ∈ ({x, y, z} : Set X)) (hv : v ∈ ({x, y, z} : Set X)) (huv : u ≠ v) :
    line u v = {x, y, z} := by
  rw [← hL] at hu hv ⊢
  exact line_eq_of_mem hu hv huv

private lemma image_triple_eq_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (x y z p q r : α) :
    ({f x, f y, f z} : Set β) = {f p, f q, f r} ↔ ({x, y, z} : Set α) = {p, q, r} := by
  have h1 : ({f x, f y, f z} : Set β) = f '' ({x, y, z} : Set α) := by simp
  have h2 : ({f p, f q, f r} : Set β) = f '' ({p, q, r} : Set α) := by simp
  rw [h1, h2]
  exact (Set.image_injective.mpr hf).eq_iff

private lemma line_inter_pair_of_triple {o a b c d : X}
    (hLob : line o b = {o, b, c}) (hLab : line a b = {a, b, d})
    (hoa : o ≠ a) (hob : o ≠ b) (hoc : o ≠ c) (hod : o ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (huniv : Set.univ = ({o, a, b, c, d} : Set X))
    (hLac : line a c = {a, c}) :
    line o a = {o, a} ∧ line o d = {o, d} ∧ line c d = {c, d} := by
  have hnot_in : ∀ {x y : X},
      (∀ w, w ∈ line x y → w ≠ x → w ≠ y → False) → line x y = {x, y} := by
    intro x y hall
    apply Set.Subset.antisymm _ (pair_subset_line x y)
    intro w hw
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    exact hall w hw hnot.1 hnot.2
  have hLoa : line o a = {o, a} := by
    apply hnot_in
    intro w hw hwo hwa
    have hmem : w ∈ ({o, a, b, c, d} : Set X) := huniv ▸ Set.mem_univ w
    rcases hmem with h1 | h1 | h1 | h1 | h1
    · exact hwo h1
    · exact hwa h1
    · rw [h1] at hw
      have : a ∈ line o b := mem_line_right_of_mem hw hob
      rw [hLob] at this; rcases this with h | h | h
      · exact hoa h.symm
      · exact hab h
      · exact hac h
    · rw [h1] at hw
      have : a ∈ line o c := mem_line_right_of_mem hw hoc
      rw [line_eq_triple hLob (Or.inl rfl) (Or.inr (Or.inr rfl)) hoc] at this
      rcases this with h | h | h
      · exact hoa h.symm
      · exact hab h
      · exact hac h
    · rw [h1] at hw
      have : o ∈ line a d := by
        rw [line_comm]; exact mem_line_left_of_mem' hw had.symm
      rw [line_eq_triple hLab (Or.inl rfl) (Or.inr (Or.inr rfl)) had] at this
      rcases this with h | h | h
      · exact hoa h
      · exact hob h
      · exact hod h
  have hLod : line o d = {o, d} := by
    apply hnot_in
    intro w hw hwo hwd
    have hmem : w ∈ ({o, a, b, c, d} : Set X) := huniv ▸ Set.mem_univ w
    rcases hmem with h1 | h1 | h1 | h1 | h1
    · exact hwo h1
    · rw [h1] at hw
      have : d ∈ line o a := mem_line_right_of_mem hw hoa
      rw [hLoa] at this; rcases this with h | h
      · exact hod h.symm
      · exact had h.symm
    · rw [h1] at hw
      have : d ∈ line o b := mem_line_right_of_mem hw hob
      rw [hLob] at this; rcases this with h | h | h
      · exact hod h.symm
      · exact hbd h.symm
      · exact hcd h.symm
    · rw [h1] at hw
      have : d ∈ line o c := mem_line_right_of_mem hw hoc
      rw [line_eq_triple hLob (Or.inl rfl) (Or.inr (Or.inr rfl)) hoc] at this
      rcases this with h | h | h
      · exact hod h.symm
      · exact hbd h.symm
      · exact hcd h.symm
    · exact hwd h1
  have hLcd : line c d = {c, d} := by
    apply hnot_in
    intro w hw hwc hwd
    have hmem : w ∈ ({o, a, b, c, d} : Set X) := huniv ▸ Set.mem_univ w
    rcases hmem with h1 | h1 | h1 | h1 | h1
    · rw [h1] at hw
      have : c ∈ line o d := mem_line_left_of_mem' hw hod
      rw [hLod] at this; rcases this with h | h
      · exact hoc h.symm
      · exact hcd h
    · rw [h1, line_comm] at hw
      have : d ∈ line a c := mem_line_left_of_mem' hw hac
      rw [hLac] at this; rcases this with h | h
      · exact had h.symm
      · exact hcd h.symm
    · rw [h1] at hw
      have : c ∈ line b d := mem_line_left_of_mem' hw hbd
      rw [line_eq_triple hLab (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hbd] at this
      rcases this with h | h | h
      · exact hac h.symm
      · exact hbc h.symm
      · exact hcd h
    · exact hwc h1
    · exact hwd h1
  exact ⟨hLoa, hLod, hLcd⟩

/-- Theorem 8.1.12: If a Proclus plane `X` is not projective and not 3-long, then `X` has a
projective completion and `#X ≤ 6`. More precisely, `X` is isomorphic to `P \ H` for a Steiner
projective plane `P` (`FanoPt`) and a subset `H ⊆ P` with `#H = 1 ∨ #H = 2`. If `X` is regular
or para-Playfair, then `#X = 6` and `#H = 1`. -/
theorem small_proclus_plane_structure (hProclus : IsProclus X) (hPlane : IsPlaneLiner X)
    (hNotProj : ¬ IsProjective X) (hNot3 : ¬ IsLong X 3) :
    HasProjectiveCompletion X ∧ #X ≤ 6 ∧
    (∃ H : Set FanoPt.{u},
      (#H = 1 ∨ #H = 2) ∧
      ((IsRegular X ∨ IsParaPlayfair X) → #H = 1 ∧ #X = 6) ∧
      letI := fanoLiner.{u}
      Nonempty (LinerEquiv X (Set.univ \ H : Set FanoPt.{u}))) := by
  have ⟨hPA, h3PR⟩ : IsProaffine X ∧ IsKProregular X 3 :=
    ((proclus_tfae (X := X)).out 1 2).mp hProclus
  have h3rk : IsKRanked X 3 := (isKRanked_and_hasKExchange_of_isKProregular h3PR).1
  have hexA : ∃ A : Set X, IsLine A ∧ #A < 3 := by
    unfold IsLong at hNot3; push Not at hNot3; exact hNot3
  obtain ⟨A, hAline, hAlt3⟩ := hexA
  obtain ⟨a₁, a₂, ha₁₂, hAeq⟩ := exists_pair_eq_of_two_le_mk_lt_three hAline.two_le_mk hAlt3
  have hex_b : ∃ b : X, b ∉ A := by
    by_contra h; push Not at h
    have hrk2 : rank (Set.univ : Set X) = 2 := by
      rw [← Set.eq_univ_of_forall h]; exact ((isLine_iff_isFlat_and_rank_eq_two A).mp hAline).2
    rw [hPlane] at hrk2; exact absurd hrk2 (by norm_num)
  obtain ⟨b, hbA⟩ := hex_b
  have hXeq : (Set.univ : Set X) = flatHull (insert b A) :=
    plane_eq_flatHull_insert_of_isKRanked_three h3rk ⟨isFlat_univ, hPlane⟩ hAline
      (Set.subset_univ A) (Set.mem_univ b) hbA
  have hex_o : ∃ o ∈ A, line o b ≠ {o, b} := by
    by_contra h; push Not at h
    have hflat : IsFlat (insert b A) :=
      isFlat_insert_of_line_eq_pair (isFlat_of_isLine hAline) h
    exact hNotProj (isProjective_of_univ_eq_insert_line hAline hbA
      (by rw [hXeq, flatHull_eq_self hflat]))
  obtain ⟨o, hoA, hob_ne⟩ := hex_o
  obtain ⟨a, haA, hoa, hAoa⟩ : ∃ a ∈ A, o ≠ a ∧ A = {o, a} := by
    rw [hAeq] at hoA
    rcases hoA with rfl | rfl
    · exact ⟨a₂, hAeq ▸ Or.inr rfl, ha₁₂, hAeq⟩
    · exact ⟨a₁, hAeq ▸ Or.inl rfl, ha₁₂.symm, by rw [hAeq, Set.pair_comm]⟩
  have hob : o ≠ b := fun h => hbA (h ▸ hoA)
  have hab : a ≠ b := fun h => hbA (h ▸ haA)
  let L : Set X := line o b
  have hLline : IsLine L := ⟨o, b, hob, rfl⟩
  have haL : a ∉ L := by
    intro haL
    have hEq : line o a = L := line_eq_of_mem (pair_subset_line o b (Or.inl rfl)) haL hoa
    exact hbA (hAline.line_eq hoA haA hoa ▸ hEq ▸ pair_subset_line o b (Or.inr rfl))
  have hXneLA : flatHull (L ∪ A) ≠ L ∪ A := by
    intro hEq
    have hLA : flatHull (L ∪ A) = Set.univ := by
      have hsub : insert b A ⊆ L ∪ A := by
        rintro z (rfl | hz)
        · exact Or.inl (pair_subset_line o z (Or.inr rfl))
        · exact Or.inr hz
      exact Set.Subset.antisymm (Set.subset_univ _) (hXeq ▸ flatHull_mono hsub)
    have huniv : Set.univ = insert a L := by
      rw [← hLA, hEq, hAoa]; ext z
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (hz | rfl | rfl)
        · exact Or.inr hz
        · exact Or.inr (pair_subset_line z b (Or.inl rfl))
        · exact Or.inl rfl
      · rintro (rfl | hz)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl hz
    exact hNotProj (isProjective_of_univ_eq_insert_line hLline haL huniv)
  have hLle3 : #L ≤ 3 := by
    have h1 := (mk_line_of_inter_of_isProaffine_or_isProjective hLline hAline
      ⟨o, pair_subset_line o b (Or.inl rfl), hoA⟩ hXneLA).1 hPA
    rw [hAoa, mk_pair_eq_two hoa] at h1; norm_num at h1; exact h1
  obtain ⟨c, hcL, hco, hcb⟩ := exists_third_point_of_line_ne_pair hob_ne
  have hLeq : L = {o, b, c} := by
    apply Set.Subset.antisymm _ (by
      rintro z (rfl | rfl | rfl)
      · exact pair_subset_line z b (Or.inl rfl)
      · exact pair_subset_line o z (Or.inr rfl)
      · exact hcL)
    intro z hz; by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    have h4 : ({o, b, c, z} : Set X) ⊆ L := by
      rintro w (rfl | rfl | rfl | rfl)
      · exact pair_subset_line w b (Or.inl rfl)
      · exact pair_subset_line o w (Or.inr rfl)
      · exact hcL
      · exact hz
    have h4le3 : (4 : Cardinal.{u}) ≤ 3 :=
      (mk_quad_eq_four hob (Ne.symm hco) (Ne.symm hnot.1) (Ne.symm hcb)
        (Ne.symm hnot.2.1) (Ne.symm hnot.2.2)) ▸ (Cardinal.mk_le_mk_of_subset h4).trans hLle3
    exact absurd h4le3 (by norm_num)
  have hac : a ≠ c := fun h => haL (h ▸ hcL)
  have huniv_cov : (Set.univ : Set X) = lineUnion A L := by
    rw [hXeq, ← flatHull_eq_self (isFlat_of_isLine hAline)]
    simpa only [flatHull_eq_self (isFlat_of_isLine hAline)] using
      h3PR A hAlt3 o (subset_flatHull A hoA) b
        (by rwa [flatHull_eq_self (isFlat_of_isLine hAline)]) hob_ne
  have huniv_3 : (Set.univ : Set X) = insert o (line a b ∪ line a c) := by
    apply Set.Subset.antisymm _ (Set.subset_univ _)
    intro z _
    have hz : z ∈ lineUnion A L := huniv_cov ▸ Set.mem_univ z
    rw [mem_lineUnion] at hz
    obtain ⟨x, hxA, y, hyL, hzx⟩ := hz
    rw [hAoa] at hxA; rw [hLeq] at hyL
    rcases hxA with hx_eq | hx_eq
    · rw [hx_eq] at hzx
      have hzL : z ∈ L :=
        isFlat_line o b o (pair_subset_line o b (Or.inl rfl)) y (by change y ∈ L; rwa [hLeq]) hzx
      rw [hLeq] at hzL
      rcases hzL with hz_eq | hz_eq | hz_eq
      · exact Or.inl hz_eq
      · exact Or.inr (Or.inl (hz_eq ▸ pair_subset_line a b (Or.inr rfl)))
      · exact Or.inr (Or.inr (hz_eq ▸ pair_subset_line a c (Or.inr rfl)))
    · rw [hx_eq] at hzx
      rcases hyL with hy_eq | hy_eq | hy_eq
      · rw [hy_eq] at hzx
        have : z ∈ A := isFlat_of_isLine hAline a haA o hoA hzx
        rw [hAoa] at this
        rcases this with hz_eq | hz_eq
        · exact Or.inl hz_eq
        · exact Or.inr (Or.inl (hz_eq ▸ pair_subset_line a b (Or.inl rfl)))
      · rw [hy_eq] at hzx; exact Or.inr (Or.inl hzx)
      · rw [hy_eq] at hzx; exact Or.inr (Or.inr hzx)
  have hmk_le3 : ∀ {x : X}, x ∈ L → x ≠ o → #(line a x) ≤ 3 := by
    intro x hxL hxo
    have hax : a ≠ x := fun h => haL (h ▸ hxL)
    have hax_line : IsLine (line a x) := ⟨a, x, hax, rfl⟩
    have ho_not : o ∉ line a x := by
      intro ho_ax
      have hEq : line a o = line a x :=
        line_eq_of_mem (pair_subset_line a x (Or.inl rfl)) ho_ax hoa.symm
      have hxA : x ∈ A := hAline.line_eq haA hoA hoa.symm ▸ hEq ▸ pair_subset_line a x (Or.inr rfl)
      rw [hAoa] at hxA; rcases hxA with rfl | rfl
      · exact hxo rfl
      · exact hax rfl
    have hne_u : flatHull (line a x ∪ A) ≠ line a x ∪ A := by
      intro hEq
      have hsub : insert x A ⊆ line a x ∪ A := by
        rintro z (rfl | hz)
        · exact Or.inl (pair_subset_line a z (Or.inr rfl))
        · exact Or.inr hz
      have hflat_axA : flatHull (line a x ∪ A) = Set.univ := by
        have hP : IsPlane (flatHull (insert x A)) :=
          isPlane_flatHull_insert hAline (fun hxA => by
            rw [hAoa] at hxA; rcases hxA with rfl | rfl
            · exact hxo rfl
            · exact hax rfl)
        have hEqU : flatHull (insert x A) = Set.univ :=
          h3rk _ Set.univ hP.1 isFlat_univ (Set.subset_univ _) (hP.2.trans hPlane.symm)
            (by rw [hP.2]; simp) hP.2.le
        exact Set.Subset.antisymm (Set.subset_univ _) (hEqU ▸ flatHull_mono hsub)
      have huniv_ins : Set.univ = insert o (line a x) := by
        rw [← hflat_axA, hEq, hAoa]; ext z
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (hz | rfl | rfl)
          · exact Or.inr hz
          · exact Or.inl rfl
          · exact Or.inr (pair_subset_line z x (Or.inl rfl))
        · rintro (rfl | hz)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hz
      exact hNotProj (isProjective_of_univ_eq_insert_line hax_line ho_not huniv_ins)
    have h1 := (mk_line_of_inter_of_isProaffine_or_isProjective hax_line hAline
      ⟨a, pair_subset_line a x (Or.inl rfl), haA⟩ hne_u).1 hPA
    rw [hAoa, mk_pair_eq_two hoa] at h1; norm_num at h1; exact h1
  have hab_le3 : #(line a b) ≤ 3 := hmk_le3 (pair_subset_line o b (Or.inr rfl)) hob.symm
  have hac_le3 : #(line a c) ≤ 3 := hmk_le3 hcL hco
  have hex_long : line a b ≠ {a, b} ∨ line a c ≠ {a, c} := by
    by_contra h; push Not at h
    have huniv_LA : Set.univ = insert a L := by
      rw [huniv_3, h.1, h.2, hLeq]
      ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact hNotProj (isProjective_of_univ_eq_insert_line hLline haL huniv_LA)
  suffices hmain : ∀ {b c : X}, b ∉ A → o ≠ b → a ≠ b → o ≠ c → b ≠ c → a ≠ c →
      line o b = {o, b, c} → Set.univ = insert o (line a b ∪ line a c) →
      #(line a b) ≤ 3 → #(line a c) ≤ 3 → line a b ≠ {a, b} →
      HasProjectiveCompletion X ∧ #X ≤ 6 ∧
      (∃ H : Set FanoPt.{u},
        (#H = 1 ∨ #H = 2) ∧
        ((IsRegular X ∨ IsParaPlayfair X) → #H = 1 ∧ #X = 6) ∧
        letI := fanoLiner.{u}
        Nonempty (LinerEquiv X (Set.univ \ H : Set FanoPt.{u}))) by
    rcases hex_long with h1 | h2
    · exact hmain hbA hob hab (Ne.symm hco) (Ne.symm hcb) hac hLeq huniv_3 hab_le3 hac_le3 h1
    · have hcA : c ∉ A := by
        intro hcA'; rw [hAoa] at hcA'; rcases hcA' with rfl | rfl
        · exact hco rfl
        · exact hac rfl
      have hLoc : line o c = {o, c, b} := by
        rw [line_eq_triple hLeq (Or.inl rfl) (Or.inr (Or.inr rfl)) (Ne.symm hco)]
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact hmain hcA (Ne.symm hco) hac hob hcb hab hLoc
        (by rw [huniv_3, Set.union_comm]) hac_le3 hab_le3 h2
  clear! b c
  intro b c hbA hob hab hoc hbc hac hLob huniv_3 hab_le3 hac_le3 hab_ne
  obtain ⟨d, hdab, hda, hdb⟩ := exists_third_point_of_line_ne_pair hab_ne
  have hLab : line a b = {a, b, d} := by
    apply Set.Subset.antisymm _ (by
      rintro z (rfl | rfl | rfl)
      · exact pair_subset_line z b (Or.inl rfl)
      · exact pair_subset_line a z (Or.inr rfl)
      · exact hdab)
    intro z hz; by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    have h4 : ({a, b, d, z} : Set X) ⊆ line a b := by
      rintro w (rfl | rfl | rfl | rfl)
      · exact pair_subset_line w b (Or.inl rfl)
      · exact pair_subset_line a w (Or.inr rfl)
      · exact hdab
      · exact hz
    have h4le3 : (4 : Cardinal.{u}) ≤ 3 :=
      (mk_quad_eq_four hab (Ne.symm hda) (Ne.symm hnot.1) (Ne.symm hdb)
        (Ne.symm hnot.2.1) (Ne.symm hnot.2.2)) ▸ (Cardinal.mk_le_mk_of_subset h4).trans hab_le3
    exact absurd h4le3 (by norm_num)
  have hdo : d ≠ o := by
    intro h; subst h
    exact hbA (by
      rw [← hAline.line_eq haA hoA hoa.symm,
        line_eq_triple hLab (Or.inl rfl) (Or.inr (Or.inr rfl)) hoa.symm]
      exact Or.inr (Or.inl rfl))
  have hdc : d ≠ c := by
    intro h; subst h
    have hEq : line b d = line o b :=
      line_eq_of_mem (pair_subset_line o b (Or.inr rfl)) (hLob ▸ Or.inr (Or.inr rfl)) hbc
    have haLob : a ∈ line o b := by
      rw [← hEq, line_eq_triple hLab (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hdb.symm]
      exact Or.inl rfl
    rw [hLob] at haLob; rcases haLob with h | h | h
    · exact hoa h.symm
    · exact hab h
    · exact hac h
  by_cases hac_eq : line a c = {a, c}
  · -- Case 1: 5 points `{o, a, b, c, d}`, `H = {⟨4⟩, ⟨6⟩}`.
    have huniv5 : (Set.univ : Set X) = {o, a, b, c, d} := by
      rw [huniv_3, hLab, hac_eq]
      ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    obtain ⟨hLoa, hLod, hLcd⟩ := line_inter_pair_of_triple hLob hLab hoa hob hoc hdo.symm
      hab hac hda.symm hbc hdb.symm hdc.symm huniv5 hac_eq
    have hmk5 : #X = 5 := by
      have hcard : #(Set.univ : Set X) = 5 := by
        rw [huniv5]
        have hnot : o ∉ ({a, b, c, d} : Set X) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨hoa, hob, hoc, hdo.symm⟩
        rw [Cardinal.mk_insert hnot, mk_quad_eq_four hab hac hda.symm hbc hdb.symm hdc.symm]
        norm_num
      rwa [Cardinal.mk_univ] at hcard
    have hnotReg : ¬ IsRegular X := by
      intro hReg
      have hflatA : IsFlat ({o, a} : Set X) := hAoa ▸ isFlat_of_isLine hAline
      have hdA : d ∉ ({o, a} : Set X) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨hdo, hda⟩
      have hEq := hReg {o, a} hflatA o (Or.inl rfl) d hdA
      have hc_in : c ∈ flatHull (insert d ({o, a} : Set X)) := by
        have hP : IsPlane (flatHull (insert d ({o, a} : Set X))) :=
          isPlane_flatHull_insert (hAoa ▸ hAline) hdA
        have hU : flatHull (insert d ({o, a} : Set X)) = Set.univ :=
          h3rk _ Set.univ hP.1 isFlat_univ (Set.subset_univ _) (hP.2.trans hPlane.symm)
            (by rw [hP.2]; simp) hP.2.le
        rw [hU]; exact Set.mem_univ c
      rw [hEq, hLod, mem_lineUnion] at hc_in
      obtain ⟨x, hx, y, hy, hcxy⟩ := hc_in
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rw [line_self] at hcxy; exact hoc hcxy.symm
      · rw [hLod] at hcxy; rcases hcxy with h | h
        · exact hoc h.symm
        · exact hdc h.symm
      · rw [line_comm, hLoa] at hcxy; rcases hcxy with h | h
        · exact hoc h.symm
        · exact hac h.symm
      · rw [line_eq_triple hLab (Or.inl rfl) (Or.inr (Or.inr rfl)) hda.symm] at hcxy
        rcases hcxy with h | h | h
        · exact hac h.symm
        · exact hbc h.symm
        · exact hdc h.symm
    have hnotPP : ¬ IsParaPlayfair X := by
      intro hPP
      have hL1 : IsLine ({a, c} : Set X) := ⟨a, c, hac, hac_eq.symm⟩
      have hL2 : IsLine ({o, d} : Set X) := ⟨o, d, hdo.symm, hLod.symm⟩
      have hdisj : Disjoint ({a, c} : Set X) {o, d} := by
        rw [Set.disjoint_left]
        rintro x (rfl | rfl) (h | h)
        · exact hoa h.symm
        · exact hda h.symm
        · exact hoc h.symm
        · exact hdc h.symm
      have hbnot : b ∈ (Set.univ : Set X) \ {a, c} :=
        ⟨Set.mem_univ b, by simp [hab.symm, hbc]⟩
      obtain ⟨Λ, ⟨hΛline, hbΛ, hΛsub⟩, _⟩ :=
        hPP Set.univ {a, c} {o, d} ⟨isFlat_univ, hPlane⟩ hL1 hL2 (Set.subset_univ _)
          (Set.subset_univ _) hdisj b hbnot
      obtain ⟨z, hzΛ, hzb⟩ := hΛline.exists_ne b
      have hzmem : z ∈ ({o, a, b, c, d} : Set X) := huniv5 ▸ Set.mem_univ z
      have hΛeq : line b z = Λ := hΛline.line_eq hbΛ hzΛ hzb.symm
      rcases hzmem with rfl | rfl | rfl | rfl | rfl
      · exact (hΛsub (hΛeq ▸ by rw [line_comm, hLob]; exact Or.inr (Or.inr rfl))).2 (Or.inr rfl)
      · exact (hΛsub hzΛ).2 (Or.inl rfl)
      · exact hzb rfl
      · exact (hΛsub hzΛ).2 (Or.inr rfl)
      · exact (hΛsub (hΛeq ▸ by
          rw [line_eq_triple hLab (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hdb.symm]
          exact Or.inl rfl)).2 (Or.inl rfl)
    let H : Set FanoPt.{u} := {⟨4⟩, ⟨6⟩}
    let := fanoLiner.{u}
    have hH2 : #H = 2 := mk_pair_eq_two (by decide)
    have hPC_H : IsProjectiveCompletion (Set.univ \ H : Set FanoPt.{u}) := by
      refine ⟨⟨fun S hS => (fano_isSteiner.mk_line hS).ge, ?_⟩, fano_isProjective,
        fun _ => ⟨⟨4⟩, Set.mem_univ _, fun h => h.2 (Or.inl rfl)⟩⟩
      have hdiff : (Set.univ : Set FanoPt.{u}) \ (Set.univ \ H) = H := by ext x; simp
      rw [hdiff]; intro hEq
      have h0 : (⟨0⟩ : FanoPt.{u}) ∈ flatHull H := hEq ▸ Set.mem_univ _
      rw [flatHull_pair] at h0
      have h46 : (⟨4⟩ : FanoPt.{u}) ≠ ⟨6⟩ := by decide
      rw [fano_line_eq h46] at h0
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, fanoThird, fanoThirdFin] at h0
      revert h0; decide
    classical
    let toF : X → (Set.univ \ H : Set FanoPt.{u}) := fun x =>
      if x = o then ⟨⟨0⟩, Set.mem_univ _, by simp [H]⟩
      else if x = b then ⟨⟨1⟩, Set.mem_univ _, by simp [H]⟩
      else if x = c then ⟨⟨2⟩, Set.mem_univ _, by simp [H]⟩
      else if x = a then ⟨⟨3⟩, Set.mem_univ _, by simp [H]⟩
      else ⟨⟨5⟩, Set.mem_univ _, by simp [H]⟩
    let invF : (Set.univ \ H : Set FanoPt.{u}) → X := fun p =>
      if p.1 = ⟨0⟩ then o
      else if p.1 = ⟨1⟩ then b
      else if p.1 = ⟨2⟩ then c
      else if p.1 = ⟨3⟩ then a
      else d
    have hleft : Function.LeftInverse invF toF := by
      intro x
      have hx : x ∈ ({o, a, b, c, d} : Set X) := huniv5 ▸ Set.mem_univ x
      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        simp [toF, invF, hoa.symm, hob.symm, hoc.symm, hdo, hab, hac, hda, hbc.symm, hdb, hdc]
    have hright : Function.RightInverse invF toF := by
      rintro ⟨⟨p⟩, _, hpH⟩
      rcases p with ⟨_ | _ | _ | _ | _ | _ | _ | _, hv⟩
      · simp [toF, invF]
      · simp [toF, invF, hob.symm]
      · simp [toF, invF, hoc.symm, hbc.symm]
      · simp [toF, invF, hoa.symm, hab, hac]
      · exact absurd (Or.inl rfl) hpH
      · simp [toF, invF, hdo, hdb, hdc, hda]
      · exact absurd (Or.inr rfl) hpH
      · omega
    have hinjF : Function.Injective (fun x : X => (toF x).1.down) := by
      intro x y hEq
      have h1 : toF x = toF y := Subtype.ext (ULift.ext hEq)
      exact hleft x ▸ hleft y ▸ congrArg invF h1
    have hmapL : ∀ x y z : X, L (toF x) (toF y) (toF z) ↔ L x y z := by
      intro x y z
      by_cases hxy : x = y
      · subst hxy; simp [refl_left]
      by_cases hyz : y = z
      · subst hyz; simp [refl_right]
      by_cases hxz : x = z
      · subst hxz
        constructor
        · intro h; exact absurd (hleft x ▸ hleft y ▸ congrArg invF (Liner.identity h)) hxy
        · intro h; exact absurd (Liner.identity h) hxy
      have hX_iff : L x y z ↔ ({x, y, z} : Set X) = {o, b, c} ∨ ({x, y, z} : Set X)
        = {a, b, d} := by
        constructor
        · intro hLxyz
          have hmem : y ∈ line x z := hLxyz
          have hnot2 : line x z ≠ {x, z} := fun h => by
            rcases h ▸ hmem with rfl | rfl
            · exact hxy rfl
            · exact hyz rfl
          have hnot2' : ∀ {u v : X}, line u v = {u, v} →
              (x = u ∧ z = v) ∨ (x = v ∧ z = u) → False := by
            rintro u v huv (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hnot2 huv
            · exact hnot2 (by rw [line_comm, huv, Set.pair_comm])
          have h3 : ∀ {p q r : X}, line p q = {p, q, r} →
              x ∈ ({p, q, r} : Set X) → z ∈ ({p, q, r} : Set X) →
              ({x, y, z} : Set X) = {p, q, r} := fun hpq hx3 hz3 => by
            have hEq := line_eq_triple hpq hx3 hz3 hxz
            exact triple_eq_of_mem hxy hyz hxz hx3 (hEq ▸ hmem) hz3
          have hx : x ∈ ({o, a, b, c, d} : Set X) := huniv5 ▸ Set.mem_univ x
          have hz : z ∈ ({o, a, b, c, d} : Set X) := huniv5 ▸ Set.mem_univ z
          rcases hx with rfl | rfl | rfl | rfl | rfl <;>
            rcases hz with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hxz
          · exact False.elim (hnot2' hLoa (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inl (h3 hLob (Or.inl rfl) (Or.inr (Or.inl rfl)))
          · exact Or.inl (h3 hLob (Or.inl rfl) (Or.inr (Or.inr rfl)))
          · exact False.elim (hnot2' hLod (Or.inl ⟨rfl, rfl⟩))
          · exact False.elim (hnot2' hLoa (Or.inr ⟨rfl, rfl⟩))
          · exact absurd rfl hxz
          · exact Or.inr (h3 hLab (Or.inl rfl) (Or.inr (Or.inl rfl)))
          · exact False.elim (hnot2' hac_eq (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (h3 hLab (Or.inl rfl) (Or.inr (Or.inr rfl)))
          · exact Or.inl (h3 hLob (Or.inr (Or.inl rfl)) (Or.inl rfl))
          · exact Or.inr (h3 hLab (Or.inr (Or.inl rfl)) (Or.inl rfl))
          · exact absurd rfl hxz
          · exact Or.inl (h3 hLob (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
          · exact Or.inr (h3 hLab (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
          · exact Or.inl (h3 hLob (Or.inr (Or.inr rfl)) (Or.inl rfl))
          · exact False.elim (hnot2' hac_eq (Or.inr ⟨rfl, rfl⟩))
          · exact Or.inl (h3 hLob (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)))
          · exact absurd rfl hxz
          · exact False.elim (hnot2' hLcd (Or.inl ⟨rfl, rfl⟩))
          · exact False.elim (hnot2' hLod (Or.inr ⟨rfl, rfl⟩))
          · exact Or.inr (h3 hLab (Or.inr (Or.inr rfl)) (Or.inl rfl))
          · exact Or.inr (h3 hLab (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)))
          · exact False.elim (hnot2' hLcd (Or.inr ⟨rfl, rfl⟩))
          · exact absurd rfl hxz
        · rintro (hEq | hEq)
          · change y ∈ line x z
            rw [line_eq_triple hLob (hEq ▸ Or.inl rfl) (hEq ▸ Or.inr (Or.inr rfl)) hxz]
            exact hEq ▸ Or.inr (Or.inl rfl)
          · change y ∈ line x z
            rw [line_eq_triple hLab (hEq ▸ Or.inl rfl) (hEq ▸ Or.inr (Or.inr rfl)) hxz]
            exact hEq ▸ Or.inr (Or.inl rfl)
      rw [hX_iff]
      have hfxz : (toF x).1 ≠ (toF z).1 := fun h => hxz (hinjF (congrArg ULift.down h))
      have hfxy : (toF x).1.down ≠ (toF y).1.down := hinjF.ne hxy
      have hfyz : (toF y).1.down ≠ (toF z).1.down := hinjF.ne hyz
      have hfxz' : (toF x).1.down ≠ (toF z).1.down := hinjF.ne hxz
      have hF_iff : L (toF x) (toF y) (toF z) ↔
          (toF y).1.down = fanoThirdFin (toF x).1.down (toF z).1.down := by
        have hmem_iff : L (toF x) (toF y) (toF z) ↔
            (toF y).1 ∈ @line FanoPt.{u} fanoLiner (toF x).1 (toF z).1 := Iff.rfl
        rw [hmem_iff, fano_line_eq hfxz]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, fanoThird, ULift.ext_iff]
        exact ⟨fun h => (h.resolve_left hfxy.symm).resolve_left hfyz, fun h => Or.inr (Or.inr h)⟩
      rw [hF_iff, fano_distinct_collinear_five
        ⟨fun h => (toF x).2.2 (Or.inl (ULift.ext h)),
          fun h => (toF x).2.2 (Or.inr (ULift.ext h))⟩
        ⟨fun h => (toF y).2.2 (Or.inl (ULift.ext h)),
          fun h => (toF y).2.2 (Or.inr (ULift.ext h))⟩
        ⟨fun h => (toF z).2.2 (Or.inl (ULift.ext h)),
          fun h => (toF z).2.2 (Or.inr (ULift.ext h))⟩
        hfxy hfyz hfxz']
      have h0 : (toF o).1.down = 0 := by simp [toF]
      have h1 : (toF b).1.down = 1 := by simp [toF, hob.symm]
      have h2 : (toF c).1.down = 2 := by simp [toF, hoc.symm, hbc.symm]
      have h3' : (toF a).1.down = 3 := by simp [toF, hoa.symm, hab, hac]
      have h5 : (toF d).1.down = 5 := by simp [toF, hdo, hdb, hdc, hda]
      rw [← h0, ← h1, ← h2, ← h3', ← h5,
        image_triple_eq_iff hinjF x y z o b c, image_triple_eq_iff hinjF x y z a b d]
    let e : LinerEquiv X (Set.univ \ H : Set FanoPt.{u}) :=
      { toFun := toF, invFun := invF, left_inv := hleft, right_inv := hright,
        map_L_iff := fun {x y z} => hmapL x y z }
    refine ⟨⟨FanoPt.{u}, fanoLiner, Set.univ \ H, ⟨e⟩, hPC_H⟩, ?_,
      ⟨H, Or.inr hH2, fun h => (h.elim hnotReg hnotPP).elim, ⟨e⟩⟩⟩
    rw [hmk5]; norm_num
  · -- Case 2: 6 points `{o, a, b, c, d, e}`, `H = {⟨4⟩}`.
    obtain ⟨e, heac, hea, hec⟩ := exists_third_point_of_line_ne_pair hac_eq
    have hLac : line a c = {a, c, e} := by
      apply Set.Subset.antisymm _ (by
        rintro z (rfl | rfl | rfl)
        · exact pair_subset_line z c (Or.inl rfl)
        · exact pair_subset_line a z (Or.inr rfl)
        · exact heac)
      intro z hz; by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      have h4 : ({a, c, e, z} : Set X) ⊆ line a c := by
        rintro w (rfl | rfl | rfl | rfl)
        · exact pair_subset_line w c (Or.inl rfl)
        · exact pair_subset_line a w (Or.inr rfl)
        · exact heac
        · exact hz
      have h4le3 : (4 : Cardinal.{u}) ≤ 3 :=
        (mk_quad_eq_four hac (Ne.symm hea) (Ne.symm hnot.1) (Ne.symm hec)
          (Ne.symm hnot.2.1) (Ne.symm hnot.2.2)) ▸ (Cardinal.mk_le_mk_of_subset h4).trans hac_le3
      exact absurd h4le3 (by norm_num)
    have heo : e ≠ o := by
      intro h; subst h
      have hEq : line a e = A := hAline.line_eq haA hoA hoa.symm
      have hcA : c ∈ A := by
        rw [← hEq, line_eq_triple hLac (Or.inl rfl) (Or.inr (Or.inr rfl)) hea.symm]
        exact Or.inr (Or.inl rfl)
      rw [hAoa] at hcA; rcases hcA with h | h
      · exact hoc h.symm
      · exact hac h.symm
    have heb : e ≠ b := by
      intro heq
      have hcLab : c ∈ line a b := by
        rw [← heq, line_eq_triple hLac (Or.inl rfl) (Or.inr (Or.inr rfl)) hea.symm]
        exact Or.inr (Or.inl rfl)
      rw [hLab] at hcLab; rcases hcLab with h | h | h
      · exact hac h.symm
      · exact hbc h.symm
      · exact hdc h.symm
    have hed : e ≠ d := by
      intro h; subst h
      have hEq : line a e = line a b :=
        line_eq_of_mem (pair_subset_line a b (Or.inl rfl)) hdab hea.symm
      have hcLab : c ∈ line a b := by
        rw [← hEq, line_eq_triple hLac (Or.inl rfl) (Or.inr (Or.inr rfl)) hea.symm]
        exact Or.inr (Or.inl rfl)
      rw [hLab] at hcLab; rcases hcLab with h | h | h
      · exact hac h.symm
      · exact hbc h.symm
      · exact hdc h.symm
    have huniv6 : (Set.univ : Set X) = {o, a, b, c, d, e} := by
      rw [huniv_3, hLab, hLac]
      ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hLoa : line o a = {o, a} := hAoa ▸ hAline.line_eq hoA haA hoa
    -- Show `e ∈ line o d` by Proclus property at `o` wrt `line d e`.
    have heod : e ∈ line o d := by
      by_contra hnot
      have ho_de : o ∉ line d e := fun ho' =>
        hnot (line_comm d o ▸ mem_line_right_of_mem ho' hdo)
      have h1 : line o b ∈ parallelLines Set.univ (line d e) o := by
        refine ⟨⟨o, b, hob, rfl⟩, pair_subset_line o b (Or.inl rfl),
          fun z hz => ⟨Set.mem_univ z, ?_⟩⟩
        intro hzde
        have hEq : line d e = line d z := by
          have hdz : d ≠ z := by
            rw [hLob] at hz; rcases hz with rfl | rfl | rfl
            · exact hdo
            · exact hdb
            · exact hdc
          exact (line_eq_of_mem (pair_subset_line d e (Or.inl rfl)) hzde hdz).symm
        rw [hLob] at hz; rcases hz with hz_eq | hz_eq | hz_eq
        · rw [hz_eq] at hzde; exact ho_de hzde
        · rw [hz_eq] at hEq
          have heab : e ∈ line a b := by
            rw [hLab, ← line_eq_triple hLab (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hdb, ← hEq]
            exact pair_subset_line d e (Or.inr rfl)
          rw [hLab] at heab; rcases heab with h | h | h
          · exact hea h
          · exact heb h
          · exact hed h
        · rw [hz_eq] at hEq
          have hce : line c e = line d e :=
            line_eq_of_mem (hEq ▸ pair_subset_line d c (Or.inr rfl))
              (pair_subset_line d e (Or.inr rfl)) hec.symm
          have hdac : d ∈ ({a, c, e} : Set X) := by
            rw [← line_eq_triple hLac (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hec.symm, hce]
            exact pair_subset_line d e (Or.inl rfl)
          rcases hdac with h | h | h
          · exact hda h
          · exact hdc h
          · exact hed h.symm
      have h2 : line o a ∈ parallelLines Set.univ (line d e) o := by
        refine ⟨⟨o, a, hoa, rfl⟩, pair_subset_line o a (Or.inl rfl),
          fun z hz => ⟨Set.mem_univ z, ?_⟩⟩
        rw [hLoa] at hz; rcases hz with hz_eq | hz_eq
        · rw [hz_eq]; exact ho_de
        · rw [hz_eq]; intro hade
          have heab : e ∈ line a b := by
            have hEq := line_eq_of_mem (pair_subset_line d e (Or.inl rfl)) hade hda
            rw [hLab, ← line_eq_triple hLab (Or.inr (Or.inr rfl)) (Or.inl rfl) hda, hEq]
            exact pair_subset_line d e (Or.inr rfl)
          rw [hLab] at heab; rcases heab with h | h | h
          · exact hea h
          · exact heb h
          · exact hed h
      have hEq := hProclus Set.univ (line d e) ⟨isFlat_univ, hPlane⟩ ⟨d, e, hed.symm, rfl⟩
        (Set.subset_univ _) o ⟨Set.mem_univ o, ho_de⟩ h1 h2
      have : b ∈ line o a := hEq ▸ pair_subset_line o b (Or.inr rfl)
      rw [hLoa] at this; rcases this with h | h
      · exact hob h.symm
      · exact hab h.symm
    have hLod : line o d = {o, d, e} := by
      apply Set.Subset.antisymm _ (by
        rintro z (rfl | rfl | rfl)
        · exact pair_subset_line z d (Or.inl rfl)
        · exact pair_subset_line o z (Or.inr rfl)
        · exact heod)
      intro z hz
      have hmem : z ∈ ({o, a, b, c, d, e} : Set X) := huniv6 ▸ Set.mem_univ z
      rcases hmem with h1 | h1 | h1 | h1 | h1 | h1
      · exact Or.inl h1
      · rw [h1] at hz
        have : d ∈ line o a := mem_line_right_of_mem hz hoa
        rw [hLoa] at this; rcases this with h | h
        · exact absurd h hdo
        · exact absurd h hda
      · rw [h1] at hz
        have : d ∈ line o b := mem_line_right_of_mem hz hob
        rw [hLob] at this; rcases this with h | h | h
        · exact absurd h hdo
        · exact absurd h hdb
        · exact absurd h hdc
      · rw [h1] at hz
        have : d ∈ line o c := mem_line_right_of_mem hz hoc
        rw [line_eq_triple hLob (Or.inl rfl) (Or.inr (Or.inr rfl)) hoc] at this
        rcases this with h | h | h
        · exact absurd h hdo
        · exact absurd h hdb
        · exact absurd h hdc
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    have hLcd : line c d = {c, d} := by
      apply Set.Subset.antisymm _ (pair_subset_line c d)
      intro z hz
      have hmem : z ∈ ({o, a, b, c, d, e} : Set X) := huniv6 ▸ Set.mem_univ z
      rcases hmem with h1 | h1 | h1 | h1 | h1 | h1
      · rw [h1] at hz
        have : c ∈ line o d := mem_line_left_of_mem' hz hdo.symm
        rw [hLod] at this; rcases this with h | h | h
        · exact absurd h hoc.symm
        · exact absurd h hdc.symm
        · exact absurd h hec.symm
      · rw [h1] at hz
        have : c ∈ line a d := mem_line_left_of_mem' hz hda.symm
        rw [line_eq_triple hLab (Or.inl rfl) (Or.inr (Or.inr rfl)) hda.symm] at this
        rcases this with h | h | h
        · exact absurd h hac.symm
        · exact absurd h hbc.symm
        · exact absurd h hdc.symm
      · rw [h1] at hz
        have : c ∈ line b d := mem_line_left_of_mem' hz hdb.symm
        rw [line_eq_triple hLab (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hdb.symm] at this
        rcases this with h | h | h
        · exact absurd h hac.symm
        · exact absurd h hbc.symm
        · exact absurd h hdc.symm
      · exact Or.inl h1
      · exact Or.inr h1
      · rw [h1] at hz
        have : c ∈ line d e := line_comm e d ▸ mem_line_left_of_mem' hz hed
        rw [line_eq_triple hLod (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hed.symm] at this
        rcases this with h | h | h
        · exact absurd h hoc.symm
        · exact absurd h hdc.symm
        · exact absurd h hec.symm
    have hLbe : line b e = {b, e} := by
      apply Set.Subset.antisymm _ (pair_subset_line b e)
      intro z hz
      have hmem : z ∈ ({o, a, b, c, d, e} : Set X) := huniv6 ▸ Set.mem_univ z
      rcases hmem with h1 | h1 | h1 | h1 | h1 | h1
      · rw [h1] at hz
        have : e ∈ line o b := line_comm b o ▸ mem_line_right_of_mem hz hob.symm
        rw [hLob] at this; rcases this with h | h | h
        · exact absurd h heo
        · exact absurd h heb
        · exact absurd h hec
      · rw [h1] at hz
        have : e ∈ line a b := line_comm b a ▸ mem_line_right_of_mem hz hab.symm
        rw [hLab] at this; rcases this with h | h | h
        · exact absurd h hea
        · exact absurd h heb
        · exact absurd h hed
      · exact Or.inl h1
      · rw [h1] at hz
        have : b ∈ line c e := mem_line_left_of_mem' hz hec.symm
        rw [line_eq_triple hLac (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hec.symm] at this
        rcases this with h | h | h
        · exact absurd h hab.symm
        · exact absurd h hbc
        · exact absurd h heb.symm
      · rw [h1] at hz
        have : b ∈ line d e := mem_line_left_of_mem' hz hed.symm
        rw [line_eq_triple hLod (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hed.symm] at this
        rcases this with h | h | h
        · exact absurd h hob.symm
        · exact absurd h hdb.symm
        · exact absurd h heb.symm
      · exact Or.inr h1
    have hmk6 : #X = 6 := by
      have hcard : #(Set.univ : Set X) = 6 := by
        rw [huniv6]
        have hnot1 : o ∉ ({a, b, c, d, e} : Set X) := by
          simp [hoa, hob, hoc, hdo.symm, heo.symm]
        have hnot2 : a ∉ ({b, c, d, e} : Set X) := by
          simp [hab, hac, hda.symm, hea.symm]
        rw [Cardinal.mk_insert hnot1, Cardinal.mk_insert hnot2,
          mk_quad_eq_four hbc hdb.symm heb.symm hdc.symm hec.symm hed.symm]
        norm_num
      rwa [Cardinal.mk_univ] at hcard
    let H : Set FanoPt.{u} := {⟨4⟩}
    let := fanoLiner.{u}
    have hH1 : #H = 1 := Cardinal.mk_singleton _
    have hPC_H : IsProjectiveCompletion (Set.univ \ H : Set FanoPt.{u}) := by
      refine ⟨⟨fun S hS => (fano_isSteiner.mk_line hS).ge, ?_⟩, fano_isProjective,
        fun _ => ⟨⟨4⟩, Set.mem_univ _, fun h => h.2 rfl⟩⟩
      have hdiff : (Set.univ : Set FanoPt.{u}) \ (Set.univ \ H) = H := by ext x; simp
      rw [hdiff, flatHull_singleton]; intro hEq
      have h0 : (⟨0⟩ : FanoPt.{u}) ∈ ({⟨4⟩} : Set FanoPt.{u}) := hEq ▸ Set.mem_univ _
      revert h0; decide
    classical
    let toF : X → (Set.univ \ H : Set FanoPt.{u}) := fun x =>
      if x = o then ⟨⟨0⟩, Set.mem_univ _, by simp [H]⟩
      else if x = b then ⟨⟨1⟩, Set.mem_univ _, by simp [H]⟩
      else if x = c then ⟨⟨2⟩, Set.mem_univ _, by simp [H]⟩
      else if x = a then ⟨⟨3⟩, Set.mem_univ _, by simp [H]⟩
      else if x = d then ⟨⟨5⟩, Set.mem_univ _, by simp [H]⟩
      else ⟨⟨6⟩, Set.mem_univ _, by simp [H]⟩
    let invF : (Set.univ \ H : Set FanoPt.{u}) → X := fun p =>
      if p.1 = ⟨0⟩ then o
      else if p.1 = ⟨1⟩ then b
      else if p.1 = ⟨2⟩ then c
      else if p.1 = ⟨3⟩ then a
      else if p.1 = ⟨5⟩ then d
      else e
    have hleft : Function.LeftInverse invF toF := by
      intro x
      have hx : x ∈ ({o, a, b, c, d, e} : Set X) := huniv6 ▸ Set.mem_univ x
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [toF, invF, hoa.symm, hob.symm, hoc.symm, hdo, heo, hab, hac, hda, hea,
          hbc.symm, hdb, heb, hdc, hec, hed]
    have hright : Function.RightInverse invF toF := by
      rintro ⟨⟨p⟩, _, hpH⟩
      rcases p with ⟨_ | _ | _ | _ | _ | _ | _ | _, hv⟩
      · simp [toF, invF]
      · simp [toF, invF, hob.symm]
      · simp [toF, invF, hoc.symm, hbc.symm]
      · simp [toF, invF, hoa.symm, hab, hac]
      · exact absurd rfl hpH
      · simp [toF, invF, hdo, hdb, hdc, hda]
      · simp [toF, invF, heo, heb, hec, hea, hed]
      · omega
    have hinjF : Function.Injective (fun x : X => (toF x).1.down) := by
      intro x y hEq
      exact hleft x ▸ hleft y ▸ congrArg invF (Subtype.ext (ULift.ext hEq))
    have hmapL : ∀ x y z : X, L (toF x) (toF y) (toF z) ↔ L x y z := by
      intro x y z
      by_cases hxy : x = y
      · subst hxy; simp [refl_left]
      by_cases hyz : y = z
      · subst hyz; simp [refl_right]
      by_cases hxz : x = z
      · subst hxz
        constructor
        · intro h; exact absurd (hleft x ▸ hleft y ▸ congrArg invF (Liner.identity h)) hxy
        · intro h; exact absurd (Liner.identity h) hxy
      have hX_iff : L x y z ↔
          ({x, y, z} : Set X) = {o, b, c} ∨ ({x, y, z} : Set X) = {a, b, d} ∨
          ({x, y, z} : Set X) = {a, c, e} ∨ ({x, y, z} : Set X) = {o, d, e} := by
        constructor
        · intro hLxyz
          have hmem : y ∈ line x z := hLxyz
          have hnot2 : line x z ≠ {x, z} := fun h => by
            rcases h ▸ hmem with rfl | rfl
            · exact hxy rfl
            · exact hyz rfl
          have hnot2' : ∀ {u v : X}, line u v = {u, v} →
              (x = u ∧ z = v) ∨ (x = v ∧ z = u) → False := by
            rintro u v huv (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hnot2 huv
            · exact hnot2 (by rw [line_comm, huv, Set.pair_comm])
          have h3 : ∀ {p q r : X}, line p q = {p, q, r} →
              x ∈ ({p, q, r} : Set X) → z ∈ ({p, q, r} : Set X) →
              ({x, y, z} : Set X) = {p, q, r} := fun hpq hx3 hz3 => by
            have hEq := line_eq_triple hpq hx3 hz3 hxz
            exact triple_eq_of_mem hxy hyz hxz hx3 (hEq ▸ hmem) hz3
          have hx : x ∈ ({o, a, b, c, d, e} : Set X) := huniv6 ▸ Set.mem_univ x
          have hz : z ∈ ({o, a, b, c, d, e} : Set X) := huniv6 ▸ Set.mem_univ z
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hxz
          · exact False.elim (hnot2' hLoa (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inl (h3 hLob (Or.inl rfl) (Or.inr (Or.inl rfl)))
          · exact Or.inl (h3 hLob (Or.inl rfl) (Or.inr (Or.inr rfl)))
          · exact Or.inr (Or.inr (Or.inr (h3 hLod (Or.inl rfl) (Or.inr (Or.inl rfl)))))
          · exact Or.inr (Or.inr (Or.inr (h3 hLod (Or.inl rfl) (Or.inr (Or.inr rfl)))))
          · exact False.elim (hnot2' hLoa (Or.inr ⟨rfl, rfl⟩))
          · exact absurd rfl hxz
          · exact Or.inr (Or.inl (h3 hLab (Or.inl rfl) (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inl (h3 hLac (Or.inl rfl) (Or.inr (Or.inl rfl)))))
          · exact Or.inr (Or.inl (h3 hLab (Or.inl rfl) (Or.inr (Or.inr rfl))))
          · exact Or.inr (Or.inr (Or.inl (h3 hLac (Or.inl rfl) (Or.inr (Or.inr rfl)))))
          · exact Or.inl (h3 hLob (Or.inr (Or.inl rfl)) (Or.inl rfl))
          · exact Or.inr (Or.inl (h3 hLab (Or.inr (Or.inl rfl)) (Or.inl rfl)))
          · exact absurd rfl hxz
          · exact Or.inl (h3 hLob (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
          · exact Or.inr (Or.inl (h3 hLab (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))))
          · exact False.elim (hnot2' hLbe (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inl (h3 hLob (Or.inr (Or.inr rfl)) (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inl (h3 hLac (Or.inr (Or.inl rfl)) (Or.inl rfl))))
          · exact Or.inl (h3 hLob (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)))
          · exact absurd rfl hxz
          · exact False.elim (hnot2' hLcd (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inl (h3 hLac (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))))
          · exact Or.inr (Or.inr (Or.inr (h3 hLod (Or.inr (Or.inl rfl)) (Or.inl rfl))))
          · exact Or.inr (Or.inl (h3 hLab (Or.inr (Or.inr rfl)) (Or.inl rfl)))
          · exact Or.inr (Or.inl (h3 hLab (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))))
          · exact False.elim (hnot2' hLcd (Or.inr ⟨rfl, rfl⟩))
          · exact absurd rfl hxz
          · exact Or.inr (Or.inr (Or.inr (h3 hLod (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))))
          · exact Or.inr (Or.inr (Or.inr (h3 hLod (Or.inr (Or.inr rfl)) (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inl (h3 hLac (Or.inr (Or.inr rfl)) (Or.inl rfl))))
          · exact False.elim (hnot2' hLbe (Or.inr ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inl (h3 hLac (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)))))
          · exact Or.inr (Or.inr (Or.inr (h3 hLod (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)))))
          · exact absurd rfl hxz
        · rintro (hEq | hEq | hEq | hEq)
          · change y ∈ line x z
            rw [line_eq_triple hLob (hEq ▸ Or.inl rfl) (hEq ▸ Or.inr (Or.inr rfl)) hxz]
            exact hEq ▸ Or.inr (Or.inl rfl)
          · change y ∈ line x z
            rw [line_eq_triple hLab (hEq ▸ Or.inl rfl) (hEq ▸ Or.inr (Or.inr rfl)) hxz]
            exact hEq ▸ Or.inr (Or.inl rfl)
          · change y ∈ line x z
            rw [line_eq_triple hLac (hEq ▸ Or.inl rfl) (hEq ▸ Or.inr (Or.inr rfl)) hxz]
            exact hEq ▸ Or.inr (Or.inl rfl)
          · change y ∈ line x z
            rw [line_eq_triple hLod (hEq ▸ Or.inl rfl) (hEq ▸ Or.inr (Or.inr rfl)) hxz]
            exact hEq ▸ Or.inr (Or.inl rfl)
      rw [hX_iff]
      have hfxz : (toF x).1 ≠ (toF z).1 := fun h => hxz (hinjF (congrArg ULift.down h))
      have hfxy : (toF x).1.down ≠ (toF y).1.down := hinjF.ne hxy
      have hfyz : (toF y).1.down ≠ (toF z).1.down := hinjF.ne hyz
      have hfxz' : (toF x).1.down ≠ (toF z).1.down := hinjF.ne hxz
      have hF_iff : L (toF x) (toF y) (toF z) ↔
          (toF y).1.down = fanoThirdFin (toF x).1.down (toF z).1.down := by
        have hmem_iff : L (toF x) (toF y) (toF z) ↔
            (toF y).1 ∈ @line FanoPt.{u} fanoLiner (toF x).1 (toF z).1 := Iff.rfl
        rw [hmem_iff, fano_line_eq hfxz]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, fanoThird, ULift.ext_iff]
        exact ⟨fun h => (h.resolve_left hfxy.symm).resolve_left hfyz, fun h => Or.inr (Or.inr h)⟩
      rw [hF_iff, fano_distinct_collinear_six
        (fun h => (toF x).2.2 (ULift.ext h))
        (fun h => (toF y).2.2 (ULift.ext h))
        (fun h => (toF z).2.2 (ULift.ext h))
        hfxy hfyz hfxz']
      have h0 : (toF o).1.down = 0 := by simp [toF]
      have h1 : (toF b).1.down = 1 := by simp [toF, hob.symm]
      have h2 : (toF c).1.down = 2 := by simp [toF, hoc.symm, hbc.symm]
      have h3' : (toF a).1.down = 3 := by simp [toF, hoa.symm, hab, hac]
      have h5 : (toF d).1.down = 5 := by simp [toF, hdo, hdb, hdc, hda]
      have h6 : (toF e).1.down = 6 := by simp [toF, heo, heb, hec, hea, hed]
      rw [← h0, ← h1, ← h2, ← h3', ← h5, ← h6,
        image_triple_eq_iff hinjF x y z o b c, image_triple_eq_iff hinjF x y z a b d,
        image_triple_eq_iff hinjF x y z a c e, image_triple_eq_iff hinjF x y z o d e]
    let e' : LinerEquiv X (Set.univ \ H : Set FanoPt.{u}) :=
      { toFun := toF, invFun := invF, left_inv := hleft, right_inv := hright,
        map_L_iff := fun {x y z} => hmapL x y z }
    refine ⟨⟨FanoPt.{u}, fanoLiner, Set.univ \ H, ⟨e'⟩, hPC_H⟩, ?_,
      ⟨H, Or.inl hH1, fun _ => ⟨hH1, hmk6⟩, ⟨e'⟩⟩⟩
    rw [hmk6]

end SmallProclus

section ProclusPlaneNormal

variable {Y : Type u} [Liner Y]

/-- Corollary 8.1.13: Any projective completion `Y` of a (non-projective Proclus) plane `X`
is normal. (Follows directly from Proposition 8.1.8 since `rank X = 3 ≤ 3`.) -/
theorem isNormalCompletion_of_isProclus_plane {X : Set Y}
    (hPC : IsProjectiveCompletion X) (hPlane : IsPlaneLiner X) :
    IsNormalCompletion X :=
  isNormalCompletion_of_rank_le_three hPC hPlane.le

end ProclusPlaneNormal

end Liner
