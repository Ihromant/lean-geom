import LeanGeom.Liner.Automorphisms.Hypersymmetric

/-!
# Exercises on Special Automorphisms of Liners (Chapter 12)

Formalizes the standalone exercises from Chapter 12:
- `isPlayfair_of_isParaPlayfair_of_isRegular_of_exists_translation` (Ex 12.2.3):
  Every para-Playfair regular liner admitting a non-identity translation is Playfair.
- `exists_proaffine_regular_not_playfair_dilation` (Ex 12.1.7):
  A 5-point proaffine regular non-Playfair liner admitting a non-identity dilation.
-/

universe u

open scoped Cardinal

namespace Liner

section Exercise12_2_3

variable {X : Type u} [Liner X]

/-- Exercise 12.2.3: Every para-Playfair regular liner admitting a non-identity translation is
Playfair. -/
theorem isPlayfair_of_isParaPlayfair_of_isRegular_of_exists_translation
    (hPP : IsParaPlayfair X) (hReg : IsRegular X)
    (hT : ∃ T : LinerEquiv X X, IsTranslation T ∧ T ≠ 1) : IsPlayfair X := by
  obtain ⟨T, hTra, hTne1⟩ := hT
  have hProcl : IsProclus X := isProclus_of_isParaPlayfair hPP
  by_cases hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)
  · have h3rk : IsKRanked X 3 :=
      (isRanked_and_hasExchange_of_isProregular
        (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1.isKRanked 3
    refine (playfair_bolyai_tfae.out 3 1).mp (And.intro hProcl fun L hL => ?_)
    rw [isBolyaiLine_iff_exists_disjoint_coplanar_of_isRegular hPP hReg hrk hL]
    by_cases hTL : T '' L = L
    · have hL_ne : L ≠ Set.univ := by
        intro heq
        have h2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
        rw [heq] at h2; rw [h2] at hrk; exact absurd hrk (by norm_num)
      obtain ⟨x, hxL⟩ : ∃ x : X, x ∉ L := by
        by_contra h; push Not at h; exact hL_ne (Set.eq_univ_iff_forall.mpr h)
      obtain ⟨a, haL, _, _, _⟩ := hL.exists_two_ne
      have hTa_ne : T a ≠ a := hTra.apply_ne_self hTne1 a
      have hTaL : T a ∈ L := hTL ▸ ⟨a, haL, rfl⟩
      have hL_eq : line a (T a) = L := hL.line_eq haL hTaL hTa_ne.symm
      have hTx_ne : T x ≠ x := hTra.apply_ne_self hTne1 x
      have hpar : IsParallel L (line x (T x)) := by
        rw [← hL_eq]
        exact ((isTranslation_iff_isParacentral_and_fixSet h3rk T).mp hTra).1
          _ ⟨a, hTa_ne, rfl⟩ _ ⟨x, hTx_ne, rfl⟩
      have hMx : IsLine (line x (T x)) := ⟨x, T x, hTx_ne.symm, rfl⟩
      have hiff := (isParallel_lines_iff h3rk hL hMx).mp hpar
      exact ⟨line x (T x), hMx,
        hiff.2.resolve_left (fun heq => hxL (heq ▸ pair_subset_line x (T x) (Or.inl rfl))),
        ⟨hL, hMx, hiff.1⟩⟩
    · have hTL_line : IsLine (T '' L) := (T.isLine_image_iff L).mpr hL
      have hpar : IsParallel L (T '' L) := isParallel_symm (hTra.1 L hL)
      have hiff := (isParallel_lines_iff h3rk hL hTL_line).mp hpar
      exact ⟨T '' L, hTL_line, hiff.2.resolve_left (Ne.symm hTL), ⟨hL, hTL_line, hiff.1⟩⟩
  · refine (playfair_bolyai_tfae.out 2 1).mp (And.intro hProcl fun P _ hP _ _ _ _ => ?_)
    exact absurd (hP.2 ▸ rank_mono (Set.subset_univ P)) hrk

end Exercise12_2_3

section Exercise12_1_7

private abbrev TenPt := Option (Fin 3 × Fin 3)

private def vertLine (x : Fin 3) : Set TenPt :=
  insert none {p | ∃ y : Fin 3, p = some (x, y)}

private def slopeLine (m b : Fin 3) : Set TenPt :=
  {p | ∃ x : Fin 3, p = some (x, m * x + b)}

private def tenLines : Set (Set TenPt) :=
  Set.range vertLine ∪ Set.range (Function.uncurry slopeLine)

private theorem tenLines_hL1 :
    ∀ a b : TenPt, a ≠ b → ∃! S : Set TenPt, S ∈ tenLines ∧ a ∈ S ∧ b ∈ S := by
  have hfin3 : ∀ x₁ x₂ y₁ y₂ : Fin 3, x₁ ≠ x₂ →
      ∃! mb : Fin 3 × Fin 3, mb.1 * x₁ + mb.2 = y₁ ∧ mb.1 * x₂ + mb.2 = y₂ := by
    dsimp only [ExistsUnique]; decide
  intro a b hab
  rcases a with _ | ⟨x₁, y₁⟩ <;> rcases b with _ | ⟨x₂, y₂⟩
  · exact absurd rfl hab
  · refine ⟨vertLine x₂, ⟨Or.inl ⟨x₂, rfl⟩, Or.inl rfl, Or.inr ⟨y₂, rfl⟩⟩, ?_⟩
    rintro S ⟨(⟨x, rfl⟩ | ⟨⟨m, b⟩, rfl⟩), h1, h2⟩
    · rcases h2 with h2 | ⟨y, hy⟩
      · exact absurd h2 (by simp)
      · cases hy; rfl
    · rcases h1 with ⟨x, hx⟩; exact absurd hx (by simp)
  · refine ⟨vertLine x₁, ⟨Or.inl ⟨x₁, rfl⟩, Or.inr ⟨y₁, rfl⟩, Or.inl rfl⟩, ?_⟩
    rintro S ⟨(⟨x, rfl⟩ | ⟨⟨m, b⟩, rfl⟩), h1, h2⟩
    · rcases h1 with h1 | ⟨y, hy⟩
      · exact absurd h1 (by simp)
      · cases hy; rfl
    · rcases h2 with ⟨x, hx⟩; exact absurd hx (by simp)
  · by_cases hx : x₁ = x₂
    · subst hx
      refine ⟨vertLine x₁, ⟨Or.inl ⟨x₁, rfl⟩, Or.inr ⟨y₁, rfl⟩, Or.inr ⟨y₂, rfl⟩⟩, ?_⟩
      rintro S ⟨(⟨x, rfl⟩ | ⟨⟨m, b⟩, rfl⟩), h1, h2⟩
      · rcases h1 with h1 | ⟨y, hy⟩
        · exact absurd h1 (by simp)
        · cases hy; rfl
      · rcases h1 with ⟨x', hx'⟩; rcases h2 with ⟨x'', hx''⟩
        cases hx'; cases hx''; exact absurd rfl hab
    · obtain ⟨⟨m, b⟩, ⟨hm1, hm2⟩, huniq⟩ := hfin3 x₁ x₂ y₁ y₂ hx
      refine ⟨slopeLine m b, ⟨Or.inr ⟨(m, b), rfl⟩, ⟨x₁, by rw [hm1]⟩, ⟨x₂, by rw [hm2]⟩⟩, ?_⟩
      rintro S ⟨(⟨x, rfl⟩ | ⟨⟨m', b'⟩, rfl⟩), h1, h2⟩
      · rcases h1 with h1 | ⟨_, hy1⟩
        · exact absurd h1 (by simp)
        · rcases h2 with h2 | ⟨_, hy2⟩
          · exact absurd h2 (by simp)
          · cases hy1; cases hy2; exact absurd rfl hx
      · rcases h1 with ⟨x', hx'⟩; rcases h2 with ⟨x'', hx''⟩
        cases hx'; cases hx''
        have heq := huniq (m', b') ⟨rfl, rfl⟩
        cases heq; rfl

private theorem tenLines_hL2 :
    ∀ S : Set TenPt, S ∈ tenLines → ∃ a b : TenPt, a ≠ b ∧ a ∈ S ∧ b ∈ S := by
  rintro S (⟨x, rfl⟩ | ⟨⟨m, b⟩, rfl⟩)
  · exact ⟨none, some (x, 0), by simp, Or.inl rfl, Or.inr ⟨0, rfl⟩⟩
  · exact ⟨some (0, m * 0 + b), some (1, m * 1 + b),
      fun h => absurd (Prod.mk.inj (Option.some.inj h)).1 (by decide), ⟨0, rfl⟩, ⟨1, rfl⟩⟩

private instance tenLiner : Liner TenPt :=
  ofLineFamily tenLines tenLines_hL1 tenLines_hL2

private theorem tenLiner_isLine_iff (S : Set TenPt) :
    @IsLine TenPt tenLiner S ↔ S ∈ tenLines :=
  ofLineFamily_isLine_iff tenLines tenLines_hL1 tenLines_hL2 S

private theorem tenLiner_isLong_three : @IsLong TenPt tenLiner 3 := by
  let := tenLiner
  intro S hS
  rw [tenLiner_isLine_iff] at hS
  rcases hS with ⟨x, rfl⟩ | ⟨⟨m, b⟩, rfl⟩
  · have hsub : ({none, some (x, 0), some (x, 1)} : Set TenPt) ⊆ vertLine x := by
      rintro p (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inr ⟨1, rfl⟩
    have h3 : #({none, some (x, 0), some (x, 1)} : Set TenPt) = 3 :=
      mk_triple_eq_three (by simp) (by simp)
        (fun h => absurd (Prod.mk.inj (Option.some.inj h)).2 (by decide))
    exact h3 ▸ Cardinal.mk_le_mk_of_subset hsub
  · have hsub : ({some (0, m * 0 + b), some (1, m * 1 + b), some (2, m * 2 + b)} : Set TenPt) ⊆
        slopeLine m b := by
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    have h3 : #({some (0, m * 0 + b), some (1, m * 1 + b), some (2, m * 2 + b)} : Set TenPt) = 3 :=
      mk_triple_eq_three
        (fun h => absurd (Prod.mk.inj (Option.some.inj h)).1 (by decide))
        (fun h => absurd (Prod.mk.inj (Option.some.inj h)).1 (by decide))
        (fun h => absurd (Prod.mk.inj (Option.some.inj h)).1 (by decide))
    exact h3 ▸ Cardinal.mk_le_mk_of_subset hsub

private theorem tenLiner_isProclus : @IsProclus TenPt tenLiner := by
  let := tenLiner
  have hmeet : ∀ m₁ b₁ m₂ b₂ : Fin 3, m₁ ≠ m₂ → ∃ x : Fin 3, m₁ * x + b₁ = m₂ * x + b₂ := by
    decide
  intro P L _ hL _ p _ M₁ hM₁ M₂ hM₂
  have hM₁L : M₁ ∩ L = ∅ := parallelLines.inter_eq_empty hM₁
  have hM₂L : M₂ ∩ L = ∅ := parallelLines.inter_eq_empty hM₂
  rw [tenLiner_isLine_iff] at hL
  have hM₁_mem : M₁ ∈ tenLines := (tenLiner_isLine_iff M₁).mp hM₁.1
  have hM₂_mem : M₂ ∈ tenLines := (tenLiner_isLine_iff M₂).mp hM₂.1
  rcases hL with ⟨x, rfl⟩ | ⟨⟨m, b⟩, rfl⟩
  · exfalso
    rcases hM₁_mem with ⟨x', rfl⟩ | ⟨⟨m', b'⟩, rfl⟩
    · exact not_mem_of_inter_eq_empty hM₁L (Or.inl rfl) (Or.inl rfl)
    · exact not_mem_of_inter_eq_empty hM₁L ⟨x, rfl⟩ (Or.inr ⟨m' * x + b', rfl⟩)
  · rcases hM₁_mem with ⟨x₁, rfl⟩ | ⟨⟨m₁, b₁⟩, rfl⟩
    · exact absurd (not_mem_of_inter_eq_empty hM₁L (Or.inr ⟨m * x₁ + b, rfl⟩) ⟨x₁, rfl⟩)
        (fun h => h)
    · rcases hM₂_mem with ⟨x₂, rfl⟩ | ⟨⟨m₂, b₂⟩, rfl⟩
      · exact absurd (not_mem_of_inter_eq_empty hM₂L (Or.inr ⟨m * x₂ + b, rfl⟩) ⟨x₂, rfl⟩)
          (fun h => h)
      · have hm₁ : m₁ = m := by
          by_contra hne
          obtain ⟨x, hx⟩ := hmeet m₁ b₁ m b hne
          exact not_mem_of_inter_eq_empty hM₁L ⟨x, rfl⟩ ⟨x, by rw [hx]⟩
        have hm₂ : m₂ = m := by
          by_contra hne
          obtain ⟨x, hx⟩ := hmeet m₂ b₂ m b hne
          exact not_mem_of_inter_eq_empty hM₂L ⟨x, rfl⟩ ⟨x, by rw [hx]⟩
        subst m₁; subst m₂
        rcases hM₁.2.1 with ⟨x₁, hx₁⟩
        rcases hM₂.2.1 with ⟨x₂, hx₂⟩
        have h12 : some (x₁, m * x₁ + b₁) = some (x₂, m * x₂ + b₂) := hx₁.symm.trans hx₂
        have hx_eq : x₁ = x₂ := congrArg Prod.fst (Option.some.inj h12)
        have hy_eq : m * x₁ + b₁ = m * x₂ + b₂ := congrArg Prod.snd (Option.some.inj h12)
        subst hx_eq
        have hb_eq : b₁ = b₂ := add_left_cancel hy_eq
        subst hb_eq; rfl

private theorem tenLiner_rank_univ : @rank TenPt tenLiner Set.univ = 3 := by
  let := tenLiner
  have hV0 : IsLine (vertLine 0) := (tenLiner_isLine_iff _).mpr (Or.inl ⟨0, rfl⟩)
  have h10 : (some (1, 0) : TenPt) ∉ vertLine 0 := by
    rintro (h | ⟨y, hy⟩)
    · exact absurd h (by simp)
    · exact absurd (Prod.mk.inj (Option.some.inj hy)).1 (by decide)
  have hP := isPlane_flatHull_insert hV0 h10
  have huniv : flatHull (insert (some (1, 0) : TenPt) (vertLine 0)) = Set.univ := by
    ext p; simp only [Set.mem_univ, iff_true]
    set F := flatHull (insert (some (1, 0) : TenPt) (vertLine 0))
    have hF : IsFlat F := isFlat_flatHull _
    have hnone : (none : TenPt) ∈ F := subset_flatHull _ (Or.inr (Or.inl rfl))
    have h10F : (some (1, 0) : TenPt) ∈ F := subset_flatHull _ (Or.inl rfl)
    have h0y : ∀ y : Fin 3, (some (0, y) : TenPt) ∈ F := fun y =>
      subset_flatHull _ (Or.inr (Or.inr ⟨y, rfl⟩))
    have h1y : ∀ y : Fin 3, (some (1, y) : TenPt) ∈ F := fun y => by
      have hline : line (none : TenPt) (some (1, 0)) = vertLine 1 :=
        ofLineFamily_line_eq tenLines tenLines_hL1 tenLines_hL2 (Or.inl ⟨1, rfl⟩)
          (Or.inl rfl) (Or.inr ⟨0, rfl⟩) (by simp)
      exact hF _ hnone _ h10F (hline ▸ Or.inr ⟨y, rfl⟩)
    rcases p with _ | ⟨x, y⟩
    · exact hnone
    · fin_cases x
      · exact h0y y
      · exact h1y y
      · have hline : line (some (0, y) : TenPt) (some (1, y)) = slopeLine 0 y :=
          ofLineFamily_line_eq tenLines tenLines_hL1 tenLines_hL2 (Or.inr ⟨(0, y), rfl⟩)
            ⟨0, by simp⟩ ⟨1, by simp⟩
            (fun h => absurd (Prod.mk.inj (Option.some.inj h)).1 (by decide))
        exact hF _ (h0y y) _ (h1y y) (hline ▸ ⟨2, by simp⟩)
  rw [← huniv]; exact hP.2

private def tenDilationFun (p : TenPt) : TenPt :=
  match p with
  | none => none
  | some (x, y) => some (x, y + 1)

private def tenDilationInv (p : TenPt) : TenPt :=
  match p with
  | none => none
  | some (x, y) => some (x, y - 1)

private def tenDilationEquiv : @LinerEquiv TenPt TenPt tenLiner tenLiner := by
  letI := tenLiner
  let e : TenPt ≃ TenPt :=
    { toFun := tenDilationFun
      invFun := tenDilationInv
      left_inv := fun p => by rcases p with _ | ⟨x, y⟩ <;> simp [tenDilationFun, tenDilationInv]
      right_inv := fun p => by rcases p with _ | ⟨x, y⟩ <;> simp [tenDilationFun, tenDilationInv] }
  have himg : ∀ S : Set TenPt, IsLine S → IsLine (e '' S) := by
    intro S hS
    rw [tenLiner_isLine_iff] at hS ⊢
    rcases hS with ⟨x, rfl⟩ | ⟨⟨m, b⟩, rfl⟩
    · left; refine ⟨x, ?_⟩
      ext p; constructor
      · rintro (rfl | ⟨y, rfl⟩)
        · exact ⟨none, Or.inl rfl, rfl⟩
        · exact ⟨some (x, y - 1), Or.inr ⟨y - 1, rfl⟩, by simp [e, tenDilationFun]⟩
      · rintro ⟨q, hq, rfl⟩
        rcases hq with rfl | ⟨y, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨y + 1, rfl⟩
    · right; refine ⟨(m, b + 1), ?_⟩
      ext p; constructor
      · rintro ⟨x, rfl⟩
        exact ⟨some (x, m * x + b), ⟨x, rfl⟩, by simp [e, tenDilationFun, add_assoc]⟩
      · rintro ⟨q, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, by simp [e, tenDilationFun, add_assoc]⟩
  have hiff : ∀ x y z : TenPt, L (e x) (e y) (e z) ↔ L x y z :=
    ((isFlatFun_tfae_of_bijective e.bijective).out 3 2).mp himg
  exact ⟨e, fun {x y z} => hiff x y z⟩

/-- Exercise 12.1.7: There exists a proaffine regular liner `X` which is not Playfair, yet
admits a non-identity dilation. -/
theorem exists_proaffine_regular_not_playfair_dilation :
    ∃ (X : Type) (_ : Liner X),
      IsProaffine X ∧ IsRegular X ∧ ¬ IsPlayfair X ∧
      ∃ D : LinerEquiv X X, IsDilation D ∧ D ≠ 1 := by
  let := tenLiner
  have hProcl : IsProclus TenPt := tenLiner_isProclus
  have h3 : IsLong TenPt 3 := tenLiner_isLong_three
  have h3proreg : IsKProregular TenPt 3 := isKProregular_three_of_isProclus hProcl
  have h3reg : IsKRegular TenPt 3 :=
    (isKRegular_iff_isKProregular_of_isLong_three h3 3).mpr h3proreg
  have h3rk : IsKRanked TenPt 3 := (isKRanked_and_hasKExchange_of_isKProregular h3proreg).1
  refine ⟨TenPt, tenLiner, isProaffine_of_isProclus hProcl, ?_, ?_, tenDilationEquiv, ?_, ?_⟩
  · -- Regular
    rw [isRegular_iff_isKRegular_rank_univ, tenLiner_rank_univ]
    exact h3reg
  · -- Not Playfair: `vertLine 0` has no parallel through `some (1, 0)`
    intro hPlay
    have hV0 : IsLine (vertLine 0) := (tenLiner_isLine_iff _).mpr (Or.inl ⟨0, rfl⟩)
    have h10 : (some (1, 0) : TenPt) ∉ vertLine 0 := by
      rintro (h | ⟨y, hy⟩)
      · exact absurd h (by simp)
      · exact absurd (Prod.mk.inj (Option.some.inj hy)).1 (by decide)
    obtain ⟨M, ⟨hM, _, hpar⟩, _⟩ := existsUnique_parallel_line_of_isPlayfair hPlay hV0 h10
    have hdisj : M ∩ vertLine 0 = ∅ :=
      ((isParallel_lines_iff h3rk hM hV0).mp hpar).2.resolve_left (fun heq => h10 (heq ▸ ‹_›))
    rw [tenLiner_isLine_iff] at hM
    rcases hM with ⟨x, rfl⟩ | ⟨⟨m, b⟩, rfl⟩
    · exact not_mem_of_inter_eq_empty hdisj (Or.inl rfl) (Or.inl rfl)
    · exact not_mem_of_inter_eq_empty hdisj ⟨0, rfl⟩ (Or.inr ⟨m * 0 + b, rfl⟩)
  · -- IsDilation
    intro S hS
    have hS' : IsLine (tenDilationEquiv '' S) := (tenDilationEquiv.isLine_image_iff S).mpr hS
    refine (isParallel_lines_iff h3rk hS' hS).mpr
      ⟨(rank_mono (Set.subset_univ _)).trans (le_of_eq tenLiner_rank_univ), ?_⟩
    rw [tenLiner_isLine_iff] at hS
    rcases hS with ⟨x, rfl⟩ | ⟨⟨m, b⟩, rfl⟩
    · left
      ext p; constructor
      · rintro ⟨q, (rfl | ⟨y, rfl⟩), rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨y + 1, rfl⟩
      · rintro (rfl | ⟨y, rfl⟩)
        · exact ⟨none, Or.inl rfl, rfl⟩
        · exact ⟨some (x, y - 1), Or.inr ⟨y - 1, rfl⟩, by simp [tenDilationEquiv, tenDilationFun]⟩
    · right
      ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨q, ⟨x₁, rfl⟩, rfl⟩ ⟨x₂, hx₂⟩
      have hx : x₁ = x₂ := congrArg Prod.fst (Option.some.inj hx₂)
      have hy : m * x₁ + b + 1 = m * x₂ + b := congrArg Prod.snd (Option.some.inj hx₂)
      subst hx
      have : (1 : Fin 3) = 0 := add_left_cancel (a := m * x₁ + b) (by rwa [add_zero])
      exact absurd this (by decide)
  · -- D ≠ 1
    intro h
    have : tenDilationEquiv (some (0, 0)) = some (0, 0) := by rw [h]; rfl
    exact absurd this (by decide)

end Exercise12_1_7

end Liner
