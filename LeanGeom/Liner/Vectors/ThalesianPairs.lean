import LeanGeom.Liner.Vectors.TranslationEquiv

/-!
# Thalesian Pairs in Affine Spaces (Chapter 14, §14.2)

Formalization of §14.2 of *Liner Geometry*:
- Corollary 14.2.1 (`exists_traEquiv`, `existsUnique_traEquiv_of_isThalesian`).
- Definition 14.2.2 (`IsThalesianPair`).
- Example 14.2.3 (`isThalesianPair_self`).
- Corollary 14.2.4 (`isThalesian_iff_forall_isThalesianPair`).
- Exercise 14.2.5 (`IsThalesianPair.of_traEquiv`).
- Proposition 14.2.6 (`IsThalesianPair.swap`).
Formalization of Theorem 14.2.7 of *Liner Geometry*:
A pair `(a, a')` in an affine space `X` is Thalesian iff
for all `b, b', c, c' : X`,
`IsParallel (line a b) (line a' b') → IsParallel (line b c) (line b' c') →`
`line a a' ∩ line b b' = ∅ → line b b' ∩ line c c' = ∅ → IsParallel (line a c) (line a' c')`.
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- Helper: every element of `InLineTraMonoid` is either `idRel Set.univ` or a
parallel translation. -/
private lemma inLineTraMonoid_eq_id_or_isParallelTranslation {F : Set (X × X)}
    (hF : InLineTraMonoid F) : F = idRel Set.univ ∨ IsParallelTranslation F := by
  induction hF with
  | id => exact Or.inl rfl
  | of_lineShift hS => exact Or.inr (IsParallelTranslation.of_shift hS.isParallelShift)
  | comp _ _ ihF ihG =>
    rcases ihF with rfl | hPF
    · rw [relComp_idRel_univ_left]; exact ihG
    · rcases ihG with rfl | hPG
      · rw [relComp_idRel_univ_right]; exact Or.inr hPF
      · exact Or.inr (IsParallelTranslation.comp hPF hPG)

/-- Helper: the domain and range of a line translation are parallel. -/
lemma IsLineTranslation.isParallel_dom_rng (hAffSp : IsAffineSpace X) {T : Set (X × X)}
    (hT : IsLineTranslation T) : IsParallel (Prod.fst '' T) (Prod.snd '' T) := by
  rcases inLineTraMonoid_eq_id_or_isParallelTranslation hT.2.2.2 with rfl | hPT
  · have h1 : Prod.fst '' idRel (Set.univ : Set X) = Set.univ := by
      ext x; exact ⟨fun _ => trivial, fun _ => ⟨(x, x), ⟨trivial, rfl⟩, rfl⟩⟩
    have h2 : Prod.snd '' idRel (Set.univ : Set X) = Set.univ := by
      ext x; exact ⟨fun _ => trivial, fun _ => ⟨(x, x), ⟨trivial, rfl⟩, rfl⟩⟩
    rw [h1, h2]; exact isParallel_refl Set.univ
  · exact hPT.isParallel_dom_rng hAffSp

/-- Helper: if `(a, u)` and `(b, v)` are in a disjoint line shift, then `line a u ∥ line b v`. -/
private lemma isLineShift_isParallel_steps {S : Set (X × X)} (hS : IsLineShift S)
    (hdisj : (Prod.fst '' S) ∩ (Prod.snd '' S) = ∅) {a b u v : X}
    (hau : (a, u) ∈ S) (hbv : (b, v) ∈ S) : IsParallel (line a u) (line b v) := by
  obtain ⟨d, hd⟩ := hS.1.1
  have ha_dom : a ∈ Prod.fst '' S := ⟨(a, u), hau, rfl⟩
  have hb_dom : b ∈ Prod.fst '' S := ⟨(b, v), hbv, rfl⟩
  have hu_rng : u ∈ Prod.snd '' S := ⟨(a, u), hau, rfl⟩
  have hv_rng : v ∈ Prod.snd '' S := ⟨(b, v), hbv, rfl⟩
  have hau_ne : a ≠ u := fun h => not_mem_of_inter_eq_empty hdisj ha_dom (h ▸ hu_rng)
  have hbv_ne : b ≠ v := fun h => not_mem_of_inter_eq_empty hdisj hb_dom (h ▸ hv_rng)
  rw [hd.2] at hau hbv
  have h1 : line a u = dirLine a d :=
    (dirLine_isLine a d).line_eq (mem_dirLine a d) (hau.2.2 ▸ mem_dirLine u d) hau_ne
  have h2 : line b v = dirLine b d :=
    (dirLine_isLine b d).line_eq (mem_dirLine b d) (hbv.2.2 ▸ mem_dirLine v d) hbv_ne
  rw [h1, h2]
  exact dirLine_isParallel a b d

/-! ### Corollary 14.2.1 -/

/-- Corollary 14.2.1 (existence): For every pair `xy` in an affine space `X` and every point `a`,
there exists `b : X` such that `ab # xy`. -/
theorem exists_traEquiv (hAffSp : IsAffineSpace X) (x y a : X) :
    ∃ b : X, TraEquiv a b x y := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨a, TraEquiv.diag hAffSp a x⟩
  · have hL : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
    have hL' : ∃ L' : Set X, IsLine L' ∧ a ∈ L' ∧ IsParallel (line x y) L' := by
      by_cases haL : a ∈ line x y
      · exact ⟨line x y, hL, haL, isParallel_refl (line x y)⟩
      · obtain ⟨L', ⟨hL', haL', hpar⟩, _⟩ :=
          existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hL haL
        exact ⟨L', hL', haL', isParallel_symm hpar⟩
    obtain ⟨L', hL', haL', hpar⟩ := hL'
    obtain ⟨S₁, S₂, _, _, hT, hdom, _, hxa⟩ :=
      exists_lineTranslation_two_shifts hAffSp hL hL' hpar (refl_left x y) haL'
    have hy_dom : y ∈ Prod.fst '' relComp S₂ S₁ := by rw [hdom]; exact refl_right x y
    obtain ⟨⟨y', b⟩, hy'b, hy'eq⟩ := hy_dom
    have hy' : y' = y := hy'eq
    subst hy'
    exact ⟨b, (TraEquiv.symm hAffSp ⟨relComp S₂ S₁, hT, hxa, hy'b⟩)⟩

/-- Corollary 14.2.1 (uniqueness in Thalesian affine spaces): In a Thalesian affine space `X`,
for every pair `xy` and point `a`, there exists a unique `b : X` such that `ab # xy`. -/
theorem existsUnique_traEquiv_of_isThalesian (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    (x y a : X) : ∃! b : X, TraEquiv a b x y := by
  obtain ⟨b, hb⟩ := exists_traEquiv hAffSp x y a
  refine ⟨b, hb, fun b' hb' => ?_⟩
  by_cases hxy : x = y
  · have hab : a = b := (hb.symm hAffSp).eq_of_eq hxy
    have hab' : a = b' := (hb'.symm hAffSp).eq_of_eq hxy
    exact hab'.symm.trans hab
  · have hL : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
    obtain ⟨T, hT, hxa, hyb⟩ := hb.symm hAffSp
    obtain ⟨T', hT', hxa', hyb'⟩ := hb'.symm hAffSp
    have hdom : Prod.fst '' T = line x y :=
      (hT.2.1.line_eq ⟨(x, a), hxa, rfl⟩ ⟨(y, b), hyb, rfl⟩ hxy).symm
    have hdom' : Prod.fst '' T' = line x y :=
      (hT'.2.1.line_eq ⟨(x, a), hxa', rfl⟩ ⟨(y, b'), hyb', rfl⟩ hxy).symm
    obtain ⟨_, _, huniq⟩ :=
      (isThalesian_iff_existsUnique_lineTranslation hAffSp).mp hTh
        (line x y) hL x (refl_left x y) a
    have hTT' : T' = T :=
      (huniq T' ⟨hT', hdom', hxa'⟩).trans (huniq T ⟨hT, hdom, hxa⟩).symm
    rw [hTT'] at hyb'
    exact hT.1.1 y b' b hyb' hyb

/-! ### Definition 14.2.2, Example 14.2.3, Corollary 14.2.4, Exercise 14.2.5 -/

/-- Definition 14.2.2: A pair `(x, y)` in an affine space `X` is Thalesian if for every
point `a : X` there exists a unique `b : X` such that `ab # xy`. -/
def IsThalesianPair (x y : X) : Prop :=
  ∀ a : X, ∃! b : X, TraEquiv a b x y

/-- Example 14.2.3: For every point `x : X`, the diagonal pair `(x, x)` is Thalesian. -/
theorem isThalesianPair_self (hAffSp : IsAffineSpace X) (x : X) : IsThalesianPair x x :=
  fun a => ⟨a, TraEquiv.diag hAffSp a x, fun _ hb => ((hb.symm hAffSp).eq_of_eq rfl).symm⟩

/-- Corollary 14.2.4: An affine space `X` is Thalesian iff every pair `(x, y)` is Thalesian. -/
theorem isThalesian_iff_forall_isThalesianPair (hAffSp : IsAffineSpace X) :
    IsThalesian X ↔ ∀ x y : X, IsThalesianPair x y := by
  constructor
  · intro hTh x y a
    exact existsUnique_traEquiv_of_isThalesian hAffSp hTh x y a
  · intro hall
    rw [isThalesian_iff_existsUnique_lineTranslation hAffSp]
    intro L hL x hxL x'
    have hL' : ∃ L' : Set X, IsLine L' ∧ x' ∈ L' ∧ IsParallel L L' := by
      by_cases hx'L : x' ∈ L
      · exact ⟨L, hL, hx'L, isParallel_refl L⟩
      · obtain ⟨L', ⟨hL', hx'L', hpar⟩, _⟩ :=
          existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hL hx'L
        exact ⟨L', hL', hx'L', isParallel_symm hpar⟩
    obtain ⟨L', hL', hx'L', hpar⟩ := hL'
    obtain ⟨S₁, S₂, _, _, hT₀, hdom₀, _, hxx'₀⟩ :=
      exists_lineTranslation_two_shifts hAffSp hL hL' hpar hxL hx'L'
    refine ⟨relComp S₂ S₁, ⟨hT₀, hdom₀, hxx'₀⟩, fun T ⟨hT, hdom, hxx'⟩ => ?_⟩
    ext ⟨u, v⟩
    constructor
    · intro huv
      have huL : u ∈ L := hdom ▸ ⟨(u, v), huv, rfl⟩
      have hu_dom₀ : u ∈ Prod.fst '' relComp S₂ S₁ := hdom₀ ▸ huL
      obtain ⟨⟨u', v₀⟩, huv₀, hu'eq⟩ := hu_dom₀
      have hu' : u' = u := hu'eq
      subst hu'
      have heq1 : TraEquiv x' v x u' := TraEquiv.symm hAffSp ⟨T, hT, hxx', huv⟩
      have heq2 : TraEquiv x' v₀ x u' := TraEquiv.symm hAffSp ⟨relComp S₂ S₁, hT₀, hxx'₀, huv₀⟩
      have hvv₀ : v = v₀ := by
        obtain ⟨w, _, huniq⟩ := hall x u' x'
        exact (huniq v heq1).trans (huniq v₀ heq2).symm
      rw [hvv₀]
      exact huv₀
    · intro huv₀
      have huL : u ∈ L := hdom₀ ▸ ⟨(u, v), huv₀, rfl⟩
      have hu_dom : u ∈ Prod.fst '' T := hdom ▸ huL
      obtain ⟨⟨u', v₁⟩, huv₁, hu'eq⟩ := hu_dom
      have hu' : u' = u := hu'eq
      subst hu'
      have heq1 : TraEquiv x' v₁ x u' := TraEquiv.symm hAffSp ⟨T, hT, hxx', huv₁⟩
      have heq2 : TraEquiv x' v x u' := TraEquiv.symm hAffSp ⟨relComp S₂ S₁, hT₀, hxx'₀, huv₀⟩
      have hvv₁ : v = v₁ := by
        obtain ⟨w, _, huniq⟩ := hall x u' x'
        exact (huniq v heq2).trans (huniq v₁ heq1).symm
      rw [hvv₁]
      exact huv₁

/-- Exercise 14.2.5: Being a Thalesian pair is invariant under translation equivalence. -/
theorem IsThalesianPair.of_traEquiv (hAffSp : IsAffineSpace X) {a b x y : X}
    (heq : TraEquiv a b x y) (h : IsThalesianPair a b) : IsThalesianPair x y := by
  intro p
  obtain ⟨q, hq, huniq⟩ := h p
  exact ⟨q, hq.trans hAffSp heq, fun q' hq' => huniq q' (hq'.trans hAffSp (heq.symm hAffSp))⟩

/-- Helper: to show `(x, y)` is Thalesian, it suffices to check uniqueness at `a = x`. -/
lemma IsThalesianPair.of_unique_at_left (hAffSp : IsAffineSpace X) {x y : X}
    (huniq : ∀ y' : X, TraEquiv x y' x y → y' = y) : IsThalesianPair x y := by
  intro a
  obtain ⟨b, hb⟩ := exists_traEquiv hAffSp x y a
  refine ⟨b, hb, fun b' hb' => ?_⟩
  by_cases hxy : x = y
  · have hab : a = b := (hb.symm hAffSp).eq_of_eq hxy
    have hab' : a = b' := (hb'.symm hAffSp).eq_of_eq hxy
    exact hab'.symm.trans hab
  · have hab : a ≠ b := fun h => hxy (hb.eq_of_eq h)
    have hab' : a ≠ b' := fun h => hxy (hb'.eq_of_eq h)
    obtain ⟨T, hT, hax, hby⟩ := hb
    obtain ⟨T', hT', hax', hb'y⟩ := hb'
    have hdomT : Prod.fst '' T = line a b :=
      (hT.2.1.line_eq ⟨(a, x), hax, rfl⟩ ⟨(b, y), hby, rfl⟩ hab).symm
    have hrngT : Prod.snd '' T = line x y :=
      (hT.2.2.1.line_eq ⟨(a, x), hax, rfl⟩ ⟨(b, y), hby, rfl⟩ hxy).symm
    have hdomT' : Prod.fst '' T' = line a b' :=
      (hT'.2.1.line_eq ⟨(a, x), hax', rfl⟩ ⟨(b', y), hb'y, rfl⟩ hab').symm
    have hrngT' : Prod.snd '' T' = line x y :=
      (hT'.2.2.1.line_eq ⟨(a, x), hax', rfl⟩ ⟨(b', y), hb'y, rfl⟩ hxy).symm
    have hpar1 : IsParallel (line a b) (line x y) := by
      rw [← hdomT, ← hrngT]; exact hT.isParallel_dom_rng hAffSp
    have hpar2 : IsParallel (line a b') (line x y) := by
      rw [← hdomT', ← hrngT']; exact hT'.isParallel_dom_rng hAffSp
    have hpar_ab : IsParallel (line a b) (line a b') :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        ⟨a, b, hab, rfl⟩ ⟨x, y, hxy, rfl⟩ ⟨a, b', hab', rfl⟩ hpar1 (isParallel_symm hpar2)
    have hline_eq : line a b = line a b' :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line a b')
        ⟨a, refl_left a b, refl_left a b'⟩).mp hpar_ab
    have hb'_dom : b' ∈ Prod.fst '' T := by
      rw [hdomT, hline_eq]; exact refl_right a b'
    obtain ⟨⟨b'', y'⟩, hb''y', hb''eq⟩ := hb'_dom
    have hb'' : b'' = b' := hb''eq
    subst hb''
    have htr : TraEquiv x y' x y :=
      (TraEquiv.symm hAffSp ⟨T, hT, hax, hb''y'⟩).trans hAffSp ⟨T', hT', hax', hb'y⟩
    have hy' : y' = y := huniq y' htr
    rw [hy'] at hb''y'
    exact hT.1.2 b'' b y hb''y' hby

/-! ### Proposition 14.2.6 -/

/-- Proposition 14.2.6: If `(x, y)` is a Thalesian pair in an affine space `X`, then
the opposite pair `(y, x)` is also Thalesian. -/
theorem IsThalesianPair.swap (hAffSp : IsAffineSpace X) {x y : X}
    (h : IsThalesianPair x y) : IsThalesianPair y x := by
  apply IsThalesianPair.of_unique_at_left hAffSp
  intro x' hx'
  by_cases hxy : x = y
  · subst hxy
    exact ((hx'.symm hAffSp).eq_of_eq rfl).symm
  · have hL : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
    obtain ⟨T, hT, hyy, hxx'⟩ := hx'.symm hAffSp
    have hdomT : Prod.fst '' T = line x y :=
      (hT.2.1.line_eq ⟨(x, x'), hxx', rfl⟩ ⟨(y, y), hyy, rfl⟩ hxy).symm
    have hrngT : Prod.snd '' T = line x y := by
      have hpar : IsParallel (line x y) (Prod.snd '' T) := by
        rw [← hdomT]; exact hT.isParallel_dom_rng hAffSp
      exact ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL)
        (isFlat_of_isLine hT.2.2.1) ⟨y, refl_right x y, ⟨(y, y), hyy, rfl⟩⟩).mp hpar).symm
    have hx'_L : x' ∈ line x y := hrngT ▸ ⟨(x, x'), hxx', rfl⟩
    obtain ⟨Λ, hΛ, hΛpar, hΛdisj⟩ :=
      exists_parallel_line_disjoint_union hAffSp hL hL (isParallel_refl (line x y))
    rw [Set.union_self] at hΛdisj
    obtain ⟨b, hbΛ, _⟩ := hΛ.exists_two_ne
    have hb_not : b ∉ line x y := fun hbL => not_mem_of_inter_eq_empty hΛdisj hbΛ hbL
    obtain ⟨S, ⟨hS, hSdom, hyb⟩, _⟩ :=
      existsUnique_lineShift_of_not_mem hAffSp hL (refl_right x y) hb_not
    have hSrng : Prod.snd '' S = Λ := by
      obtain ⟨M, _, huniq⟩ :=
        existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hL hb_not
      have h1 := huniq (Prod.snd '' S)
        ⟨hS.1.2.2, ⟨(y, b), hyb, rfl⟩, hSdom ▸ isParallel_symm hS.2⟩
      have h2 := huniq Λ ⟨hΛ, hbΛ, hΛpar⟩
      exact h1.trans h2.symm
    have hx'_domS : x' ∈ Prod.fst '' S := hSdom ▸ hx'_L
    obtain ⟨⟨x'', a⟩, hx''a, hx''eq⟩ := hx'_domS
    have hx'' : x'' = x' := hx''eq
    subst hx''
    have haΛ : a ∈ Λ := hSrng ▸ ⟨(x'', a), hx''a, rfl⟩
    have hx_notΛ : x ∉ Λ := fun hxΛ => not_mem_of_inter_eq_empty hΛdisj hxΛ (refl_left x y)
    obtain ⟨S', ⟨hS', hS'dom, hax⟩, _⟩ :=
      existsUnique_lineShift_of_not_mem hAffSp hΛ haΛ hx_notΛ
    have hS'rng : Prod.snd '' S' = line x y := by
      obtain ⟨M, _, huniq⟩ :=
        existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hΛ hx_notΛ
      have h1 := huniq (Prod.snd '' S')
        ⟨hS'.1.2.2, ⟨(a, x), hax, rfl⟩, hS'dom ▸ isParallel_symm hS'.2⟩
      have h2 := huniq (line x y) ⟨hL, refl_left x y, isParallel_symm hΛpar⟩
      exact h1.trans h2.symm
    have hb_domS' : b ∈ Prod.fst '' S' := hS'dom ▸ hbΛ
    obtain ⟨⟨b', y'⟩, hb'y', hb'eq⟩ := hb_domS'
    have hb' : b' = b := hb'eq
    subst hb'
    have h1 : TraEquiv x y x'' y := ⟨T, hT, hxx', hyy⟩
    have h2 : TraEquiv x'' y a b' := ⟨S, hS.isLineTranslation hAffSp, hx''a, hyb⟩
    have h3 : TraEquiv a b' x y' := ⟨S', hS'.isLineTranslation hAffSp, hax, hb'y'⟩
    have htr : TraEquiv x y' x y := ((h1.trans hAffSp h2).trans hAffSp h3).symm hAffSp
    have hy'eq : y' = y := by
      obtain ⟨w, _, huniq⟩ := h x
      exact (huniq y' htr).trans (huniq y (TraEquiv.refl hAffSp x y)).symm
    rw [hy'eq] at hb'y'
    have hSdisj : (Prod.fst '' S) ∩ (Prod.snd '' S) = ∅ := by
      rw [hSdom, hSrng, Set.inter_comm]; exact hΛdisj
    have hS'disj : (Prod.fst '' S') ∩ (Prod.snd '' S') = ∅ := by
      rw [hS'dom, hS'rng]; exact hΛdisj
    have hpar1 : IsParallel (line x'' a) (line y b') :=
      isLineShift_isParallel_steps hS hSdisj hx''a hyb
    have hpar2 : IsParallel (line a x) (line b' y) :=
      isLineShift_isParallel_steps hS' hS'disj hax hb'y'
    rw [line_comm b' y] at hpar2
    have hx'a_ne : x'' ≠ a := fun heq => not_mem_of_inter_eq_empty hΛdisj (heq ▸ haΛ) hx'_L
    have hyb_ne : y ≠ b' := fun heq => not_mem_of_inter_eq_empty hΛdisj (heq ▸ hbΛ) (refl_right x y)
    have hax_ne : a ≠ x := fun heq => not_mem_of_inter_eq_empty hΛdisj haΛ (heq ▸ refl_left x y)
    have hpar_ax : IsParallel (line x'' a) (line a x) :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        ⟨x'', a, hx'a_ne, rfl⟩ ⟨y, b', hyb_ne, rfl⟩ ⟨a, x, hax_ne, rfl⟩
        hpar1 (isParallel_symm hpar2)
    have hline_ax : line x'' a = line a x :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line x'' a) (isFlat_line a x)
        ⟨a, refl_right x'' a, refl_left a x⟩).mp hpar_ax
    by_contra hx'x
    have hL_eq : line x'' x = line x y := hL.line_eq hx'_L (refl_left x y) hx'x
    have hax_eq : line x'' x = line a x :=
      line_eq_of_mem (hline_ax ▸ refl_left x'' a) (refl_right a x) hx'x
    have ha_in_L : a ∈ line x y := by
      rw [← hL_eq, hax_eq]; exact refl_left a x
    exact not_mem_of_inter_eq_empty hΛdisj haΛ ha_in_L

/-- Helper: in a Playfair plane, any two non-parallel lines intersect. -/
private lemma inter_nonempty_of_not_isParallel_plane (hAffSp : IsAffineSpace X)
    (hPlane : IsPlaneLiner X) {L M : Set X} (hL : IsLine L) (hM : IsLine M)
    (hnot : ¬ IsParallel L M) : (L ∩ M).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hrk : rank (L ∪ M) ≤ 3 :=
    (rank_mono (Set.subset_univ _)).trans (le_of_eq hPlane)
  exact hnot ((isParallel_lines_iff hAffSp.isKRanked_three hL hM).mpr ⟨hrk, Or.inr hemp⟩)

/-- Helper: from a single parallel-disjoint step with `x₀ ≠ y₀`, the base lines are parallel. -/
private lemma step_isParallel_base (hAffSp : IsAffineSpace X) {x₀ y₀ x₁ y₁ : X}
    (hne₀ : x₀ ≠ y₀) (hpar : IsParallel (line x₀ x₁) (line y₀ y₁))
    (hdisj : line x₀ y₀ ∩ line x₁ y₁ = ∅) :
    x₁ ≠ y₁ ∧ IsParallel (line x₀ y₀) (line x₁ y₁) := by
  have hne₁ : x₁ ≠ y₁ := fun h => hne₀ ((claim_14_1_5 hpar hdisj).mpr h)
  have hx₀x₁ : x₀ ≠ x₁ := fun h =>
    not_mem_of_inter_eq_empty hdisj (refl_left x₀ y₀) (h ▸ refl_left x₁ y₁)
  have hy₀y₁ : y₀ ≠ y₁ := fun h =>
    not_mem_of_inter_eq_empty hdisj (refl_right x₀ y₀) (h ▸ refl_right x₁ y₁)
  have hLx : IsLine (line x₀ x₁) := ⟨x₀, x₁, hx₀x₁, rfl⟩
  have hLy : IsLine (line y₀ y₁) := ⟨y₀, y₁, hy₀y₁, rfl⟩
  have hrk_xy : rank (line x₀ x₁ ∪ line y₀ y₁) ≤ 3 :=
    ((isParallel_lines_iff hAffSp.isKRanked_three hLx hLy).mp hpar).1
  have hsub : line x₀ y₀ ∪ line x₁ y₁ ⊆ flatHull (line x₀ x₁ ∪ line y₀ y₁) := by
    have hf := isFlat_flatHull (line x₀ x₁ ∪ line y₀ y₁)
    exact Set.union_subset
      (hf x₀ (subset_flatHull _ (Or.inl (refl_left x₀ x₁)))
          y₀ (subset_flatHull _ (Or.inr (refl_left y₀ y₁))))
      (hf x₁ (subset_flatHull _ (Or.inl (refl_right x₀ x₁)))
          y₁ (subset_flatHull _ (Or.inr (refl_right y₀ y₁))))
  have hrk_01 : rank (line x₀ y₀ ∪ line x₁ y₁) ≤ 3 :=
    (rank_mono hsub).trans (by rw [rank_flatHull]; exact hrk_xy)
  exact ⟨hne₁, (isParallel_lines_iff hAffSp.isKRanked_three
    ⟨x₀, y₀, hne₀, rfl⟩ ⟨x₁, y₁, hne₁, rfl⟩).mpr ⟨hrk_01, Or.inr hdisj⟩⟩

/-- Helper: if `(a, u)` and `(b, v)` are in a disjoint line shift, then `line a u ∥ line b v`. -/
private lemma lineShift_isParallel_steps {S : Set (X × X)} (hS : IsLineShift S)
    (hdisj : (Prod.fst '' S) ∩ (Prod.snd '' S) = ∅) {a b u v : X}
    (hau : (a, u) ∈ S) (hbv : (b, v) ∈ S) : IsParallel (line a u) (line b v) := by
  obtain ⟨d, hd⟩ := hS.1.1
  have ha_dom : a ∈ Prod.fst '' S := ⟨(a, u), hau, rfl⟩
  have hb_dom : b ∈ Prod.fst '' S := ⟨(b, v), hbv, rfl⟩
  have hu_rng : u ∈ Prod.snd '' S := ⟨(a, u), hau, rfl⟩
  have hv_rng : v ∈ Prod.snd '' S := ⟨(b, v), hbv, rfl⟩
  have hau_ne : a ≠ u := fun h => not_mem_of_inter_eq_empty hdisj ha_dom (h ▸ hu_rng)
  have hbv_ne : b ≠ v := fun h => not_mem_of_inter_eq_empty hdisj hb_dom (h ▸ hv_rng)
  rw [hd.2] at hau hbv
  have h1 : line a u = dirLine a d :=
    (dirLine_isLine a d).line_eq (mem_dirLine a d) (hau.2.2 ▸ mem_dirLine u d) hau_ne
  have h2 : line b v = dirLine b d :=
    (dirLine_isLine b d).line_eq (mem_dirLine b d) (hbv.2.2 ▸ mem_dirLine v d) hbv_ne
  rw [h1, h2]
  exact dirLine_isParallel a b d

/-- Forward direction of Theorem 14.2.7. -/
private lemma thalesianPair_imp_cond (hAffSp : IsAffineSpace X) {a a' : X}
    (hTh : IsThalesianPair a a') {b b' c c' : X}
    (hab : IsParallel (line a b) (line a' b'))
    (hbc : IsParallel (line b c) (line b' c'))
    (hdisj1 : line a a' ∩ line b b' = ∅)
    (hdisj2 : line b b' ∩ line c c' = ∅) :
    IsParallel (line a c) (line a' c') := by
  have hch : TraChain 2 a a' c c' := by
    refine ⟨fun i => if i = 0 then a else if i = 1 then b else c,
      fun i => if i = 0 then a' else if i = 1 then b' else c',
      rfl, rfl, rfl, rfl, fun i hi hle => ?_⟩
    have hcases : i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨hab, hdisj1⟩
    · exact ⟨hbc, hdisj2⟩
  have htr : TraEquiv a a' c c' := (traEquiv_iff_traChain hAffSp a a' c c').mpr ⟨2, hch⟩
  by_cases haa' : a = a'
  · have hcc' : c = c' := htr.eq_of_eq haa'
    subst haa'; subst hcc'
    exact isParallel_refl (line a c)
  · obtain ⟨hbb', hpar_ab⟩ := step_isParallel_base hAffSp haa' hab hdisj1
    obtain ⟨hcc', hpar_bc⟩ := step_isParallel_base hAffSp hbb' hbc hdisj2
    have hpar_ac : IsParallel (line a a') (line c c') :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        ⟨a, a', haa', rfl⟩ ⟨b, b', hbb', rfl⟩ ⟨c, c', hcc', rfl⟩ hpar_ab hpar_bc
    by_cases hcL : c ∈ line a a'
    · have hline_eq : line c c' = line a a' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line c c') (isFlat_line a a')
          ⟨c, refl_left c c', hcL⟩).mp (isParallel_symm hpar_ac)
      by_cases hac : a = c
      · subst hac
        have ha'c' : c' = a' := by
          obtain ⟨w, _, huniq⟩ := hTh a
          exact (huniq c' (htr.symm hAffSp)).trans (huniq a' (TraEquiv.refl hAffSp a a')).symm
        subst ha'c'
        rw [line_self, line_self]
        exact isParallel_singleton a c'
      · have ha'c' : a' ≠ c' := by
          intro h
          subst h
          have hsw := hTh.swap hAffSp
          obtain ⟨w, _, huniq⟩ := hsw a'
          have h1 : TraEquiv a' c a' a := (htr.symm hAffSp).swap
          have h2 : TraEquiv a' a a' a := TraEquiv.refl hAffSp a' a
          exact hac ((huniq c h1).trans (huniq a h2).symm).symm
        have h1 : line a c = line a a' :=
          line_eq_of_mem (refl_left a a') hcL hac
        have h2 : line a' c' = line a a' :=
          line_eq_of_mem (refl_right a a') (hline_eq ▸ refl_right c c') ha'c'
        rw [h1, h2]
        exact isParallel_refl (line a a')
    · obtain ⟨S, ⟨hS, hSdom, hac_S⟩, _⟩ :=
        existsUnique_lineShift_of_not_mem hAffSp ⟨a, a', haa', rfl⟩ (refl_left a a') hcL
      have hSrng : Prod.snd '' S = line c c' := by
        obtain ⟨M, _, huniq⟩ :=
          existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair ⟨a, a', haa', rfl⟩ hcL
        have h1 := huniq (Prod.snd '' S)
          ⟨hS.1.2.2, ⟨(a, c), hac_S, rfl⟩, hSdom ▸ isParallel_symm hS.2⟩
        have h2 := huniq (line c c') ⟨⟨c, c', hcc', rfl⟩, refl_left c c', isParallel_symm hpar_ac⟩
        exact h1.trans h2.symm
      have ha'_dom : a' ∈ Prod.fst '' S := hSdom ▸ refl_right a a'
      obtain ⟨⟨a'', c''⟩, ha''c'', ha''eq⟩ := ha'_dom
      have ha'' : a'' = a' := ha''eq
      subst ha''
      have htr2 : TraEquiv c c'' a a'' :=
        TraEquiv.symm hAffSp ⟨S, hS.isLineTranslation hAffSp, hac_S, ha''c''⟩
      have hc''eq : c'' = c' := by
        obtain ⟨w, _, huniq⟩ := hTh c
        exact (huniq c'' htr2).trans (huniq c' (htr.symm hAffSp)).symm
      rw [hc''eq] at ha''c''
      have hSdisj : (Prod.fst '' S) ∩ (Prod.snd '' S) = ∅ := by
        by_contra hne
        have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hS.1.2.1)
          (isFlat_of_isLine hS.1.2.2) (Set.nonempty_iff_ne_empty.mpr hne)).mp hS.2
        rw [hSdom, hSrng] at heq
        exact hcL (heq ▸ refl_left c c')
      exact lineShift_isParallel_steps hS hSdisj hac_S ha''c''

/-- Backward direction of Theorem 14.2.7 in a Playfair plane. -/
private lemma cond_imp_thalesianPair_plane (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {a a' : X}
    (hcond : ∀ b b' c c' : X,
      IsParallel (line a b) (line a' b') → IsParallel (line b c) (line b' c') →
      line a a' ∩ line b b' = ∅ → line b b' ∩ line c c' = ∅ →
      IsParallel (line a c) (line a' c')) :
    IsThalesianPair a a' := by
  apply IsThalesianPair.of_unique_at_left hAffSp
  intro a'' ha''
  by_contra hne_a
  have htr : TraEquiv a a' a a'' := ha''.symm hAffSp
  have haa' : a ≠ a' := fun h => hne_a ((htr.eq_of_eq h).symm.trans h)
  have hex : ∃ n : ℕ, TraChain n a a' a a'' :=
    (traEquiv_iff_traChain hAffSp a a' a a'').mp htr
  classical
  let n := Nat.find hex
  have hn_spec : TraChain n a a' a a'' := Nat.find_spec hex
  have hn_min : ∀ m < n, ¬ TraChain m a a' a a'' := fun m hm => Nat.find_min hex hm
  obtain ⟨x, y, hx0, hy0, hxn, hyn, hstep⟩ := hn_spec
  have hn_ne0 : n ≠ 0 := by
    intro h0
    have : a' = a'' := by rw [← hy0, ← hyn, h0]
    exact hne_a this.symm
  have hn_ne1 : n ≠ 1 := by
    intro h1
    have hd := (hstep 1 (by omega) (by omega)).2
    have h0 : x 0 = x 1 := by rw [hx0, ← h1, hxn]
    exact not_mem_of_inter_eq_empty hd (refl_left (x 0) (y 0)) (h0 ▸ refl_left (x 1) (y 1))
  have hn_ge2 : 2 ≤ n := by omega
  have hxy_ne : ∀ k ≤ n, x k ≠ y k := by
    intro k hk
    induction k with
    | zero => rw [hx0, hy0]; exact haa'
    | succ k ih =>
      have hst := hstep (k + 1) (Nat.succ_pos k) hk
      exact (step_isParallel_base hAffSp (ih (Nat.le_of_succ_le hk)) hst.1 hst.2).1
  have hbase_par : ∀ k, k < n → IsParallel (line (x k) (y k)) (line (x (k + 1)) (y (k + 1))) := by
    intro k hk
    have hst := hstep (k + 1) (Nat.succ_pos k) hk
    exact (step_isParallel_base hAffSp (hxy_ne k (Nat.le_of_lt hk)) hst.1 hst.2).2
  have hline02_inter : (line (x 0) (y 0) ∩ line (x 2) (y 2)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hst1 := hstep 1 (by omega) (by omega)
    have hst2 := hstep 2 (by omega) (by omega)
    have hpar02 : IsParallel (line (x 0) (x 2)) (line (y 0) (y 2)) := by
      rw [hx0, hy0] at hst1 ⊢
      exact hcond (x 1) (y 1) (x 2) (y 2) hst1.1 hst2.1 hst1.2 hst2.2
    have hch' : TraChain (n - 1) a a' a a'' := by
      refine ⟨fun i => if i = 0 then x 0 else x (i + 1),
        fun i => if i = 0 then y 0 else y (i + 1),
        by simp [hx0], by simp [hy0], ?_, ?_, ?_⟩
      · have hne : n - 1 ≠ 0 := by omega
        simp [hne, Nat.sub_add_cancel (by omega : 1 ≤ n), hxn]
      · have hne : n - 1 ≠ 0 := by omega
        simp [hne, Nat.sub_add_cancel (by omega : 1 ≤ n), hyn]
      · intro i hi hle
        by_cases hi1 : i = 1
        · subst hi1; simp only [Nat.sub_self, ↓reduceIte, one_ne_zero]; exact ⟨hpar02, hemp⟩
        · have hne1 : i - 1 ≠ 0 := by omega
          have hne2 : i ≠ 0 := by omega
          have hsub : i - 1 + 1 = i := by omega
          simp only [hne1, hne2, ↓reduceIte, hsub]
          exact hstep (i + 1) (by omega) (by omega)
    exact hn_min (n - 1) (by omega) hch'
  have hpar02_base : IsParallel (line (x 0) (y 0)) (line (x 2) (y 2)) :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
      ⟨x 0, y 0, hxy_ne 0 (by omega), rfl⟩ ⟨x 1, y 1, hxy_ne 1 (by omega), rfl⟩
      ⟨x 2, y 2, hxy_ne 2 (by omega), rfl⟩ (hbase_par 0 (by omega)) (hbase_par 1 (by omega))
  have hline02_eq : line (x 0) (y 0) = line (x 2) (y 2) :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line (x 0) (y 0)) (isFlat_line (x 2) (y 2))
      hline02_inter).mp hpar02_base
  have hn_ne2 : n ≠ 2 := by
    intro h2
    have hst1 := hstep 1 (by omega) (by omega)
    have hst2 := hstep 2 (by omega) (by omega)
    have hx2 : x 2 = x 0 := by rw [← h2, hxn, hx0]
    have hy2 : y 2 = a'' := by rw [← h2, hyn]
    have hx01 : x 0 ≠ x 1 := fun h =>
      not_mem_of_inter_eq_empty hst1.2 (refl_left (x 0) (y 0)) (h ▸ refl_left (x 1) (y 1))
    have hy01 : y 0 ≠ y 1 := fun h =>
      not_mem_of_inter_eq_empty hst1.2 (refl_right (x 0) (y 0)) (h ▸ refl_right (x 1) (y 1))
    have hy12 : y 1 ≠ y 2 := fun h =>
      not_mem_of_inter_eq_empty hst2.2 (refl_right (x 1) (y 1)) (h ▸ refl_right (x 2) (y 2))
    have hpar_y : IsParallel (line (y 0) (y 1)) (line (y 1) (y 2)) := by
      have h1 : IsParallel (line (x 0) (x 1)) (line (y 0) (y 1)) := hst1.1
      have h2' : IsParallel (line (x 0) (x 1)) (line (y 1) (y 2)) := by
        rw [← hx2, line_comm (x 2) (x 1)]; exact hst2.1
      exact isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        ⟨y 0, y 1, hy01, rfl⟩ ⟨x 0, x 1, hx01, rfl⟩ ⟨y 1, y 2, hy12, rfl⟩
        (isParallel_symm h1) h2'
    have hline_y : line (y 0) (y 1) = line (y 1) (y 2) :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line (y 0) (y 1)) (isFlat_line (y 1) (y 2))
        ⟨y 1, refl_right (y 0) (y 1), refl_left (y 1) (y 2)⟩).mp hpar_y
    have hy2_in : y 2 ∈ line (y 0) (y 1) := hline_y ▸ refl_right (y 1) (y 2)
    have hy2_in0 : y 2 ∈ line (x 0) (y 0) := hline02_eq ▸ refl_right (x 2) (y 2)
    have hne_y : y 0 ≠ y 2 := by rw [hy0, hy2]; exact fun h => hne_a h.symm
    have h1 : line (y 0) (y 2) = line (y 0) (y 1) :=
      line_eq_of_mem (refl_left (y 0) (y 1)) hy2_in hne_y
    have h2' : line (y 0) (y 2) = line (x 0) (y 0) :=
      line_eq_of_mem (refl_right (x 0) (y 0)) hy2_in0 hne_y
    have hy1_in0 : y 1 ∈ line (x 0) (y 0) := by
      rw [← h2', h1]; exact refl_right (y 0) (y 1)
    exact not_mem_of_inter_eq_empty hst1.2 hy1_in0 (refl_right (x 1) (y 1))
  have hn_ge3 : 3 ≤ n := by omega
  have hst1 := hstep 1 (by omega) (by omega)
  have hst2 := hstep 2 (by omega) (by omega)
  have hst3 := hstep 3 (by omega) (by omega)
  have hx12 : x 1 ≠ x 2 := fun h =>
    not_mem_of_inter_eq_empty hst2.2 (refl_left (x 1) (y 1)) (h ▸ refl_left (x 2) (y 2))
  have hy12 : y 1 ≠ y 2 := fun h =>
    not_mem_of_inter_eq_empty hst2.2 (refl_right (x 1) (y 1)) (h ▸ refl_right (x 2) (y 2))
  have hx23 : x 2 ≠ x 3 := fun h =>
    not_mem_of_inter_eq_empty hst3.2 (refl_left (x 2) (y 2)) (h ▸ refl_left (x 3) (y 3))
  have hy23 : y 2 ≠ y 3 := fun h =>
    not_mem_of_inter_eq_empty hst3.2 (refl_right (x 2) (y 2)) (h ▸ refl_right (x 3) (y 3))
  have hx12_ne_x23 : line (x 1) (x 2) ≠ line (x 2) (x 3) := by
    intro heq
    have hpar_y : IsParallel (line (y 1) (y 2)) (line (y 2) (y 3)) :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        ⟨y 1, y 2, hy12, rfl⟩ ⟨x 2, x 3, hx23, rfl⟩ ⟨y 2, y 3, hy23, rfl⟩
        (heq ▸ isParallel_symm hst2.1) hst3.1
    have hline_y : line (y 1) (y 2) = line (y 2) (y 3) :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line (y 1) (y 2)) (isFlat_line (y 2) (y 3))
        ⟨y 2, refl_right (y 1) (y 2), refl_left (y 2) (y 3)⟩).mp hpar_y
    by_cases h13 : line (x 1) (y 1) ∩ line (x 3) (y 3) = ∅
    · have hx13 : x 1 ≠ x 3 := fun h =>
        not_mem_of_inter_eq_empty h13 (refl_left (x 1) (y 1)) (h ▸ refl_left (x 3) (y 3))
      have hy13 : y 1 ≠ y 3 := fun h =>
        not_mem_of_inter_eq_empty h13 (refl_right (x 1) (y 1)) (h ▸ refl_right (x 3) (y 3))
      have hpar13 : IsParallel (line (x 1) (x 3)) (line (y 1) (y 3)) := by
        have h1 : line (x 1) (x 3) = line (x 1) (x 2) :=
          line_eq_of_mem (refl_left (x 1) (x 2)) (heq.symm ▸ refl_right (x 2) (x 3)) hx13
        have h2 : line (y 1) (y 3) = line (y 1) (y 2) :=
          line_eq_of_mem (refl_left (y 1) (y 2)) (hline_y.symm ▸ refl_right (y 2) (y 3)) hy13
        rw [h1, h2]; exact hst2.1
      have hch' : TraChain (n - 1) a a' a a'' := by
        refine ⟨fun i => if i ≤ 1 then x i else x (i + 1),
          fun i => if i ≤ 1 then y i else y (i + 1),
          by simp [hx0], by simp [hy0], ?_, ?_, ?_⟩
        · have hgt : ¬ n - 1 ≤ 1 := by omega
          simp [hgt, Nat.sub_add_cancel (by omega : 1 ≤ n), hxn]
        · have hgt : ¬ n - 1 ≤ 1 := by omega
          simp [hgt, Nat.sub_add_cancel (by omega : 1 ≤ n), hyn]
        · intro i hi hle
          by_cases hi1 : i = 1
          · subst hi1; exact hst1
          · by_cases hi2 : i = 2
            · subst hi2; exact ⟨hpar13, h13⟩
            · have h1 : ¬ i - 1 ≤ 1 := by omega
              have h2 : ¬ i ≤ 1 := by omega
              have hsub : i - 1 + 1 = i := by omega
              simp only [h1, h2, ↓reduceIte, hsub]
              exact hstep (i + 1) (by omega) (by omega)
      exact hn_min (n - 1) (by omega) hch'
    · have hpar13 : IsParallel (line (x 1) (y 1)) (line (x 3) (y 3)) :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          ⟨x 1, y 1, hxy_ne 1 (by omega), rfl⟩ ⟨x 2, y 2, hxy_ne 2 (by omega), rfl⟩
          ⟨x 3, y 3, hxy_ne 3 (by omega), rfl⟩ (hbase_par 1 (by omega)) (hbase_par 2 (by omega))
      have h13_eq : line (x 1) (y 1) = line (x 3) (y 3) :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line (x 1) (y 1)) (isFlat_line (x 3) (y 3))
          (Set.nonempty_iff_ne_empty.mpr h13)).mp hpar13
      have hx13 : x 1 = x 3 := by
        by_contra hne
        have h1 : line (x 1) (x 3) = line (x 1) (x 2) :=
          line_eq_of_mem (refl_left (x 1) (x 2)) (heq.symm ▸ refl_right (x 2) (x 3)) hne
        have h2 : line (x 1) (x 3) = line (x 1) (y 1) :=
          line_eq_of_mem (refl_left (x 1) (y 1)) (h13_eq ▸ refl_left (x 3) (y 3)) hne
        have hx2_in : x 2 ∈ line (x 1) (y 1) := by rw [← h2, h1]; exact refl_right (x 1) (x 2)
        exact not_mem_of_inter_eq_empty hst2.2 hx2_in (refl_left (x 2) (y 2))
      have hy13 : y 1 = y 3 := by
        by_contra hne
        have h1 : line (y 1) (y 3) = line (y 1) (y 2) :=
          line_eq_of_mem (refl_left (y 1) (y 2)) (hline_y.symm ▸ refl_right (y 2) (y 3)) hne
        have h2 : line (y 1) (y 3) = line (x 1) (y 1) :=
          line_eq_of_mem (refl_right (x 1) (y 1)) (h13_eq ▸ refl_right (x 3) (y 3)) hne
        have hy2_in : y 2 ∈ line (x 1) (y 1) := by rw [← h2, h1]; exact refl_right (y 1) (y 2)
        exact not_mem_of_inter_eq_empty hst2.2 hy2_in (refl_right (x 2) (y 2))
      have hch' : TraChain (n - 2) a a' a a'' := by
        refine ⟨fun i => if i = 0 then x 0 else x (i + 2),
          fun i => if i = 0 then y 0 else y (i + 2),
          by simp [hx0], by simp [hy0], ?_, ?_, ?_⟩
        · have hne : n - 2 ≠ 0 := by omega
          simp [hne, Nat.sub_add_cancel (by omega : 2 ≤ n), hxn]
        · have hne : n - 2 ≠ 0 := by omega
          simp [hne, Nat.sub_add_cancel (by omega : 2 ≤ n), hyn]
        · intro i hi hle
          by_cases hi1 : i = 1
          · subst hi1
            simp only [Nat.sub_self, ↓reduceIte, one_ne_zero, ← hx13, ← hy13]
            exact hst1
          · have h1 : i - 1 ≠ 0 := by omega
            have h2 : i ≠ 0 := by omega
            have hsub : i - 1 + 2 = i + 1 := by omega
            simp only [h1, h2, ↓reduceIte, hsub]
            exact hstep (i + 2) (by omega) (by omega)
      exact hn_min (n - 2) (by omega) hch'
  -- Choose x₁' ∈ line (x 2) (x 3) \ {x 2, x 3}
  obtain ⟨x₁', hx₁'_mem, hx₁'_ne2, hx₁'_ne3⟩ :=
    hAffSp.isLong_three.exists_third_point hx23
  have hx₁'_not0 : x₁' ∉ line (x 0) (y 0) := by
    intro hmem
    rw [hline02_eq] at hmem
    have h1 : line (x 2) x₁' = line (x 2) (y 2) :=
      line_eq_of_mem (refl_left (x 2) (y 2)) hmem hx₁'_ne2.symm
    have h2 : line (x 2) x₁' = line (x 2) (x 3) :=
      line_eq_of_mem (refl_left (x 2) (x 3)) hx₁'_mem hx₁'_ne2.symm
    have hx3_in : x 3 ∈ line (x 2) (y 2) := by rw [← h1, h2]; exact refl_right (x 2) (x 3)
    exact not_mem_of_inter_eq_empty hst3.2 hx3_in (refl_left (x 3) (y 3))
  -- Construct (x₁', y₁') by line shift from line (x 0) (y 0)
  obtain ⟨S, ⟨hS, hSdom, hx0_x₁'⟩, _⟩ :=
    existsUnique_lineShift_of_not_mem hAffSp ⟨x 0, y 0, hxy_ne 0 (by omega), rfl⟩
      (refl_left (x 0) (y 0)) hx₁'_not0
  have hy0_dom : y 0 ∈ Prod.fst '' S := hSdom ▸ refl_right (x 0) (y 0)
  obtain ⟨⟨y0', y₁'⟩, hy0'_y₁', hy0'eq⟩ := hy0_dom
  have hy0' : y0' = y 0 := hy0'eq
  subst hy0'
  have hSdisj : (Prod.fst '' S) ∩ (Prod.snd '' S) = ∅ := by
    by_contra hne
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hS.1.2.1)
      (isFlat_of_isLine hS.1.2.2) (Set.nonempty_iff_ne_empty.mpr hne)).mp hS.2
    exact hx₁'_not0 (hSdom ▸ heq ▸ ⟨(x 0, x₁'), hx0_x₁', rfl⟩)
  have hx₁'y₁'_ne : x₁' ≠ y₁' := fun h =>
    hxy_ne 0 (by omega) (hS.1.isPartialInj hAffSp |>.2 (x 0) (y 0) x₁' hx0_x₁' (h ▸ hy0'_y₁'))
  have hSrng : Prod.snd '' S = line x₁' y₁' :=
    (hS.1.2.2.line_eq ⟨(x 0, x₁'), hx0_x₁', rfl⟩ ⟨(y 0, y₁'), hy0'_y₁', rfl⟩ hx₁'y₁'_ne).symm
  have hdisj_0_1' : line (x 0) (y 0) ∩ line x₁' y₁' = ∅ := by
    rw [← hSdom, ← hSrng]; exact hSdisj
  have hpar_0_1' : IsParallel (line (x 0) (y 0)) (line x₁' y₁') := by
    rw [← hSdom, ← hSrng]; exact hS.2
  have hpar_x0_x₁' : IsParallel (line (x 0) x₁') (line (y 0) y₁') :=
    lineShift_isParallel_steps hS hSdisj hx0_x₁' hy0'_y₁'
  have hdisj_1'_3 : line x₁' y₁' ∩ line (x 3) (y 3) = ∅ := by
    by_contra hne
    have hpar_1'_3 : IsParallel (line x₁' y₁') (line (x 3) (y 3)) :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        ⟨x₁', y₁', hx₁'y₁'_ne, rfl⟩ ⟨x 2, y 2, hxy_ne 2 (by omega), rfl⟩
        ⟨x 3, y 3, hxy_ne 3 (by omega), rfl⟩ (hline02_eq ▸ isParallel_symm hpar_0_1')
        (hbase_par 2 (by omega))
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line x₁' y₁')
      (isFlat_line (x 3) (y 3)) (Set.nonempty_iff_ne_empty.mpr hne)).mp hpar_1'_3
    have hx₁'_in3 : x₁' ∈ line (x 3) (y 3) := heq ▸ refl_left x₁' y₁'
    have h1 : line x₁' (x 3) = line (x 3) (y 3) :=
      line_eq_of_mem hx₁'_in3 (refl_left (x 3) (y 3)) hx₁'_ne3
    have h2 : line x₁' (x 3) = line (x 2) (x 3) :=
      line_eq_of_mem hx₁'_mem (refl_right (x 2) (x 3)) hx₁'_ne3
    have hx2_in3 : x 2 ∈ line (x 3) (y 3) := by rw [← h1, h2]; exact refl_left (x 2) (x 3)
    exact not_mem_of_inter_eq_empty hst3.2 (refl_left (x 2) (y 2)) hx2_in3
  -- Claim: line x₁' (x 2) ∥ line y₁' (y 2)
  have hpar_1'_2 : IsParallel (line x₁' (x 2)) (line y₁' (y 2)) := by
    by_contra hnot_par
    have hLx₁'2 : IsLine (line x₁' (x 2)) := ⟨x₁', x 2, hx₁'_ne2, rfl⟩
    have hline_x₁'2 : line x₁' (x 2) = line (x 2) (x 3) :=
      line_eq_of_mem hx₁'_mem (refl_left (x 2) (x 3)) hx₁'_ne2
    -- L' is the line through y₁' parallel to line x₁' (x 2)
    have hL' : ∃ L' : Set X, IsLine L' ∧ y₁' ∈ L' ∧ IsParallel L' (line x₁' (x 2)) := by
      by_cases hy₁' : y₁' ∈ line x₁' (x 2)
      · exact ⟨line x₁' (x 2), hLx₁'2, hy₁', isParallel_refl _⟩
      · obtain ⟨L', ⟨hL', hy₁'L', hparL'⟩, _⟩ :=
          existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hLx₁'2 hy₁'
        exact ⟨L', hL', hy₁'L', hparL'⟩
    obtain ⟨L', hL', hy₁'L', hparL'⟩ := hL'
    have hL'_not_par : ¬ IsParallel L' (line (y 1) (y 2)) := by
      intro hpar_L'y
      have h1 : IsParallel (line (x 2) (x 3)) (line (x 1) (x 2)) :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          ⟨x 2, x 3, hx23, rfl⟩ ⟨y 1, y 2, hy12, rfl⟩ ⟨x 1, x 2, hx12, rfl⟩
          (isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
            ⟨x 2, x 3, hx23, rfl⟩ hL' ⟨y 1, y 2, hy12, rfl⟩
            (hline_x₁'2 ▸ isParallel_symm hparL') hpar_L'y)
          (isParallel_symm hst2.1)
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line (x 2) (x 3))
        (isFlat_line (x 1) (x 2)) ⟨x 2, refl_left (x 2) (x 3), refl_right (x 1) (x 2)⟩).mp h1
      exact hx12_ne_x23 heq.symm
    obtain ⟨y₂', hy₂'L', hy₂'_y12⟩ :=
      inter_nonempty_of_not_isParallel_plane hAffSp hPlane hL' ⟨y 1, y 2, hy12, rfl⟩ hL'_not_par
    have hy₂'_ne2 : y₂' ≠ y 2 := by
      intro heq
      subst heq
      have hy₁'y2 : y₁' ≠ y 2 := by
        intro h
        have hm1 : y 2 ∈ line (x 0) (y 0) := by rw [hline02_eq]; exact refl_right (x 2) (y 2)
        have hm2 : y 2 ∈ line x₁' y₁' := by rw [← h]; exact refl_right x₁' y₁'
        exact not_mem_of_inter_eq_empty hdisj_0_1' hm1 hm2
      have hL'eq : line y₁' (y 2) = L' := hL'.line_eq hy₁'L' hy₂'L' hy₁'y2
      exact hnot_par (hL'eq ▸ isParallel_symm hparL')
    have hy₂'_not0 : y₂' ∉ line (x 0) (y 0) := by
      intro hmem
      rw [hline02_eq] at hmem
      have h1 : line y₂' (y 2) = line (x 2) (y 2) :=
        line_eq_of_mem hmem (refl_right (x 2) (y 2)) hy₂'_ne2
      have h2 : line y₂' (y 2) = line (y 1) (y 2) :=
        line_eq_of_mem hy₂'_y12 (refl_right (y 1) (y 2)) hy₂'_ne2
      have hy1_in : y 1 ∈ line (x 2) (y 2) := by rw [← h1, h2]; exact refl_left (y 1) (y 2)
      exact not_mem_of_inter_eq_empty hst2.2 (refl_right (x 1) (y 1)) hy1_in
    -- M is the line through y₂' parallel to line (x 0) (y 0)
    obtain ⟨M, ⟨hM, hy₂'M, hparM⟩, _⟩ :=
      existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair
        ⟨x 0, y 0, hxy_ne 0 (by omega), rfl⟩ hy₂'_not0
    have hM_disj0 : M ∩ line (x 0) (y 0) = ∅ := by
      by_contra hne
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hM)
        (isFlat_line (x 0) (y 0)) (Set.nonempty_iff_ne_empty.mpr hne)).mp hparM
      exact hy₂'_not0 (heq ▸ hy₂'M)
    have hM_not_x12 : ¬ IsParallel M (line (x 1) (x 2)) := by
      intro hpar_Mx12
      have h1 : IsParallel (line (x 2) (y 2)) (line (x 1) (x 2)) :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          ⟨x 2, y 2, hxy_ne 2 (by omega), rfl⟩ hM ⟨x 1, x 2, hx12, rfl⟩
          (hline02_eq ▸ isParallel_symm hparM) hpar_Mx12
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line (x 2) (y 2))
        (isFlat_line (x 1) (x 2)) ⟨x 2, refl_left (x 2) (y 2), refl_right (x 1) (x 2)⟩).mp h1
      exact not_mem_of_inter_eq_empty hst2.2 (refl_left (x 1) (y 1))
        (heq ▸ refl_left (x 1) (x 2))
    have hM_not_x₁'2 : ¬ IsParallel M (line x₁' (x 2)) := by
      intro hpar_Mx₁'2
      have h1 : IsParallel (line (x 2) (y 2)) (line x₁' (x 2)) :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          ⟨x 2, y 2, hxy_ne 2 (by omega), rfl⟩ hM hLx₁'2
          (hline02_eq ▸ isParallel_symm hparM) hpar_Mx₁'2
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line (x 2) (y 2))
        (isFlat_line x₁' (x 2)) ⟨x 2, refl_left (x 2) (y 2), refl_right x₁' (x 2)⟩).mp h1
      exact hx₁'_not0 (hline02_eq ▸ heq ▸ refl_left x₁' (x 2))
    obtain ⟨x₂', hx₂'M, hx₂'_x12⟩ :=
      inter_nonempty_of_not_isParallel_plane hAffSp hPlane hM ⟨x 1, x 2, hx12, rfl⟩ hM_not_x12
    obtain ⟨x₂'', hx₂''M, hx₂''_x₁'2⟩ :=
      inter_nonempty_of_not_isParallel_plane hAffSp hPlane hM hLx₁'2 hM_not_x₁'2
    -- Apply hcond (or equality) for (x₂', y₂')
    have hpar_x0_x₂' : IsParallel (line (x 0) x₂') (line (y 0) y₂') := by
      by_cases hy1_eq : y 1 = y₂'
      · subst hy1_eq
        have hM_eq : M = line (x 1) (y 1) := by
          have hpar_M1 : IsParallel M (line (x 1) (y 1)) :=
            isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
              hM ⟨x 0, y 0, hxy_ne 0 (by omega), rfl⟩ ⟨x 1, y 1, hxy_ne 1 (by omega), rfl⟩
              hparM (hbase_par 0 (by omega))
          exact (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hM)
            (isFlat_line (x 1) (y 1)) ⟨y 1, hy₂'M, refl_right (x 1) (y 1)⟩).mp hpar_M1
        have hx1_eq : x 1 = x₂' := by
          by_contra hne
          have h1 : line (x 1) x₂' = line (x 1) (x 2) :=
            line_eq_of_mem (refl_left (x 1) (x 2)) hx₂'_x12 hne
          have h2 : line (x 1) x₂' = line (x 1) (y 1) :=
            line_eq_of_mem (refl_left (x 1) (y 1)) (hM_eq ▸ hx₂'M) hne
          have hx2_in : x 2 ∈ line (x 1) (y 1) := by rw [← h2, h1]; exact refl_right (x 1) (x 2)
          exact not_mem_of_inter_eq_empty hst2.2 hx2_in (refl_left (x 2) (y 2))
        rw [← hx1_eq]; exact hst1.1
      · have hpar_M1 : IsParallel M (line (x 1) (y 1)) :=
          isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
            hM ⟨x 0, y 0, hxy_ne 0 (by omega), rfl⟩ ⟨x 1, y 1, hxy_ne 1 (by omega), rfl⟩
            hparM (hbase_par 0 (by omega))
        have hM_disj1 : line (x 1) (y 1) ∩ M = ∅ := by
          by_contra hne
          have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line (x 1) (y 1))
            (isFlat_of_isLine hM) (Set.nonempty_iff_ne_empty.mpr hne)).mp (isParallel_symm hpar_M1)
          have hy₂'_in1 : y₂' ∈ line (x 1) (y 1) := heq ▸ hy₂'M
          have h1 : line (y 1) y₂' = line (x 1) (y 1) :=
            line_eq_of_mem (refl_right (x 1) (y 1)) hy₂'_in1 hy1_eq
          have h2 : line (y 1) y₂' = line (y 1) (y 2) :=
            line_eq_of_mem (refl_left (y 1) (y 2)) hy₂'_y12 hy1_eq
          have hy2_in1 : y 2 ∈ line (x 1) (y 1) := by rw [← h1, h2]; exact refl_right (y 1) (y 2)
          exact not_mem_of_inter_eq_empty hst2.2 hy2_in1 (refl_right (x 2) (y 2))
        have hx1_ne : x 1 ≠ x₂' := fun h =>
          not_mem_of_inter_eq_empty hM_disj1 (refl_left (x 1) (y 1)) (h ▸ hx₂'M)
        have hline_x : line (x 1) x₂' = line (x 1) (x 2) :=
          line_eq_of_mem (refl_left (x 1) (x 2)) hx₂'_x12 hx1_ne
        have hline_y : line (y 1) y₂' = line (y 1) (y 2) :=
          line_eq_of_mem (refl_left (y 1) (y 2)) hy₂'_y12 hy1_eq
        have hsub_disj : line (x 1) (y 1) ∩ line x₂' y₂' = ∅ :=
          Set.eq_empty_of_subset_empty
            (hM_disj1 ▸ Set.inter_subset_inter_right _ (isFlat_of_isLine hM x₂' hx₂'M y₂' hy₂'M))
        rw [hx0, hy0] at hst1 ⊢
        exact hcond (x 1) (y 1) x₂' y₂' hst1.1 (hline_x ▸ hline_y ▸ hst2.1) hst1.2 hsub_disj
    -- Apply hcond (or equality) for (x₂'', y₂')
    have hpar_x0_x₂'' : IsParallel (line (x 0) x₂'') (line (y 0) y₂') := by
      by_cases hy₁'_eq : y₁' = y₂'
      · subst hy₁'_eq
        have hM_eq : M = line x₁' y₁' := by
          have hpar_M1' : IsParallel M (line x₁' y₁') :=
            isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
              hM ⟨x 0, y 0, hxy_ne 0 (by omega), rfl⟩ ⟨x₁', y₁', hx₁'y₁'_ne, rfl⟩
              hparM hpar_0_1'
          exact (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hM)
            (isFlat_line x₁' y₁') ⟨y₁', hy₂'M, refl_right x₁' y₁'⟩).mp hpar_M1'
        have hx₁'_eq : x₁' = x₂'' := by
          by_contra hne
          have h1 : line x₁' x₂'' = line x₁' (x 2) :=
            line_eq_of_mem (refl_left x₁' (x 2)) hx₂''_x₁'2 hne
          have h2 : line x₁' x₂'' = line x₁' y₁' :=
            line_eq_of_mem (refl_left x₁' y₁') (hM_eq ▸ hx₂''M) hne
          have hx2_in : x 2 ∈ line x₁' y₁' := by rw [← h2, h1]; exact refl_right x₁' (x 2)
          exact not_mem_of_inter_eq_empty hdisj_0_1' (hline02_eq ▸ refl_left (x 2) (y 2)) hx2_in
        rw [← hx₁'_eq]; exact hpar_x0_x₁'
      · have hpar_M1' : IsParallel M (line x₁' y₁') :=
          isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
            hM ⟨x 0, y 0, hxy_ne 0 (by omega), rfl⟩ ⟨x₁', y₁', hx₁'y₁'_ne, rfl⟩
            hparM hpar_0_1'
        have hM_disj1' : line x₁' y₁' ∩ M = ∅ := by
          by_contra hne
          have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line x₁' y₁')
            (isFlat_of_isLine hM) (Set.nonempty_iff_ne_empty.mpr hne)).mp (isParallel_symm hpar_M1')
          have hy₂'_in1' : y₂' ∈ line x₁' y₁' := heq ▸ hy₂'M
          have h1 : line y₁' y₂' = line x₁' y₁' :=
            line_eq_of_mem (refl_right x₁' y₁') hy₂'_in1' hy₁'_eq
          have h2 : line y₁' y₂' = L' := hL'.line_eq hy₁'L' hy₂'L' hy₁'_eq
          have hpar_1'x : IsParallel (line x₁' y₁') (line x₁' (x 2)) := by
            rw [← h1, h2]; exact hparL'
          have heq2 := (isParallel_iff_eq_of_inter_nonempty (isFlat_line x₁' y₁')
            (isFlat_line x₁' (x 2)) ⟨x₁', refl_left x₁' y₁', refl_left x₁' (x 2)⟩).mp hpar_1'x
          have hm1 : x 2 ∈ line (x 0) (y 0) := by rw [hline02_eq]; exact refl_left (x 2) (y 2)
          have hm2 : x 2 ∈ line x₁' y₁' := by rw [heq2]; exact refl_right x₁' (x 2)
          exact not_mem_of_inter_eq_empty hdisj_0_1' hm1 hm2
        have hx₁'_ne : x₁' ≠ x₂'' := fun h =>
          not_mem_of_inter_eq_empty hM_disj1' (refl_left x₁' y₁') (h ▸ hx₂''M)
        have hline_x : line x₁' x₂'' = line x₁' (x 2) :=
          line_eq_of_mem (refl_left x₁' (x 2)) hx₂''_x₁'2 hx₁'_ne
        have hline_y : line y₁' y₂' = L' := hL'.line_eq hy₁'L' hy₂'L' hy₁'_eq
        have hsub_disj : line x₁' y₁' ∩ line x₂'' y₂' = ∅ :=
          Set.eq_empty_of_subset_empty
            (hM_disj1' ▸ Set.inter_subset_inter_right _ (isFlat_of_isLine hM x₂'' hx₂''M y₂' hy₂'M))
        rw [hx0, hy0] at hpar_x0_x₁' hdisj_0_1' ⊢
        exact hcond x₁' y₁' x₂'' y₂' hpar_x0_x₁' (hline_x ▸ hline_y ▸ isParallel_symm hparL')
          hdisj_0_1' hsub_disj
    -- Derive contradiction: x₂' ≠ x₂'' and line (x 0) x₂' = line (x 0) x₂'' = M
    have hx0_x₂' : x 0 ≠ x₂' := fun h =>
      not_mem_of_inter_eq_empty hM_disj0 (h ▸ hx₂'M) (refl_left (x 0) (y 0))
    have hx0_x₂'' : x 0 ≠ x₂'' := fun h =>
      not_mem_of_inter_eq_empty hM_disj0 (h ▸ hx₂''M) (refl_left (x 0) (y 0))
    have hy0_y₂' : y 0 ≠ y₂' := fun h =>
      not_mem_of_inter_eq_empty hM_disj0 (h ▸ hy₂'M) (refl_right (x 0) (y 0))
    have hpar_0 : IsParallel (line (x 0) x₂') (line (x 0) x₂'') :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        ⟨x 0, x₂', hx0_x₂', rfl⟩ ⟨y 0, y₂', hy0_y₂', rfl⟩ ⟨x 0, x₂'', hx0_x₂'', rfl⟩
        hpar_x0_x₂' (isParallel_symm hpar_x0_x₂'')
    have hline_0 : line (x 0) x₂' = line (x 0) x₂'' :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line (x 0) x₂') (isFlat_line (x 0) x₂'')
        ⟨x 0, refl_left (x 0) x₂', refl_left (x 0) x₂''⟩).mp hpar_0
    have hx₂'_ne_x₂'' : x₂' ≠ x₂'' := by
      intro heq
      subst heq
      have hx₂'_ne2 : x₂' ≠ x 2 := fun h =>
        not_mem_of_inter_eq_empty hM_disj0 (h ▸ hx₂'M) (hline02_eq ▸ refl_left (x 2) (y 2))
      have h1 : line x₂' (x 2) = line (x 1) (x 2) :=
        line_eq_of_mem hx₂'_x12 (refl_right (x 1) (x 2)) hx₂'_ne2
      have h2 : line x₂' (x 2) = line (x 2) (x 3) :=
        line_eq_of_mem (hline_x₁'2 ▸ hx₂''_x₁'2) (refl_left (x 2) (x 3)) hx₂'_ne2
      exact hx12_ne_x23 (h1.symm.trans h2)
    have h1 : line x₂' x₂'' = line (x 0) x₂' :=
      line_eq_of_mem (refl_right (x 0) x₂') (hline_0 ▸ refl_right (x 0) x₂'') hx₂'_ne_x₂''
    have h2 : line x₂' x₂'' = M := hM.line_eq hx₂'M hx₂''M hx₂'_ne_x₂''
    have hx0_M : x 0 ∈ M := by rw [← h2, h1]; exact refl_left (x 0) x₂'
    exact not_mem_of_inter_eq_empty hM_disj0 hx0_M (refl_left (x 0) (y 0))
  -- From hpar_1'_2, deduce line x₁' (x 3) ∥ line y₁' (y 3) and shorten the chain
  have hy₁'y2 : y₁' ≠ y 2 := by
    intro h
    have hm1 : y 2 ∈ line (x 0) (y 0) := by rw [hline02_eq]; exact refl_right (x 2) (y 2)
    have hm2 : y 2 ∈ line x₁' y₁' := by rw [← h]; exact refl_right x₁' y₁'
    exact not_mem_of_inter_eq_empty hdisj_0_1' hm1 hm2
  have hline_x₁'2 : line x₁' (x 2) = line (x 2) (x 3) :=
    line_eq_of_mem hx₁'_mem (refl_left (x 2) (x 3)) hx₁'_ne2
  have hpar_y1'2_y23 : IsParallel (line y₁' (y 2)) (line (y 2) (y 3)) :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
      ⟨y₁', y 2, hy₁'y2, rfl⟩ ⟨x 2, x 3, hx23, rfl⟩ ⟨y 2, y 3, hy23, rfl⟩
      (hline_x₁'2 ▸ isParallel_symm hpar_1'_2) hst3.1
  have hline_y1'2 : line y₁' (y 2) = line (y 2) (y 3) :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line y₁' (y 2)) (isFlat_line (y 2) (y 3))
      ⟨y 2, refl_right y₁' (y 2), refl_left (y 2) (y 3)⟩).mp hpar_y1'2_y23
  have hy₁'_ne3 : y₁' ≠ y 3 := fun h =>
    not_mem_of_inter_eq_empty hdisj_1'_3 (refl_right x₁' y₁') (h ▸ refl_right (x 3) (y 3))
  have hpar_1'_3 : IsParallel (line x₁' (x 3)) (line y₁' (y 3)) := by
    have h1 : line x₁' (x 3) = line (x 2) (x 3) :=
      line_eq_of_mem hx₁'_mem (refl_right (x 2) (x 3)) hx₁'_ne3
    have h2 : line y₁' (y 3) = line (y 2) (y 3) :=
      line_eq_of_mem (hline_y1'2 ▸ refl_left y₁' (y 2)) (refl_right (y 2) (y 3)) hy₁'_ne3
    rw [h1, h2]; exact hst3.1
  have hch' : TraChain (n - 1) a a' a a'' := by
    refine ⟨fun i => if i = 0 then x 0 else if i = 1 then x₁' else x (i + 1),
      fun i => if i = 0 then y 0 else if i = 1 then y₁' else y (i + 1),
      by simp [hx0], by simp [hy0], ?_, ?_, ?_⟩
    · have hne0 : n - 1 ≠ 0 := by omega
      have hne1 : n - 1 ≠ 1 := by omega
      simp [hne0, hne1, Nat.sub_add_cancel (by omega : 1 ≤ n), hxn]
    · have hne0 : n - 1 ≠ 0 := by omega
      have hne1 : n - 1 ≠ 1 := by omega
      simp [hne0, hne1, Nat.sub_add_cancel (by omega : 1 ≤ n), hyn]
    · intro i hi hle
      by_cases hi1 : i = 1
      · subst hi1; exact ⟨hpar_x0_x₁', hdisj_0_1'⟩
      · by_cases hi2 : i = 2
        · subst hi2; exact ⟨hpar_1'_3, hdisj_1'_3⟩
        · have h1 : i - 1 ≠ 0 := by omega
          have h2 : i - 1 ≠ 1 := by omega
          have h3 : i ≠ 0 := by omega
          have h4 : i ≠ 1 := by omega
          have hsub : i - 1 + 1 = i := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte, hsub]
          exact hstep (i + 1) (by omega) (by omega)
  exact hn_min (n - 1) (by omega) hch'

/-- Theorem 14.2.7: A pair `(a, a')` in an affine space `X` is Thalesian iff for all
`b, b', c, c' : X`, `ab ∥ a'b'`, `bc ∥ b'c'`, and `aa' ∩ bb' = ∅ = bb' ∩ cc'` imply
`ac ∥ a'c'`. -/
theorem isThalesianPair_iff_parallel_chain (hAffSp : IsAffineSpace X) (a a' : X) :
    IsThalesianPair a a' ↔
      ∀ b b' c c' : X,
        IsParallel (line a b) (line a' b') → IsParallel (line b c) (line b' c') →
        line a a' ∩ line b b' = ∅ → line b b' ∩ line c c' = ∅ →
        IsParallel (line a c) (line a' c') := by
  refine ⟨fun hTh b b' c c' hab hbc h1 h2 =>
    thalesianPair_imp_cond hAffSp hTh hab hbc h1 h2, fun hcond => ?_⟩
  by_cases hPl : IsPlaneLiner X
  · exact cond_imp_thalesianPair_plane hAffSp hPl hcond
  · have hDes : IsDesarguesian X :=
      isDesarguesian_of_isAffine_rank_ne_three hAffSp.isAffine hPl
    have hTh : IsThalesian X :=
      isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
    exact (isThalesian_iff_forall_isThalesianPair hAffSp).mp hTh a a'

end Liner
