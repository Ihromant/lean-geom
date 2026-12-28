import LeanGeom.Liner.CentralProjections

/-!
# Projective Equivalence and Pappian Quadruples (Chapter 24, §24.1–§24.2)

Formalizes line quadruples in projective spaces, projective equivalence,
and Pappian quadruples (Definitions 24.1.1, 24.1.3, 24.2.1; Propositions 24.1.4,
24.2.2, 24.2.7; Corollaries 24.1.5, 24.2.3, 24.2.5, 24.2.8; Exercise 24.2.6;
Claim 24.2.9; Lemma 24.2.10).
-/

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-! ### §24.1. Projective equivalence of line quadruples -/

/-- Definition 24.1.1: A line quadruple `z v u i` in a projective space `X`
consists of a collinear triple `z u i` and a point `v` on the line `line z u`. -/
def IsProjQuad (z v u i : X) : Prop :=
  IsCollinearTriple z u i ∧ v ∈ line z u

lemma IsProjQuad.ne_zu {z v u i : X} (h : IsProjQuad z v u i) : z ≠ u :=
  h.1.1

lemma IsProjQuad.ne_zi {z v u i : X} (h : IsProjQuad z v u i) : z ≠ i :=
  h.1.2.1

lemma IsProjQuad.ne_ui {z v u i : X} (h : IsProjQuad z v u i) : u ≠ i :=
  h.1.2.2.1

lemma IsProjQuad.i_mem_line_zu {z v u i : X} (h : IsProjQuad z v u i) : i ∈ line z u :=
  (isCollinearTriple_iff_mem_line.mp h.1).2.2.2

lemma IsProjQuad.line_zi_eq_zu {z v u i : X} (h : IsProjQuad z v u i) :
    line z i = line z u :=
  line_eq_of_mem (refl_left z u) h.i_mem_line_zu h.ne_zi

lemma IsProjQuad.mem_line_zi {z v u i : X} (h : IsProjQuad z v u i) : v ∈ line z i := by
  rw [h.line_zi_eq_zu]
  exact h.2

lemma IsProjQuad.isLine {z v u i : X} (h : IsProjQuad z v u i) : IsLine (line z u) :=
  ⟨z, u, h.ne_zu, rfl⟩

lemma IsProjQuad.swap_zu {z v u i : X} (h : IsProjQuad z v u i) : IsProjQuad u v z i := by
  refine ⟨isCollinearTriple_iff_mem_line.mpr ⟨h.ne_zu.symm, h.ne_ui, h.ne_zi, ?_⟩, ?_⟩
  · rw [line_comm]
    exact h.i_mem_line_zu
  · rw [line_comm]
    exact h.2

lemma IsProjQuad.swap_vu {z v u i : X} (h : IsProjQuad z v u i)
    (hvz : v ≠ z) (hvi : v ≠ i) : IsProjQuad z u v i := by
  have hzv : z ≠ v := hvz.symm
  have hline : line z v = line z u := line_eq_of_mem (refl_left z u) h.2 hzv
  refine ⟨isCollinearTriple_iff_mem_line.mpr ⟨hzv, h.ne_zi, hvi, ?_⟩, ?_⟩
  · rw [hline]
    exact h.i_mem_line_zu
  · rw [hline]
    exact refl_right z u

/-- Definition 24.1.3: Two line quadruples `z v u i` and `o x e j` are projectively
equivalent if some line projectivity maps `z ↦ o`, `v ↦ x`, `u ↦ e`, `i ↦ j`. -/
def ProjEquiv (z v u i o x e j : X) : Prop :=
  ∃ P : Set (X × X), IsLineProjectivity P ∧
    (z, o) ∈ P ∧ (v, x) ∈ P ∧ (u, e) ∈ P ∧ (i, j) ∈ P

lemma IsLineProjectivity.dom_eq_line {P : Set (X × X)} (hP : IsLineProjectivity P)
    {a b x y : X} (hab : a ≠ b) (hax : (a, x) ∈ P) (hby : (b, y) ∈ P) :
    Prod.fst '' P = line a b :=
  (hP.2.1.line_eq ⟨(a, x), hax, rfl⟩ ⟨(b, y), hby, rfl⟩ hab).symm

lemma IsLineProjectivity.rng_eq_line {P : Set (X × X)} (hP : IsLineProjectivity P)
    {a b x y : X} (hxy : x ≠ y) (hax : (a, x) ∈ P) (hby : (b, y) ∈ P) :
    Prod.snd '' P = line x y :=
  (hP.2.2.1.line_eq ⟨(a, x), hax, rfl⟩ ⟨(b, y), hby, rfl⟩ hxy).symm

lemma idRel_isLineProjectivity (hPS : IsProjectiveSpace X) {L : Set X} (hL : IsLine L) :
    IsLineProjectivity (idRel L) := by
  have hne : L ≠ Set.univ := by
    intro hEq
    have h2 : rank (Set.univ : Set X) = 2 := by
      rw [← hEq]
      exact (isLine_iff_isFlat_and_rank_eq_two L).mp hL |>.2
    have h3 : (3 : Cardinal.{u}) ≤ 2 := h2 ▸ hPS.three_le_rank
    norm_num at h3
  have hcp : IsCentralProj (idRel L) := idRel_isCentralProj (isFlat_of_isLine hL) hne
  have hdom : Prod.fst '' idRel L = L := by
    ext x
    simp only [Set.mem_image, idRel, Set.mem_ofPred_eq, Prod.exists]
    exact ⟨fun ⟨_, _, ⟨h, _⟩, hEq⟩ => hEq ▸ h, fun h => ⟨x, x, ⟨h, rfl⟩, rfl⟩⟩
  have hrng : Prod.snd '' idRel L = L := by
    ext x
    simp only [Set.mem_image, idRel, Set.mem_ofPred_eq, Prod.exists]
    exact ⟨fun ⟨_, _, ⟨h, hEq⟩, hEq2⟩ => hEq2 ▸ hEq ▸ h, fun h => ⟨x, x, ⟨h, rfl⟩, rfl⟩⟩
  exact IsLinePerspectivity.isLineProjectivity ⟨hcp, hdom.symm ▸ hL, hrng.symm ▸ hL⟩

/-- Proposition 24.1.4(1): Projective equivalence is reflexive on line quadruples. -/
theorem ProjEquiv.refl (hPS : IsProjectiveSpace X) {z v u i : X}
    (h : IsProjQuad z v u i) : ProjEquiv z v u i z v u i := by
  refine ⟨idRel (line z u), idRel_isLineProjectivity hPS h.isLine, ?_, ?_, ?_, ?_⟩
  · exact ⟨refl_left z u, rfl⟩
  · exact ⟨h.2, rfl⟩
  · exact ⟨refl_right z u, rfl⟩
  · exact ⟨h.i_mem_line_zu, rfl⟩

/-- Proposition 24.1.4(2): Projective equivalence is symmetric. -/
theorem ProjEquiv.symm {z v u i o x e j : X} (h : ProjEquiv z v u i o x e j) :
    ProjEquiv o x e j z v u i := by
  rcases h with ⟨P, hP, hzo, hvx, hue, hij⟩
  exact ⟨relInv P, hP.relInv, hzo, hvx, hue, hij⟩

/-- Proposition 24.1.4(3): Projective equivalence is transitive. -/
theorem ProjEquiv.trans {z v u i o x e j a b c d : X} (hoe : o ≠ e)
    (h₁ : ProjEquiv z v u i o x e j) (h₂ : ProjEquiv o x e j a b c d) :
    ProjEquiv z v u i a b c d := by
  rcases h₁ with ⟨P, hP, hzo, hvx, hue, hij⟩
  rcases h₂ with ⟨Q, hQ, hoa, hxb, hec, hjd⟩
  have hmid : Prod.snd '' P = Prod.fst '' Q := by
    rw [hP.rng_eq_line hoe hzo hue, hQ.dom_eq_line hoe hoa hec]
  exact ⟨relComp Q P, hQ.comp hP hmid,
    ⟨o, hzo, hoa⟩, ⟨x, hvx, hxb⟩, ⟨e, hue, hec⟩, ⟨j, hij, hjd⟩⟩

/-- Corollary 24.1.5 (existence): For every line quadruple `z v u i` and collinear
triple `o e j`, there exists `x ∈ line o e` such that `ProjEquiv o x e j z v u i`. -/
theorem exists_projEquiv (hPS : IsProjectiveSpace X) {z v u i o e j : X}
    (hq : IsProjQuad z v u i) (ht : IsCollinearTriple o e j) :
    ∃ x ∈ line o e, ProjEquiv o x e j z v u i := by
  obtain ⟨P, hP, hdom, hrng, hzo, hue, hij, _⟩ :=
    exists_lineProjectivity_collinearTriple hPS hq.1 ht
  have hv_dom : v ∈ Prod.fst '' P := hdom ▸ hq.2
  rcases hv_dom with ⟨⟨v', x⟩, hvx, rfl⟩
  have hx_mem : x ∈ line o e := hrng ▸ ⟨(v', x), hvx, rfl⟩
  exact ⟨x, hx_mem, ProjEquiv.symm ⟨P, hP, hzo, hvx, hue, hij⟩⟩

/-- Corollary 24.1.5 (uniqueness in Pappian projective spaces). -/
theorem existsUnique_projEquiv_of_isPappian (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    {z v u i o e j : X} (hq : IsProjQuad z v u i) (ht : IsCollinearTriple o e j) :
    ∃! x : X, x ∈ line o e ∧ ProjEquiv o x e j z v u i := by
  obtain ⟨x, hx, heq⟩ := exists_projEquiv hPS hq ht
  refine ⟨x, ⟨hx, heq⟩, ?_⟩
  rintro y ⟨_, ⟨Q, hQ, hqz, hqv, hqu, hqi⟩⟩
  rcases heq with ⟨P, hP, hpz, hpv, hpu, hpi⟩
  have huniq := (isPappian_iff_existsUnique_lineProjectivity_collinearTriple hPS).mp hPap ht hq.1
  have hPQ : P = Q := huniq.unique ⟨hP, hpz, hpu, hpi⟩ ⟨hQ, hqz, hqu, hqi⟩
  subst hPQ
  exact hP.1.2 y x v hqv hpv

/-! ### §24.2. Pappian quadruples in projective spaces -/

/-- Definition 24.2.1: A line quadruple `z v u i` is Pappian if for every collinear
triple `o e j`, there exists a unique `x ∈ line o e` with `ProjEquiv o x e j z v u i`. -/
def IsPappianQuad (z v u i : X) : Prop :=
  IsProjQuad z v u i ∧
    ∀ o e j : X, IsCollinearTriple o e j →
      ∃! x : X, x ∈ line o e ∧ ProjEquiv o x e j z v u i

/-- Proposition 24.2.2: Characterization of Pappian quadruples. -/
theorem isPappianQuad_tfae (hPS : IsProjectiveSpace X) {z v u i : X}
    (hq : IsProjQuad z v u i) :
    List.TFAE [
      IsPappianQuad z v u i,
      ∃! x : X, x ∈ line z u ∧ ProjEquiv z x u i z v u i,
      ∀ P : Set (X × X), IsLineProjectivity P →
        (z, z) ∈ P → (u, u) ∈ P → (i, i) ∈ P → (v, v) ∈ P
    ] := by
  tfae_have 1 → 2 := fun h => h.2 z u i hq.1
  tfae_have 2 → 3 := by
    intro h P hP hz hu hi
    have hdom : Prod.fst '' P = line z u := hP.dom_eq_line hq.ne_zu hz hu
    have hrng : Prod.snd '' P = line z u := hP.rng_eq_line hq.ne_zu hz hu
    have hv_dom : v ∈ Prod.fst '' P := hdom ▸ hq.2
    rcases hv_dom with ⟨⟨v', w⟩, hvw, rfl⟩
    have hw_mem : w ∈ line z u := hrng ▸ ⟨(v', w), hvw, rfl⟩
    have heq_w : ProjEquiv z w u i z v' u i :=
      ProjEquiv.symm ⟨P, hP, hz, hvw, hu, hi⟩
    have heq_v : ProjEquiv z v' u i z v' u i := ProjEquiv.refl hPS hq
    have hwv : w = v' := h.unique ⟨hw_mem, heq_w⟩ ⟨hq.2, heq_v⟩
    exact hwv ▸ hvw
  tfae_have 3 → 1 := by
    intro hfix
    refine ⟨hq, fun o e j ht => ?_⟩
    obtain ⟨x, hx, heq⟩ := exists_projEquiv hPS hq ht
    refine ⟨x, ⟨hx, heq⟩, ?_⟩
    rintro y ⟨_, ⟨Q, hQ, hqz, hqv, hqu, hqi⟩⟩
    rcases heq with ⟨P, hP, hpz, hpv, hpu, hpi⟩
    have hmid : Prod.snd '' (relInv Q) = Prod.fst '' P := by
      have hQdom : Prod.fst '' Q = line o e := hQ.dom_eq_line ht.1 hqz hqu
      have hPdom : Prod.fst '' P = line o e := hP.dom_eq_line ht.1 hpz hpu
      have hInvRng : Prod.snd '' relInv Q = Prod.fst '' Q := by
        ext a
        simp only [Set.mem_image, relInv, Set.mem_ofPred_eq, Prod.exists]
        exact ⟨fun ⟨b, c, h, hEq⟩ => ⟨c, b, h, hEq⟩, fun ⟨c, b, h, hEq⟩ => ⟨b, c, h, hEq⟩⟩
      rw [hInvRng, hQdom, hPdom]
    have hcomp : IsLineProjectivity (relComp P (relInv Q)) := hP.comp hQ.relInv hmid
    have hvv : (v, v) ∈ relComp P (relInv Q) :=
      hfix _ hcomp ⟨o, hqz, hpz⟩ ⟨e, hqu, hpu⟩ ⟨j, hqi, hpi⟩
    rcases hvv with ⟨t, htq, htp⟩
    have hty : t = y := hQ.1.2 t y v htq hqv
    have htx : t = x := hP.1.2 t x v htp hpv
    exact hty.symm.trans htx
  tfae_finish

lemma isPappianQuad_iff_fix (hPS : IsProjectiveSpace X) {z v u i : X}
    (hq : IsProjQuad z v u i) :
    IsPappianQuad z v u i ↔
      ∀ P : Set (X × X), IsLineProjectivity P →
        (z, z) ∈ P → (u, u) ∈ P → (i, i) ∈ P → (v, v) ∈ P :=
  (isPappianQuad_tfae hPS hq).out 1 3

/-- Corollary 24.2.3: Every degenerate line quadruple (`v ∈ {z, u, i}`) is Pappian. -/
theorem isPappianQuad_of_mem_triple (hPS : IsProjectiveSpace X) {z v u i : X}
    (ht : IsCollinearTriple z u i) (hv : v = z ∨ v = u ∨ v = i) :
    IsPappianQuad z v u i := by
  have hq : IsProjQuad z v u i := by
    refine ⟨ht, ?_⟩
    rcases hv with rfl | rfl | rfl
    · exact refl_left v u
    · exact refl_right z v
    · exact (isCollinearTriple_iff_mem_line.mp ht).2.2.2
  rw [isPappianQuad_iff_fix hPS hq]
  intro P _ hz hu hi
  rcases hv with rfl | rfl | rfl <;> assumption

/-- Corollary 24.2.5: A projective space is Pappian iff every line quadruple is Pappian. -/
theorem isPappian_iff_forall_isPappianQuad (hPS : IsProjectiveSpace X) :
    IsPappian X ↔ ∀ z v u i : X, IsProjQuad z v u i → IsPappianQuad z v u i := by
  constructor
  · intro hPap z v u i hq
    exact ⟨hq, fun o e j ht => existsUnique_projEquiv_of_isPappian hPS hPap hq ht⟩
  · intro hall
    rw [isPappian_iff_existsUnique_lineProjectivity_collinearTriple hPS]
    intro x₁ x₂ x₃ z₁ z₂ z₃ hx hz
    obtain ⟨P, hP, _, _, h1, h2, h3, _⟩ :=
      exists_lineProjectivity_collinearTriple hPS hx hz
    refine ⟨P, ⟨hP, h1, h2, h3⟩, ?_⟩
    rintro Q ⟨hQ, hq1, hq2, hq3⟩
    have hmid : Prod.snd '' Q = Prod.fst '' relInv P := by
      have hQrng : Prod.snd '' Q = line z₁ z₂ := hQ.rng_eq_line hz.1 hq1 hq2
      have hPrng : Prod.snd '' P = line z₁ z₂ := hP.rng_eq_line hz.1 h1 h2
      have hInvDom : Prod.fst '' relInv P = Prod.snd '' P := by
        ext a
        simp only [Set.mem_image, relInv, Set.mem_ofPred_eq, Prod.exists]
        exact ⟨fun ⟨b, c, h, hEq⟩ => ⟨c, b, h, hEq⟩, fun ⟨c, b, h, hEq⟩ => ⟨b, c, h, hEq⟩⟩
      rw [hInvDom, hQrng, hPrng]
    have hcomp : IsLineProjectivity (relComp (relInv P) Q) := hP.relInv.comp hQ hmid
    have hfix : ∀ v ∈ line x₁ x₂, (v, v) ∈ relComp (relInv P) Q := fun v hv =>
      (isPappianQuad_iff_fix hPS ⟨hx, hv⟩).mp (hall x₁ v x₂ x₃ ⟨hx, hv⟩) _ hcomp
        ⟨z₁, hq1, h1⟩ ⟨z₂, hq2, h2⟩ ⟨z₃, hq3, h3⟩
    have hPdom : Prod.fst '' P = line x₁ x₂ := hP.dom_eq_line hx.1 h1 h2
    have hQdom : Prod.fst '' Q = line x₁ x₂ := hQ.dom_eq_line hx.1 hq1 hq2
    ext ⟨a, b⟩
    constructor
    · intro hab
      have ha : a ∈ line x₁ x₂ := hQdom ▸ ⟨(a, b), hab, rfl⟩
      rcases hfix a ha with ⟨y, hayQ, hayP⟩
      have hby : b = y := hQ.1.1 a b y hab hayQ
      exact hby ▸ hayP
    · intro hab
      have ha : a ∈ line x₁ x₂ := hPdom ▸ ⟨(a, b), hab, rfl⟩
      rcases hfix a ha with ⟨y, hayQ, hayP⟩
      have hby : b = y := hP.1.1 a b y hab hayP
      exact hby ▸ hayQ

/-- Exercise 24.2.6: Pappianness of a line quadruple is invariant under projective
equivalence. -/
theorem IsPappianQuad.of_projEquiv (hPS : IsProjectiveSpace X) {z v u i o x e j : X}
    (h : IsPappianQuad z v u i) (heq : ProjEquiv z v u i o x e j)
    (hq' : IsProjQuad o x e j) : IsPappianQuad o x e j := by
  rw [isPappianQuad_iff_fix hPS hq']
  intro Q hQ ho he hj
  rcases heq with ⟨P, hP, hzo, hvx, hue, hij⟩
  have hmid1 : Prod.snd '' P = Prod.fst '' Q := by
    rw [hP.rng_eq_line hq'.ne_zu hzo hue, hQ.dom_eq_line hq'.ne_zu ho he]
  have hQP : IsLineProjectivity (relComp Q P) := hQ.comp hP hmid1
  have hmid2 : Prod.snd '' relComp Q P = Prod.fst '' relInv P := by
    have hQPrng : Prod.snd '' relComp Q P = line o e :=
      hQP.rng_eq_line hq'.ne_zu ⟨o, hzo, ho⟩ ⟨e, hue, he⟩
    have hPrng : Prod.snd '' P = line o e := hP.rng_eq_line hq'.ne_zu hzo hue
    have hInvDom : Prod.fst '' relInv P = Prod.snd '' P := by
      ext a
      simp only [Set.mem_image, relInv, Set.mem_ofPred_eq, Prod.exists]
      exact ⟨fun ⟨b, c, h, hEq⟩ => ⟨c, b, h, hEq⟩, fun ⟨c, b, h, hEq⟩ => ⟨b, c, h, hEq⟩⟩
    rw [hInvDom, hQPrng, hPrng]
  have hconj : IsLineProjectivity (relComp (relInv P) (relComp Q P)) :=
    hP.relInv.comp hQP hmid2
  have hvv : (v, v) ∈ relComp (relInv P) (relComp Q P) :=
    (isPappianQuad_iff_fix hPS h.1).mp h _ hconj
      ⟨o, ⟨o, hzo, ho⟩, hzo⟩ ⟨e, ⟨e, hue, he⟩, hue⟩ ⟨j, ⟨j, hij, hj⟩, hij⟩
  rcases hvv with ⟨y, ⟨t, hvt, hty⟩, hvy⟩
  have htx : t = x := hP.1.1 v t x hvt hvx
  have hyx : y = x := hP.1.1 v y x hvy hvx
  subst htx; subst hyx; exact hty

/-- Proposition 24.2.7(1): If `z v u i` is Pappian, then `u v z i` is Pappian. -/
theorem IsPappianQuad.swap_zu (hPS : IsProjectiveSpace X) {z v u i : X}
    (h : IsPappianQuad z v u i) : IsPappianQuad u v z i := by
  rw [isPappianQuad_iff_fix hPS h.1.swap_zu]
  intro P hP hu hz hi
  exact (isPappianQuad_iff_fix hPS h.1).mp h P hP hz hu hi

/-- Proposition 24.2.7(2): If `z v u i` is Pappian and `v ∉ {z, i}`, then `z u v i`
is Pappian. -/
theorem IsPappianQuad.swap_vu (hPS : IsProjectiveSpace X) {z v u i : X}
    (h : IsPappianQuad z v u i) (hvz : v ≠ z) (hvi : v ≠ i) :
    IsPappianQuad z u v i := by
  have hq' : IsProjQuad z u v i := h.1.swap_vu hvz hvi
  rw [isPappianQuad_iff_fix hPS hq']
  intro P hP hz hv hi
  have hLzi : IsLine (line z i) := ⟨z, i, h.1.ne_zi, rfl⟩
  have hPdom : Prod.fst '' P = line z i := hP.dom_eq_line h.1.ne_zi hz hi
  have hPrng : Prod.snd '' P = line z i := hP.rng_eq_line h.1.ne_zi hz hi
  have hu_mem_zi : u ∈ line z i := by
    rw [h.1.line_zi_eq_zu]
    exact refl_right z u
  obtain ⟨⟨u₁, u'⟩, huu', rfl⟩ : u ∈ Prod.fst '' P := hPdom ▸ hu_mem_zi
  have hu'_mem_zi : u' ∈ line z i := hPrng ▸ ⟨(u₁, u'), huu', rfl⟩
  have hu'_ne_z : u' ≠ z := fun hEq => h.1.ne_zu.symm (hP.1.2 u₁ z z (hEq ▸ huu') hz)
  have hu'_ne_i : u' ≠ i := fun hEq => h.1.ne_ui (hP.1.2 u₁ i i (hEq ▸ huu') hi)
  -- Pick a point `j ∉ line z i` and set `L = line z j`.
  have hne_univ : line z i ≠ Set.univ := by
    intro hEq
    have h2 : rank (Set.univ : Set X) = 2 := by
      rw [← hEq]
      exact (isLine_iff_isFlat_and_rank_eq_two (line z i)).mp hLzi |>.2
    have h3 : (3 : Cardinal.{u}) ≤ 2 := h2 ▸ hPS.three_le_rank
    norm_num at h3
  obtain ⟨j, hj_not_zi⟩ : ∃ j : X, j ∉ line z i := by
    by_contra hall
    push Not at hall
    exact hne_univ (Set.eq_univ_of_forall hall)
  have hzj : z ≠ j := fun hEq => hj_not_zi (hEq ▸ refl_left z i)
  have hij : i ≠ j := fun hEq => hj_not_zi (hEq ▸ refl_right z i)
  set L : Set X := line z j
  have hL : IsLine L := ⟨z, j, hzj, rfl⟩
  have hL_ne_zi : L ≠ line z i := fun hEq => hj_not_zi (hEq ▸ refl_right z j)
  have hL_inter_zi : L ∩ line z i = {z} := by
    ext a
    constructor
    · rintro ⟨haL, hazi⟩
      by_contra haz
      have hEq : line z i = L := by
        rw [← line_eq_of_mem (refl_left z i) hazi (Ne.symm haz),
            line_eq_of_mem (refl_left z j) haL (Ne.symm haz)]
      exact hL_ne_zi hEq.symm
    · rintro rfl
      exact ⟨refl_left a j, refl_left a i⟩
  set P₀ : Set X := flatHull (insert j (line z i))
  have hP₀ : IsPlane P₀ := isPlane_flatHull_insert hLzi hj_not_zi
  have hzi_sub : line z i ⊆ P₀ :=
    (Set.subset_insert j (line z i)).trans (subset_flatHull _)
  have hj_P₀ : j ∈ P₀ := subset_flatHull _ (Set.mem_insert j _)
  have hL_sub : L ⊆ P₀ := hP₀.1 z (hzi_sub (refl_left z i)) j hj_P₀
  have hij_sub : line i j ⊆ P₀ := hP₀.1 i (hzi_sub (refl_right z i)) j hj_P₀
  have hP₀_eq : P₀ = flatHull (line z i ∪ L) := by
    apply le_antisymm
    · refine flatHull_minimal (isFlat_flatHull _) ?_
      rintro x (rfl | hx)
      · exact subset_flatHull _ (Or.inr (refl_right z x))
      · exact subset_flatHull _ (Or.inl hx)
    · exact flatHull_minimal hP₀.1 (Set.union_subset hzi_sub hL_sub)
  -- Pick a third point `c ∈ line i j \ {i, j}`.
  obtain ⟨c, hc_ij, hci, hcj⟩ := hPS.isLong_three.exists_third_point hij
  have hc_not_zi : c ∉ line z i := by
    intro hc_zi
    have hEq : line i c = line z i := line_eq_of_mem (refl_right z i) hc_zi hci.symm
    exact hj_not_zi (hEq ▸ mem_line_right_of_mem hc_ij hci.symm)
  have hc_not_L : c ∉ L := by
    intro hc_L
    have hEq : line j c = L := line_eq_of_mem (refl_right z j) hc_L hcj.symm
    have hi_L : i ∈ L := hEq ▸ mem_line_left_of_mem hc_ij hcj.symm
    have : i ∈ L ∩ line z i := ⟨hi_L, refl_right z i⟩
    rw [hL_inter_zi] at this
    exact h.1.ne_zi (Set.mem_singleton_iff.mp this).symm
  have hcop : Coplanar (line z i) L := by
    refine ⟨hLzi, hL, ?_⟩
    rw [← rank_flatHull, ← hP₀_eq]
    exact le_of_eq hP₀.2
  have hc_hull : c ∈ flatHull (line z i ∪ L) := hP₀_eq ▸ hij_sub hc_ij
  -- Line perspectivity `C` from `line z i` to `L` with center `c`.
  set C : Set (X × X) := centralProjRel (line z i) L c
  obtain ⟨hC_persp, hC_dom, hC_rng⟩ :=
    centralProjRel_isLinePerspectivityWith hPS.isProjective hcop hc_hull hc_not_zi hc_not_L
  have hCz : (z, z) ∈ C :=
    centralProjRel_self_of_mem_inter ⟨refl_left z i, refl_left z j⟩
  have hCi : (i, j) ∈ C := by
    refine ⟨refl_right z i, refl_right z j, ?_⟩
    rw [line_comm]
    exact mem_line_right_of_mem hc_ij hci.symm
  obtain ⟨⟨u'₁, w'⟩, hCw', rfl⟩ : u' ∈ Prod.fst '' C := hC_dom ▸ hu'_mem_zi
  obtain ⟨⟨v₁, v'⟩, hCv', rfl⟩ : v ∈ Prod.fst '' C := hC_dom ▸ h.1.mem_line_zi
  have hw'_L : w' ∈ L := hC_rng ▸ ⟨(u'₁, w'), hCw', rfl⟩
  have hv'_L : v' ∈ L := hC_rng ▸ ⟨(v₁, v'), hCv', rfl⟩
  have hw'_ne_z : w' ≠ z := by
    intro hEq; rw [hEq] at hCw'
    exact hu'_ne_z (hC_persp.props.1.2 u'₁ z z hCw' hCz)
  have hw'_ne_j : w' ≠ j := by
    intro hEq; rw [hEq] at hCw'
    exact hu'_ne_i (hC_persp.props.1.2 u'₁ i j hCw' hCi)
  have hv'_ne_z : v' ≠ z := by
    intro hEq; rw [hEq] at hCv'
    exact hvz (hC_persp.props.1.2 v₁ z z hCv' hCz)
  have hu_ne_w' : u₁ ≠ w' := by
    intro hEq
    have : w' ∈ L ∩ line z i := ⟨hw'_L, hEq ▸ hu_mem_zi⟩
    rw [hL_inter_zi] at this
    exact hw'_ne_z (Set.mem_singleton_iff.mp this)
  -- Intersect `line u₁ w'` and `line i j` in the plane `P₀` to get `c'`.
  have huw'_sub : line u₁ w' ⊆ P₀ := hP₀.1 u₁ (hzi_sub hu_mem_zi) w' (hL_sub hw'_L)
  have huw'_ne_ij : line u₁ w' ≠ line i j := by
    intro hEq
    have hu_ij : u₁ ∈ line i j := hEq ▸ refl_left u₁ w'
    have hEq2 : line i u₁ = line i j := line_eq_of_mem (refl_left i j) hu_ij h.1.ne_ui.symm
    have hEq3 : line i u₁ = line z i := line_eq_of_mem (refl_right z i) hu_mem_zi h.1.ne_ui.symm
    exact hj_not_zi (hEq3 ▸ hEq2 ▸ refl_right i j)
  obtain ⟨c', hc'_inter⟩ := projective_inter_unique_of_subset_plane hPS.isProjective hP₀
    ⟨u₁, w', hu_ne_w', rfl⟩ ⟨i, j, hij, rfl⟩ huw'_sub hij_sub huw'_ne_ij
  have hc'_mem : c' ∈ line u₁ w' ∩ line i j := hc'_inter ▸ Set.mem_singleton c'
  have hc'_not_zi : c' ∉ line z i := by
    intro hc'_zi
    have hci' : c' = i := by
      by_contra hne
      have hEq : line i c' = line z i := line_eq_of_mem (refl_right z i) hc'_zi (Ne.symm hne)
      exact hj_not_zi (hEq ▸ mem_line_right_of_mem hc'_mem.2 (Ne.symm hne))
    subst hci'
    have hw'_zi : w' ∈ line z c' := by
      have hEq : line u₁ c' = line z c' := line_eq_of_mem hu_mem_zi (refl_right z c') h.1.ne_ui
      exact hEq ▸ mem_line_right_of_mem hc'_mem.1 h.1.ne_ui
    have : w' ∈ L ∩ line z c' := ⟨hw'_L, hw'_zi⟩
    rw [hL_inter_zi] at this
    exact hw'_ne_z (Set.mem_singleton_iff.mp this)
  have hc'_not_L : c' ∉ L := by
    intro hc'_L
    have hcj' : c' = j := by
      by_contra hne
      have hEq : line j c' = L := line_eq_of_mem (refl_right z j) hc'_L (Ne.symm hne)
      have hi_L : i ∈ L := hEq ▸ mem_line_left_of_mem hc'_mem.2 (Ne.symm hne)
      have : i ∈ L ∩ line z i := ⟨hi_L, refl_right z i⟩
      rw [hL_inter_zi] at this
      exact h.1.ne_zi (Set.mem_singleton_iff.mp this).symm
    subst hcj'
    have hu_L : u₁ ∈ L := by
      have hEq : line w' c' = L := line_eq_of_mem hw'_L (refl_right z c') hw'_ne_j
      exact hEq ▸ mem_line_left_of_mem hc'_mem.1 hw'_ne_j
    have : u₁ ∈ L ∩ line z i := ⟨hu_L, hu_mem_zi⟩
    rw [hL_inter_zi] at this
    exact h.1.ne_zu (Set.mem_singleton_iff.mp this).symm
  have hcop' : Coplanar L (line z i) := ⟨hL, hLzi, Set.union_comm L (line z i) ▸ hcop.2.2⟩
  have hc'_hull : c' ∈ flatHull (L ∪ line z i) := by
    rw [Set.union_comm, ← hP₀_eq]
    exact hij_sub hc'_mem.2
  -- Line perspectivity `C'` from `L` to `line z i` with center `c'`.
  set C' : Set (X × X) := centralProjRel L (line z i) c'
  obtain ⟨hC'_persp, hC'_dom, hC'_rng⟩ :=
    centralProjRel_isLinePerspectivityWith hPS.isProjective hcop' hc'_hull hc'_not_L hc'_not_zi
  have hC'z : (z, z) ∈ C' :=
    centralProjRel_self_of_mem_inter ⟨refl_left z j, refl_left z i⟩
  have hC'j : (j, i) ∈ C' := by
    refine ⟨refl_right z j, refl_right z i, ?_⟩
    have hc'j : c' ≠ j := fun hEq => hc'_not_L (hEq ▸ refl_right z j)
    exact mem_line_left_of_mem' hc'_mem.2 hc'j
  have hC'w' : (w', u₁) ∈ C' := by
    refine ⟨hw'_L, hu_mem_zi, ?_⟩
    have hc'w' : c' ≠ w' := fun hEq => hc'_not_L (hEq ▸ hw'_L)
    exact mem_line_left_of_mem' hc'_mem.1 hc'w'
  -- Form `Q = C' ∘ C ∘ P`; it fixes `z, u₁, i`, hence fixes `v₁`.
  have hCP : IsLineProjectivity (relComp C P) :=
    hC_persp.isLinePerspectivity.isLineProjectivity.comp hP (hPrng.trans hC_dom.symm)
  have hCP_rng : Prod.snd '' relComp C P = L :=
    hCP.rng_eq_line hzj ⟨z, hz, hCz⟩ ⟨i, hi, hCi⟩
  have hQ : IsLineProjectivity (relComp C' (relComp C P)) :=
    hC'_persp.isLinePerspectivity.isLineProjectivity.comp hCP (hCP_rng.trans hC'_dom.symm)
  have hQv : (v₁, v₁) ∈ relComp C' (relComp C P) :=
    (isPappianQuad_iff_fix hPS h.1).mp h _ hQ
      ⟨z, ⟨z, hz, hCz⟩, hC'z⟩ ⟨w', ⟨u'₁, huu', hCw'⟩, hC'w'⟩ ⟨j, ⟨i, hi, hCi⟩, hC'j⟩
  rcases hQv with ⟨y, ⟨t, hvt, hty⟩, hyv⟩
  have htv : t = v₁ := hP.1.1 v₁ t v₁ hvt hv
  have hyv' : y = v' := hC_persp.props.1.1 v₁ y v' (htv ▸ hty) hCv'
  have hC'v' : (v', v₁) ∈ C' := hyv' ▸ hyv
  -- Both `c` and `c'` lie on `line v₁ v'`, forcing `c' = c`.
  have hv_ne_v' : v₁ ≠ v' := by
    intro hEq
    have : v' ∈ L ∩ line z i := ⟨hv'_L, hEq ▸ h.1.mem_line_zi⟩
    rw [hL_inter_zi] at this
    exact hv'_ne_z (Set.mem_singleton_iff.mp this)
  have hc_vv' : c ∈ line v₁ v' := mem_line_left_of_mem hCv'.2.2 hv_ne_v'
  have hc'_vv' : c' ∈ line v₁ v' := mem_line_left_of_mem' hC'v'.2.2 hv_ne_v'
  have hcc' : c = c' := by
    by_contra hne
    have hEq1 : line c c' = line v₁ v' := line_eq_of_mem hc_vv' hc'_vv' hne
    have hEq2 : line c c' = line i j := line_eq_of_mem hc_ij hc'_mem.2 hne
    have hv_ij : v₁ ∈ line i j := hEq2 ▸ hEq1 ▸ refl_left v₁ v'
    have hEq3 : line i v₁ = line i j := line_eq_of_mem (refl_left i j) hv_ij hvi.symm
    have hEq4 : line i v₁ = line z i :=
      line_eq_of_mem (refl_right z i) h.1.mem_line_zi hvi.symm
    exact hj_not_zi (hEq4 ▸ hEq3 ▸ refl_right i j)
  -- Since `c = c'`, `C' = relInv C`, so `(u₁, w') ∈ C`, hence `u'₁ = u₁`.
  have hCuw' : (u₁, w') ∈ C := by
    have hC'_inv : C' = relInv C := by
      rw [show C' = centralProjRel L (line z i) c from hcc' ▸ rfl,
          ← relInv_centralProjRel hc_not_zi hc_not_L]
    rw [hC'_inv] at hC'w'
    exact hC'w'
  have hu'u : u'₁ = u₁ := hC_persp.props.1.2 u'₁ u₁ w' hCw' hCuw'
  exact hu'u ▸ huu'

/-- Claim 24.2.9: Permuting the reference triple `{z, u, i}` preserves Pappianness. -/
theorem IsPappianQuad.perm_ref (hPS : IsProjectiveSpace X) {z v u i a c d : X}
    (h : IsPappianQuad z v u i) (hq' : IsProjQuad a v c d)
    (hset : ({a, c, d} : Set X) = {z, u, i}) : IsPappianQuad a v c d := by
  rw [isPappianQuad_iff_fix hPS hq']
  intro P hP ha hc hd
  have hfix_mem : ∀ x ∈ ({z, u, i} : Set X), (x, x) ∈ P := by
    intro x hx
    rw [← hset] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact (isPappianQuad_iff_fix hPS h.1).mp h P hP
    (hfix_mem z (by simp)) (hfix_mem u (by simp)) (hfix_mem i (by simp))

/-- Corollary 24.2.8: Any permutation of a 4-element Pappian line quadruple is Pappian. -/
theorem IsPappianQuad.perm_four (hPS : IsProjectiveSpace X) {z v u i a b c d : X}
    (h : IsPappianQuad z v u i) (hvz : v ≠ z) (hvu : v ≠ u) (hvi : v ≠ i)
    (hq' : IsProjQuad a b c d) (hset : ({a, b, c, d} : Set X) = {z, v, u, i}) :
    IsPappianQuad a b c d := by
  by_cases hbd : b = a ∨ b = c ∨ b = d
  · exact isPappianQuad_of_mem_triple hPS hq'.1 hbd
  push Not at hbd
  rcases hbd with ⟨hba, hbc, hbd⟩
  have hset_sdiff : ∀ x : X, x ∈ ({z, v, u, i} : Set X) →
      x = b → ({a, c, d} : Set X) = ({z, v, u, i} : Set X) \ {x} := by
    intro x _ hxb
    subst hxb
    ext y
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, ← hset, Set.mem_insert_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, hba.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hbc.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hbd.symm⟩
    · rintro ⟨(rfl | rfl | rfl | rfl), hne⟩
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hb_mem : b ∈ ({z, v, u, i} : Set X) :=
    hset ▸ Set.mem_insert_of_mem a (Set.mem_insert b _)
  rcases hb_mem with rfl | rfl | rfl | rfl
  · have h1 : IsPappianQuad u b v i := (h.swap_zu hPS).swap_vu hPS hvu hvi
    refine h1.perm_ref hPS hq' ?_
    rw [hset_sdiff b (by simp) rfl]
    ext y; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
      · exact absurd rfl hne
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h.1.ne_zu.symm⟩
      · exact ⟨Or.inr (Or.inl rfl), hvz⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h.1.ne_zi.symm⟩
  · refine h.perm_ref hPS hq' ?_
    rw [hset_sdiff b (by simp) rfl]
    ext y; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, hvz.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hvu.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hvi.symm⟩
  · have h1 : IsPappianQuad z b v i := h.swap_vu hPS hvz hvi
    refine h1.perm_ref hPS hq' ?_
    rw [hset_sdiff b (by simp) rfl]
    ext y; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hne
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, h.1.ne_zu⟩
      · exact ⟨Or.inr (Or.inl rfl), hvu⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h.1.ne_ui.symm⟩
  · have hq_zviu : IsProjQuad z v b u := by
      refine ⟨isCollinearTriple_iff_mem_line.mpr
        ⟨h.1.ne_zi, h.1.ne_zu, h.1.ne_ui.symm, ?_⟩, h.1.mem_line_zi⟩
      rw [h.1.line_zi_eq_zu]
      exact refl_right z u
    have h_zviu : IsPappianQuad z v b u := by
      refine h.perm_ref hPS hq_zviu ?_
      ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have h1 : IsPappianQuad z b v u := h_zviu.swap_vu hPS hvz hvu
    refine h1.perm_ref hPS hq' ?_
    rw [hset_sdiff b (by simp) rfl]
    ext y; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl hne
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, h.1.ne_zi⟩
      · exact ⟨Or.inr (Or.inl rfl), hvi⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h.1.ne_ui⟩

/-- Lemma 24.2.10: Compatibility of projective equivalence with multiplication. -/
theorem projEquiv_trans_mid (hPS : IsProjectiveSpace X) {z a b u i o x y e j : X}
    (hq1 : IsProjQuad z a b i) (hq2 : IsProjQuad z b u i)
    (hq3 : IsProjQuad o x y j) (hq4 : IsProjQuad o y e j)
    (heq1 : ProjEquiv z a b i o x y j) (heq2 : ProjEquiv z b u i o y e j)
    (hPap : IsPappianQuad z a b i ∨ IsPappianQuad z b u i) :
    IsProjQuad z a u i ∧ IsProjQuad o x e j ∧ ProjEquiv z a u i o x e j := by
  have hza : a ∈ line z u := by
    rw [← hq2.line_zi_eq_zu]
    exact hq1.mem_line_zi
  have hox : x ∈ line o e := by
    rw [← hq4.line_zi_eq_zu]
    exact hq3.mem_line_zi
  refine ⟨⟨hq2.1, hza⟩, ⟨hq4.1, hox⟩, ?_⟩
  rcases heq1 with ⟨P, hP, hpz, hpa, hpb, hpi⟩
  rcases heq2 with ⟨Q, hQ, hqz, hqb, hqu, hqi⟩
  have hmid : Prod.snd '' P = Prod.fst '' relInv Q := by
    have hPrng : Prod.snd '' P = line o j := hP.rng_eq_line hq3.ne_zi hpz hpi
    have hQrng : Prod.snd '' Q = line o j := hQ.rng_eq_line hq4.ne_zi hqz hqi
    have hInvDom : Prod.fst '' relInv Q = Prod.snd '' Q := by
      ext t
      simp only [Set.mem_image, relInv, Set.mem_ofPred_eq, Prod.exists]
      exact ⟨fun ⟨s, r, h, hEq⟩ => ⟨r, s, h, hEq⟩, fun ⟨r, s, h, hEq⟩ => ⟨s, r, h, hEq⟩⟩
    rw [hInvDom, hPrng, hQrng]
  have hcomp : IsLineProjectivity (relComp (relInv Q) P) := hQ.relInv.comp hP hmid
  rcases hPap with hPap1 | hPap2
  · have haa : (a, a) ∈ relComp (relInv Q) P :=
      (isPappianQuad_iff_fix hPS hq1).mp hPap1 _ hcomp
        ⟨o, hpz, hqz⟩ ⟨y, hpb, hqb⟩ ⟨j, hpi, hqi⟩
    rcases haa with ⟨t, hpat, hqat⟩
    have htx : t = x := hP.1.1 a t x hpat hpa
    exact ⟨Q, hQ, hqz, htx ▸ hqat, hqu, hqi⟩
  · have hPap2' : IsPappianQuad z u b i := hPap2.swap_vu hPS hq1.ne_zu.symm hq1.ne_ui
    have huu : (u, u) ∈ relComp (relInv Q) P :=
      (isPappianQuad_iff_fix hPS hPap2'.1).mp hPap2' _ hcomp
        ⟨o, hpz, hqz⟩ ⟨y, hpb, hqb⟩ ⟨j, hpi, hqi⟩
    rcases huu with ⟨t, hput, hqut⟩
    have hte : t = e := hQ.1.1 u t e hqut hqu
    exact ⟨P, hP, hpz, hpa, hte ▸ hput, hpi⟩

end Liner
