import LeanGeom.Liner.LineAffinities.Desarguesian

/-!
# Homotheties versus Line Shears (§15.5)

This file formalizes §15.5 of *Liner Geometry*:
- `IsHomothety.comm_lineShear` (Theorem 15.5.1): if `H : X → X` is a homothety of an affine
  space `X` with center `o`, then `H ∘ R = R ∘ H` for every line shear `R` around `o`.
- `homothety_restrict_tfae` (Theorem 15.5.2, with Claims 15.5.3–15.5.4): characterization of
  restrictions of homotheties to a line `L` fixing `o ∈ L` via commutation with compositions of
  line shears around `o`.
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- **Theorem 15.5.1.** Let `X` be an affine space and `H : X → X` be a homothety of `X` with
center `o`. Then `H ∘ R = R ∘ H` for every line shear `R` in `X` around `o`. -/
theorem IsHomothety.comm_lineShear (hAffSp : IsAffineSpace X)
    {H : LinerEquiv X X} (hH : IsHomothety H) {o : X} (hHo : H o = o)
    {R : Set (X × X)} (hR : IsLineShear R) (hoR : (o, o) ∈ R) :
    relComp (funGraph H) R = relComp R (funGraph H) := by
  obtain ⟨⟨⟨d, hRd⟩, hdom, hrng⟩, _⟩ := hR
  have hH_dom : H '' (Prod.fst '' R) = Prod.fst '' R :=
    (isParallel_iff_eq_of_inter_nonempty
      (H.isFlatFun.1 _ (isFlat_of_isLine hdom)) (isFlat_of_isLine hdom)
      ⟨o, ⟨o, ⟨(o, o), hoR, rfl⟩, hHo⟩, ⟨(o, o), hoR, rfl⟩⟩).mp
      (hH.isDilation _ hdom)
  have hH_rng : H '' (Prod.snd '' R) = Prod.snd '' R :=
    (isParallel_iff_eq_of_inter_nonempty
      (H.isFlatFun.1 _ (isFlat_of_isLine hrng)) (isFlat_of_isLine hrng)
      ⟨o, ⟨o, ⟨(o, o), hoR, rfl⟩, hHo⟩, ⟨(o, o), hoR, rfl⟩⟩).mp
      (hH.isDilation _ hrng)
  have hmap : ∀ (G : LinerEquiv X X), IsDilation G →
      G '' (Prod.fst '' R) = Prod.fst '' R → G '' (Prod.snd '' R) = Prod.snd '' R →
      ∀ x y : X, (x, y) ∈ R → (G x, G y) ∈ R := by
    intro G hGd hG_dom hG_rng x y hxy
    have hxG : G x ∈ Prod.fst '' R := hG_dom ▸ ⟨x, ⟨(x, y), hxy, rfl⟩, rfl⟩
    have hyG : G y ∈ Prod.snd '' R := hG_rng ▸ ⟨y, ⟨(x, y), hxy, rfl⟩, rfl⟩
    by_cases hxy_eq : x = y
    · subst hxy_eq
      exact hRd.2.symm ▸ ⟨hxG, hyG, rfl⟩
    · have hdir_eq : dirLine x d = line x y := by
        have hmem : y ∈ dirLine x d := dirLine_eq_iff.mp (hRd.2 ▸ hxy).2.2
        exact ((dirLine_isLine x d).line_eq (mem_dirLine x d) hmem hxy_eq).symm
      have hpar_G : IsParallel (line (G x) (G y)) (dirLine x d) := by
        rw [hdir_eq, ← G.image_line x y]
        exact hGd (line x y) ⟨x, y, hxy_eq, rfl⟩
      have hpar_Gx : IsParallel (line (G x) (G y)) (dirLine (G x) d) :=
        isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          (isFlat_line (G x) (G y)) (isFlat_of_isLine (dirLine_isLine x d))
          (isFlat_of_isLine (dirLine_isLine (G x) d)) hpar_G (dirLine_isParallel x (G x) d)
      have hline_eq : line (G x) (G y) = dirLine (G x) d :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line (G x) (G y))
          (isFlat_of_isLine (dirLine_isLine (G x) d))
          ⟨G x, refl_left (G x) (G y), mem_dirLine (G x) d⟩).mp hpar_Gx
      exact hRd.2.symm ▸ ⟨hxG, hyG, dirLine_eq_iff.mpr (hline_eq ▸ refl_right (G x) (G y))⟩
  have hHinv_dom : (H⁻¹ : LinerEquiv X X) '' (Prod.fst '' R) = Prod.fst '' R := by
    conv_lhs => rw [← hH_dom]
    rw [← LinerEquiv.mul_image, inv_mul_cancel, LinerEquiv.one_image]
  have hHinv_rng : (H⁻¹ : LinerEquiv X X) '' (Prod.snd '' R) = Prod.snd '' R := by
    conv_lhs => rw [← hH_rng]
    rw [← LinerEquiv.mul_image, inv_mul_cancel, LinerEquiv.one_image]
  ext ⟨x, z⟩
  constructor
  · rintro ⟨y, hxy, hyz⟩
    change z = H y at hyz
    subst hyz
    exact ⟨H x, rfl, hmap H hH.isDilation hH_dom hH_rng x y hxy⟩
  · rintro ⟨w, hxw, hwz⟩
    change w = H x at hxw
    subst hxw
    have h1 := hmap H⁻¹ hH.isDilation.inv hHinv_dom hHinv_rng (H x) z hwz
    have hHx : (H⁻¹ : LinerEquiv X X) (H x) = x := H.toEquiv.symm_apply_apply x
    rw [hHx] at h1
    refine ⟨(H⁻¹ : LinerEquiv X X) z, h1, ?_⟩
    dsimp only [funGraph]
    exact (H.apply_symm_apply z).symm

private lemma exists_lineShear_to_line (hAffSp : IsAffineSpace X)
    {L : Set X} (hL : IsLine L) {o : X} (hoL : o ∈ L) {x : X} (hx : x ∉ L) :
    ∃ R : Set (X × X), IsLineShear R ∧ Prod.fst '' R = line o x ∧ Prod.snd '' R = L := by
  have hxo : x ≠ o := fun h => hx (h ▸ hoL)
  have hox : IsLine (line o x) := ⟨o, x, hxo.symm, rfl⟩
  have hne : line o x ≠ L := fun h => hx (h ▸ refl_right o x)
  have hconc : Concurrent (line o x) L :=
    Concurrent.of_inter_nonempty_ne hox hL hne ⟨o, refl_left o x, hoL⟩
  obtain ⟨a, haL, hao⟩ := hL.exists_ne o
  have ha_not : a ∉ line o x := fun h => hao (hconc.2.2.unique ⟨h, haL⟩ ⟨refl_left o x, hoL⟩)
  obtain ⟨R, ⟨hR, hR_dom, hR_rng, _, _⟩, _⟩ :=
    existsUnique_lineShear_of_concurrent hAffSp hconc ⟨refl_left o x, hoL⟩
      (refl_right o x) hx haL ha_not
  exact ⟨R, hR, hR_dom, hR_rng⟩

private lemma exists_mem_conj_of_shear {L : Set X} {o x : X} {A R : Set (X × X)}
    (hA_dom : Prod.fst '' A = L) (hA_rng : Prod.snd '' A = L)
    (hR_dom : Prod.fst '' R = line o x) (hR_rng : Prod.snd '' R = L) :
    ∃ y, (x, y) ∈ relComp (relInv R) (relComp A R) := by
  obtain ⟨⟨x₀, z⟩, hxz, rfl⟩ :=
    (show x ∈ Prod.fst '' R from hR_dom.symm ▸ (refl_right o x : x ∈ line o x))
  have hzL : z ∈ Prod.fst '' A := hA_dom.symm ▸ hR_rng ▸ ⟨(x₀, z), hxz, rfl⟩
  obtain ⟨⟨z₀, w⟩, hzw, hzeq⟩ := hzL
  dsimp only at hzeq; subst hzeq
  have hwL : w ∈ Prod.snd '' R := hR_rng.symm ▸ hA_rng ▸ ⟨(z₀, w), hzw, rfl⟩
  obtain ⟨⟨y, w₀⟩, hyw, hweq⟩ := hwL
  dsimp only at hweq; subst hweq
  exact ⟨y, ⟨w₀, ⟨z₀, hxz, hzw⟩, hyw⟩⟩

open Classical in
/-- Helper: given a bijection `A : L → L` with `(o, o) ∈ A`, extend `A` to a map `X → X` via
shears `line o x → L` (used in Theorem 15.5.2 `(3) → (1)`). -/
private noncomputable def homothetyExt (hAffSp : IsAffineSpace X)
    {L : Set X} (hL : IsLine L) {o : X} (hoL : o ∈ L)
    {A : Set (X × X)} (hA_dom : Prod.fst '' A = L) (hA_rng : Prod.snd '' A = L) (x : X) : X :=
  if hx : x ∈ L then
    Classical.choose (show ∃ y, (x, y) ∈ A by
      obtain ⟨⟨x₀, y⟩, hxy, rfl⟩ := hA_dom.symm ▸ hx; exact ⟨y, hxy⟩)
  else
    let hR := Classical.choose_spec (exists_lineShear_to_line hAffSp hL hoL hx)
    Classical.choose (exists_mem_conj_of_shear hA_dom hA_rng hR.2.1 hR.2.2)

private lemma homothetyExt_mem_of_mem (hAffSp : IsAffineSpace X)
    {L : Set X} (hL : IsLine L) {o : X} (hoL : o ∈ L)
    {A : Set (X × X)} (hA_dom : Prod.fst '' A = L) (hA_rng : Prod.snd '' A = L)
    {x : X} (hx : x ∈ L) :
    (x, homothetyExt hAffSp hL hoL hA_dom hA_rng x) ∈ A := by
  classical
  unfold homothetyExt
  rw [dite_eq_left hx]
  exact Classical.choose_spec (show ∃ y, (x, y) ∈ A by
    obtain ⟨⟨x₀, y⟩, hxy, rfl⟩ := hA_dom.symm ▸ hx; exact ⟨y, hxy⟩)

private lemma homothetyExt_mem_conj (hAffSp : IsAffineSpace X)
    {L : Set X} (hL : IsLine L) {o : X} (hoL : o ∈ L)
    {A : Set (X × X)} (hA_dom : Prod.fst '' A = L) (hA_rng : Prod.snd '' A = L)
    (h3 : ∀ (Λ : Set X), IsLine Λ → L ∩ Λ = {o} →
      ∀ (P R : Set (X × X)), IsLineShear P → IsLineShear R →
        Prod.fst '' P = Λ → Prod.snd '' P = L → Prod.fst '' R = Λ → Prod.snd '' R = L →
        relComp (relInv P) (relComp A P) = relComp (relInv R) (relComp A R))
    {x : X} (hx : x ∉ L) {R : Set (X × X)} (hR : IsLineShear R)
    (hR_dom : Prod.fst '' R = line o x) (hR_rng : Prod.snd '' R = L) :
    (x, homothetyExt hAffSp hL hoL hA_dom hA_rng x) ∈ relComp (relInv R) (relComp A R) := by
  classical
  have hxo : x ≠ o := fun h => hx (h ▸ hoL)
  have hox : IsLine (line o x) := ⟨o, x, hxo.symm, rfl⟩
  have hne : line o x ≠ L := fun h => hx (h ▸ refl_right o x)
  have hconc : Concurrent (line o x) L :=
    Concurrent.of_inter_nonempty_ne hox hL hne ⟨o, refl_left o x, hoL⟩
  have hinter : L ∩ line o x = {o} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hzL, hzox⟩ => hconc.2.2.unique ⟨hzox, hzL⟩ ⟨refl_left o x, hoL⟩,
      fun h => h.symm ▸ ⟨hoL, refl_left o x⟩⟩
  unfold homothetyExt
  rw [dite_eq_right hx]
  have hR₀ := Classical.choose_spec (exists_lineShear_to_line hAffSp hL hoL hx)
  have hspec := Classical.choose_spec (exists_mem_conj_of_shear hA_dom hA_rng hR₀.2.1 hR₀.2.2)
  have heq := h3 (line o x) hox hinter _ R hR₀.1 hR hR₀.2.1 hR₀.2.2 hR_dom hR_rng
  exact heq ▸ hspec

/-- Helper: `homothetyExt` maps `x` into `line o x`. -/
private lemma homothetyExt_mem_line (hAffSp : IsAffineSpace X)
    {L : Set X} (hL : IsLine L) {o : X} (hoL : o ∈ L)
    {A : Set (X × X)} (hA_inj : IsPartialInj A)
    (hA_dom : Prod.fst '' A = L) (hA_rng : Prod.snd '' A = L) (hoA : (o, o) ∈ A)
    (h3 : ∀ (Λ : Set X), IsLine Λ → L ∩ Λ = {o} →
      ∀ (P R : Set (X × X)), IsLineShear P → IsLineShear R →
        Prod.fst '' P = Λ → Prod.snd '' P = L → Prod.fst '' R = Λ → Prod.snd '' R = L →
        relComp (relInv P) (relComp A P) = relComp (relInv R) (relComp A R))
    (x : X) :
    homothetyExt hAffSp hL hoL hA_dom hA_rng x ∈ line o x := by
  by_cases hx : x ∈ L
  · by_cases hxo : x = o
    · subst hxo
      have h1 := homothetyExt_mem_of_mem hAffSp hL hoL hA_dom hA_rng hoL
      have h2 := hA_inj.1 x _ x h1 hoA
      rw [h2]; exact refl_left x x
    · have h1 := homothetyExt_mem_of_mem hAffSp hL hoL hA_dom hA_rng hx
      have h2 : homothetyExt hAffSp hL hoL hA_dom hA_rng x ∈ L :=
        hA_rng.subset ⟨(x, homothetyExt hAffSp hL hoL hA_dom hA_rng x), h1, rfl⟩
      rw [hL.line_eq hoL hx (Ne.symm hxo)]; exact h2
  · have hxo : x ≠ o := fun h => hx (h ▸ hoL)
    have hox : IsLine (line o x) := ⟨o, x, hxo.symm, rfl⟩
    have hne : line o x ≠ L := fun h => hx (h ▸ refl_right o x)
    have hconc : Concurrent (line o x) L :=
      Concurrent.of_inter_nonempty_ne hox hL hne ⟨o, refl_left o x, hoL⟩
    obtain ⟨a, haL, hao⟩ := hL.exists_ne o
    have ha_not : a ∉ line o x := fun h => hao (hconc.2.2.unique ⟨h, haL⟩ ⟨refl_left o x, hoL⟩)
    obtain ⟨R, ⟨hR, hR_dom, hR_rng, _, _⟩, _⟩ :=
      existsUnique_lineShear_of_concurrent hAffSp hconc ⟨refl_left o x, hoL⟩
        (refl_right o x) hx haL ha_not
    obtain ⟨w, _, hwy⟩ := homothetyExt_mem_conj hAffSp hL hoL hA_dom hA_rng h3 hx hR hR_dom hR_rng
    exact hR_dom ▸ ⟨(_, w), hwy, rfl⟩

/-- Helper: `homothetyExt` of `relInv A` is a two-sided inverse to `homothetyExt` of `A`
(Claim 15.5.3). -/
private lemma homothetyExt_left_inv (hAffSp : IsAffineSpace X)
    {L : Set X} (hL : IsLine L) {o : X} (hoL : o ∈ L)
    {A : Set (X × X)} (hA_inj : IsPartialInj A)
    (hA_dom : Prod.fst '' A = L) (hA_rng : Prod.snd '' A = L) (hoA : (o, o) ∈ A)
    (h3 : ∀ (Λ : Set X), IsLine Λ → L ∩ Λ = {o} →
      ∀ (P R : Set (X × X)), IsLineShear P → IsLineShear R →
        Prod.fst '' P = Λ → Prod.snd '' P = L → Prod.fst '' R = Λ → Prod.snd '' R = L →
        relComp (relInv P) (relComp A P) = relComp (relInv R) (relComp A R))
    (x : X) :
    homothetyExt hAffSp hL hoL ((relInv_fst_image A).trans hA_rng)
      ((relInv_snd_image A).trans hA_dom) (homothetyExt hAffSp hL hoL hA_dom hA_rng x) = x := by
  set H := homothetyExt hAffSp hL hoL hA_dom hA_rng
  have hAinv_dom : Prod.fst '' relInv A = L := (relInv_fst_image A).trans hA_rng
  have hAinv_rng : Prod.snd '' relInv A = L := (relInv_snd_image A).trans hA_dom
  set H' := homothetyExt hAffSp hL hoL hAinv_dom hAinv_rng
  have h3_inv : ∀ (Λ : Set X), IsLine Λ → L ∩ Λ = {o} →
      ∀ (P R : Set (X × X)), IsLineShear P → IsLineShear R →
        Prod.fst '' P = Λ → Prod.snd '' P = L → Prod.fst '' R = Λ → Prod.snd '' R = L →
        relComp (relInv P) (relComp (relInv A) P) = relComp (relInv R) (relComp (relInv A) R) := by
    intro Λ hΛ hinter P R hP hR hP_dom hP_rng hR_dom hR_rng
    have heq := congrArg relInv (h3 Λ hΛ hinter P R hP hR hP_dom hP_rng hR_dom hR_rng)
    simp only [relInv_relComp] at heq
    have hinv_inv : ∀ S : Set (X × X), relInv (relInv S) = S := fun S => by ext ⟨a, b⟩; rfl
    rw [hinv_inv, hinv_inv, relComp_assoc, relComp_assoc] at heq
    exact heq
  by_cases hxL : x ∈ L
  · have h1 : (x, H x) ∈ A := homothetyExt_mem_of_mem hAffSp hL hoL hA_dom hA_rng hxL
    have hHxL : H x ∈ L := hA_rng ▸ ⟨(x, H x), h1, rfl⟩
    have h2 : (H x, H' (H x)) ∈ relInv A :=
      homothetyExt_mem_of_mem hAffSp hL hoL hAinv_dom hAinv_rng hHxL
    exact hA_inj.2 (H' (H x)) x (H x) h2 h1
  · have hxo : x ≠ o := fun h => hxL (h ▸ hoL)
    have hox : IsLine (line o x) := ⟨o, x, hxo.symm, rfl⟩
    have hne : line o x ≠ L := fun h => hxL (h ▸ refl_right o x)
    have hconc : Concurrent (line o x) L :=
      Concurrent.of_inter_nonempty_ne hox hL hne ⟨o, refl_left o x, hoL⟩
    obtain ⟨a, haL, hao⟩ := hL.exists_ne o
    have ha_not : a ∉ line o x := fun h => hao (hconc.2.2.unique ⟨h, haL⟩ ⟨refl_left o x, hoL⟩)
    obtain ⟨R, ⟨hR, hR_dom, hR_rng, hoR, _⟩, _⟩ :=
      existsUnique_lineShear_of_concurrent hAffSp hconc ⟨refl_left o x, hoL⟩
        (refl_right o x) hxL haL ha_not
    have h1 := homothetyExt_mem_conj hAffSp hL hoL hA_dom hA_rng h3 hxL hR hR_dom hR_rng
    obtain ⟨w, ⟨z, hxz, hzw⟩, hH_w⟩ := h1
    have hHx_ne_o : H x ≠ o := by
      intro heq
      have hw_eq : w = o := (hR.1.isPartialInj hAffSp).1 o w o (heq ▸ hH_w) hoR
      have hz_eq : z = o := hA_inj.2 z o o (hw_eq ▸ hzw) hoA
      exact hxo ((hR.1.isPartialInj hAffSp).2 x o o (hz_eq ▸ hxz) hoR)
    have hHx_mem : H x ∈ line o x := hR_dom ▸ ⟨(H x, w), hH_w, rfl⟩
    have hline_eq : line o (H x) = line o x := hox.line_eq (refl_left o x) hHx_mem hHx_ne_o.symm
    have hHxL : H x ∉ L := fun h =>
      hHx_ne_o (hconc.2.2.unique ⟨hHx_mem, h⟩ ⟨refl_left o x, hoL⟩)
    have h2 := homothetyExt_mem_conj hAffSp hL hoL hAinv_dom hAinv_rng h3_inv hHxL hR
      (hR_dom.trans hline_eq.symm) hR_rng
    obtain ⟨z', ⟨w', hHx_w', hw'z'⟩, hH'_z'⟩ := h2
    have hw'_eq : w' = w := (hR.1.isPartialInj hAffSp).1 (H x) w' w hHx_w' hH_w
    subst hw'_eq
    have hz'_eq : z' = z := hA_inj.2 z' z w' hw'z' hzw
    subst hz'_eq
    exact (hR.1.isPartialInj hAffSp).2 (H' (H x)) x z' hH'_z' hxz

private lemma homothetyExt_parallel_of_mem_not_mem (hAffSp : IsAffineSpace X)
    {L : Set X} (hL : IsLine L) {o : X} (hoL : o ∈ L)
    {A : Set (X × X)} (hA_inj : IsPartialInj A)
    (hA_dom : Prod.fst '' A = L) (hA_rng : Prod.snd '' A = L) (hoA : (o, o) ∈ A)
    (h3 : ∀ (Λ : Set X), IsLine Λ → L ∩ Λ = {o} →
      ∀ (P R : Set (X × X)), IsLineShear P → IsLineShear R →
        Prod.fst '' P = Λ → Prod.snd '' P = L → Prod.fst '' R = Λ → Prod.snd '' R = L →
        relComp (relInv P) (relComp A P) = relComp (relInv R) (relComp A R))
    {a b : X} (haL : a ∈ L) (hao : a ≠ o) (hbL : b ∉ L) :
    IsParallel (line (homothetyExt hAffSp hL hoL hA_dom hA_rng a)
      (homothetyExt hAffSp hL hoL hA_dom hA_rng b)) (line a b) := by
  set H := homothetyExt hAffSp hL hoL hA_dom hA_rng
  have hH_inj : Function.Injective H := by
    intro u v huv
    have hu := homothetyExt_left_inv hAffSp hL hoL hA_inj hA_dom hA_rng hoA h3 u
    have hv := homothetyExt_left_inv hAffSp hL hoL hA_inj hA_dom hA_rng hoA h3 v
    dsimp only [H] at huv
    rw [huv] at hu; exact hu.symm.trans hv
  have hbo : b ≠ o := fun h => hbL (h ▸ hoL)
  have hob : IsLine (line o b) := ⟨o, b, hbo.symm, rfl⟩
  have hne : line o b ≠ L := fun h => hbL (h ▸ refl_right o b)
  have hconc : Concurrent (line o b) L :=
    Concurrent.of_inter_nonempty_ne hob hL hne ⟨o, refl_left o b, hoL⟩
  have ha_not : a ∉ line o b := fun h => hao (hconc.2.2.unique ⟨h, haL⟩ ⟨refl_left o b, hoL⟩)
  obtain ⟨R, ⟨hR, hR_dom, hR_rng, _, hbaR⟩, _⟩ :=
    existsUnique_lineShear_of_concurrent hAffSp hconc ⟨refl_left o b, hoL⟩
      (refl_right o b) hbL haL ha_not
  obtain ⟨⟨d, hRd⟩, _, _⟩ := hR.1
  obtain ⟨w, ⟨z, hbz, hzw⟩, hHb_w⟩ :=
    homothetyExt_mem_conj hAffSp hL hoL hA_dom hA_rng h3 hbL hR hR_dom hR_rng
  have hz_eq : z = a := hRd.1 b z a hbz hbaR
  subst hz_eq
  have hw_eq : w = H z :=
    hA_inj.1 z w (H z) hzw (homothetyExt_mem_of_mem hAffSp hL hoL hA_dom hA_rng haL)
  subst hw_eq
  have hba_ne : b ≠ z := fun h => hbL (h ▸ haL)
  have hHbHa_ne : H b ≠ H z := fun h => hba_ne (hH_inj h)
  have hdir1 : dirLine b d = line b z := by
    have hm : z ∈ dirLine b d := dirLine_eq_iff.mp (hRd.2 ▸ hbaR).2.2
    exact ((dirLine_isLine b d).line_eq (mem_dirLine b d) hm hba_ne).symm
  have hdir2 : dirLine (H b) d = line (H b) (H z) := by
    have hm : H z ∈ dirLine (H b) d := dirLine_eq_iff.mp (hRd.2 ▸ hHb_w).2.2
    exact ((dirLine_isLine (H b) d).line_eq (mem_dirLine (H b) d) hm hHbHa_ne).symm
  rw [line_comm (H z) (H b), line_comm z b, ← hdir1, ← hdir2]
  exact dirLine_isParallel (H b) b d

/-- Helper: `homothetyExt` maps every line `line x y` to a parallel line `line (H x) (H y)`
(Claim 15.5.4). -/
private lemma homothetyExt_parallel (hAffSp : IsAffineSpace X)
    {L : Set X} (hL : IsLine L) {o : X} (hoL : o ∈ L)
    {A : Set (X × X)} (hA_inj : IsPartialInj A)
    (hA_dom : Prod.fst '' A = L) (hA_rng : Prod.snd '' A = L) (hoA : (o, o) ∈ A)
    (h3 : ∀ (Λ : Set X), IsLine Λ → L ∩ Λ = {o} →
      ∀ (P R : Set (X × X)), IsLineShear P → IsLineShear R →
        Prod.fst '' P = Λ → Prod.snd '' P = L → Prod.fst '' R = Λ → Prod.snd '' R = L →
        relComp (relInv P) (relComp A P) = relComp (relInv R) (relComp A R))
    {x y : X} (hxy : x ≠ y) :
    IsParallel (line (homothetyExt hAffSp hL hoL hA_dom hA_rng x)
      (homothetyExt hAffSp hL hoL hA_dom hA_rng y)) (line x y) := by
  set H := homothetyExt hAffSp hL hoL hA_dom hA_rng
  have hHo : H o = o :=
    hA_inj.1 o (H o) o (homothetyExt_mem_of_mem hAffSp hL hoL hA_dom hA_rng hoL) hoA
  have hH_inj : Function.Injective H := by
    intro a b hab
    have ha := homothetyExt_left_inv hAffSp hL hoL hA_inj hA_dom hA_rng hoA h3 a
    have hb := homothetyExt_left_inv hAffSp hL hoL hA_inj hA_dom hA_rng hoA h3 b
    dsimp only [H] at hab
    rw [hab] at ha; exact ha.symm.trans hb
  have hHx_mem : H x ∈ line o x :=
    homothetyExt_mem_line hAffSp hL hoL hA_inj hA_dom hA_rng hoA h3 x
  have hHy_mem : H y ∈ line o y :=
    homothetyExt_mem_line hAffSp hL hoL hA_inj hA_dom hA_rng hoA h3 y
  have hHxy : H x ≠ H y := fun h => hxy (hH_inj h)
  -- Degenerate cases: x = o, y = o, or line o x = line o y
  by_cases hxo : x = o
  · subst hxo
    rw [hHo]
    have hHy_ne : H y ≠ x := fun h => hxy (hH_inj (hHo.trans h.symm))
    rw [line_eq_of_mem (refl_left x y) hHy_mem hHy_ne.symm]
    exact isParallel_refl _
  by_cases hyo : y = o
  · subst hyo
    rw [hHo]
    have hHx_ne : H x ≠ y := fun h => hxy (hH_inj (h.trans hHo.symm))
    rw [line_comm, line_eq_of_mem (refl_left y x) hHx_mem hHx_ne.symm, line_comm]
    exact isParallel_refl _
  by_cases hcol : line o x = line o y
  · have hxy_eq : line x y = line o x :=
      line_eq_of_mem (refl_right o x) (hcol ▸ refl_right o y) hxy
    have hHxy_eq : line (H x) (H y) = line o x :=
      line_eq_of_mem hHx_mem (hcol ▸ hHy_mem) hHxy
    rw [hxy_eq, hHxy_eq]; exact isParallel_refl _
  -- Helper for Case 1 (and Case 2 by symmetry): a ∈ L \ {o}, b ∉ L
  have hcase1 : ∀ a b : X, a ∈ L → a ≠ o → b ∉ L →
      IsParallel (line (H a) (H b)) (line a b) := by
    intro a b haL hao hbL
    have hbo : b ≠ o := fun h => hbL (h ▸ hoL)
    have hob : IsLine (line o b) := ⟨o, b, hbo.symm, rfl⟩
    have hne : line o b ≠ L := fun h => hbL (h ▸ refl_right o b)
    have hconc : Concurrent (line o b) L :=
      Concurrent.of_inter_nonempty_ne hob hL hne ⟨o, refl_left o b, hoL⟩
    have ha_not : a ∉ line o b := fun h => hao (hconc.2.2.unique ⟨h, haL⟩ ⟨refl_left o b, hoL⟩)
    obtain ⟨R, ⟨hR, hR_dom, hR_rng, _, hbaR⟩, _⟩ :=
      existsUnique_lineShear_of_concurrent hAffSp hconc ⟨refl_left o b, hoL⟩
        (refl_right o b) hbL haL ha_not
    obtain ⟨⟨d, hRd⟩, _, _⟩ := hR.1
    obtain ⟨w, ⟨z, hbz, hzw⟩, hHb_w⟩ :=
      homothetyExt_mem_conj hAffSp hL hoL hA_dom hA_rng h3 hbL hR hR_dom hR_rng
    have hz_eq : z = a := hRd.1 b z a hbz hbaR
    subst hz_eq
    have hw_eq : w = H z :=
      hA_inj.1 z w (H z) hzw (homothetyExt_mem_of_mem hAffSp hL hoL hA_dom hA_rng haL)
    subst hw_eq
    have hba_ne : b ≠ z := fun h => hbL (h ▸ haL)
    have hHbHa_ne : H b ≠ H z := fun h => hba_ne (hH_inj h)
    have hdir1 : dirLine b d = line b z := by
      have hm : z ∈ dirLine b d := dirLine_eq_iff.mp (hRd.2 ▸ hbaR).2.2
      exact ((dirLine_isLine b d).line_eq (mem_dirLine b d) hm hba_ne).symm
    have hdir2 : dirLine (H b) d = line (H b) (H z) := by
      have hm : H z ∈ dirLine (H b) d := dirLine_eq_iff.mp (hRd.2 ▸ hHb_w).2.2
      exact ((dirLine_isLine (H b) d).line_eq (mem_dirLine (H b) d) hm hHbHa_ne).symm
    rw [line_comm (H z) (H b), line_comm z b, ← hdir1, ← hdir2]
    exact dirLine_isParallel (H b) b d
  -- Case 1: x ∈ L
  by_cases hxL : x ∈ L
  · have hyL : y ∉ L := fun hyL => hcol ((hL.line_eq hoL hxL (Ne.symm hxo)).trans
      (hL.line_eq hoL hyL (Ne.symm hyo)).symm)
    exact hcase1 x y hxL hxo hyL
  -- Case 2: y ∈ L
  by_cases hyL : y ∈ L
  · rw [line_comm (H x) (H y), line_comm x y]
    exact hcase1 y x hyL hyo hxL
  -- Helper for Case 3 (given z ∈ line x y ∩ L)
  have hcase3 : ∀ z : X, z ∈ line x y → z ∈ L → IsParallel (line (H x) (H y)) (line x y) := by
    intro z hzxy hzL
    have hzo : z ≠ o := by
      intro heq; subst heq
      have h1 : line z x = line x y := line_eq_of_mem hzxy (refl_left x y) (Ne.symm hxo)
      have h2 : line z y = line x y := line_eq_of_mem hzxy (refl_right x y) (Ne.symm hyo)
      exact hcol (h1.trans h2.symm)
    have hpar_xz : IsParallel (line (H z) (H x)) (line z x) := hcase1 z x hzL hzo hxL
    have hpar_yz : IsParallel (line (H z) (H y)) (line z y) := hcase1 z y hzL hzo hyL
    have hzx_ne : z ≠ x := fun h => hxL (h ▸ hzL)
    have hzy_ne : z ≠ y := fun h => hyL (h ▸ hzL)
    have hzx_eq : line z x = line x y := line_eq_of_mem hzxy (refl_left x y) hzx_ne
    have hzy_eq : line z y = line x y := line_eq_of_mem hzxy (refl_right x y) hzy_ne
    rw [hzx_eq] at hpar_xz
    rw [hzy_eq] at hpar_yz
    have hpar_H : IsParallel (line (H z) (H x)) (line (H z) (H y)) :=
      isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        (isFlat_line (H z) (H x)) (isFlat_line x y) (isFlat_line (H z) (H y))
        hpar_xz (isParallel_symm hpar_yz)
    have hH_eq : line (H z) (H x) = line (H z) (H y) :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line (H z) (H x)) (isFlat_line (H z) (H y))
        ⟨H z, refl_left _ _, refl_left _ _⟩).mp hpar_H
    have hHxy_eq : line (H x) (H y) = line (H z) (H x) :=
      line_eq_of_mem (refl_right (H z) (H x)) (hH_eq ▸ refl_right (H z) (H y)) hHxy
    rw [hHxy_eq]; exact hpar_xz
  -- Case 3: line x y meets L
  by_cases hmeet : (line x y ∩ L).Nonempty
  · obtain ⟨z, hzxy, hzL⟩ := hmeet
    exact hcase3 z hzxy hzL
  -- Now line x y ∩ L = ∅
  have hdisj : line x y ∩ L = ∅ := Set.not_nonempty_iff_eq_empty.mp hmeet
  -- Case 4: line x y and L are coplanar
  by_cases hcopl : rank (L ∪ line x y) ≤ 3
  · have hpar_L : IsParallel L (line x y) :=
      (isParallel_lines_iff hAffSp.isKRanked_three hL ⟨x, y, hxy, rfl⟩).mpr
        ⟨hcopl, Or.inr (Set.inter_comm L (line x y) ▸ hdisj)⟩
    set P := flatHull (insert x L)
    have hP : IsPlane P := isPlane_flatHull_insert hL hxL
    have hLP : L ⊆ P := (Set.subset_insert x L).trans (subset_flatHull _)
    have hxyP : line x y ⊆ P := by
      have h1 := hpar_L.2 x (refl_left x y)
      exact h1
    have hHxP : H x ∈ P := by
      have hoxP : line o x ⊆ P := hP.1 o (hLP hoL) x (subset_flatHull _ (Set.mem_insert x L))
      exact hoxP hHx_mem
    have hHyP : H y ∈ P := by
      have hoyP : line o y ⊆ P := hP.1 o (hLP hoL) y (hxyP (refl_right x y))
      exact hoyP hHy_mem
    have hHxyP : line (H x) (H y) ⊆ P := hP.1 (H x) hHxP (H y) hHyP
    have hdisj' : line (H x) (H y) ∩ L = ∅ := by
      by_contra hne'
      obtain ⟨z', hz'xy, hz'L⟩ := Set.nonempty_iff_ne_empty.mpr hne'
      have hHx_ne_o : H x ≠ o := fun h => hxo (hH_inj (h.trans hHo.symm))
      have hHy_ne_o : H y ≠ o := fun h => hyo (hH_inj (h.trans hHo.symm))
      have hox_eq : line o (H x) = line o x :=
        line_eq_of_mem (refl_left o x) hHx_mem hHx_ne_o.symm
      have hoy_eq : line o (H y) = line o y :=
        line_eq_of_mem (refl_left o y) hHy_mem hHy_ne_o.symm
      have hz'o : z' ≠ o := by
        intro heq; subst heq
        have h1 : line z' (H x) = line (H x) (H y) :=
          line_eq_of_mem hz'xy (refl_left _ _) hHx_ne_o.symm
        have h2 : line z' (H y) = line (H x) (H y) :=
          line_eq_of_mem hz'xy (refl_right _ _) hHy_ne_o.symm
        exact hcol (hox_eq.symm.trans (h1.trans (h2.symm.trans hoy_eq)))
      -- Apply Case 1 to H⁻¹ on (z', H x) and (z', H y)
      have hAinv_dom : Prod.fst '' relInv A = L := (relInv_fst_image A).trans hA_rng
      have hAinv_rng : Prod.snd '' relInv A = L := (relInv_snd_image A).trans hA_dom
      have hAinv_inj : IsPartialInj (relInv A) :=
        ⟨fun a b₁ b₂ h₁ h₂ => hA_inj.2 b₁ b₂ a h₁ h₂,
         fun a₁ a₂ b h₁ h₂ => hA_inj.1 b a₁ a₂ h₁ h₂⟩
      have h3_inv : ∀ (Λ : Set X), IsLine Λ → L ∩ Λ = {o} →
          ∀ (P R : Set (X × X)), IsLineShear P → IsLineShear R →
            Prod.fst '' P = Λ → Prod.snd '' P = L → Prod.fst '' R = Λ → Prod.snd '' R = L →
            relComp (relInv P) (relComp (relInv A) P) =
              relComp (relInv R) (relComp (relInv A) R) := by
        intro Λ hΛ hinter P R hP hR hP_dom hP_rng hR_dom hR_rng
        have heq := congrArg relInv (h3 Λ hΛ hinter P R hP hR hP_dom hP_rng hR_dom hR_rng)
        simp only [relInv_relComp] at heq
        have hinv_inv : ∀ S : Set (X × X), relInv (relInv S) = S := fun S => by ext ⟨a, b⟩; rfl
        rw [hinv_inv, hinv_inv, relComp_assoc, relComp_assoc] at heq
        exact heq
      set H' := homothetyExt hAffSp hL hoL hAinv_dom hAinv_rng
      have hH'_Hx : H' (H x) = x :=
        homothetyExt_left_inv hAffSp hL hoL hA_inj hA_dom hA_rng hoA h3 x
      have hH'_Hy : H' (H y) = y :=
        homothetyExt_left_inv hAffSp hL hoL hA_inj hA_dom hA_rng hoA h3 y
      have hHxL : H x ∉ L := fun h => by
        have hconc := Concurrent.of_inter_nonempty_ne ⟨o, x, Ne.symm hxo, rfl⟩ hL
          (fun heq => hxL (heq ▸ refl_right o x)) ⟨o, refl_left o x, hoL⟩
        exact hHx_ne_o (hconc.2.2.unique ⟨hHx_mem, h⟩ ⟨refl_left o x, hoL⟩)
      have hHyL : H y ∉ L := fun h => by
        have hconc := Concurrent.of_inter_nonempty_ne ⟨o, y, Ne.symm hyo, rfl⟩ hL
          (fun heq => hyL (heq ▸ refl_right o y)) ⟨o, refl_left o y, hoL⟩
        exact hHy_ne_o (hconc.2.2.unique ⟨hHy_mem, h⟩ ⟨refl_left o y, hoL⟩)
      have hz'x_ne : z' ≠ H x := fun h => hHxL (h ▸ hz'L)
      have hz'y_ne : z' ≠ H y := fun h => hHyL (h ▸ hz'L)
      -- Use H' via shears on line o (H x) and line o (H y)
      have hH'_z'L : H' z' ∈ L :=
        hAinv_rng ▸ ⟨(z', H' z'), homothetyExt_mem_of_mem hAffSp hL hoL hAinv_dom hAinv_rng hz'L,
          rfl⟩
      have hpar1 : IsParallel (line (H' z') x) (line z' (H x)) := by
        have h1 := homothetyExt_parallel_of_mem_not_mem hAffSp hL hoL hAinv_inj hAinv_dom
          hAinv_rng hoA h3_inv hz'L hz'o hHxL
        change IsParallel (line (H' z') (H' (H x))) (line z' (H x)) at h1
        rwa [hH'_Hx] at h1
      have hpar2 : IsParallel (line (H' z') y) (line z' (H y)) := by
        have h1 := homothetyExt_parallel_of_mem_not_mem hAffSp hL hoL hAinv_inj hAinv_dom
          hAinv_rng hoA h3_inv hz'L hz'o hHyL
        change IsParallel (line (H' z') (H' (H y))) (line z' (H y)) at h1
        rwa [hH'_Hy] at h1
      have hz'x_eq : line z' (H x) = line (H x) (H y) :=
        line_eq_of_mem hz'xy (refl_left _ _) hz'x_ne
      have hz'y_eq : line z' (H y) = line (H x) (H y) :=
        line_eq_of_mem hz'xy (refl_right _ _) hz'y_ne
      rw [hz'x_eq] at hpar1
      rw [hz'y_eq] at hpar2
      have hpar12 : IsParallel (line (H' z') x) (line (H' z') y) :=
        isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          (isFlat_line _ _) (isFlat_line _ _) (isFlat_line _ _) hpar1 (isParallel_symm hpar2)
      have heq12 : line (H' z') x = line (H' z') y :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
          ⟨H' z', refl_left _ _, refl_left _ _⟩).mp hpar12
      have hHz'_mem : H' z' ∈ line x y := by
        have h1 : line x y = line (H' z') x :=
          line_eq_of_mem (refl_right (H' z') x) (heq12 ▸ refl_right (H' z') y) hxy
        rw [h1]; exact refl_left _ _
      exact not_mem_of_inter_eq_empty hdisj hHz'_mem hH'_z'L
    have hrk' : rank (line (H x) (H y) ∪ L) ≤ 3 :=
      (rank_mono (Set.union_subset hHxyP hLP)).trans hP.2.le
    have hpar_HL : IsParallel (line (H x) (H y)) L :=
      (isParallel_lines_iff hAffSp.isKRanked_three ⟨H x, H y, hHxy, rfl⟩ hL).mpr
        ⟨hrk', Or.inr hdisj'⟩
    exact isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
      (isFlat_line (H x) (H y)) (isFlat_of_isLine hL) (isFlat_line x y) hpar_HL hpar_L
  -- Case 5: L and line x y are skew, so rank Set.univ ≥ 4; apply Desargues' Theorem 10.1.1
  · have hrk4 : (4 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := by
      have hlt : (3 : Cardinal.{u}) < rank (Set.univ : Set X) :=
        (not_le.mp hcopl).trans_le (rank_mono (Set.subset_univ _))
      have := cardinal_add_one_le_of_lt (by simp : (3 : Cardinal.{u}) < Cardinal.aleph0) hlt
      norm_num at this; exact this
    obtain ⟨z, hzL, hzo⟩ := hL.exists_ne o
    have hpar_xz : IsParallel (line (H z) (H x)) (line z x) := hcase1 z x hzL hzo hxL
    have hpar_yz : IsParallel (line (H z) (H y)) (line z y) := hcase1 z y hzL hzo hyL
    have hconc3 : AreConcurrent ({line o x, L, line o y} : Set (Set X)) := by
      refine ⟨?_, o, ?_, ?_⟩
      · intro M hM; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
        rcases hM with rfl | rfl | rfl
        · exact ⟨o, x, Ne.symm hxo, rfl⟩
        · exact hL
        · exact ⟨o, y, Ne.symm hyo, rfl⟩
      · intro M hM; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
        rcases hM with rfl | rfl | rfl
        · exact refl_left o x
        · exact hoL
        · exact refl_left o y
      · intro p hp
        have hconc := Concurrent.of_inter_nonempty_ne ⟨o, x, Ne.symm hxo, rfl⟩ hL
          (fun h => hxL (h ▸ refl_right o x)) ⟨o, refl_left o x, hoL⟩
        exact hconc.2.2.unique ⟨hp (line o x) (by simp), hp L (by simp)⟩ ⟨refl_left o x, hoL⟩
    have hHx_ne_o : H x ≠ o := fun h => hxo (hH_inj (h.trans hHo.symm))
    have hHy_ne_o : H y ≠ o := fun h => hyo (hH_inj (h.trans hHo.symm))
    have hHz_ne_o : H z ≠ o := fun h => hzo (hH_inj (h.trans hHo.symm))
    have hHzL : H z ∈ L :=
      hA_rng ▸ ⟨(z, H z), homothetyExt_mem_of_mem hAffSp hL hoL hA_dom hA_rng hzL, rfl⟩
    have hconc_xL : Concurrent (line o x) L :=
      Concurrent.of_inter_nonempty_ne ⟨o, x, Ne.symm hxo, rfl⟩ hL
        (fun h => hxL (h ▸ refl_right o x)) ⟨o, refl_left o x, hoL⟩
    have hconc_yL : Concurrent (line o y) L :=
      Concurrent.of_inter_nonempty_ne ⟨o, y, Ne.symm hyo, rfl⟩ hL
        (fun h => hyL (h ▸ refl_right o y)) ⟨o, refl_left o y, hoL⟩
    have hconc_xy : Concurrent (line o x) (line o y) :=
      Concurrent.of_inter_nonempty_ne ⟨o, x, Ne.symm hxo, rfl⟩ ⟨o, y, Ne.symm hyo, rfl⟩ hcol
        ⟨o, refl_left o x, refl_left o y⟩
    have hx_m : x ∈ line o x \ (L ∪ line o y) :=
      ⟨refl_right o x, fun h => h.elim hxL
        (fun h2 => hxo (hconc_xy.2.2.unique ⟨refl_right o x, h2⟩ ⟨refl_left o x, refl_left o y⟩))⟩
    have hHx_m : H x ∈ line o x \ (L ∪ line o y) :=
      ⟨hHx_mem, fun h => h.elim
        (fun h1 => hHx_ne_o (hconc_xL.2.2.unique ⟨hHx_mem, h1⟩ ⟨refl_left o x, hoL⟩))
        (fun h2 => hHx_ne_o (hconc_xy.2.2.unique ⟨hHx_mem, h2⟩ ⟨refl_left o x, refl_left o y⟩))⟩
    have hz_m : z ∈ L \ (line o x ∪ line o y) :=
      ⟨hzL, fun h => h.elim
        (fun h1 => hzo (hconc_xL.2.2.unique ⟨h1, hzL⟩ ⟨refl_left o x, hoL⟩))
        (fun h2 => hzo (hconc_yL.2.2.unique ⟨h2, hzL⟩ ⟨refl_left o y, hoL⟩))⟩
    have hHz_m : H z ∈ L \ (line o x ∪ line o y) :=
      ⟨hHzL, fun h => h.elim
        (fun h1 => hHz_ne_o (hconc_xL.2.2.unique ⟨h1, hHzL⟩ ⟨refl_left o x, hoL⟩))
        (fun h2 => hHz_ne_o (hconc_yL.2.2.unique ⟨h2, hHzL⟩ ⟨refl_left o y, hoL⟩))⟩
    have hy_m : y ∈ line o y \ (line o x ∪ L) :=
      ⟨refl_right o y, fun h => h.elim
        (fun h1 => hyo (hconc_xy.2.2.unique ⟨h1, refl_right o y⟩ ⟨refl_left o x, refl_left o y⟩))
        hyL⟩
    have hHy_m : H y ∈ line o y \ (line o x ∪ L) :=
      ⟨hHy_mem, fun h => h.elim
        (fun h1 => hHy_ne_o (hconc_xy.2.2.unique ⟨h1, hHy_mem⟩ ⟨refl_left o x, refl_left o y⟩))
        (fun h2 => hHy_ne_o (hconc_yL.2.2.unique ⟨hHy_mem, h2⟩ ⟨refl_left o y, hoL⟩))⟩
    exact isParallel_symm (desargues_affine hAffSp.isAffine hAffSp.isRegular hrk4 (Or.inr hconc3)
      hx_m hHx_m hz_m hHz_m hy_m hHy_m
      (by rw [line_comm x z, line_comm (H x) (H z)]; exact isParallel_symm hpar_xz)
      (isParallel_symm hpar_yz))

/-- **Theorem 15.5.2.** Let `X` be an affine space, `L` be a line in `X`, and `o ∈ L`. For a
bijection `A : L → L` with `(o, o) ∈ A`, the following conditions are equivalent:
1. `A = equivRestrict H L` for some homothety `H : X → X`;
2. for every line `Λ ⊆ X` with `L ∩ Λ = {o}` and any line shears `P : L → Λ` and `R : Λ → L`,
   `A ∘ (R ∘ P) = (R ∘ P) ∘ A`;
3. for every line `Λ ⊆ X` with `L ∩ Λ = {o}` and any line shears `P, R : Λ → L`,
   `P⁻¹ ∘ A ∘ P = R⁻¹ ∘ A ∘ R`. -/
theorem homothety_restrict_tfae (hAffSp : IsAffineSpace X)
    {L : Set X} (hL : IsLine L) {o : X} (hoL : o ∈ L)
    {A : Set (X × X)} (hA_inj : IsPartialInj A)
    (hA_dom : Prod.fst '' A = L) (hA_rng : Prod.snd '' A = L) (hoA : (o, o) ∈ A) :
    List.TFAE
      [ ∃ H : LinerEquiv X X, IsHomothety H ∧ equivRestrict H L = A,
        ∀ (Λ : Set X), IsLine Λ → L ∩ Λ = {o} →
          ∀ (P R : Set (X × X)), IsLineShear P → IsLineShear R →
            Prod.fst '' P = L → Prod.snd '' P = Λ → Prod.fst '' R = Λ → Prod.snd '' R = L →
            relComp A (relComp R P) = relComp (relComp R P) A,
        ∀ (Λ : Set X), IsLine Λ → L ∩ Λ = {o} →
          ∀ (P R : Set (X × X)), IsLineShear P → IsLineShear R →
            Prod.fst '' P = Λ → Prod.snd '' P = L → Prod.fst '' R = Λ → Prod.snd '' R = L →
            relComp (relInv P) (relComp A P) = relComp (relInv R) (relComp A R) ] := by
  tfae_have 1 → 2 := by
    rintro ⟨H, hH, hHL⟩ Λ hΛ hinter P R hP hR hP_dom hP_rng hR_dom hR_rng
    have hHo : H o = o := (hHL ▸ hoA).2.symm
    have hoΛ : o ∈ Λ := (Set.ext_iff.mp hinter o).mpr rfl |>.2
    have hoP : (o, o) ∈ P :=
      hP.1.1.choose_spec.self_mem_of_mem_inter (hP_dom.symm ▸ hoL) (hP_rng.symm ▸ hoΛ)
    have hoR : (o, o) ∈ R :=
      hR.1.1.choose_spec.self_mem_of_mem_inter (hR_dom.symm ▸ hoΛ) (hR_rng.symm ▸ hoL)
    have hA_eq : A = relComp (funGraph H) (idRel L) := by
      rw [← hHL]; ext ⟨x, y⟩; simp [equivRestrict, funGraph, idRel, relComp]
    have hcommP := hH.comm_lineShear hAffSp hHo hP hoP
    have hcommR := hH.comm_lineShear hAffSp hHo hR hoR
    have hRP_dom : Prod.fst '' relComp R P = L :=
      (relComp_dom_rng_of_eq (hP_rng.trans hR_dom.symm)).1.trans hP_dom
    have hRP_rng : Prod.snd '' relComp R P = L :=
      (relComp_dom_rng_of_eq (hP_rng.trans hR_dom.symm)).2.trans hR_rng
    calc relComp A (relComp R P)
        = relComp (funGraph H) (relComp (idRel L) (relComp R P)) := by
          rw [hA_eq, relComp_assoc]
      _ = relComp (funGraph H) (relComp R P) := by rw [relComp_idRel_left hRP_rng.le]
      _ = relComp (relComp (funGraph H) R) P := (relComp_assoc _ _ _).symm
      _ = relComp (relComp R (funGraph H)) P := by rw [hcommR]
      _ = relComp R (relComp (funGraph H) P) := relComp_assoc _ _ _
      _ = relComp R (relComp P (funGraph H)) := by rw [hcommP]
      _ = relComp (relComp R P) (funGraph H) := (relComp_assoc _ _ _).symm
      _ = relComp (relComp (relComp R P) (idRel L)) (funGraph H) := by
          rw [relComp_idRel_right hRP_dom.le]
      _ = relComp (relComp R P) (relComp (idRel L) (funGraph H)) := relComp_assoc _ _ _
      _ = relComp (relComp R P) A := by
          congr 1; rw [← hHL]; ext ⟨x, y⟩
          simp only [relComp, idRel, funGraph, equivRestrict, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨z, hxz, hzL, rfl⟩
            have hH_L : H '' L = L :=
              (isParallel_iff_eq_of_inter_nonempty (H.isFlatFun.1 L (isFlat_of_isLine hL))
                (isFlat_of_isLine hL) ⟨o, ⟨o, hoL, hHo⟩, hoL⟩).mp (hH.isDilation L hL)
            have hxL : x ∈ L := by
              have : H x ∈ H '' L := hH_L.symm ▸ (hxz ▸ hzL)
              obtain ⟨u, huL, hu⟩ := this
              exact H.injective hu ▸ huL
            exact ⟨hxL, hxz⟩
          · rintro ⟨hxL, rfl⟩
            have hH_L : H '' L = L :=
              (isParallel_iff_eq_of_inter_nonempty (H.isFlatFun.1 L (isFlat_of_isLine hL))
                (isFlat_of_isLine hL) ⟨o, ⟨o, hoL, hHo⟩, hoL⟩).mp (hH.isDilation L hL)
            exact ⟨H x, rfl, hH_L ▸ ⟨x, hxL, rfl⟩, rfl⟩
  tfae_have 2 → 3 := by
    intro h2 Λ hΛ hinter P R hP hR hP_dom hP_rng hR_dom hR_rng
    have hRinv : IsLineShear (relInv R) := hR.relInv hAffSp
    have hcomm := h2 Λ hΛ hinter (relInv R) P hRinv hP
      ((relInv_fst_image R).trans hR_rng) ((relInv_snd_image R).trans hR_dom) hP_dom hP_rng
    have h1 := congrArg (fun S => relComp (relInv P) (relComp S R)) hcomm
    rw [relComp_assoc A, relComp_assoc P, relComp_relInv_self (hR.1.isPartialInj hAffSp), hR_dom,
      relComp_idRel_right hP_dom.le] at h1
    rw [relComp_assoc (relComp P (relInv R)) A R,
          relComp_assoc P (relInv R),
          ← relComp_assoc (relInv P) P,
          relComp_relInv_self (hP.1.isPartialInj hAffSp), hP_dom,
          ← relComp_assoc (idRel Λ),
          relComp_idRel_left ((relInv_snd_image R).trans hR_dom).le] at h1
    exact h1
  tfae_have 3 → 1 := by
    intro h3
    set H := homothetyExt hAffSp hL hoL hA_dom hA_rng
    have hAinv_dom : Prod.fst '' relInv A = L := (relInv_fst_image A).trans hA_rng
    have hAinv_rng : Prod.snd '' relInv A = L := (relInv_snd_image A).trans hA_dom
    have hAinv_inj : IsPartialInj (relInv A) :=
      ⟨fun a b₁ b₂ h₁ h₂ => hA_inj.2 b₁ b₂ a h₁ h₂,
       fun a₁ a₂ b h₁ h₂ => hA_inj.1 b a₁ a₂ h₁ h₂⟩
    have h3_inv : ∀ (Λ : Set X), IsLine Λ → L ∩ Λ = {o} →
        ∀ (P R : Set (X × X)), IsLineShear P → IsLineShear R →
          Prod.fst '' P = Λ → Prod.snd '' P = L → Prod.fst '' R = Λ → Prod.snd '' R = L →
          relComp (relInv P) (relComp (relInv A) P) =
            relComp (relInv R) (relComp (relInv A) R) := by
      intro Λ hΛ hinter P R hP hR hP_dom hP_rng hR_dom hR_rng
      have heq := congrArg relInv (h3 Λ hΛ hinter P R hP hR hP_dom hP_rng hR_dom hR_rng)
      simp only [relInv_relComp] at heq
      have hinv_inv : ∀ S : Set (X × X), relInv (relInv S) = S := fun S => by ext ⟨a, b⟩; rfl
      rw [hinv_inv, hinv_inv, relComp_assoc, relComp_assoc] at heq
      exact heq
    set H' := homothetyExt hAffSp hL hoL hAinv_dom hAinv_rng
    have hleft : Function.LeftInverse H' H :=
      homothetyExt_left_inv hAffSp hL hoL hA_inj hA_dom hA_rng hoA h3
    have hright : Function.RightInverse H' H := by
      intro y
      have h1 := homothetyExt_left_inv hAffSp hL hoL hAinv_inj hAinv_dom hAinv_rng hoA h3_inv y
      have hinv_inv : relInv (relInv A) = A := by ext ⟨a, b⟩; rfl
      simpa only [hinv_inv] using h1
    let e : X ≃ X := ⟨H, H', hleft, hright⟩
    have hH_line_sub : ∀ x y : X, x ≠ y → H '' line x y ⊆ line (H x) (H y) := by
      rintro x y hxy _ ⟨z, hz, rfl⟩
      by_cases hzx : z = x
      · subst hzx; exact refl_left (H z) (H y)
      · have hpar1 := homothetyExt_parallel hAffSp hL hoL hA_inj hA_dom hA_rng hoA h3 hxy
        have hpar2 := homothetyExt_parallel hAffSp hL hoL hA_inj hA_dom hA_rng hoA h3 (Ne.symm hzx)
        have hline_xz : line x z = line x y := line_eq_of_mem (refl_left x y) hz (Ne.symm hzx)
        rw [hline_xz] at hpar2
        have hpar12 : IsParallel (line (H x) (H z)) (line (H x) (H y)) :=
          isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
            (isFlat_line _ _) (isFlat_line _ _) (isFlat_line _ _) hpar2 (isParallel_symm hpar1)
        have heq12 : line (H x) (H z) = line (H x) (H y) :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
            ⟨H x, refl_left _ _, refl_left _ _⟩).mp hpar12
        exact heq12 ▸ refl_right (H x) (H z)
    have hH'_line_sub : ∀ x' y' : X, x' ≠ y' → H' '' line x' y' ⊆ line (H' x') (H' y') := by
      rintro x' y' hxy' _ ⟨z', hz', rfl⟩
      by_cases hzx' : z' = x'
      · subst hzx'; exact refl_left (H' z') (H' y')
      · have hpar1 :=
          homothetyExt_parallel hAffSp hL hoL hAinv_inj hAinv_dom hAinv_rng hoA h3_inv hxy'
        have hpar2 := homothetyExt_parallel hAffSp hL hoL hAinv_inj hAinv_dom hAinv_rng hoA
          h3_inv (Ne.symm hzx')
        have hline_xz : line x' z' = line x' y' :=
          line_eq_of_mem (refl_left x' y') hz' (Ne.symm hzx')
        rw [hline_xz] at hpar2
        have hpar12 : IsParallel (line (H' x') (H' z')) (line (H' x') (H' y')) :=
          isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
            (isFlat_line _ _) (isFlat_line _ _) (isFlat_line _ _) hpar2 (isParallel_symm hpar1)
        have heq12 : line (H' x') (H' z') = line (H' x') (H' y') :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
            ⟨H' x', refl_left _ _, refl_left _ _⟩).mp hpar12
        exact heq12 ▸ refl_right (H' x') (H' z')
    have hH_image_line : ∀ x y : X, x ≠ y → H '' line x y = line (H x) (H y) := by
      intro x y hxy
      refine Set.Subset.antisymm (hH_line_sub x y hxy) ?_
      intro w hw
      have hHxy : H x ≠ H y := fun h => hxy (e.injective h)
      have h1 : H' w ∈ line x y := by
        have := hH'_line_sub (H x) (H y) hHxy ⟨w, hw, rfl⟩
        rwa [hleft x, hleft y] at this
      exact ⟨H' w, h1, hright w⟩
    have hmap_L : ∀ x y z : X, Liner.L (e x) (e y) (e z) ↔ Liner.L x y z := by
      intro x y z
      by_cases hxz : x = z
      · subst hxz
        exact ⟨fun h => by rw [e.injective (Liner.identity h)]; exact refl_left y y,
               fun h => by rw [Liner.identity h]; exact refl_left (e y) (e y)⟩
      · have heq := hH_image_line x z hxz
        constructor
        · intro h
          have : e y ∈ H '' line x z := heq.symm ▸ h
          obtain ⟨u, hu, huy⟩ := this
          exact e.injective huy ▸ hu
        · intro h
          change H y ∈ line (H x) (H z)
          rw [← heq]
          exact ⟨y, h, rfl⟩
    let He : LinerEquiv X X := ⟨e, fun {x y z} => hmap_L x y z⟩
    have hDil : IsDilation He := by
      rintro M ⟨x, y, hxy, rfl⟩
      have heq : He '' line x y = line (H x) (H y) := hH_image_line x y hxy
      rw [heq]
      exact homothetyExt_parallel hAffSp hL hoL hA_inj hA_dom hA_rng hoA h3 hxy
    have hHe_o : He o = o :=
      hA_inj.1 o (H o) o (homothetyExt_mem_of_mem hAffSp hL hoL hA_dom hA_rng hoL) hoA
    have hHom : IsHomothety He := by
      refine ⟨hDil, ?_⟩
      by_cases h1 : He = 1
      · exact Or.inl h1
      · right
        exact ⟨o, hHe_o, fun p hp =>
          hDil.fixSet_subsingleton_of_ne_one hAffSp.three_le_rank h1 hp hHe_o⟩
    refine ⟨He, hHom, ?_⟩
    ext ⟨x, y⟩
    simp only [equivRestrict, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxL, rfl⟩
      exact homothetyExt_mem_of_mem hAffSp hL hoL hA_dom hA_rng hxL
    · intro hxy
      have hxL : x ∈ L := hA_dom ▸ ⟨(x, y), hxy, rfl⟩
      exact ⟨hxL, hA_inj.1 x y (H x) hxy (homothetyExt_mem_of_mem hAffSp hL hoL hA_dom hA_rng hxL)⟩
  tfae_finish

end Liner
