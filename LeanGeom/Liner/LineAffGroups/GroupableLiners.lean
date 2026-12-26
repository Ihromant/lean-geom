import LeanGeom.Liner.LineAffGroups.Holomorph
import LeanGeom.Liner.Desargues
import LeanGeom.Liner.Thales
import LeanGeom.Liner.Automorphisms
import Mathlib.Data.Nat.Prime.Basic

/-!
# Groupable Liners (Chapter 20, §20.4)

Formalization of Section 20.4 of *Liner Geometry*:
- Definition 20.4.1: `IsGroupableWitness`, `IsGroupable`, `IsUniquelyGroupable`.
- Proposition 20.4.2: commutativity and elementarity of the witnessing group when `rank X ≠ 2`.
- Theorem 20.4.4 (Claims 20.4.5–20.4.9): an affine space is Thalesian iff it is groupable.
- Proposition 20.4.10: every Thalesian Playfair plane is uniquely groupable.
- Proposition 20.4.12 & Corollary 20.4.13: characterization via a (commutative) group operation
  whose lines are cosets of normal subgroups.
-/

universe u

namespace Liner

section Section20_4

variable {X : Type u} [Liner X]

/-- The subset `vec L_x = {g ∈ G : g x ∈ L}` associated to a line `L` and point `x ∈ L`
(Definition 20.4.1). -/
def lineDirSet (G : Subgroup (Equiv.Perm X)) (L : Set X) (x : X) : Set (Equiv.Perm X) :=
  {g | g ∈ G ∧ g x ∈ L}

/-- A subgroup `G ≤ Perm X` witnesses that `X` is groupable if `G` is sharply transitive and
for every line `L` and point `x ∈ L`, `lineDirSet G L x` is a normal subgroup of `G`
(Definition 20.4.1). -/
def IsGroupableWitness (X : Type u) [Liner X] (G : Subgroup (Equiv.Perm X)) : Prop :=
  IsSharplyTransitivePerm (G : Set (Equiv.Perm X)) ∧
  ∀ (L : Set X), IsLine L → ∀ x ∈ L,
    ∃ H : Subgroup (Equiv.Perm X),
      (H : Set (Equiv.Perm X)) = lineDirSet G L x ∧
      ∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H

/-- **Definition 20.4.1**: A liner `X` is *groupable* if it admits a groupable witness `G`. -/
def IsGroupable (X : Type u) [Liner X] : Prop :=
  ∃ G : Subgroup (Equiv.Perm X), IsGroupableWitness X G

/-- **Definition 20.4.1**: A liner `X` is *uniquely groupable* if it admits a unique groupable
witness `G`. -/
def IsUniquelyGroupable (X : Type u) [Liner X] : Prop :=
  ∃! G : Subgroup (Equiv.Perm X), IsGroupableWitness X G

/-- **Proposition 20.4.2**: Let `G ≤ Perm X` be a sharply transitive permutation group such that
for some `o : X` and every line `L` through `o`, `lineDirSet G L o` is a normal subgroup of `G`.
If `rank X ≠ 2`, then `G` is Abelian; and if some nonidentity element of `G` has finite order,
then `G` is elementary Abelian (there is a prime `p` with `g ^ p = 1` for all `g ∈ G`). -/
theorem groupable_abelian_and_elementary (G : Subgroup (Equiv.Perm X))
    (hsh : IsSharplyTransitivePerm (G : Set (Equiv.Perm X)))
    (o : X)
    (hnorm : ∀ L : Set X, IsLine L → o ∈ L →
      ∃ H : Subgroup (Equiv.Perm X),
        (H : Set (Equiv.Perm X)) = lineDirSet G L o ∧
        ∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H)
    (hrk : rank (Set.univ : Set X) ≠ 2) :
    (∀ x y : G, x * y = y * x) ∧
    ((∃ g : G, g ≠ 1 ∧ ∃ n : ℕ, 0 < n ∧ g ^ n = 1) →
      ∃ p : ℕ, Nat.Prime p ∧ ∀ x : G, x ^ p = 1) := by
  have hmem_inter : ∀ {L Λ : Set X}, IsLine L → o ∈ L → IsLine Λ → o ∈ Λ → L ≠ Λ →
      ∀ g : Equiv.Perm X, g ∈ lineDirSet G L o → g ∈ lineDirSet G Λ o → g = 1 := by
    intro L Λ hL hoL hΛ hoΛ hne g ⟨hgG, hgL⟩ ⟨_, hgΛ⟩
    have hgo : g o = o := by
      by_contra h
      have h1 := hL.line_eq hoL hgL (Ne.symm h)
      have h2 := hΛ.line_eq hoΛ hgΛ (Ne.symm h)
      exact hne (h1.symm.trans h2)
    exact (hsh o o).unique ⟨hgG, hgo⟩ ⟨G.one_mem, rfl⟩
  have hcomm_diff : ∀ {L Λ : Set X}, IsLine L → o ∈ L → IsLine Λ → o ∈ Λ → L ≠ Λ →
      ∀ {x y : Equiv.Perm X}, x ∈ lineDirSet G L o → y ∈ lineDirSet G Λ o → x * y = y * x := by
    intro L Λ hL hoL hΛ hoΛ hne x y hx hy
    rcases hnorm L hL hoL with ⟨HL, hHL, hHLn⟩
    rcases hnorm Λ hΛ hoΛ with ⟨HΛ, hHΛ, hHΛn⟩
    have hxH : x ∈ HL := SetLike.mem_coe.mp (hHL.symm ▸ hx)
    have hyH : y ∈ HΛ := SetLike.mem_coe.mp (hHΛ.symm ▸ hy)
    have hcommL : x * y * x⁻¹ * y⁻¹ ∈ HL := by
      have h1 : y * x⁻¹ * y⁻¹ ∈ HL := hHLn y hy.1 x⁻¹ (HL.inv_mem hxH)
      simpa [mul_assoc] using HL.mul_mem hxH h1
    have hcommΛ : x * y * x⁻¹ * y⁻¹ ∈ HΛ := by
      have h1 : x * y * x⁻¹ ∈ HΛ := hHΛn x hx.1 y hyH
      exact HΛ.mul_mem h1 (HΛ.inv_mem hyH)
    have h1 : x * y * x⁻¹ * y⁻¹ = 1 :=
      hmem_inter hL hoL hΛ hoΛ hne _ (hHL ▸ hcommL) (hHΛ ▸ hcommΛ)
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = 1 * (y * x) := by rw [h1]
      _ = y * x := one_mul _
  have hab : ∀ x y : G, x * y = y * x := by
    by_cases hsub : (Set.univ : Set X).Subsingleton
    · intro x y
      apply Subtype.ext
      ext z
      exact hsub trivial trivial
    · have h3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := by
        by_contra hlt
        push Not at hlt
        have hle2 : rank (Set.univ : Set X) ≤ 2 := cardinal_le_nat_of_lt_succ hlt
        have hlt2 : rank (Set.univ : Set X) < 2 := lt_of_le_of_ne hle2 hrk
        have hle1 : rank (Set.univ : Set X) ≤ 1 := cardinal_le_nat_of_lt_succ hlt2
        rcases exists_set_mk_eq_rank (Set.univ : Set X) with ⟨B, hBcov, hBmk⟩
        rw [← hBmk] at hle1
        have : Subsingleton B := Cardinal.le_one_iff_subsingleton.mp hle1
        have hBsub : B.Subsingleton :=
          fun a ha b hb => congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : B) ⟨b, hb⟩)
        have hflat : IsFlat B := by
          rcases hBsub.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
          · exact isFlat_empty
          · exact isFlat_singleton p
        have hunivB : (Set.univ : Set X) ⊆ B := by
          rwa [← flatHull_eq_self hflat]
        exact hsub (hBsub.anti hunivB)
      intro x y
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul]
      by_cases hx1 : x.1 = 1
      · rw [hx1, one_mul, mul_one]
      by_cases hy1 : y.1 = 1
      · rw [hy1, one_mul, mul_one]
      have hxo : x.1 o ≠ o := fun h => hx1 ((hsh o o).unique ⟨x.2, h⟩ ⟨G.one_mem, rfl⟩)
      have hyo : y.1 o ≠ o := fun h => hy1 ((hsh o o).unique ⟨y.2, h⟩ ⟨G.one_mem, rfl⟩)
      let L := line o (x.1 o)
      let Λ := line o (y.1 o)
      have hL : IsLine L := ⟨o, x.1 o, Ne.symm hxo, rfl⟩
      have hΛ : IsLine Λ := ⟨o, y.1 o, Ne.symm hyo, rfl⟩
      have hoL : o ∈ L := refl_left o (x.1 o)
      have hoΛ : o ∈ Λ := refl_left o (y.1 o)
      have hxL : x.1 ∈ lineDirSet G L o := ⟨x.2, refl_right o (x.1 o)⟩
      have hyΛ : y.1 ∈ lineDirSet G Λ o := ⟨y.2, refl_right o (y.1 o)⟩
      by_cases hLΛ : L = Λ
      · have hnotcov : ∃ p : X, p ∉ L := by
          by_contra hall
          push Not at hall
          have hLuniv : L = Set.univ := Set.eq_univ_of_forall hall
          have hrk2 : rank (Set.univ : Set X) = 2 := by
            rw [← hLuniv]
            exact ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
          exact hrk hrk2
        rcases hnotcov with ⟨p, hpL⟩
        have hpo : p ≠ o := fun h => hpL (h ▸ hoL)
        let A := line o p
        have hA : IsLine A := ⟨o, p, Ne.symm hpo, rfl⟩
        have hoA : o ∈ A := refl_left o p
        have hAL : A ≠ L := fun h => hpL (h ▸ refl_right o p)
        rcases hsh o p with ⟨a, ⟨haG, hao⟩, _⟩
        have haA : a ∈ lineDirSet G A o := ⟨haG, hao ▸ refl_right o p⟩
        have hya : y.1 * a = a * y.1 := hcomm_diff hΛ hoΛ hA hoA (hLΛ ▸ hAL.symm) hyΛ haA
        have hxao : (x.1 * a) o ≠ o := by
          intro h
          have hxa1 : x.1 * a = 1 := (hsh o o).unique ⟨G.mul_mem x.2 haG, h⟩ ⟨G.one_mem, rfl⟩
          have ha_eq : a = x.1⁻¹ := eq_inv_of_mul_eq_one_right hxa1
          rcases hnorm L hL hoL with ⟨HL, hHL, _⟩
          have haL : a ∈ lineDirSet G L o :=
            hHL ▸ SetLike.mem_coe.mpr (ha_eq ▸ HL.inv_mem (SetLike.mem_coe.mp (hHL.symm ▸ hxL)))
          exact hpL (hao ▸ haL.2)
        let B := line o ((x.1 * a) o)
        have hB : IsLine B := ⟨o, (x.1 * a) o, Ne.symm hxao, rfl⟩
        have hoB : o ∈ B := refl_left o ((x.1 * a) o)
        have hxaB : x.1 * a ∈ lineDirSet G B o :=
          ⟨G.mul_mem x.2 haG, refl_right o ((x.1 * a) o)⟩
        have hBL : B ≠ L := by
          intro h
          rcases hnorm L hL hoL with ⟨HL, hHL, _⟩
          have hxaL : x.1 * a ∈ HL := SetLike.mem_coe.mp (hHL.symm ▸ (h ▸ hxaB))
          have haL : a ∈ HL := by
            have := HL.mul_mem (HL.inv_mem (SetLike.mem_coe.mp (hHL.symm ▸ hxL))) hxaL
            simpa [mul_assoc] using this
          exact hpL (hao ▸ (hHL ▸ SetLike.mem_coe.mpr haL).2)
        have hyxa : y.1 * (x.1 * a) = (x.1 * a) * y.1 :=
          hcomm_diff hΛ hoΛ hB hoB (hLΛ ▸ hBL.symm) hyΛ hxaB
        have hmul : (y.1 * x.1) * a = (x.1 * y.1) * a := by
          calc (y.1 * x.1) * a = y.1 * (x.1 * a) := mul_assoc _ _ _
            _ = (x.1 * a) * y.1 := hyxa
            _ = x.1 * (a * y.1) := mul_assoc _ _ _
            _ = x.1 * (y.1 * a) := by rw [hya]
            _ = (x.1 * y.1) * a := (mul_assoc _ _ _).symm
        exact (mul_right_cancel hmul).symm
      · exact hcomm_diff hL hoL hΛ hoΛ hLΛ hxL hyΛ
  refine ⟨hab, ?_⟩
  rintro ⟨g₀, hg₀ne, n₀, hn₀pos, hg₀pow⟩
  have hex : ∃ n : ℕ, 1 < n ∧ ∃ g : G, g ≠ 1 ∧ g ^ n = 1 := by
    refine ⟨n₀, ?_, g₀, hg₀ne, hg₀pow⟩
    by_contra hle
    have hn1 : n₀ = 1 := by omega
    rw [hn1, pow_one] at hg₀pow
    exact hg₀ne hg₀pow
  classical
  let p := Nat.find hex
  have hp_spec : 1 < p ∧ ∃ g : G, g ≠ 1 ∧ g ^ p = 1 := Nat.find_spec hex
  have hp_min : ∀ m < p, ¬ (1 < m ∧ ∃ g : G, g ≠ 1 ∧ g ^ m = 1) :=
    fun m hm => Nat.find_min hex hm
  have hp_prime : Nat.Prime p := by
    rw [Nat.prime_def_lt']
    refine ⟨hp_spec.1, fun m hm2 hmlt hdvd => ?_⟩
    rcases hp_spec.2 with ⟨g, hgne, hgpow⟩
    rcases hdvd with ⟨k, hk⟩
    by_cases hgm : g ^ m = 1
    · exact hp_min m hmlt ⟨by omega, g, hgne, hgm⟩
    · have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · rw [mul_zero] at hk; omega
        · exact hkpos
      have hk_lt : k < p := by
        rw [hk]
        exact lt_mul_of_one_lt_left hk_pos (by omega)
      have hk_gt : 1 < k := by
        by_contra hkle
        have hk1 : k = 1 := by omega
        rw [hk1, mul_one] at hk
        omega
      refine hp_min k hk_lt ⟨hk_gt, g ^ m, hgm, ?_⟩
      rw [← pow_mul, ← hk, hgpow]
  rcases hp_spec.2 with ⟨g, hgne, hgpow⟩
  have hgo : g.1 o ≠ o := fun h => hgne (Subtype.ext ((hsh o o).unique ⟨g.2, h⟩ ⟨G.one_mem, rfl⟩))
  let L := line o (g.1 o)
  have hL : IsLine L := ⟨o, g.1 o, Ne.symm hgo, rfl⟩
  have hoL : o ∈ L := refl_left o (g.1 o)
  have hgL : g.1 ∈ lineDirSet G L o := ⟨g.2, refl_right o (g.1 o)⟩
  rcases hnorm L hL hoL with ⟨HL, hHL, _⟩
  have hnotL : ∀ x : G, x.1 ∉ lineDirSet G L o → x ^ p = 1 := by
    intro x hxnotL
    have hx1 : x.1 ≠ 1 := fun h => hxnotL ⟨x.2, by rw [h]; exact hoL⟩
    have hxo : x.1 o ≠ o := fun h => hx1 ((hsh o o).unique ⟨x.2, h⟩ ⟨G.one_mem, rfl⟩)
    let Λ := line o (x.1 o)
    have hΛ : IsLine Λ := ⟨o, x.1 o, Ne.symm hxo, rfl⟩
    have hoΛ : o ∈ Λ := refl_left o (x.1 o)
    have hxΛ : x.1 ∈ lineDirSet G Λ o := ⟨x.2, refl_right o (x.1 o)⟩
    have hΛL : Λ ≠ L := fun h => hxnotL (h ▸ hxΛ)
    rcases hnorm Λ hΛ hoΛ with ⟨HΛ, hHΛ, _⟩
    have hgx_pow : (g * x) ^ p = x ^ p := by
      rw [Commute.mul_pow (hab g x), hgpow, one_mul]
    by_contra hxp
    have hxp_ne : (x ^ p).1 ≠ 1 := fun h => hxp (Subtype.ext h)
    have hgx_ne : (g * x).1 ≠ 1 := by
      intro h
      have h1 : g * x = 1 := Subtype.ext h
      rw [h1, one_pow] at hgx_pow
      exact hxp hgx_pow.symm
    have hgxo : (g * x).1 o ≠ o :=
      fun h => hgx_ne ((hsh o o).unique ⟨(g * x).2, h⟩ ⟨G.one_mem, rfl⟩)
    let M := line o ((g * x).1 o)
    have hM : IsLine M := ⟨o, (g * x).1 o, Ne.symm hgxo, rfl⟩
    have hoM : o ∈ M := refl_left o ((g * x).1 o)
    rcases hnorm M hM hoM with ⟨HM, hHM, _⟩
    have hgxM : (g * x).1 ∈ HM :=
      SetLike.mem_coe.mp (hHM.symm ▸ ⟨(g * x).2, refl_right o ((g * x).1 o)⟩)
    have hpowM : ((g * x) ^ p).1 ∈ lineDirSet G M o := by
      have : (g * x).1 ^ p ∈ HM := HM.pow_mem hgxM p
      exact hHM ▸ SetLike.mem_coe.mpr (by simpa using this)
    have hpowΛ : (x ^ p).1 ∈ lineDirSet G Λ o := by
      have : x.1 ^ p ∈ HΛ := HΛ.pow_mem (SetLike.mem_coe.mp (hHΛ.symm ▸ hxΛ)) p
      exact hHΛ ▸ SetLike.mem_coe.mpr (by simpa using this)
    have hMΛ : M = Λ := by
      by_contra hne
      exact hxp_ne (hmem_inter hM hoM hΛ hoΛ hne _ (hgx_pow ▸ hpowM) hpowΛ)
    have hgxΛ : (g * x).1 ∈ HΛ :=
      SetLike.mem_coe.mp (hHΛ.symm ▸ (hMΛ ▸ (hHM ▸ SetLike.mem_coe.mpr hgxM)))
    have hgΛ : g.1 ∈ HΛ := by
      have := HΛ.mul_mem hgxΛ (HΛ.inv_mem (SetLike.mem_coe.mp (hHΛ.symm ▸ hxΛ)))
      simpa [mul_assoc] using this
    exact hgo (congrArg (fun f : Equiv.Perm X => f o)
      (hmem_inter hL hoL hΛ hoΛ hΛL.symm _ hgL (hHΛ ▸ SetLike.mem_coe.mpr hgΛ)))
  refine ⟨p, hp_prime, fun y => ?_⟩
  by_cases hyL : y.1 ∈ lineDirSet G L o
  · have hnotcov : ∃ q : X, q ∉ L := by
      by_contra hall
      push Not at hall
      have hLuniv : L = Set.univ := Set.eq_univ_of_forall hall
      have hrk2 : rank (Set.univ : Set X) = 2 := by
        rw [← hLuniv]
        exact ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
      exact hrk hrk2
    rcases hnotcov with ⟨q, hqL⟩
    rcases hsh o q with ⟨x0, ⟨hx0G, hx0o⟩, _⟩
    let x : G := ⟨x0, hx0G⟩
    have hxnotL : x.1 ∉ lineDirSet G L o := fun h => hqL (hx0o ▸ h.2)
    have hxynotL : (x * y).1 ∉ lineDirSet G L o := by
      intro hxy
      have hxH : x.1 ∈ HL := by
        have := HL.mul_mem (SetLike.mem_coe.mp (hHL.symm ▸ hxy))
          (HL.inv_mem (SetLike.mem_coe.mp (hHL.symm ▸ hyL)))
        simpa [mul_assoc] using this
      exact hxnotL (hHL ▸ SetLike.mem_coe.mpr hxH)
    have hxp : x ^ p = 1 := hnotL x hxnotL
    have hxyp : (x * y) ^ p = 1 := hnotL (x * y) hxynotL
    rw [Commute.mul_pow (hab x y), hxp, one_mul] at hxyp
    exact hxyp
  · exact hnotL y hyL

private lemma lineDirSet_eq_of_mem {G : Subgroup (Equiv.Perm X)}
    (hW : IsGroupableWitness X G) {L : Set X} (hL : IsLine L) {x y : X}
    (hx : x ∈ L) (hy : y ∈ L) : lineDirSet G L x = lineDirSet G L y := by
  have hsub : ∀ {a b : X}, a ∈ L → b ∈ L → lineDirSet G L a ⊆ lineDirSet G L b := by
    intro a b ha hb g ⟨hgG, hga⟩
    rcases hW.1 a b with ⟨u, ⟨huG, hua⟩, _⟩
    rcases hW.2 L hL a ha with ⟨H, hH, _⟩
    have hgu : g * u ∈ H := H.mul_mem
      (SetLike.mem_coe.mp (hH.symm ▸ ⟨hgG, hga⟩))
      (SetLike.mem_coe.mp (hH.symm ▸ ⟨huG, hua ▸ hb⟩))
    have hgu' : (g * u) a ∈ L := (hH ▸ SetLike.mem_coe.mpr hgu).2
    exact ⟨hgG, by simpa [hua] using hgu'⟩
  exact Set.Subset.antisymm (hsub hx hy) (hsub hy hx)

private lemma groupable_witness_isTranslation_of_playfair_plane
    (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {G : Subgroup (Equiv.Perm X)} (hW : IsGroupableWitness X G) (g : Equiv.Perm X) (hg : g ∈ G) :
    ∃ T : LinerEquiv X X, IsTranslation T ∧ (T : X → X) = g := by
  have hPlay : IsPlayfair X := hAffSp.isPlayfair
  have hdir_orbit : ∀ {L : Set X}, IsLine L → ∀ x ∈ L,
      {y : X | ∃ f ∈ lineDirSet G L x, f x = y} = L := by
    intro L hL x hx
    ext y
    constructor
    · rintro ⟨f, ⟨_, hfx⟩, rfl⟩
      exact hfx
    · intro hy
      rcases hW.1 x y with ⟨f, ⟨hfG, hfx⟩, _⟩
      exact ⟨f, ⟨hfG, hfx ▸ hy⟩, hfx⟩
  have hdisj_eq : ∀ {L L' : Set X}, IsLine L → IsLine L' → L ∩ L' = ∅ →
      ∀ x ∈ L, ∀ y ∈ L', lineDirSet G L x = lineDirSet G L' y := by
    have hsub : ∀ {L L' : Set X}, IsLine L → IsLine L' → L ∩ L' = ∅ →
        ∀ x ∈ L, ∀ y ∈ L', lineDirSet G L x ⊆ lineDirSet G L' y := by
      intro L L' hL hL' hdisj x hx y hy f hf
      by_cases hf1 : f = 1
      · exact ⟨hf.1, by rw [hf1]; exact hy⟩
      have hfy : f y ≠ y := fun h => hf1 ((hW.1 y y).unique ⟨hf.1, h⟩ ⟨G.one_mem, rfl⟩)
      by_contra hfnot
      have hfy_not : f y ∉ L' := fun h => hfnot ⟨hf.1, h⟩
      let Λ := line y (f y)
      have hΛ : IsLine Λ := ⟨y, f y, Ne.symm hfy, rfl⟩
      have hΛne : Λ ≠ L' := fun h => hfy_not (h ▸ refl_right y (f y))
      have hyL : y ∉ L := fun hyL => Set.eq_empty_iff_forall_notMem.mp hdisj y ⟨hyL, hy⟩
      have hinter : (L ∩ Λ).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have huniq := hPlay Set.univ L ⟨isFlat_univ, hPlane⟩ hL (Set.subset_univ L) y ⟨trivial, hyL⟩
        have hL'_mem : L' ∈ parallelLines Set.univ L y :=
          ⟨hL', hy, fun z hz => ⟨trivial, fun hzL =>
            Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hzL, hz⟩⟩⟩
        have hΛ_mem : Λ ∈ parallelLines Set.univ L y :=
          ⟨hΛ, refl_left y (f y), fun z hz => ⟨trivial, fun hzL =>
            Set.eq_empty_iff_forall_notMem.mp hempty z ⟨hzL, hz⟩⟩⟩
        exact hΛne (huniq.unique hΛ_mem hL'_mem)
      rcases hinter with ⟨z, hzL, hzΛ⟩
      have hfzL : f z ∈ L := by
        have hf' : f ∈ lineDirSet G L z := (lineDirSet_eq_of_mem hW hL hx hzL) ▸ hf
        exact hf'.2
      have hfzΛ : f z ∈ Λ := by
        have hf' : f ∈ lineDirSet G Λ y := ⟨hf.1, refl_right y (f y)⟩
        have hf'' : f ∈ lineDirSet G Λ z :=
          (lineDirSet_eq_of_mem hW hΛ (refl_left y (f y)) hzΛ) ▸ hf'
        exact hf''.2
      have hLΛ : L ≠ Λ := fun h => hyL (h ▸ refl_left y (f y))
      have hfz_eq : f z = z := by
        by_contra hne
        exact hLΛ ((hL.line_eq hzL hfzL (Ne.symm hne)).symm.trans
          (hΛ.line_eq hzΛ hfzΛ (Ne.symm hne)))
      exact hf1 ((hW.1 z z).unique ⟨hf.1, hfz_eq⟩ ⟨G.one_mem, rfl⟩)
    intro L L' hL hL' hdisj x hx y hy
    exact Set.Subset.antisymm (hsub hL hL' hdisj x hx y hy)
      (hsub hL' hL (by rwa [Set.inter_comm]) y hy x hx)
  have hmap_line : ∀ L : Set X, IsLine L → IsLine (g '' L) ∧ IsParallel (g '' L) L := by
    intro L hL
    rcases hL.exists_two_ne with ⟨x, hxL, _, _, _⟩
    rcases hW.2 L hL x hxL with ⟨HL, hHL, hHLn⟩
    have memHL : ∀ {f : Equiv.Perm X}, f ∈ HL ↔ f ∈ lineDirSet G L x := by
      intro f; rw [← SetLike.mem_coe, hHL]
    by_cases hgxL : g x ∈ L
    · have hgHL : g ∈ HL := memHL.mpr ⟨hg, hgxL⟩
      have himg : g '' L = L := by
        ext z
        constructor
        · rintro ⟨w, hwL, rfl⟩
          have hw : w ∈ {y : X | ∃ f ∈ lineDirSet G L x, f x = y} :=
            (hdir_orbit hL x hxL).symm ▸ hwL
          rcases hw with ⟨f, hf, rfl⟩
          exact (memHL.mp (HL.mul_mem hgHL (memHL.mpr hf))).2
        · intro hzL
          have hz : z ∈ {y : X | ∃ f ∈ lineDirSet G L x, f x = y} :=
            (hdir_orbit hL x hxL).symm ▸ hzL
          rcases hz with ⟨f, hf, rfl⟩
          refine ⟨(g⁻¹ * f) x, (memHL.mp (HL.mul_mem (HL.inv_mem hgHL) (memHL.mpr hf))).2, ?_⟩
          change g (g⁻¹ (f x)) = f x
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      rw [himg]
      exact ⟨hL, isParallel_refl L⟩
    · rcases hPlay Set.univ L ⟨isFlat_univ, hPlane⟩ hL
        (Set.subset_univ L) (g x) ⟨trivial, hgxL⟩ with ⟨Λ, ⟨hΛ, hgxΛ, hΛsub⟩, _⟩
      have hdisj : L ∩ Λ = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hzL hzΛ
        exact (hΛsub hzΛ).2 hzL
      have hdir_eq : lineDirSet G L x = lineDirSet G Λ (g x) :=
        hdisj_eq hL hΛ hdisj x hxL (g x) hgxΛ
      have himg : g '' L = Λ := by
        ext z
        constructor
        · rintro ⟨w, hwL, rfl⟩
          have hw : w ∈ {y : X | ∃ f ∈ lineDirSet G L x, f x = y} :=
            (hdir_orbit hL x hxL).symm ▸ hwL
          rcases hw with ⟨f, hf, rfl⟩
          have hconj : g * f * g⁻¹ ∈ HL := hHLn g hg f (memHL.mpr hf)
          have hconj' : g * f * g⁻¹ ∈ lineDirSet G Λ (g x) := hdir_eq ▸ memHL.mp hconj
          have hmem : (g * f * g⁻¹) (g x) ∈ Λ := hconj'.2
          simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using hmem
        · intro hzΛ
          have hz : z ∈ {y : X | ∃ f ∈ lineDirSet G Λ (g x), f (g x) = y} :=
            (hdir_orbit hΛ (g x) hgxΛ).symm ▸ hzΛ
          rcases hz with ⟨f, hf, rfl⟩
          have hfHL : f ∈ HL := memHL.mpr (hdir_eq.symm ▸ hf)
          have hconj : g⁻¹ * f * g ∈ HL := by
            have := hHLn g⁻¹ (G.inv_mem hg) f hfHL
            simpa using this
          refine ⟨(g⁻¹ * f * g) x, (memHL.mp hconj).2, ?_⟩
          change g (g⁻¹ (f (g x))) = f (g x)
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      rw [himg]
      exact ⟨hΛ, (isParallel_lines_iff (isPlayfair_iff_unique_parallelogram.mp hPlay).2.1 hΛ hL).mpr
        ⟨by calc rank (Λ ∪ L) ≤ rank (Set.univ : Set X) := rank_mono (Set.subset_univ _)
              _ = 3 := hPlane,
         Or.inr (by rwa [Set.inter_comm])⟩⟩
  have hmapL : ∀ a b c : X, L (g a) (g b) (g c) ↔ L a b c :=
    ((isFlatFun_tfae_of_bijective g.bijective).out 3 2).mp (fun L hL => (hmap_line L hL).1)
  let T : LinerEquiv X X :=
    { toEquiv := g
      map_L_iff := fun {a b c} => hmapL a b c }
  have hTdil : IsDilation T := fun L hL => (hmap_line L hL).2
  have hTtra : IsTranslation T := by
    refine ⟨hTdil, ?_⟩
    by_cases hg1 : g = 1
    · left
      ext x
      exact congrArg (fun f : Equiv.Perm X => f x) hg1
    · right
      ext x
      simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
      intro hx
      exact hg1 ((hW.1 x x).unique ⟨hg, hx⟩ ⟨G.one_mem, rfl⟩)
  exact ⟨T, hTtra, rfl⟩

/-- **Theorem 20.4.4**: An affine space `X` is Thalesian if and only if it is groupable. -/
theorem isThalesian_iff_isGroupable (hAffSp : IsAffineSpace X) :
    IsThalesian X ↔ IsGroupable X := by
  constructor
  · intro hTh
    let G : Subgroup (Equiv.Perm X) :=
      { carrier := {f : Equiv.Perm X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T.toEquiv = f}
        mul_mem' := by
          rintro _ _ ⟨T₁, hT₁, rfl⟩ ⟨T₂, hT₂, rfl⟩
          exact ⟨T₁ * T₂, (traSubgroup hAffSp.isProaffine hAffSp.isRegular
            hAffSp.three_le_rank).mul_mem hT₁ hT₂, rfl⟩
        one_mem' := ⟨1, isTranslation_one, rfl⟩
        inv_mem' := by
          rintro _ ⟨T, hT, rfl⟩
          exact ⟨T⁻¹, (traSubgroup hAffSp.isProaffine hAffSp.isRegular
            hAffSp.three_le_rank).inv_mem hT, rfl⟩ }
    refine ⟨G, ?_, ?_⟩
    · intro x y
      rcases translationSpace_of_isThalesian hAffSp hTh x y with ⟨T, hT, hTxy⟩
      refine ⟨T.toEquiv, ⟨⟨T, hT, rfl⟩, hTxy⟩, ?_⟩
      rintro _ ⟨⟨S, hS, rfl⟩, hSxy⟩
      have heq : S = T :=
        hS.eq_of_apply_eq (isProclus_of_isPlayfair hAffSp.isPlayfair)
          hAffSp.three_le_rank hT (hSxy.trans hTxy.symm)
      rw [heq]
    · intro L hL x hxL
      have hcomm : ∀ a b : Equiv.Perm X, a ∈ G → b ∈ G → a * b = b * a := by
        rintro _ _ ⟨T₁, hT₁, rfl⟩ ⟨T₂, hT₂, rfl⟩
        have hTr : IsTranslationLiner X :=
          (isThalesian_iff_isTranslationLiner hAffSp.isLong_three hAffSp.isAffine
            hAffSp.isRegular).mp hTh
        have h := isTranslationLiner_traSubgroup_comm hTr hAffSp.isProaffine hAffSp.isRegular
          hAffSp.three_le_rank hT₁ hT₂
        exact congrArg LinerEquiv.toEquiv h
      have hsub_of_mem : ∀ {T : LinerEquiv X X}, IsTranslation T → T x ∈ L → T '' L ⊆ L :=
        fun {T} hT hTx => (isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine hL)
          (⟨T x, ⟨x, hxL, rfl⟩, hTx⟩ : (T '' L ∩ L).Nonempty)).mp (hT.isDilation L hL).1
      let H : Subgroup (Equiv.Perm X) :=
        { carrier := lineDirSet G L x
          mul_mem' := by
            rintro _ _ ⟨⟨T₁, hT₁, rfl⟩, h₁⟩ ⟨⟨T₂, hT₂, rfl⟩, h₂⟩
            have hT₁₂ : IsTranslation (T₁ * T₂) :=
              (traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank).mul_mem hT₁ hT₂
            exact ⟨⟨T₁ * T₂, hT₁₂, rfl⟩, hsub_of_mem hT₁ h₁ ⟨T₂ x, h₂, rfl⟩⟩
          one_mem' := ⟨G.one_mem, hxL⟩
          inv_mem' := by
            rintro _ ⟨⟨T, hT, rfl⟩, h₁⟩
            have hTinv : IsTranslation T⁻¹ :=
              (traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank).inv_mem hT
            have hinv_sub : (T⁻¹ : LinerEquiv X X) '' L ⊆ L :=
              (isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine hL)
                (⟨x, ⟨T x, h₁, by rw [LinerEquiv.inv_apply]; exact T.toEquiv.symm_apply_apply x⟩,
                 hxL⟩ : ((T⁻¹ : LinerEquiv X X) '' L ∩ L).Nonempty)).mp
                (hTinv.isDilation L hL).1
            exact ⟨⟨T⁻¹, hTinv, rfl⟩, hinv_sub ⟨x, hxL, rfl⟩⟩ }
      refine ⟨H, rfl, fun g hg h hh => ?_⟩
      have hc : g * h * g⁻¹ = h := by
        rw [hcomm g h hg hh.1]
        group
      rwa [hc]
  · rintro ⟨G, hW⟩
    by_cases hrk : rank (Set.univ : Set X) = 3
    · have hTr : IsTranslationLiner X := by
        intro x y
        rcases hW.1 x y with ⟨g, ⟨hgG, hgx⟩, _⟩
        rcases groupable_witness_isTranslation_of_playfair_plane hAffSp hrk hW g hgG with
          ⟨T, hT, hTg⟩
        exact ⟨T, hT, by rw [hTg, hgx]⟩
      exact (isThalesian_iff_isTranslationLiner hAffSp.isLong_three hAffSp.isAffine
        hAffSp.isRegular).mpr hTr
    · exact isThalesian_of_isDesarguesian_isProclus
        (isDesarguesian_of_isAffine_rank_ne_three hAffSp.isAffine hrk)
        (isProclus_of_isPlayfair hAffSp.isPlayfair)

/-- **Proposition 20.4.10**: Every Thalesian Playfair plane is uniquely groupable. -/
theorem isUniquelyGroupable_of_isThalesian_playfair_plane (hAffSp : IsAffineSpace X)
    (hPlane : IsPlaneLiner X) (hTh : IsThalesian X) :
    IsUniquelyGroupable X := by
  rcases (isThalesian_iff_isGroupable hAffSp).mp hTh with ⟨G₀, hW₀⟩
  refine ⟨G₀, hW₀, fun G hW => ?_⟩
  ext g
  constructor
  · intro hg
    rcases groupable_witness_isTranslation_of_playfair_plane hAffSp hPlane hW g hg with
      ⟨T, hT, hTg⟩
    rcases hAffSp.nonempty with ⟨o⟩
    rcases hW₀.1 o (g o) with ⟨g₀, ⟨hg₀, hg₀o⟩, _⟩
    rcases groupable_witness_isTranslation_of_playfair_plane hAffSp hPlane hW₀ g₀ hg₀ with
      ⟨T₀, hT₀, hT₀g⟩
    have hTeq : T = T₀ := hT.eq_of_apply_eq (isProclus_of_isPlayfair hAffSp.isPlayfair)
      hAffSp.three_le_rank hT₀ (by rw [hTg, hT₀g, hg₀o])
    have hgeq : g = g₀ := by
      ext x
      calc g x = T x := (congrFun hTg x).symm
        _ = T₀ x := congrArg (fun f : LinerEquiv X X => f x) hTeq
        _ = g₀ x := congrFun hT₀g x
    rwa [hgeq]
  · intro hg₀
    rcases groupable_witness_isTranslation_of_playfair_plane hAffSp hPlane hW₀ g hg₀ with
      ⟨T₀, hT₀, hT₀g⟩
    rcases hAffSp.nonempty with ⟨o⟩
    rcases hW.1 o (g o) with ⟨g₁, ⟨hg₁, hg₁o⟩, _⟩
    rcases groupable_witness_isTranslation_of_playfair_plane hAffSp hPlane hW g₁ hg₁ with
      ⟨T₁, hT₁, hT₁g⟩
    have hTeq : T₀ = T₁ := hT₀.eq_of_apply_eq (isProclus_of_isPlayfair hAffSp.isPlayfair)
      hAffSp.three_le_rank hT₁ (by rw [hT₀g, hT₁g, hg₁o])
    have hgeq : g = g₁ := by
      ext x
      calc g x = T₀ x := (congrFun hT₀g x).symm
        _ = T₁ x := congrArg (fun f : LinerEquiv X X => f x) hTeq
        _ = g₁ x := congrFun hT₁g x
    rwa [hgeq]

/-- **Proposition 20.4.12**: An affine space `X` is groupable if and only if `X` admits a
(commutative) group structure such that every line in `X` is a coset of a normal subgroup. -/
theorem isGroupable_iff_exists_commGroup_coset_lines (hAffSp : IsAffineSpace X) :
    IsGroupable X ↔
      ∃ (_ : CommGroup X), ∀ L : Set X, IsLine L →
        ∃ (H : Subgroup X), ∀ x ∈ L, L = (fun h : X => x * h) '' (H : Set X) := by
  constructor
  · rintro ⟨G, hW⟩
    rcases hAffSp.nonempty with ⟨o⟩
    have hrk_ne2 : rank (Set.univ : Set X) ≠ 2 := by
      have h3 := hAffSp.three_le_rank
      intro h2; rw [h2] at h3; norm_num at h3
    have hab : ∀ a b : G, a * b = b * a :=
      (groupable_abelian_and_elementary G hW.1 o (fun L hL hoL => hW.2 L hL o hoL) hrk_ne2).1
    let : CommGroup G := { mul_comm := hab }
    let α : G ≃ X := sharplyTransitiveEquiv hW.1 o
    let : CommGroup X := Equiv.commGroup α.symm
    refine ⟨inferInstance, fun L hL => ?_⟩
    rcases hL.exists_two_ne with ⟨x₀, hx₀L, _, _, _⟩
    rcases hW.2 L hL x₀ hx₀L with ⟨HL, hHL, _⟩
    let HL' : Subgroup G := HL.subgroupOf G
    let φ : G →* X :=
      { toFun := α
        map_one' := rfl
        map_mul' := fun a b => by
          change α (a * b) = α (α.symm (α a) * α.symm (α b))
          simp }
    let H : Subgroup X := HL'.map φ
    refine ⟨H, fun x hxL => ?_⟩
    have hdir : lineDirSet G L x = lineDirSet G L x₀ := lineDirSet_eq_of_mem hW hL hxL hx₀L
    let f : G := α.symm x
    have hfo : f.1 o = x := Equiv.apply_symm_apply α x
    have hxf : x = α f := (Equiv.apply_symm_apply α x).symm
    ext y
    constructor
    · intro hyL
      rcases hW.1 x y with ⟨g, ⟨hgG, hgx⟩, _⟩
      have hgHL : (⟨g, hgG⟩ : G) ∈ HL' := by
        change g ∈ HL
        rw [← SetLike.mem_coe, hHL, ← hdir]
        exact ⟨hgG, hgx ▸ hyL⟩
      refine ⟨α ⟨g, hgG⟩, ⟨⟨g, hgG⟩, hgHL, rfl⟩, ?_⟩
      dsimp only
      rw [hxf]
      change φ f * φ ⟨g, hgG⟩ = y
      rw [← φ.map_mul, mul_comm]
      change g (f.1 o) = y
      rw [hfo, hgx]
    · rintro ⟨h, ⟨k, hkHL, rfl⟩, rfl⟩
      dsimp only
      rw [hxf]
      change φ f * φ k ∈ L
      rw [← φ.map_mul, mul_comm]
      change k.1 (f.1 o) ∈ L
      rw [hfo]
      have hk' : k.1 ∈ lineDirSet G L x := by
        rw [hdir, ← hHL, SetLike.mem_coe]
        exact hkHL
      exact hk'.2
  · rintro ⟨inst, hlines⟩
    let := inst
    let G : Subgroup (Equiv.Perm X) := leftTraSubgroup X
    refine ⟨G, (leftTra_and_rightTra_isSharplyTransitive X).1, fun L hL x hxL => ?_⟩
    rcases hlines L hL with ⟨H, hH⟩
    have hLx : L = (fun h : X => x * h) '' (H : Set X) := hH x hxL
    let lH : Subgroup (Equiv.Perm X) :=
      { carrier := {f | ∃ a ∈ H, f = leftTraPerm a}
        mul_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a * b, H.mul_mem ha hb, by ext z; exact (mul_assoc a b z).symm⟩
        one_mem' := ⟨1, H.one_mem, by ext z; exact (one_mul z).symm⟩
        inv_mem' := by
          rintro _ ⟨a, ha, rfl⟩
          exact ⟨a⁻¹, H.inv_mem ha, by ext z; rfl⟩ }
    refine ⟨lH, ?_, ?_⟩
    · ext f
      constructor
      · rintro ⟨a, haH, rfl⟩
        refine ⟨⟨a, rfl⟩, ?_⟩
        rw [hLx]
        exact ⟨a, haH, mul_comm x a⟩
      · rintro ⟨⟨a, rfl⟩, hax⟩
        rw [hLx] at hax
        rcases hax with ⟨h, hhH, hxh⟩
        have ha : a = h := by
          have : x * h = x * a := hxh.trans (mul_comm a x)
          exact (mul_left_cancel this).symm
        exact ⟨a, ha ▸ hhH, rfl⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, hbH, rfl⟩
      refine ⟨b, hbH, ?_⟩
      ext z
      change a * (b * (a⁻¹ * z)) = b * z
      rw [mul_left_comm a b, mul_inv_cancel_left]

/-- **Corollary 20.4.13**: An affine space `X` is Thalesian if and only if `X` admits a
commutative group structure such that every line in `X` is a coset of a subgroup. -/
theorem isThalesian_iff_exists_commGroup_coset_lines (hAffSp : IsAffineSpace X) :
    IsThalesian X ↔
      ∃ (_ : CommGroup X), ∀ L : Set X, IsLine L →
        ∃ (H : Subgroup X), ∀ x ∈ L, L = (fun h : X => x * h) '' (H : Set X) :=
  (isThalesian_iff_isGroupable hAffSp).trans (isGroupable_iff_exists_commGroup_coset_lines hAffSp)

end Section20_4

end Liner
