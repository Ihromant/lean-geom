import Mathlib.Algebra.CharP.Defs
import LeanGeom.Liner.VectorAlgebra.LinesAndFlats

/-!
# The Minimal Field of an Affine Space (Chapter 17, §17.3)

Formalization of §17.3 of *Liner Geometry*:
- `finite_line_order_prime_pow_of_isThalesian`: in a line-finite Thalesian affine space `X`,
  the common line cardinality is `p ^ n` for a prime `p` and `n ≥ 1`, and if `n = 1` then `X`
  is Desarguesian.
- `finite_thalesian_order_and_card` (**Theorem 17.3.1**): every finite Thalesian affine space
  has order `p ^ n` and cardinality `(p ^ n) ^ d` (where `dim Set.univ = d`), and is Desarguesian
  when `n = 1`.
- `IsPrimeLiner` (**Definition 17.3.2**) and `IsPrimePowerLiner` (**Definition 17.3.5**).
- `prime_affineSpace_tfae` (**Theorem 17.3.3**): for an affine space of prime order,
  `IsDesarguesian`, `IsThalesian`, `IsTranslationLiner`, and `IsDirTranslation` are equivalent.
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

private lemma exists_eq_prime_pow_of_prime_dvd {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m)
    (hdvd : ∀ q : ℕ, Nat.Prime q → q ∣ m → q = p) : ∃ n : ℕ, m = p ^ n := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · exact ⟨0, hm1⟩
    · obtain ⟨q, hq_prime, hqm⟩ := Nat.exists_prime_and_dvd hm1
      have hqp : q = p := hdvd q hq_prime hqm
      subst hqp
      obtain ⟨k, rfl⟩ := hqm
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left hm
      have hk_lt : k < q * k := lt_mul_of_one_lt_left hk_pos hp.one_lt
      obtain ⟨n, rfl⟩ :=
        ih k hk_lt hk_pos (fun r hr hrk => hdvd r hr (dvd_mul_of_dvd_right hrk q))
      exact ⟨n + 1, by ring⟩

/-- In a line-finite Thalesian affine space `X`, there exist a prime `p` and `n ≥ 1` such that
every line has cardinality `p ^ n`; moreover, if `n = 1` then `X` is Desarguesian. -/
theorem finite_line_order_prime_pow_of_isThalesian
    (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) (hLFin : LineFinite X) :
    ∃ p n : ℕ, Nat.Prime p ∧ 0 < n ∧
      IsKBalancedWith X 2 ((p ^ n : ℕ) : Cardinal.{u}) ∧
      (n = 1 → IsDesarguesian X) := by
  let : DivisionRing (Scalar X) := thalesianScalarDivisionRing hAffSp hTh
  let : AddCommGroup (FunVector X) := funVectorAddCommGroup hAffSp hTh
  let : Module (Scalar X) (FunVector X) := funVectorModule hAffSp hTh
  obtain ⟨o, e, hoe⟩ := hAffSp.exists_two_ne
  let L : Set X := line o e
  have hL : IsLine L := ⟨o, e, hoe, rfl⟩
  have hL_fin : L.Finite := hLFin L hL
  have : Finite L := hL_fin.to_subtype
  -- Injection `Scalar X → L` via `s ↦ scalarHomothetyFun s.2 o e`
  have hsc_inj : Function.Injective (fun s : Scalar X =>
      (⟨scalarHomothetyFun s.2 o e,
        (s.2.isPortion.isLineTriple_of_mem (scalarHomothetyFun_mem s.2 hoe)).2⟩ : L)) := by
    intro s₁ s₂ h
    have hval : scalarHomothetyFun s₁.2 o e = scalarHomothetyFun s₂.2 o e :=
      congrArg Subtype.val h
    have h1 := scalarHomothetyFun_mem s₁.2 hoe
    have h2 := scalarHomothetyFun_mem s₂.2 hoe
    rw [← hval] at h2
    exact Subtype.ext
      ((s₁.2.isPortion.portion_eq_of_mem hAffSp h1).symm.trans
        (s₂.2.isPortion.portion_eq_of_mem hAffSp h2))
  have : Finite (Scalar X) := Finite.of_injective _ hsc_inj
  -- Characteristic `p` of `Scalar X` is prime
  let p := ringChar (Scalar X)
  have hp_or : Nat.Prime p ∨ p = 0 := CharP.char_is_prime_or_zero (Scalar X) p
  have hp_ne : p ≠ 0 := by
    intro hp0
    have : CharP (Scalar X) 0 := hp0 ▸ ringChar.charP (Scalar X)
    have : CharZero (Scalar X) := CharP.charP_to_charZero (Scalar X)
    have : Infinite (Scalar X) := Infinite.of_injective Nat.cast Nat.cast_injective
    exact not_finite (Scalar X)
  have hp : Nat.Prime p := hp_or.resolve_right hp_ne
  have : CharP (Scalar X) p := ringChar.charP (Scalar X)
  -- Bijection between `L` and `flatSubmodule hAffSp hTh (isFlat_line o e)`
  let M := flatSubmodule hAffSp hTh (isFlat_line o e)
  have h_all_fun := (isThalesian_vectors_tfae hAffSp).out 1 2 |>.mp hTh
  let f : L → M := fun x =>
    ⟨⟨vec o x.1, h_all_fun _ ⟨o, x.1, rfl⟩⟩, by
      change ⟨vec o x.1, _⟩ ∈ (M : Set (FunVector X))
      change ⟨vec o x.1, _⟩ ∈ {v : FunVector X | VecSubparallelFlat v.1 (line o e)}
      rw [flatSubmodule_eq_radiusVec hAffSp (isFlat_line o e) (refl_left o e)]
      exact ⟨x.1, x.2, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hvec : vec o x.1 = vec o y.1 := congrArg (fun v : M => v.1.1) hxy
      have hfun : IsFunVector (vec o x.1) := h_all_fun _ ⟨o, x.1, rfl⟩
      exact Subtype.ext ((hfun.2 o).unique (mem_vec_self hAffSp o x.1)
        (hvec ▸ mem_vec_self hAffSp o y.1))
    · intro v
      have hv_mem : v.1 ∈ {w : FunVector X | VecSubparallelFlat w.1 (line o e)} := v.2
      rw [flatSubmodule_eq_radiusVec hAffSp (isFlat_line o e) (refl_left o e)] at hv_mem
      obtain ⟨x, hxL, hvx⟩ := hv_mem
      exact ⟨⟨x, hxL⟩, Subtype.ext (Subtype.ext hvx.symm)⟩
  have : Finite M := Finite.of_surjective f hf_bij.2
  have hcard_LM : Nat.card L = Nat.card M := Nat.card_eq_of_bijective f hf_bij
  -- Every element of `M` is `p`-torsion
  have hM_tors : ∀ v : M, p • v = 0 := by
    intro v
    apply Subtype.ext
    change p • v.1 = 0
    rw [← Nat.cast_smul_eq_nsmul (Scalar X), CharP.cast_eq_zero (Scalar X) p, zero_smul]
  -- By Cauchy's theorem, every prime dividing `Nat.card M` equals `p`
  have hM_pos : 0 < Nat.card M := Nat.card_pos
  have hprime_dvd : ∀ q : ℕ, Nat.Prime q → q ∣ Nat.card M → q = p := by
    intro q hq hqdvd
    have : Fact (Nat.Prime q) := ⟨hq⟩
    have : Fintype M := Fintype.ofFinite M
    have hqdvd' : q ∣ Fintype.card M := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨v, hv_ord⟩ := exists_prime_addOrderOf_dvd_card q hqdvd'
    have hq_dvd_p : q ∣ p := by
      rw [← hv_ord]
      exact addOrderOf_dvd_of_nsmul_eq_zero (hM_tors v)
    exact ((hp.dvd_iff_eq hq.ne_one).mp hq_dvd_p).symm
  obtain ⟨n, hn_card⟩ := exists_eq_prime_pow_of_prime_dvd hp hM_pos hprime_dvd
  have hL_card : Nat.card L = p ^ n := hcard_LM.trans hn_card
  have hL_mk : #L = ((p ^ n : ℕ) : Cardinal.{u}) := by
    have : Fintype L := Fintype.ofFinite L
    rw [← hL_card, Nat.card_eq_fintype_card]
    exact Cardinal.mk_fintype L
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    rw [hn_eq, pow_zero] at hL_mk
    have h2 : (2 : Cardinal.{u}) ≤ #L := hL.two_le_mk
    rw [hL_mk] at h2
    norm_cast at h2
  obtain ⟨μ, h2μ⟩ := isKBalanced_two_of_isAffine hAffSp.isAffine
  have hμ_eq : μ = ((p ^ n : ℕ) : Cardinal.{u}) := (h2μ.mk_line hL).symm.trans hL_mk
  refine ⟨p, n, hp, hn_pos, hμ_eq ▸ h2μ, ?_⟩
  intro hn1
  -- When `n = 1`, `Nat.card L = p ≤ Nat.card (Scalar X) ≤ Nat.card L`, so `Scalar X → L` is onto
  have : Fintype (Scalar X) := Fintype.ofFinite (Scalar X)
  have : Fintype L := Fintype.ofFinite L
  have hp_le_sc : p ≤ Fintype.card (Scalar X) := by
    have h_inj : Function.Injective (fun k : Fin p => (k.1 : Scalar X)) := by
      intro a b hab
      dsimp only at hab
      have h_eq_of_le : ∀ {x y : Fin p}, x.1 ≤ y.1 →
          (x.1 : Scalar X) = (y.1 : Scalar X) → x = y := by
        intro x y hle hxy
        have hsub : ((y.1 - x.1 : ℕ) : Scalar X) = 0 := by
          rw [Nat.cast_sub hle, hxy, sub_self]
        have hdvd : p ∣ y.1 - x.1 := (CharP.cast_eq_zero_iff (Scalar X) p _).mp hsub
        have hlt : y.1 - x.1 < p := lt_of_le_of_lt (Nat.sub_le _ _) y.2
        have hzero : y.1 - x.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact Fin.ext (le_antisymm hle (Nat.sub_eq_zero_iff_le.mp hzero))
      rcases le_total a.1 b.1 with hle | hle
      · exact h_eq_of_le hle hab
      · exact (h_eq_of_le hle hab.symm).symm
    simpa using Fintype.card_le_of_injective _ h_inj
  have hsc_le_L : Fintype.card (Scalar X) ≤ Fintype.card L :=
    Fintype.card_le_of_injective _ hsc_inj
  have hL_fcard : Fintype.card L = p := by
    rw [← Nat.card_eq_fintype_card, hL_card, hn1, pow_one]
  have hsc_eq_L : Fintype.card (Scalar X) = Fintype.card L :=
    le_antisymm hsc_le_L (hL_fcard ▸ hp_le_sc)
  have hsc_surj : Function.Surjective (fun s : Scalar X =>
      (⟨scalarHomothetyFun s.2 o e,
        (s.2.isPortion.isLineTriple_of_mem (scalarHomothetyFun_mem s.2 hoe)).2⟩ : L)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hsc_inj, hsc_eq_L⟩ |>.2
  rw [isDesarguesian_iff_forall_isDesarguesianTriple hAffSp]
  intro a b c hlt
  obtain ⟨x, hxL, haff⟩ := exists_affEquiv hAffSp hlt hoe
  obtain ⟨s, hs⟩ := hsc_surj ⟨x, hxL⟩
  have hx_eq : scalarHomothetyFun s.2 o e = x := congrArg Subtype.val hs
  have hDes_oxe : IsDesarguesianTriple o x e :=
    s.2.isDesarguesianTriple_of_mem hAffSp (hx_eq ▸ scalarHomothetyFun_mem s.2 hoe)
  exact hDes_oxe.of_affEquiv hAffSp (haff.symm hAffSp)

/-- **Theorem 17.3.1**: Every finite Thalesian affine space `X` has order `p ^ n` and
cardinality `(p ^ n) ^ d` (where `dim Set.univ = d`) for some prime `p` and `n ≥ 1`.
If `n = 1`, then `X` is Desarguesian. -/
theorem finite_thalesian_order_and_card [Finite X]
    (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :
    ∃ p n d : ℕ, Nat.Prime p ∧ 0 < n ∧
      IsKBalancedWith X 2 ((p ^ n : ℕ) : Cardinal.{u}) ∧
      dim (Set.univ : Set X) = (d : Cardinal.{u}) ∧
      #X = (((p ^ n) ^ d : ℕ) : Cardinal.{u}) ∧
      (n = 1 → IsDesarguesian X) := by
  have hLFin : LineFinite X := fun S _ => Set.toFinite S
  obtain ⟨p, n, hp, hn, h2, hDes⟩ :=
    finite_line_order_prime_pow_of_isThalesian hAffSp hTh hLFin
  have hrk_lt : rank (Set.univ : Set X) < Cardinal.aleph0 :=
    lt_of_le_of_lt (rank_le_mk Set.univ) (by
      rw [Cardinal.mk_univ]
      exact Cardinal.mk_lt_aleph0)
  obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.mp hrk_lt
  have hr3 : 3 ≤ r := by
    have h3 := hAffSp.three_le_rank
    rw [hr] at h3
    exact_mod_cast h3
  let d := r - 1
  have hr_eq : r = d + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ r)).symm
  have hdim : dim (Set.univ : Set X) = (d : Cardinal.{u}) := by
    rw [dim, hr, hr_eq, cardPred_nat_succ]
  have h3pn : 3 ≤ p ^ n := by
    obtain ⟨o, e, hoe⟩ := hAffSp.exists_two_ne
    have h3L : (3 : Cardinal.{u}) ≤ #(line o e) := hAffSp.isLong_three (line o e) ⟨o, e, hoe, rfl⟩
    rw [h2.mk_line_pair hoe] at h3L
    exact_mod_cast h3L
  have hcard : #X = (((p ^ n) ^ d : ℕ) : Cardinal.{u}) :=
    mk_eq_pow_dim_of_isAffine_isRegular hAffSp.isAffine hAffSp.isRegular h3pn h2 hdim
  exact ⟨p, n, d, hp, hn, h2, hdim, hcard, hDes⟩

/-- **Definition 17.3.2**: A liner `X` is *prime* if it is completely regular and its spread
completion has projective order `p` for some prime `p`. -/
def IsPrimeLiner (X : Type u) [Liner X] : Prop :=
  ∃ (hCR : IsCompletelyRegular X) (p : ℕ), Nat.Prime p ∧
    letI := spreadCompletionLiner hCR.1
    IsKBalancedWith (SpreadCompletion X) 2 ((p + 1 : ℕ) : Cardinal.{u})

/-- **Definition 17.3.5**: A liner `X` is *prime-power* if it is completely regular and its
spread completion has projective order `p ^ n` for some prime `p` and `n ≥ 1`. -/
def IsPrimePowerLiner (X : Type u) [Liner X] : Prop :=
  ∃ (hCR : IsCompletelyRegular X) (p n : ℕ), Nat.Prime p ∧ 0 < n ∧
    letI := spreadCompletionLiner hCR.1
    IsKBalancedWith (SpreadCompletion X) 2 ((p ^ n + 1 : ℕ) : Cardinal.{u})

/-- **Theorem 17.3.3**: For an affine space `X` of prime order `p`, the following conditions are
equivalent (1-based):
1. `IsDesarguesian X`
2. `IsThalesian X`
3. `IsTranslationLiner X`
4. `IsDirTranslation X` -/
theorem prime_affineSpace_tfae (hAffSp : IsAffineSpace X)
    {p : ℕ} (hp : Nat.Prime p) (h2 : IsKBalancedWith X 2 (p : Cardinal.{u})) :
    List.TFAE
      [ IsDesarguesian X
      , IsThalesian X
      , IsTranslationLiner X
      , IsDirTranslation X ] := by
  tfae_have 1 → 2 := fun hDes =>
    isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
  tfae_have 2 → 3 := fun hTh =>
    (isThalesian_iff_isTranslationLiner hAffSp.isLong_three hAffSp.isAffine hAffSp.isRegular).mp hTh
  tfae_have 3 → 4 := isDirTranslation_of_isTranslationLiner hAffSp
  tfae_have 4 → 3 := (isTranslationLiner_iff_isDirTranslation_of_prime_order hAffSp hp h2).mpr
  tfae_have 3 → 2 := fun hTr => (isThalesian_iff_isTranslationLiner hAffSp.isLong_three
    hAffSp.isAffine hAffSp.isRegular).mpr hTr
  tfae_have 2 → 1 := by
    intro hTh
    have hLFin : LineFinite X := fun S hS => by
      rw [← Cardinal.lt_aleph0_iff_set_finite, h2.mk_line hS]
      exact Cardinal.natCast_lt_aleph0
    obtain ⟨q, n, hq, hn, h2q, hDes⟩ :=
      finite_line_order_prime_pow_of_isThalesian hAffSp hTh hLFin
    obtain ⟨o, e, hoe⟩ := hAffSp.exists_two_ne
    have heq : (p : Cardinal.{u}) = ((q ^ n : ℕ) : Cardinal.{u}) :=
      (h2.mk_line_pair hoe).symm.trans (h2q.mk_line_pair hoe)
    have hp_eq : p = q ^ n := by exact_mod_cast heq
    have hn1 : n = 1 := by
      have hq_dvd : q ∣ p := hp_eq ▸ dvd_pow_self q hn.ne'
      have hqp : q = p := ((hp.dvd_iff_eq hq.ne_one).mp hq_dvd).symm
      subst hqp
      have : q ^ 1 = q ^ n := by simpa using hp_eq
      exact (Nat.pow_right_injective hp.two_le this).symm
    exact hDes hn1
  tfae_finish

end Liner
