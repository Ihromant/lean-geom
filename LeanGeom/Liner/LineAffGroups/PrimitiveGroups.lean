import LeanGeom.Liner.LineAffGroups.Holomorph
import Mathlib.GroupTheory.Sylow

/-!
# Primitive Permutation Groups (Chapter 20, §20.6)

Formalization of Section 20.6 of *Liner Geometry*:
- Definition 20.6.1: `IsGBlock`, `IsPrimitivePerm`.
- Proposition 20.6.2: elementary properties of primitive and 2-transitive permutation groups.
- Proposition 20.6.3: equivalence of Abelian, sharply transitive, and elementary Abelian for
  nontrivial finite normal subgroups of 2-transitive permutation groups.
- Definition 20.6.4: `IsMinimalNormalPermSubgroup`, `IsMaximalPermSubgroup`,
  `IsSimplePermSubgroup`.
- Proposition 20.6.5: a transitive permutation group is primitive iff every point stabilizer
  is a maximal subgroup.
- Proposition 20.6.6: a nontrivial finite simple normal subgroup of a 2-transitive group is
  contained in every nontrivial normal subgroup.
- Proposition 20.6.7: trivial centralizer and embedding into `MulAut N` for a non-Abelian
  nontrivial finite normal subgroup of a 2-transitive group.
-/

universe u

namespace Liner

section Section20_6

variable {α : Type u}

/-- **Definition 20.6.1**: A subset `B` of `α` is a `G`-block for `G ≤ Perm α` if for every
`g ∈ G`, either `g '' B = B` or `g '' B ∩ B = ∅`. -/
def IsGBlock (G : Subgroup (Equiv.Perm α)) (B : Set α) : Prop :=
  ∀ g ∈ G, g '' B = B ∨ g '' B ∩ B = ∅

/-- **Definition 20.6.1**: A permutation group `G ≤ Perm α` is *primitive* if every `G`-block
is trivial (`B = Set.univ` or `B.Subsingleton`). -/
def IsPrimitivePerm (G : Subgroup (Equiv.Perm α)) : Prop :=
  ∀ B : Set α, IsGBlock G B → B = Set.univ ∨ B.Subsingleton

/-- **Proposition 20.6.2 (1)**: Every 2-transitive permutation group is primitive. -/
theorem isPrimitivePerm_of_isTwoTransitive {G : Subgroup (Equiv.Perm α)}
    (h2 : IsNTransitive (G : Set (Equiv.Perm α)) 2) :
    IsPrimitivePerm G := by
  intro B hB
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hne, hnsub⟩
  have hex_out : ∃ z : α, z ∉ B := by
    by_contra hall
    push Not at hall
    exact hne (Set.eq_univ_of_forall hall)
  rcases hex_out with ⟨z, hzB⟩
  rcases hnsub with ⟨x, hxB, y, hyB, hxy⟩
  have hxz : x ≠ z := fun h => hzB (h ▸ hxB)
  let f : Fin 2 → α := ![x, y]
  let g₀ : Fin 2 → α := ![x, z]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hxy
    · exact absurd hij.symm hxy
    · rfl
  have hg₀ : Function.Injective g₀ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hxz
    · exact absurd hij.symm hxz
    · rfl
  rcases h2 f g₀ hf hg₀ with ⟨g, hgG, hgf⟩
  have hgx : g x = x := hgf 0
  have hgy : g y = z := hgf 1
  rcases hB g hgG with heq | hdisj
  · exact hzB (heq ▸ ⟨y, hyB, hgy⟩)
  · exact Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨⟨x, hxB, hgx⟩, hxB⟩

/-- **Proposition 20.6.2 (2)** (strengthened): Every nontrivial subgroup normalized by a
primitive permutation group is transitive. -/
theorem isTransitivePerm_of_isPrimitivePerm_normal {G H : Subgroup (Equiv.Perm α)}
    (hprim : IsPrimitivePerm G) (hHne : H ≠ ⊥)
    (hHnorm : ∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H) :
    IsTransitivePerm (H : Set (Equiv.Perm α)) := by
  have hex : ∃ h₀ ∈ H, h₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hHne
    rw [eq_bot_iff]
    exact fun h hh => Subgroup.mem_bot.mpr (hall h hh)
  rcases hex with ⟨h₀, hh₀H, hh₀1⟩
  have hexo : ∃ o : α, h₀ o ≠ o := by
    by_contra hall
    push Not at hall
    exact hh₀1 (Equiv.ext hall)
  rcases hexo with ⟨o, hh₀o⟩
  let B : Set α := {y | ∃ h ∈ H, h o = y}
  have hoB : o ∈ B := ⟨1, H.one_mem, rfl⟩
  have hh₀B : h₀ o ∈ B := ⟨h₀, hh₀H, rfl⟩
  have hBblock : IsGBlock G B := by
    intro g hgG
    by_cases hinter : g '' B ∩ B = ∅
    · exact Or.inr hinter
    · left
      rcases Set.nonempty_iff_ne_empty.mpr hinter with ⟨_, ⟨_, ⟨φ, hφH, rfl⟩, rfl⟩, ψ, hψH, hψeq⟩
      have hgo : g (φ o) = ψ o := hψeq.symm
      ext z
      constructor
      · rintro ⟨_, ⟨h, hhH, rfl⟩, rfl⟩
        refine ⟨(g * (h * φ⁻¹) * g⁻¹) * ψ,
          H.mul_mem (hHnorm g hgG _ (H.mul_mem hhH (H.inv_mem hφH))) hψH, ?_⟩
        change g (h (φ⁻¹ (g⁻¹ (ψ o)))) = g (h o)
        simp [← hgo, Equiv.Perm.inv_def]
      · rintro ⟨h, hhH, rfl⟩
        have hmem : (g⁻¹ * (h * ψ⁻¹) * g) * φ ∈ H := by
          have := hHnorm g⁻¹ (G.inv_mem hgG) (h * ψ⁻¹) (H.mul_mem hhH (H.inv_mem hψH))
          simpa using H.mul_mem this hφH
        refine ⟨((g⁻¹ * (h * ψ⁻¹) * g) * φ) o, ⟨_, hmem, rfl⟩, ?_⟩
        change g (g⁻¹ (h (ψ⁻¹ (g (φ o))))) = h o
        simp [hgo, Equiv.Perm.inv_def]
  have hBuniv : B = Set.univ := by
    rcases hprim B hBblock with huniv | hsub
    · exact huniv
    · exact absurd (hsub hh₀B hoB) hh₀o
  intro x y
  have hx : x ∈ B := hBuniv.symm ▸ trivial
  have hy : y ∈ B := hBuniv.symm ▸ trivial
  rcases hx with ⟨h₁, hh₁, rfl⟩
  rcases hy with ⟨h₂, hh₂, rfl⟩
  refine ⟨h₂ * h₁⁻¹, H.mul_mem hh₂ (H.inv_mem hh₁), ?_⟩
  change h₂ (h₁⁻¹ (h₁ o)) = h₂ o
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- **Proposition 20.6.2 (3)**: Every transitive Abelian permutation group is sharply
transitive. -/
theorem isSharplyTransitivePerm_of_transitive_abelian {H : Subgroup (Equiv.Perm α)}
    (htr : IsTransitivePerm (H : Set (Equiv.Perm α)))
    (hab : ∀ a b : H, a * b = b * a) :
    IsSharplyTransitivePerm (H : Set (Equiv.Perm α)) := by
  intro x y
  rcases htr x y with ⟨h, hhH, hhx⟩
  refine ⟨h, ⟨hhH, hhx⟩, fun g ⟨hgH, hgx⟩ => ?_⟩
  ext z
  rcases htr x z with ⟨f, hfH, rfl⟩
  have hgf : g * f = f * g := congrArg Subtype.val (hab ⟨g, hgH⟩ ⟨f, hfH⟩)
  have hhf : h * f = f * h := congrArg Subtype.val (hab ⟨h, hhH⟩ ⟨f, hfH⟩)
  calc g (f x) = (g * f) x := rfl
    _ = (f * g) x := by rw [hgf]
    _ = f (g x) := rfl
    _ = f (h x) := by rw [hgx, hhx]
    _ = (f * h) x := rfl
    _ = (h * f) x := by rw [hhf]
    _ = h (f x) := rfl

/-- **Proposition 20.6.2 (4)**: If `G` is primitive and `A` is a nontrivial normal Abelian
subgroup of `G`, then `A` is contained in every nontrivial normal subgroup `H` of `G`. -/
theorem le_normal_of_isPrimitivePerm_abelian {G A H : Subgroup (Equiv.Perm α)}
    (hprim : IsPrimitivePerm G)
    (hAG : A ≤ G) (hAne : A ≠ ⊥) (hAnorm : ∀ g ∈ G, ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (hAab : ∀ a b : A, a * b = b * a)
    (hHG : H ≤ G) (hHne : H ≠ ⊥) (hHnorm : ∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H) :
    A ≤ H := by
  have hAtr : IsTransitivePerm (A : Set (Equiv.Perm α)) :=
    isTransitivePerm_of_isPrimitivePerm_normal hprim hAne hAnorm
  have hAsh : IsSharplyTransitivePerm (A : Set (Equiv.Perm α)) :=
    isSharplyTransitivePerm_of_transitive_abelian hAtr hAab
  have hAHne : A ⊓ H ≠ ⊥ := by
    intro hbot
    have hcomm : ∀ a ∈ A, ∀ h ∈ H, a * h = h * a := by
      intro a ha h hh
      have hcA : a * h * a⁻¹ * h⁻¹ ∈ A := by
        have h1 : h * a⁻¹ * h⁻¹ ∈ A := hAnorm h (hHG hh) a⁻¹ (A.inv_mem ha)
        simpa [mul_assoc] using A.mul_mem ha h1
      have hcH : a * h * a⁻¹ * h⁻¹ ∈ H :=
        H.mul_mem (hHnorm a (hAG ha) h hh) (H.inv_mem hh)
      have hc1 : a * h * a⁻¹ * h⁻¹ = 1 :=
        Subgroup.mem_bot.mp (hbot ▸ (⟨hcA, hcH⟩ : a * h * a⁻¹ * h⁻¹ ∈ A ⊓ H))
      calc a * h = (a * h * a⁻¹ * h⁻¹) * (h * a) := by group
        _ = 1 * (h * a) := by rw [hc1]
        _ = h * a := one_mul _
    have hex : ∃ h ∈ H, h ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hHne
      rw [eq_bot_iff]
      exact fun h hh => Subgroup.mem_bot.mpr (hall h hh)
    rcases hex with ⟨h, hhH, hh1⟩
    have hexo : ∃ o : α, h o ≠ o := by
      by_contra hall
      push Not at hall
      exact hh1 (Equiv.ext hall)
    rcases hexo with ⟨o, _⟩
    rcases hAtr o (h o) with ⟨a, haA, hao⟩
    have hah : h = a := by
      ext x
      rcases hAtr o x with ⟨b, hbA, rfl⟩
      have hhb : h * b = b * h := (hcomm b hbA h hhH).symm
      have hba : b * a = a * b := congrArg Subtype.val (hAab ⟨b, hbA⟩ ⟨a, haA⟩)
      calc h (b o) = (h * b) o := rfl
        _ = (b * h) o := by rw [hhb]
        _ = b (h o) := rfl
        _ = b (a o) := by rw [hao]
        _ = (b * a) o := rfl
        _ = (a * b) o := by rw [hba]
        _ = a (b o) := rfl
    have hmem : h ∈ A ⊓ H := ⟨hah ▸ haA, hhH⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hh1 hmem
  have hAHnorm : ∀ g ∈ G, ∀ x ∈ A ⊓ H, g * x * g⁻¹ ∈ A ⊓ H :=
    fun g hg x ⟨hxA, hxH⟩ => ⟨hAnorm g hg x hxA, hHnorm g hg x hxH⟩
  have hAHtr : IsTransitivePerm ((A ⊓ H : Subgroup (Equiv.Perm α)) : Set (Equiv.Perm α)) :=
    isTransitivePerm_of_isPrimitivePerm_normal hprim hAHne hAHnorm
  intro a haA
  by_cases ha1 : a = 1
  · exact ha1 ▸ H.one_mem
  have hexo : ∃ o : α, a o ≠ o := by
    by_contra hall
    push Not at hall
    exact ha1 (Equiv.ext hall)
  rcases hexo with ⟨o, _⟩
  rcases hAHtr o (a o) with ⟨b, ⟨hbA, hbH⟩, hbo⟩
  have hab : a = b := (hAsh o (a o)).unique ⟨haA, rfl⟩ ⟨hbA, hbo⟩
  exact hab ▸ hbH

/-- **Proposition 20.6.2 (5)**: If `G` is 2-transitive and `H` is a sharply transitive normal
subgroup of `G`, then any two nonidentity elements of `H` are conjugate in `G` (and hence have
the same order). -/
theorem conj_of_isTwoTransitive_sharplyTransitive {G H : Subgroup (Equiv.Perm α)}
    (h2 : IsNTransitive (G : Set (Equiv.Perm α)) 2)
    (hHnorm : ∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H)
    (hHsh : IsSharplyTransitivePerm (H : Set (Equiv.Perm α)))
    {h₁ h₂ : Equiv.Perm α} (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) (hne₁ : h₁ ≠ 1) (hne₂ : h₂ ≠ 1) :
    ∃ g ∈ G, g⁻¹ * h₂ * g = h₁ := by
  have hexo : ∃ o : α, h₁ o ≠ o := by
    by_contra hall
    push Not at hall
    exact hne₁ (Equiv.ext hall)
  rcases hexo with ⟨o, ho₁⟩
  have ho₂ : h₂ o ≠ o := fun h => hne₂ ((hHsh o o).unique ⟨hh₂, h⟩ ⟨H.one_mem, rfl⟩)
  let f : Fin 2 → α := ![o, h₁ o]
  let g₀ : Fin 2 → α := ![o, h₂ o]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij.symm ho₁
    · exact absurd hij ho₁
    · rfl
  have hg₀ : Function.Injective g₀ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij.symm ho₂
    · exact absurd hij ho₂
    · rfl
  rcases h2 f g₀ hf hg₀ with ⟨g, hgG, hgf⟩
  have hgo : g o = o := hgf 0
  have hgh : g (h₁ o) = h₂ o := hgf 1
  have hconjH : g⁻¹ * h₂ * g ∈ H := by
    have := hHnorm g⁻¹ (G.inv_mem hgG) h₂ hh₂
    simpa using this
  have hconjo : (g⁻¹ * h₂ * g) o = h₁ o := by
    change g⁻¹ (h₂ (g o)) = h₁ o
    rw [hgo, ← hgh, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  exact ⟨g, hgG, (hHsh o (h₁ o)).unique ⟨hconjH, hconjo⟩ ⟨hh₁, rfl⟩⟩

private lemma eq_prime_pow_of_forall_prime_dvd {n p : ℕ} (hp : Nat.Prime p) (hn : 0 < n)
    (hdiv : ∀ q : ℕ, Nat.Prime q → q ∣ n → q = p) :
    ∃ k : ℕ, n = p ^ k := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · exact ⟨0, by rw [hm1, pow_zero]⟩
    · rcases Nat.exists_prime_and_dvd hm1 with ⟨q, hq, hqm⟩
      have hqp : q = p := hdiv q hq hqm
      rw [hqp] at hqm
      rcases hqm with ⟨r, rfl⟩
      have hrpos : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | hpos
        · simp at hn
        · exact hpos
      have hrlt : r < p * r := lt_mul_of_one_lt_left hrpos hp.one_lt
      rcases ih r hrlt hrpos (fun q' hq' hq'r => hdiv q' hq' (dvd_mul_of_dvd_right hq'r p)) with
        ⟨k, rfl⟩
      exact ⟨k + 1, by rw [pow_succ']⟩

/-- **Proposition 20.6.3** (strengthened): For a nontrivial finite subgroup `H` normalized by a
2-transitive permutation group `G ≤ Perm α`, the following are equivalent:
1. `H` is Abelian;
2. `H` is sharply transitive;
3. `H` is elementary Abelian. -/
theorem finite_normal_of_isTwoTransitive_tfae {G H : Subgroup (Equiv.Perm α)}
    (h2 : IsNTransitive (G : Set (Equiv.Perm α)) 2) (hHne : H ≠ ⊥)
    (hHnorm : ∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H) [Finite H] :
    List.TFAE
      [ ∀ a b : H, a * b = b * a
      , IsSharplyTransitivePerm (H : Set (Equiv.Perm α))
      , (∀ a b : H, a * b = b * a) ∧ ∃ p : ℕ, Nat.Prime p ∧ ∀ h : H, h ^ p = 1 ] := by
  have hprim : IsPrimitivePerm G := isPrimitivePerm_of_isTwoTransitive h2
  have hHtr : IsTransitivePerm (H : Set (Equiv.Perm α)) :=
    isTransitivePerm_of_isPrimitivePerm_normal hprim hHne hHnorm
  tfae_have 1 → 2 := fun hab => isSharplyTransitivePerm_of_transitive_abelian hHtr hab
  tfae_have 2 → 3 := by
    intro hHsh
    have : Fintype H := Fintype.ofFinite H
    have hcard_gt : 1 < Fintype.card H := by
      have hex : ∃ h : H, h ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hHne
        rw [eq_bot_iff]
        exact fun h hh => Subgroup.mem_bot.mpr (congrArg Subtype.val (hall ⟨h, hh⟩))
      rcases hex with ⟨h, hh1⟩
      exact Fintype.one_lt_card_iff.mpr ⟨1, h, hh1.symm⟩
    rcases Nat.exists_prime_and_dvd (by omega : Fintype.card H ≠ 1) with ⟨p, hp, hpdvd⟩
    have : Fact (Nat.Prime p) := ⟨hp⟩
    rcases exists_prime_orderOf_dvd_card p hpdvd with ⟨h₀, hh₀ord⟩
    have hh₀ne : h₀ ≠ 1 := by
      intro h1
      rw [h1, orderOf_one] at hh₀ord
      exact hp.ne_one hh₀ord.symm
    have hord_eq : ∀ h : H, h ≠ 1 → orderOf h = p := by
      intro h hne
      rcases conj_of_isTwoTransitive_sharplyTransitive h2 hHnorm hHsh h.2 h₀.2
        (fun h1 => hne (Subtype.ext h1)) (fun h1 => hh₀ne (Subtype.ext h1)) with ⟨g, _, hconj⟩
      have hcp : ∀ n : ℕ, (g⁻¹ * h₀.1 * g) ^ n = g⁻¹ * h₀.1 ^ n * g := fun n => by
        induction n with
        | zero => group
        | succ n ih => rw [pow_succ, ih, pow_succ]; group
      have hhp : h ^ p = 1 := by
        apply Subtype.ext
        rw [Subgroup.coe_pow, ← hconj, hcp p]
        have h0p : h₀.1 ^ p = 1 := by
          rw [← Subgroup.coe_pow, ← hh₀ord, pow_orderOf_eq_one]; rfl
        rw [h0p, Subgroup.coe_one]; group
      have hdvd : orderOf h ∣ p := orderOf_dvd_of_pow_eq_one hhp
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
      · exact absurd (orderOf_eq_one_iff.mp h1) hne
      · exact hp_eq
    have hpow : ∀ h : H, h ^ p = 1 := by
      intro h
      by_cases h1 : h = 1
      · rw [h1, one_pow]
      · rw [← hord_eq h h1, pow_orderOf_eq_one]
    have hdiv : ∀ q : ℕ, Nat.Prime q → q ∣ Fintype.card H → q = p := by
      intro q hq hqdvd
      have : Fact (Nat.Prime q) := ⟨hq⟩
      rcases exists_prime_orderOf_dvd_card q hqdvd with ⟨x, hxord⟩
      have hxne : x ≠ 1 := by
        intro h1
        rw [h1, orderOf_one] at hxord
        exact hq.ne_one hxord.symm
      exact hxord.symm.trans (hord_eq x hxne)
    rcases eq_prime_pow_of_forall_prime_dvd hp Fintype.card_pos hdiv with ⟨k, hcard_eq⟩
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rw [pow_zero] at hcard_eq; omega
      · exact hpos
    have hZnt : Nontrivial (Subgroup.center H) :=
      burnside_center_nontrivial hp hk_pos hcard_eq
    let Z : Subgroup (Equiv.Perm α) := (Subgroup.center H).map H.subtype
    have hZleH : Z ≤ H := by
      rintro _ ⟨z, _, rfl⟩; exact z.2
    have hZne : Z ≠ ⊥ := by
      intro hbot
      rcases exists_ne (1 : Subgroup.center H) with ⟨z, hz1⟩
      have hmem : z.1.1 ∈ Z := ⟨z.1, z.2, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      exact hz1 (Subtype.ext (Subtype.ext hmem))
    have hZnorm : ∀ g ∈ G, ∀ z ∈ Z, g * z * g⁻¹ ∈ Z := by
      rintro g hgG _ ⟨z, hzZ, rfl⟩
      have hgzH : g * z.1 * g⁻¹ ∈ H := hHnorm g hgG z.1 z.2
      refine ⟨⟨g * z.1 * g⁻¹, hgzH⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_center_iff]
      intro y
      apply Subtype.ext
      have hgyH : g⁻¹ * y.1 * g ∈ H := by
        have := hHnorm g⁻¹ (G.inv_mem hgG) y.1 y.2
        simpa using this
      have hcomm := Subgroup.mem_center_iff.mp (SetLike.mem_coe.mp hzZ) ⟨g⁻¹ * y.1 * g, hgyH⟩
      have hcomm' : g⁻¹ * y.1 * g * z.1 = z.1 * (g⁻¹ * y.1 * g) := congrArg Subtype.val hcomm
      calc y.1 * (g * z.1 * g⁻¹) = g * (g⁻¹ * y.1 * g * z.1) * g⁻¹ := by group
        _ = g * (z.1 * (g⁻¹ * y.1 * g)) * g⁻¹ := by rw [hcomm']
        _ = g * z.1 * g⁻¹ * y.1 := by group
    have hZtr : IsTransitivePerm (Z : Set (Equiv.Perm α)) :=
      isTransitivePerm_of_isPrimitivePerm_normal hprim hZne hZnorm
    have hHZ : ∀ h : H, h ∈ Subgroup.center H := by
      intro h
      by_cases h1 : h = 1
      · exact h1 ▸ (Subgroup.center H).one_mem
      have hexo : ∃ o : α, h.1 o ≠ o := by
        by_contra hall
        push Not at hall
        exact h1 (Subtype.ext (Equiv.ext hall))
      rcases hexo with ⟨o, _⟩
      rcases hZtr o (h.1 o) with ⟨z, ⟨z', hz'Z, rfl⟩, hzo⟩
      have heq : h = z' := Subtype.ext ((hHsh o (h.1 o)).unique ⟨h.2, rfl⟩ ⟨z'.2, hzo⟩)
      exact heq ▸ hz'Z
    exact ⟨fun a b => Subgroup.mem_center_iff.mp (hHZ b) a, p, hp, hpow⟩
  tfae_have 3 → 1 := fun ⟨hab, _⟩ => hab
  tfae_finish

/-- **Definition 20.6.4**: A subgroup `M ≤ G` is *maximal* in `G` if `M < G` and there is no
strictly intermediate subgroup `M < H < G`. -/
def IsMaximalPermSubgroup {G : Type u} [Group G] (M K : Subgroup G) : Prop :=
  M < K ∧ ∀ H : Subgroup G, M < H → H ≤ K → H = K

/-- **Definition 20.6.4**: A subgroup `N ≤ G` is *minimal normal* in `G` if `N` is nontrivial,
normal in `G`, and contains no nontrivial proper subgroup normal in `G`. -/
def IsMinimalNormalPermSubgroup (G N : Subgroup (Equiv.Perm α)) : Prop :=
  N ≤ G ∧ N ≠ ⊥ ∧ (∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) ∧
  ∀ K : Subgroup (Equiv.Perm α), K ≤ N → K ≠ ⊥ →
    (∀ g ∈ G, ∀ k ∈ K, g * k * g⁻¹ ∈ K) → K = N

/-- A subgroup `N ≤ Perm α` is *simple* if it is nontrivial and has no nontrivial proper normal
subgroup. -/
def IsSimplePermSubgroup (N : Subgroup (Equiv.Perm α)) : Prop :=
  N ≠ ⊥ ∧ ∀ K : Subgroup (Equiv.Perm α), K ≤ N →
    (∀ n ∈ N, ∀ k ∈ K, n * k * n⁻¹ ∈ K) → K = ⊥ ∨ K = N

/-- **Proposition 20.6.5**: A transitive permutation group `G ≤ Perm α` (with `Nontrivial α`) is
primitive if and only if for every `x : α`, its stabilizer `G_x` is a maximal subgroup of `G`. -/
theorem isPrimitivePerm_iff_stabilizer_maximal [Nontrivial α] {G : Subgroup (Equiv.Perm α)}
    (htr : IsTransitivePerm (G : Set (Equiv.Perm α))) :
    IsPrimitivePerm G ↔ ∀ x : α, IsMaximalPermSubgroup (permStabilizer G x) G := by
  constructor
  · intro hprim x
    have hlt : permStabilizer G x < G := by
      refine lt_of_le_of_ne (fun _ hg => hg.1) fun heq => ?_
      rcases exists_ne x with ⟨y, hyx⟩
      rcases htr x y with ⟨g, hgG, hgx⟩
      have hgx' : g x = x := (heq.symm ▸ hgG : g ∈ permStabilizer G x).2
      exact hyx (hgx.symm.trans hgx')
    refine ⟨hlt, fun H hltH hHG => ?_⟩
    have hexH : ∃ h ∈ H, h x ≠ x := by
      by_contra hall
      push Not at hall
      exact hltH.ne (le_antisymm hltH.le (fun h hh => ⟨hHG hh, hall h hh⟩))
    rcases hexH with ⟨h₀, hh₀H, hh₀x⟩
    let B : Set α := {y | ∃ h ∈ H, h x = y}
    have hxB : x ∈ B := ⟨1, H.one_mem, rfl⟩
    have hh₀B : h₀ x ∈ B := ⟨h₀, hh₀H, rfl⟩
    have hBblock : IsGBlock G B := by
      intro g hgG
      by_cases hinter : g '' B ∩ B = ∅
      · exact Or.inr hinter
      · left
        rcases Set.nonempty_iff_ne_empty.mpr hinter with ⟨_, ⟨_, ⟨φ, hφH, rfl⟩, rfl⟩, ψ, hψH, hψeq⟩
        have hstab : ψ⁻¹ * g * φ ∈ permStabilizer G x := by
          refine ⟨G.mul_mem (G.mul_mem (G.inv_mem (hHG hψH)) hgG) (hHG hφH), ?_⟩
          change ψ⁻¹ (g (φ x)) = x
          rw [← hψeq, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        have hgH : g ∈ H := by
          have h1 : ψ * (ψ⁻¹ * g * φ) * φ⁻¹ ∈ H :=
            H.mul_mem (H.mul_mem hψH (hltH.le hstab)) (H.inv_mem hφH)
          simpa [mul_assoc] using h1
        ext z
        constructor
        · rintro ⟨_, ⟨h, hhH, rfl⟩, rfl⟩
          exact ⟨g * h, H.mul_mem hgH hhH, rfl⟩
        · rintro ⟨h, hhH, rfl⟩
          refine ⟨(g⁻¹ * h) x, ⟨g⁻¹ * h, H.mul_mem (H.inv_mem hgH) hhH, rfl⟩, ?_⟩
          change g (g⁻¹ (h x)) = h x
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    have hBuniv : B = Set.univ := by
      rcases hprim B hBblock with huniv | hsub
      · exact huniv
      · exact absurd (hsub hh₀B hxB) hh₀x
    refine le_antisymm hHG fun g hgG => ?_
    have hgx : g x ∈ B := hBuniv.symm ▸ trivial
    rcases hgx with ⟨h, hhH, hhx⟩
    have hstab : h⁻¹ * g ∈ permStabilizer G x := by
      refine ⟨G.mul_mem (G.inv_mem (hHG hhH)) hgG, ?_⟩
      change h⁻¹ (g x) = x
      rw [← hhx, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    have := H.mul_mem hhH (hltH.le hstab)
    simpa [mul_assoc] using this
  · intro hmax B hB
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hne, hnsub⟩
    have hex_out : ∃ z : α, z ∉ B := by
      by_contra hall
      push Not at hall
      exact hne (Set.eq_univ_of_forall hall)
    rcases hex_out with ⟨z, hzB⟩
    rcases hnsub with ⟨x, hxB, y, hyB, hxy⟩
    let GB : Subgroup (Equiv.Perm α) :=
      { carrier := {g | g ∈ G ∧ g '' B = B}
        mul_mem' {a b} ha hb := ⟨G.mul_mem ha.1 hb.1, by
          change (a * b) '' B = B
          rw [Equiv.Perm.coe_mul, Set.image_comp, hb.2, ha.2]⟩
        one_mem' := ⟨G.one_mem, Set.image_id B⟩
        inv_mem' {a} ha := ⟨G.inv_mem ha.1, by
          ext u
          constructor
          · rintro ⟨v, hvB, rfl⟩
            have hv' : v ∈ a '' B := ha.2.symm ▸ hvB
            rcases hv' with ⟨w, hwB, rfl⟩
            change a⁻¹ (a w) ∈ B
            rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
            exact hwB
          · intro huB
            refine ⟨a u, ha.2 ▸ ⟨u, huB, rfl⟩, ?_⟩
            change a⁻¹ (a u) = u
            rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]⟩ }
    have hle : permStabilizer G x ≤ GB := by
      intro g ⟨hgG, hgx⟩
      refine ⟨hgG, ?_⟩
      rcases hB g hgG with heq | hdisj
      · exact heq
      · exact absurd (Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨⟨x, hxB, hgx⟩, hxB⟩) id
    rcases htr x y with ⟨g₁, hg₁G, hg₁x⟩
    have hg₁GB : g₁ ∈ GB := by
      refine ⟨hg₁G, ?_⟩
      rcases hB g₁ hg₁G with heq | hdisj
      · exact heq
      · exact absurd (Set.eq_empty_iff_forall_notMem.mp hdisj y ⟨⟨x, hxB, hg₁x⟩, hyB⟩) id
    have hlt : permStabilizer G x < GB :=
      lt_of_le_of_ne hle fun heq => hxy (hg₁x.symm.trans (heq.symm ▸ hg₁GB).2).symm
    have hGB_eq : GB = G := (hmax x).2 GB hlt (fun _ hg => hg.1)
    rcases htr x z with ⟨g₂, hg₂G, hg₂x⟩
    have hg₂GB : g₂ ∈ GB := hGB_eq.symm ▸ hg₂G
    exact hzB (hg₂GB.2 ▸ ⟨x, hxB, hg₂x⟩)

/-- **Proposition 20.6.6**: Let `N` be a nontrivial finite normal subgroup of a 2-transitive
permutation group `G ≤ Perm α`. If `N` is simple, then `N` is contained in any nontrivial
normal subgroup `H` of `G`. -/
theorem le_normal_of_isTwoTransitive_simple {G N H : Subgroup (Equiv.Perm α)}
    (h2 : IsNTransitive (G : Set (Equiv.Perm α)) 2)
    (hNG : N ≤ G) (hNnorm : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N)
    (hNsim : IsSimplePermSubgroup N) [Finite N]
    (hHG : H ≤ G) (hHne : H ≠ ⊥) (hHnorm : ∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H) :
    N ≤ H := by
  by_contra hnotle
  have hNH_norm : ∀ n ∈ N, ∀ k ∈ N ⊓ H, n * k * n⁻¹ ∈ N ⊓ H :=
    fun n hn k ⟨hkN, hkH⟩ => ⟨N.mul_mem (N.mul_mem hn hkN) (N.inv_mem hn), hHnorm n (hNG hn) k hkH⟩
  have hNH_bot : N ⊓ H = ⊥ := by
    rcases hNsim.2 (N ⊓ H) inf_le_left hNH_norm with hbot | htop
    · exact hbot
    · exact absurd (htop ▸ inf_le_right) hnotle
  have hcomm : ∀ x ∈ N, ∀ y ∈ H, x * y = y * x := by
    intro x hx y hy
    have hcN : x * y * x⁻¹ * y⁻¹ ∈ N := by
      have h1 : y * x⁻¹ * y⁻¹ ∈ N := hNnorm y (hHG hy) x⁻¹ (N.inv_mem hx)
      simpa [mul_assoc] using N.mul_mem hx h1
    have hcH : x * y * x⁻¹ * y⁻¹ ∈ H :=
      H.mul_mem (hHnorm x (hNG hx) y hy) (H.inv_mem hy)
    have hc1 : x * y * x⁻¹ * y⁻¹ = 1 :=
      Subgroup.mem_bot.mp (hNH_bot ▸ (⟨hcN, hcH⟩ : x * y * x⁻¹ * y⁻¹ ∈ N ⊓ H))
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = 1 * (y * x) := by rw [hc1]
      _ = y * x := one_mul _
  have hprim : IsPrimitivePerm G := isPrimitivePerm_of_isTwoTransitive h2
  have hNtr : IsTransitivePerm (N : Set (Equiv.Perm α)) :=
    isTransitivePerm_of_isPrimitivePerm_normal hprim hNsim.1 hNnorm
  have hHtr : IsTransitivePerm (H : Set (Equiv.Perm α)) :=
    isTransitivePerm_of_isPrimitivePerm_normal hprim hHne hHnorm
  have hNsh : IsSharplyTransitivePerm (N : Set (Equiv.Perm α)) := by
    intro x y
    rcases hNtr x y with ⟨n, hnN, hnx⟩
    refine ⟨n, ⟨hnN, hnx⟩, fun m ⟨hmN, hmx⟩ => ?_⟩
    ext z
    rcases hHtr x z with ⟨h, hhH, rfl⟩
    have hmh : m * h = h * m := hcomm m hmN h hhH
    have hnh : n * h = h * n := hcomm n hnN h hhH
    calc m (h x) = (m * h) x := rfl
      _ = (h * m) x := by rw [hmh]
      _ = h (m x) := rfl
      _ = h (n x) := by rw [hmx, hnx]
      _ = (h * n) x := rfl
      _ = (n * h) x := by rw [hnh]
      _ = n (h x) := rfl
  have hNab : ∀ a b : N, a * b = b * a :=
    ((finite_normal_of_isTwoTransitive_tfae h2 hNsim.1 hNnorm).out 2 1).mp hNsh
  exact hnotle (le_normal_of_isPrimitivePerm_abelian hprim hNG hNsim.1 hNnorm hNab hHG hHne hHnorm)

/-- The centralizer `C_G(N) = {g ∈ G : ∀ x ∈ N, g * x = x * g}` in `Perm α`. -/
def permCentralizer (G N : Subgroup (Equiv.Perm α)) : Subgroup (Equiv.Perm α) where
  carrier := {g | g ∈ G ∧ ∀ x ∈ N, g * x = x * g}
  mul_mem' {a b} ha hb := ⟨G.mul_mem ha.1 hb.1, fun x hx => by
    calc a * b * x = a * (b * x) := mul_assoc _ _ _
      _ = a * (x * b) := by rw [hb.2 x hx]
      _ = a * x * b := (mul_assoc _ _ _).symm
      _ = x * a * b := by rw [ha.2 x hx]
      _ = x * (a * b) := mul_assoc _ _ _⟩
  one_mem' := ⟨G.one_mem, fun x _ => by rw [one_mul, mul_one]⟩
  inv_mem' {a} ha := ⟨G.inv_mem ha.1, fun x hx => by
    calc a⁻¹ * x = a⁻¹ * (x * a) * a⁻¹ := by group
      _ = a⁻¹ * (a * x) * a⁻¹ := by rw [ha.2 x hx]
      _ = x * a⁻¹ := by group⟩

/-- **Proposition 20.6.7** (strengthened): Let `N` be a nontrivial finite subgroup normalized by
a 2-transitive permutation group `G ≤ Perm α`. If `N` is not Abelian, then `C_G(N) = ⊥` and the
conjugation homomorphism `G →* MulAut N` is injective. -/
theorem centralizer_eq_bot_of_isTwoTransitive_nonAbelian {G N : Subgroup (Equiv.Perm α)}
    (h2 : IsNTransitive (G : Set (Equiv.Perm α)) 2)
    (hNne : N ≠ ⊥) (hNnorm : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N)
    [Finite N] (hNnonAb : ¬ ∀ a b : N, a * b = b * a) :
    permCentralizer G N = ⊥ ∧
    ∃ φ : G →* MulAut N, Function.Injective φ := by
  have hCbot : permCentralizer G N = ⊥ := by
    by_contra hCne
    have hCnorm : ∀ g ∈ G, ∀ c ∈ permCentralizer G N, g * c * g⁻¹ ∈ permCentralizer G N := by
      intro g hgG c ⟨hcG, hcc⟩
      refine ⟨G.mul_mem (G.mul_mem hgG hcG) (G.inv_mem hgG), fun x hx => ?_⟩
      have hgx : g⁻¹ * x * g ∈ N := by
        have := hNnorm g⁻¹ (G.inv_mem hgG) x hx
        simpa using this
      have h1 := hcc (g⁻¹ * x * g) hgx
      calc g * c * g⁻¹ * x = g * (c * (g⁻¹ * x * g)) * g⁻¹ := by group
        _ = g * (g⁻¹ * x * g * c) * g⁻¹ := by rw [h1]
        _ = x * (g * c * g⁻¹) := by group
    have hprim : IsPrimitivePerm G := isPrimitivePerm_of_isTwoTransitive h2
    have hNtr : IsTransitivePerm (N : Set (Equiv.Perm α)) :=
      isTransitivePerm_of_isPrimitivePerm_normal hprim hNne hNnorm
    have hCtr : IsTransitivePerm ((permCentralizer G N : Subgroup (Equiv.Perm α)) :
        Set (Equiv.Perm α)) :=
      isTransitivePerm_of_isPrimitivePerm_normal hprim hCne hCnorm
    have hNsh : IsSharplyTransitivePerm (N : Set (Equiv.Perm α)) := by
      intro x y
      rcases hNtr x y with ⟨n, hnN, hnx⟩
      refine ⟨n, ⟨hnN, hnx⟩, fun m ⟨hmN, hmx⟩ => ?_⟩
      ext z
      rcases hCtr x z with ⟨c, ⟨_, hcc⟩, rfl⟩
      have hmc : m * c = c * m := (hcc m hmN).symm
      have hnc : n * c = c * n := (hcc n hnN).symm
      calc m (c x) = (m * c) x := rfl
        _ = (c * m) x := by rw [hmc]
        _ = c (m x) := rfl
        _ = c (n x) := by rw [hmx, hnx]
        _ = (c * n) x := rfl
        _ = (n * c) x := by rw [hnc]
        _ = n (c x) := rfl
    exact hNnonAb (((finite_normal_of_isTwoTransitive_tfae h2 hNne hNnorm).out 2 1).mp hNsh)
  refine ⟨hCbot, ?_⟩
  let φ : G →* MulAut N :=
    { toFun := fun g =>
        { toFun := fun x => ⟨g.1 * x.1 * g.1⁻¹, hNnorm g.1 g.2 x.1 x.2⟩
          invFun := fun x => ⟨g.1⁻¹ * x.1 * g.1, by
            simpa using hNnorm g.1⁻¹ (G.inv_mem g.2) x.1 x.2⟩
          left_inv := fun x => Subtype.ext (by group)
          right_inv := fun x => Subtype.ext (by group)
          map_mul' := fun x y => Subtype.ext (by
            change g.1 * (x.1 * y.1) * g.1⁻¹ = g.1 * x.1 * g.1⁻¹ * (g.1 * y.1 * g.1⁻¹)
            group) }
      map_one' := by
        apply MulEquiv.ext; intro x; apply Subtype.ext
        change (1 : Equiv.Perm α) * x.1 * 1⁻¹ = x.1; group
      map_mul' := fun a b => by
        apply MulEquiv.ext; intro x; apply Subtype.ext
        change a.1 * b.1 * x.1 * (a.1 * b.1)⁻¹ = a.1 * (b.1 * x.1 * b.1⁻¹) * a.1⁻¹
        group }
  refine ⟨φ, (MonoidHom.ker_eq_bot_iff φ).mp ?_⟩
  rw [eq_bot_iff]
  intro g hg
  rw [MonoidHom.mem_ker] at hg
  have hmem : g.1 ∈ permCentralizer G N := by
    refine ⟨g.2, fun x hx => ?_⟩
    have h1 : (φ g) ⟨x, hx⟩ = ⟨x, hx⟩ := by rw [hg]; rfl
    have h2' : g.1 * x * g.1⁻¹ = x := congrArg Subtype.val h1
    calc g.1 * x = g.1 * x * g.1⁻¹ * g.1 := by group
      _ = x * g.1 := by rw [h2']
  rw [hCbot, Subgroup.mem_bot] at hmem
  exact Subgroup.mem_bot.mpr (Subtype.ext hmem)

end Section20_6

end Liner
