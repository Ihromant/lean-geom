import LeanGeom.Liner.Axioms
import Mathlib.Tactic.TFAE

/-!
# Steiner Liners (Chapter 4, §4.2)

Formalization of Definition 4.2.1, Exercises 4.2.2–4.2.3, Corollaries 4.2.4–4.2.5,
Theorem 4.2.7 (per-plane and 3-balanced versions), midpoint operation and algebraic
characterizations (Theorem 4.2.8, Propositions 4.2.9–4.2.10), and Theorem 4.2.12.
-/

open Set Cardinal

universe u

namespace Liner

/-! ## Algebraic definitions for magmas and loops (§4.2) -/

section MagmaDefs

variable {M : Type u}

def IsCommOp (op : M → M → M) : Prop := ∀ x y, op x y = op y x
def IsAssocOp (op : M → M → M) : Prop := ∀ x y z, op (op x y) z = op x (op y z)
def IsIdempOp (op : M → M → M) : Prop := ∀ x, op x x = x
def IsInvolOp (op : M → M → M) : Prop := ∀ x y, op x (op x y) = y
def IsSelfDistribOp (op : M → M → M) : Prop := ∀ x y z, op x (op y z) = op (op x y) (op x z)
def IsUnitalOp (op : M → M → M) (e : M) : Prop := ∀ x, op x e = x ∧ op e x = x
def IsQuasigroupOp (op : M → M → M) : Prop :=
  ∀ a b, (∃! x, op a x = b) ∧ (∃! y, op y a = b)
def IsLoopOp (op : M → M → M) (e : M) : Prop := IsUnitalOp op e ∧ IsQuasigroupOp op
def IsMoufangOp (op : M → M → M) : Prop :=
  ∀ x y z, op (op x y) (op z x) = op (op x (op y z)) x
def HasExpThreeOp (op : M → M → M) (e : M) : Prop :=
  ∀ x, op (op x x) x = e ∧ op x (op x x) = e

def IsSubmagma (op : M → M → M) (S : Set M) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, op x y ∈ S

def IsSubloop (op : M → M → M) (S : Set M) : Prop :=
  IsSubmagma op S ∧ ∀ a ∈ S, ∀ b ∈ S, (∃ x ∈ S, op a x = b) ∧ (∃ y ∈ S, op y a = b)

end MagmaDefs

section SteinerLiners

variable {X : Type u} [Liner X]

/-! ## 4.2. Steiner liners -/

/-- **Definition 4.2.1**: A liner `X` is *Steiner* if it is `2`-balanced with `|X|₂ = 3`. -/
def IsSteiner (X : Type u) [Liner X] : Prop :=
  IsKBalancedWith X 2 3

lemma IsSteiner.isLong_three (hS : IsSteiner X) : IsLong X 3 :=
  fun _ hL => le_of_eq (hS.mk_line hL).symm

/-- **Exercise 4.2.2**: Every Steiner liner is proaffine. -/
theorem isProaffine_of_isSteiner (hS : IsSteiner X) : IsProaffine X :=
  isProaffine_of_mk_line_le_three fun _ hL => le_of_eq (hS.mk_line hL)

/-- **Exercise 4.2.3**: A Steiner liner is affine iff it is injective. -/
theorem isAffine_iff_isInjective_of_isSteiner (hS : IsSteiner X) :
    IsAffine X ↔ IsInjective X := by
  constructor
  · intro hAff o x y p ⟨hpxy, hp_not⟩ u ⟨huoy, hu_not⟩
    have hpox : p ∉ line o x := fun h => hp_not (Or.inl h)
    have hpoy : p ∉ line o y := fun h => hp_not (Or.inr h)
    have huo : u ≠ o := fun h => hu_not (Or.inl h)
    have huy : u ≠ y := fun h => hu_not (Or.inr h)
    have hoy : o ≠ y := fun h => hpox (line_comm x o ▸ (h ▸ hpxy))
    rcases hAff o x y p ⟨hpxy, hpox⟩ with ⟨w, hwoy, hiff⟩
    have hw_ne_o : w ≠ o := by
      rintro rfl
      exact not_mem_of_inter_eq_empty ((hiff w hwoy).mp rfl) (refl_left w p) (refl_left w x)
    have hw_ne_y : w ≠ y := by
      rintro rfl
      have hpy : p ≠ w := fun h => hpoy (h ▸ refl_right o w)
      exact not_mem_of_inter_eq_empty ((hiff w hwoy).mp rfl)
        (mem_line_left_of_mem hpxy hpy.symm) (refl_right o x)
    have hw_eq_u : w = u := by
      by_contra hwu
      have hsub : ({o, y, u, w} : Set X) ⊆ line o y := by
        intro z hz; rcases hz with rfl | rfl | rfl | rfl
        · exact refl_left z y
        · exact refl_right o z
        · exact huoy
        · exact hwoy
      have h4le : (4 : Cardinal.{u}) ≤ #(line o y) :=
        mk_quad_eq_four hoy huo.symm hw_ne_o.symm huy.symm hw_ne_y.symm (Ne.symm hwu) ▸
          Cardinal.mk_le_mk_of_subset hsub
      rw [hS.mk_line_pair hoy] at h4le
      exact not_lt_of_ge h4le (by norm_num)
    exact hw_eq_u ▸ (hiff w hwoy).mp rfl
  · intro hInj
    exact isAffine_of_isProaffine_and_isHyperaffine (isProaffine_of_isSteiner hS)
      (isHyperaffine_of_isLong_three_and_isInjective hS.isLong_three hInj)

/-- **Corollary 4.2.4**: For `r ∈ {3, ℵ₀}`, every `ℵ₀`-long plane `X` contains an infinite
affine Steiner subliner `Y ⊆ X` of cardinality `ℵ₀` and rank `r`. -/
theorem exists_affine_steiner_subliner_of_isLong_aleph0_plane
    (hInf : IsLong X ℵ₀) (hPlane : IsPlaneLiner X)
    {r : Cardinal.{u}} (hr : r = 3 ∨ r = ℵ₀) :
    ∃ Y : Set X, IsAffine Y ∧ IsSteiner Y ∧ #Y = ℵ₀ ∧ rank (Set.univ : Set Y) = r := by
  rcases exists_injective_subliner_of_isLong_aleph0_plane hInf hPlane (lam := 3)
      le_rfl (Cardinal.natCast_lt_aleph0.le) with
    ⟨Y, hInj, _, hCard, hRank, hBal2, hBal3⟩
  rcases hr with rfl | rfl
  · have h3Y : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set Y) := by
      rw [hRank]; exact Cardinal.natCast_lt_aleph0.le
    rcases exists_line_and_point_not_mem_of_three_le_rank isFlat_univ h3Y with
      ⟨_, ⟨a, b, hab, rfl⟩, _, c, _, hcΛ⟩
    set P : Set Y := flatHull (insert c (line a b))
    have hP : IsPlane P := isPlane_flatHull_insert ⟨a, b, hab, rfl⟩ hcΛ
    set Z : Set X := Subtype.val '' P
    let toY (z : Z) : Y := ⟨z.1, let ⟨y, _, hy⟩ := z.2; hy ▸ y.2⟩
    have toY_mem_P : ∀ z : Z, toY z ∈ P := fun z =>
      let ⟨y, hyP, hy⟩ := z.2
      (Subtype.ext hy.symm : toY z = y) ▸ hyP
    have hZ_card : #Z = ℵ₀ := by
      rw [Cardinal.mk_image_eq Subtype.val_injective]
      exact hBal3 3 le_rfl P hP.1 hP.2
    have hZ_steiner : IsSteiner Z := by
      rw [IsSteiner, isKBalancedWith_two_iff]
      rintro _ ⟨u, v, huv, rfl⟩
      have huvY : toY u ≠ toY v := fun h => huv (Subtype.ext (congrArg (fun y : Y => y.1) h))
      let e : (line u v : Set Z) ≃ (line (toY u) (toY v) : Set Y) :=
        { toFun := fun w => ⟨toY w.1, w.2⟩
          invFun := fun y =>
            ⟨⟨y.1.1, y.1, hP.1 (toY u) (toY_mem_P u) (toY v) (toY_mem_P v) y.2, rfl⟩, y.2⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
      rw [Cardinal.mk_congr e]
      exact hBal2.mk_line_pair huvY
    have hZ_inj : IsInjective Z := by
      intro o x y p ⟨hpxy, hpnot⟩ u ⟨huoy, hunot⟩
      ext w
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hw1, hw2⟩
      have hdisj := hInj (toY o) (toY x) (toY y) (toY p) ⟨hpxy, hpnot⟩ (toY u)
        ⟨huoy, fun h => hunot (h.elim
          (fun h' => Or.inl (Subtype.ext (congrArg (fun y : Y => y.1) h')))
          (fun h' => Or.inr (Subtype.ext (congrArg (fun y : Y => y.1) h'))))⟩
      exact not_mem_of_inter_eq_empty hdisj (x := toY w) hw1 hw2
    have hZ_rank : rank (Set.univ : Set Z) = 3 := by
      let aZ : Z := ⟨a.1, a, subset_flatHull _ (Or.inr (refl_left a b)), rfl⟩
      let bZ : Z := ⟨b.1, b, subset_flatHull _ (Or.inr (refl_right a b)), rfl⟩
      let cZ : Z := ⟨c.1, c, subset_flatHull _ (Or.inl rfl), rfl⟩
      have hle3 : rank (Set.univ : Set Z) ≤ 3 := by
        let F : Set Y :=
          {y : Y | ∃ hy : y.1 ∈ Z, (⟨y.1, hy⟩ : Z) ∈ flatHull ({aZ, bZ, cZ} : Set Z)}
        have hF_flat : IsFlat F := by
          rintro y₁ ⟨hy₁, h1⟩ y₂ ⟨hy₂, h2⟩ y₃ h3
          have hy₁P : y₁ ∈ P := toY_mem_P ⟨y₁.1, hy₁⟩
          have hy₂P : y₂ ∈ P := toY_mem_P ⟨y₂.1, hy₂⟩
          have hy₃P : y₃ ∈ P := hP.1 y₁ hy₁P y₂ hy₂P h3
          exact ⟨⟨y₃, hy₃P, rfl⟩, isFlat_flatHull _ ⟨y₁.1, hy₁⟩ h1 ⟨y₂.1, hy₂⟩ h2 h3⟩
        have haF : a ∈ F := ⟨aZ.2, subset_flatHull _ (Or.inl rfl)⟩
        have hbF : b ∈ F := ⟨bZ.2, subset_flatHull _ (Or.inr (Or.inl rfl))⟩
        have hcF : c ∈ F := ⟨cZ.2, subset_flatHull _ (Or.inr (Or.inr rfl))⟩
        have hPF : P ⊆ F := flatHull_minimal hF_flat (insert_subset hcF (hF_flat a haF b hbF))
        have hspan : (Set.univ : Set Z) ⊆ flatHull ({aZ, bZ, cZ} : Set Z) := fun z _ => by
          rcases hPF (toY_mem_P z) with ⟨_, hz⟩
          exact hz
        exact (rank_le_mk_of_subset_flatHull hspan).trans (mk_triple_le_three aZ bZ cZ)
      have hge3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set Z) := by
        have habZ : aZ ≠ bZ := fun h => hab (Subtype.ext (congrArg (fun z : Z => z.1) h))
        have hPZ : IsPlane (flatHull (insert cZ (line aZ bZ))) :=
          isPlane_flatHull_insert ⟨aZ, bZ, habZ, rfl⟩ hcΛ
        exact hPZ.2 ▸ rank_mono (subset_univ _)
      exact le_antisymm hle3 hge3
    exact ⟨Z, (isAffine_iff_isInjective_of_isSteiner hZ_steiner).mpr hZ_inj,
      hZ_steiner, hZ_card, hZ_rank⟩
  · exact ⟨Y, (isAffine_iff_isInjective_of_isSteiner hBal2).mpr hInj, hBal2, hCard, hRank⟩

/-- **Corollary 4.2.5 (Kirkman, 1846)**: Every finite nonempty Steiner liner `X` has
cardinality `n` with `n % 6 = 1 ∨ n % 6 = 3`. -/
theorem card_mod_six_of_finite_isSteiner [Finite X] [Nonempty X] (hS : IsSteiner X) :
    ∃ n : ℕ, #X = (n : Cardinal.{u}) ∧ (n % 6 = 1 ∨ n % 6 = 3) := by
  rcases Cardinal.lt_aleph0.mp (Cardinal.lt_aleph0_of_finite X) with ⟨n, hn⟩
  refine ⟨n, hn, ?_⟩
  have hne : n ≠ 0 := by
    intro h0
    rcases ‹Nonempty X› with ⟨x⟩
    have hpos : (1 : Cardinal.{u}) ≤ #X :=
      Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨x⟩)
    rw [hn, h0, Nat.cast_zero] at hpos
    exact not_lt_of_ge hpos zero_lt_one
  by_cases hlt3 : n ≤ 3
  · have hn_ne2 : n ≠ 2 := by
      intro h2
      have h2le : (2 : Cardinal.{u}) ≤ #(Set.univ : Set X) := by
        rw [Cardinal.mk_univ, hn, h2]; norm_num
      rcases exists_pair_ne_of_two_le_mk h2le with ⟨a, _, b, _, hab⟩
      have h3le : (3 : Cardinal.{u}) ≤ #X := by
        rw [← Cardinal.mk_univ, ← hS.mk_line_pair hab]
        exact Cardinal.mk_le_mk_of_subset (subset_univ _)
      rw [hn, h2] at h3le
      exact not_lt_of_ge h3le (by norm_num)
    omega
  · have hlt : (3 : Cardinal.{u}) < #X := by rw [hn]; exact_mod_cast (by omega : 3 < n)
    rcases ‹Nonempty X› with ⟨x₀⟩
    have hbal3 : IsKBalancedWith X 2 ((3 : ℕ) : Cardinal.{u}) := by simpa [IsSteiner] using hS
    have ⟨h1, _, _⟩ := balanced2_incidence_equations hbal3 hlt
    have : Finite (Set X) := inferInstance
    rcases Cardinal.lt_aleph0.mp (Cardinal.lt_aleph0_of_finite (linesInThrough Set.univ x₀)) with
      ⟨r, hr⟩
    have h1x := h1 x₀
    rw [hn, cardSubOne_nat, hr] at h1x
    have hn_eq : n = 1 + 2 * r := by exact_mod_cast h1x
    have hdvd : 3 ∣ (r - 1) * r := balanced2_finite_dvd hbal3 hlt x₀ hr
    have hmod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases hmod with hr0 | hr1 | hr2
    · omega
    · omega
    · exfalso
      have hdiv : ((r - 1) * r) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rw [Nat.mul_mod, show (r - 1) % 3 = 1 by omega, hr2] at hdiv
      omega

/-- **Theorem 4.2.7** (per-plane version): In a Steiner 3-regular liner `X`, every plane `P`
has cardinality `7` or `9`, and for every line `L ⊆ P` and `x ∈ P \ L`,
`#(parallelLines P L x)` is `0` (if `#P = 7`) or `1` (if `#P = 9`). -/
theorem steiner_plane_card_seven_or_nine (hS : IsSteiner X) (h3Reg : IsKRegular X 3)
    {P : Set X} (hP : IsPlane P) :
    (#P = 7 ∧ ∀ L, IsLine L → L ⊆ P → ∀ x ∈ P \ L, #(parallelLines P L x) = 0) ∨
    (#P = 9 ∧ ∀ L, IsLine L → L ⊆ P → ∀ x ∈ P \ L, #(parallelLines P L x) = 1) := by
  have h3Rk : IsKRanked X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_of_isKRegular h3Reg)).1
  rcases exists_line_and_point_not_mem_of_isPlane hP with ⟨L₀, hL₀, hL₀P, b, hbP, hbL₀⟩
  rcases hL₀ with ⟨o, a, hoa, rfl⟩
  have hob : o ≠ b := fun h => hbL₀ (h ▸ refl_left o a)
  have hP_eq : P = flatHull (insert b (line o a)) :=
    plane_eq_flatHull_insert_of_isKRanked_three h3Rk hP ⟨o, a, hoa, rfl⟩ hL₀P hbP hbL₀
  have hP_lu : P = lineUnion (line o a) (line o b) := by
    rw [hP_eq, ← flatHull_pair o a, flatHull_insert_flatHull]
    exact h3Reg ({o, a} : Set X) (lt_of_le_of_lt (mk_pair_le_two o a) (by norm_num))
      o (subset_flatHull _ (Or.inl rfl)) b (by rwa [flatHull_pair])
  rcases hS.isLong_three.exists_third_point hoa with ⟨a', ha'_oa, ha'o, ha'a⟩
  rcases hS.isLong_three.exists_third_point hob with ⟨b', hb'_ob, hb'o, hb'b⟩
  have hline_triple : ∀ {u v w : X}, u ≠ v → w ∈ line u v → w ≠ u → w ≠ v →
      line u v = {u, v, w} := by
    intro u v w huv hw hwu hwv
    apply Subset.antisymm _ (fun z hz => by
      rcases hz with rfl | rfl | rfl
      · exact refl_left z v
      · exact refl_right u z
      · exact hw)
    intro z hz
    by_contra hz_not
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz_not
    have h4le : (4 : Cardinal.{u}) ≤ #(line u v) :=
      mk_quad_eq_four huv hwu.symm (Ne.symm hz_not.1) hwv.symm (Ne.symm hz_not.2.1)
        (Ne.symm hz_not.2.2) ▸
        Cardinal.mk_le_mk_of_subset (fun t ht => by
          rcases ht with rfl | rfl | rfl | rfl
          · exact refl_left t v
          · exact refl_right u t
          · exact hw
          · exact hz)
    rw [hS.mk_line_pair huv] at h4le
    exact not_lt_of_ge h4le (by norm_num)
  have hoa_eq : line o a = {o, a, a'} := hline_triple hoa ha'_oa ha'o ha'a
  have hob_eq : line o b = {o, b, b'} := hline_triple hob hb'_ob hb'o hb'b
  have hP_le9 : #P ≤ 9 := by
    have hdiff_le1 : ∀ u v : X, #(line u v \ ({u, v} : Set X) : Set X) ≤ 1 := by
      intro u v
      by_cases huv : u = v
      · subst huv; rw [line_self]
        have : ({u} \ ({u, u} : Set X) : Set X) = ∅ := by ext; simp
        rw [this]; simp
      · have hsplit : #(line u v \ ({u, v} : Set X) : Set X) + 2 = 3 := by
          rw [← mk_pair_eq_two huv, ← Cardinal.mk_union_of_disjoint disjoint_sdiff_self_left,
            Set.sdiff_union_of_subset (pair_subset_line u v), hS.mk_line_pair huv]
        have hfin : #(line u v \ ({u, v} : Set X) : Set X) < ℵ₀ :=
          lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset sdiff_subset)
            (hS.mk_line_pair huv ▸ Cardinal.natCast_lt_aleph0)
        rcases Cardinal.lt_aleph0.mp hfin with ⟨m, hm⟩
        rw [hm] at hsplit ⊢
        have : m + 2 = 3 := by exact_mod_cast hsplit
        exact_mod_cast (by omega : m ≤ 1)
    have hP_sub : P ⊆ line o a ∪ line o b ∪
        ((line a b \ {a, b}) ∪ (line a b' \ {a, b'}) ∪
         (line a' b \ {a', b}) ∪ (line a' b' \ {a', b'})) := by
      intro z hz
      rw [hP_lu] at hz
      rcases mem_lineUnion.mp hz with ⟨u, hu, v, hv, hzuv⟩
      by_cases hzu : z = u
      · exact Or.inl (Or.inl (hzu ▸ hu))
      by_cases hzv : z = v
      · exact Or.inl (Or.inr (hzv ▸ hv))
      rw [hoa_eq] at hu; rw [hob_eq] at hv
      rcases hu with rfl | rfl | rfl
      · exact Or.inl (Or.inr (isFlat_line u b u (refl_left u b) v (hob_eq ▸ hv) hzuv))
      · rcases hv with hvo | hvb | hvb'
        · rw [hvo] at hzuv
          exact Or.inl (Or.inl (isFlat_line o u u (refl_right o u) o (refl_left o u) hzuv))
        · rw [hvb] at hzuv hzv
          exact Or.inr (Or.inl (Or.inl (Or.inl ⟨hzuv, fun h => h.elim hzu hzv⟩)))
        · rw [hvb'] at hzuv hzv
          exact Or.inr (Or.inl (Or.inl (Or.inr ⟨hzuv, fun h => h.elim hzu hzv⟩)))
      · rcases hv with hvo | hvb | hvb'
        · rw [hvo] at hzuv
          exact Or.inl (Or.inl (isFlat_line o a u ha'_oa o (refl_left o a) hzuv))
        · rw [hvb] at hzuv hzv
          exact Or.inr (Or.inl (Or.inr ⟨hzuv, fun h => h.elim hzu hzv⟩))
        · rw [hvb'] at hzuv hzv
          exact Or.inr (Or.inr ⟨hzuv, fun h => h.elim hzu hzv⟩)
    have h5 : #(line o a ∪ line o b : Set X) ≤ 5 := by
      have hunion : line o a ∪ line o b = line o a ∪ (line o b \ {o}) := by
        ext z; simp only [mem_union, mem_sdiff, mem_singleton_iff]
        by_cases hzo : z = o
        · subst hzo; exact ⟨fun _ => Or.inl (refl_left z a), fun _ => Or.inl (refl_left z a)⟩
        · tauto
      rw [hunion]
      calc #(line o a ∪ (line o b \ {o}) : Set X)
          ≤ #(line o a) + #(line o b \ {o} : Set X) := Cardinal.mk_union_le _ _
        _ = 3 + 2 := by
            rw [hS.mk_line_pair hoa, mk_sdiff_singleton_eq_sub_one (refl_left o b),
              hS.mk_line_pair hob,
              show cardSubOne (3 : Cardinal.{u}) = 2 by simpa using cardSubOne_nat.{u} 3]
        _ = 5 := by norm_num
    calc #P ≤ #(line o a ∪ line o b ∪
          ((line a b \ {a, b}) ∪ (line a b' \ {a, b'}) ∪
           (line a' b \ {a', b}) ∪ (line a' b' \ {a', b'})) : Set X) :=
          Cardinal.mk_le_mk_of_subset hP_sub
      _ ≤ #(line o a ∪ line o b : Set X) +
          #((line a b \ {a, b}) ∪ (line a b' \ {a, b'}) ∪
            (line a' b \ {a', b}) ∪ (line a' b' \ {a', b'}) : Set X) :=
          Cardinal.mk_union_le _ _
      _ ≤ 5 + (1 + 1 + 1 + 1) := by
          refine add_le_add h5 ?_
          calc #((line a b \ {a, b}) ∪ (line a b' \ {a, b'}) ∪
                (line a' b \ {a', b}) ∪ (line a' b' \ {a', b'}) : Set X)
              ≤ #((line a b \ {a, b}) ∪ (line a b' \ {a, b'}) ∪
                  (line a' b \ {a', b}) : Set X) + #(line a' b' \ {a', b'} : Set X) :=
                Cardinal.mk_union_le _ _
            _ ≤ #((line a b \ {a, b}) ∪ (line a b' \ {a, b'}) : Set X) +
                #(line a' b \ {a', b} : Set X) + #(line a' b' \ {a', b'} : Set X) :=
                add_le_add (Cardinal.mk_union_le _ _) le_rfl
            _ ≤ #(line a b \ {a, b} : Set X) + #(line a b' \ {a, b'} : Set X) +
                #(line a' b \ {a', b} : Set X) + #(line a' b' \ {a', b'} : Set X) :=
                add_le_add (add_le_add (Cardinal.mk_union_le _ _) le_rfl) le_rfl
            _ ≤ 1 + 1 + 1 + 1 :=
                add_le_add (add_le_add (add_le_add (hdiff_le1 a b) (hdiff_le1 a b'))
                  (hdiff_le1 a' b)) (hdiff_le1 a' b')
      _ = 9 := by norm_num
  have hformula : ∀ L, IsLine L → L ⊆ P → ∀ x ∈ P \ L,
      #P = 1 + (#(parallelLines P L x) + 3) * 2 := by
    intro L hL hLP x ⟨hxP, hxL⟩
    rw [mk_flat_eq_one_add_mul_linesInThrough hS hP.1 hxP,
      mk_linesInThrough_plane hP hL hLP hxP hxL, hS.mk_line hL,
      show cardSubOne (3 : Cardinal.{u}) = 2 by simpa using cardSubOne_nat.{u} 3]
  have hpar0_fin : #(parallelLines P (line o a) b) < ℵ₀ := by
    have h := hformula (line o a) ⟨o, a, hoa, rfl⟩ hL₀P b ⟨hbP, hbL₀⟩
    by_contra hinf; push Not at hinf
    have hPinf : ℵ₀ ≤ #P := by
      rw [h]
      exact le_trans hinf (le_trans le_self_add
        (le_trans (by simpa only [mul_one] using mul_le_mul' le_rfl (by norm_num :
          (1 : Cardinal.{u}) ≤ 2)) le_add_self))
    exact not_lt_of_ge (le_trans hPinf hP_le9) Cardinal.natCast_lt_aleph0
  rcases Cardinal.lt_aleph0.mp hpar0_fin with ⟨p, hp⟩
  have hP_eq_p : #P = ((1 + (p + 3) * 2 : ℕ) : Cardinal.{u}) := by
    rw [hformula (line o a) ⟨o, a, hoa, rfl⟩ hL₀P b ⟨hbP, hbL₀⟩, hp]; push_cast; rfl
  have hp_le1 : p ≤ 1 := by
    rw [hP_eq_p] at hP_le9
    have : 1 + (p + 3) * 2 ≤ 9 := by exact_mod_cast hP_le9
    omega
  have hpar_eq : ∀ {k : ℕ}, #P = ((1 + (k + 3) * 2 : ℕ) : Cardinal.{u}) →
      ∀ L, IsLine L → L ⊆ P → ∀ x ∈ P \ L, #(parallelLines P L x) = (k : Cardinal.{u}) := by
    intro k hPk L hL hLP x hx
    have h1 := (hformula L hL hLP x hx).symm.trans hPk
    have h2 : #(parallelLines P L x) + 3 = (k : Cardinal.{u}) + 3 :=
      cardinal_one_add_mul_right_cancel (c := (2 : Cardinal.{u})) (by norm_num) (by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h1)
        (Or.inl (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 2)))
    exact cardinal_add_right_cancel h2
      (Or.inl (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 3)))
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
  · left
    exact ⟨by simpa using hP_eq_p, fun L hL hLP x hx =>
      by simpa using hpar_eq hP_eq_p L hL hLP x hx⟩
  · right
    exact ⟨by simpa using hP_eq_p, fun L hL hLP x hx =>
      by simpa using hpar_eq hP_eq_p L hL hLP x hx⟩

/-- **Theorem 4.2.7** (global version for 3-balanced liners): Every 3-balanced Steiner
3-regular liner `X` is `0`-parallel (projective) or `1`-parallel (affine). -/
theorem isKParallel_zero_or_one_of_isSteiner_isKRegular_three_isKBalanced_three
    (hS : IsSteiner X) (h3Reg : IsKRegular X 3) (hBal3 : IsKBalanced X 3) :
    (IsKParallel X 0 ∨ IsKParallel X 1) ∧ (IsProjective X ∨ IsAffine X) := by
  by_cases hrank3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)
  · rcases hBal3 with ⟨ν, h3⟩
    rcases exists_plane_of_three_le_rank_univ hrank3 with ⟨P₀, hP₀⟩
    rcases steiner_plane_card_seven_or_nine hS h3Reg hP₀ with ⟨hP₀7, _⟩ | ⟨hP₀9, _⟩
    · have hν7 : ν = 7 := (h3 P₀ hP₀.1 hP₀.2).symm.trans hP₀7
      have hPar0 : IsKParallel X 0 := by
        intro P L hP hL hLP x hx
        rcases steiner_plane_card_seven_or_nine hS h3Reg hP with ⟨_, h0⟩ | ⟨h9, _⟩
        · exact h0 L hL hLP x hx
        · have : (7 : Cardinal.{u}) = 9 := hν7.symm.trans ((h3 P hP.1 hP.2).symm.trans h9)
          norm_num at this
      exact ⟨Or.inl hPar0, Or.inl (isKParallel_zero_iff_isProjective.mp hPar0)⟩
    · have hν9 : ν = 9 := (h3 P₀ hP₀.1 hP₀.2).symm.trans hP₀9
      have hPar1 : IsKParallel X 1 := by
        intro P L hP hL hLP x hx
        rcases steiner_plane_card_seven_or_nine hS h3Reg hP with ⟨h7, _⟩ | ⟨_, h1⟩
        · have : (9 : Cardinal.{u}) = 7 := hν9.symm.trans ((h3 P hP.1 hP.2).symm.trans h7)
          norm_num at this
        · exact h1 L hL hLP x hx
      exact ⟨Or.inr hPar1, Or.inr (isAffine_of_isKParallel_one hPar1)⟩
  · push Not at hrank3
    have hPar0 : IsKParallel X 0 := fun P _ hP =>
      (ne_of_lt (lt_of_le_of_lt (rank_mono (subset_univ P)) hrank3) hP.2).elim
    exact ⟨Or.inl hPar0, Or.inl (isKParallel_zero_iff_isProjective.mp hPar0)⟩

/-! ### Midpoint operation and loop `X_e` (Theorem 4.2.8 – Proposition 4.2.10) -/

open Classical in
/-- The midpoint operation `x ∘ y` on a Steiner liner `X`: `x ∘ x = x`, and for `x ≠ y`,
`x ∘ y` is the unique third point of `line x y`. -/
noncomputable def midpoint (hS : IsSteiner X) (x y : X) : X :=
  if hxy : x = y then x
  else Classical.choose (hS.isLong_three.exists_third_point hxy)

lemma midpoint_self (hS : IsSteiner X) (x : X) : midpoint hS x x = x := by
  simp [midpoint]

lemma midpoint_mem_line (hS : IsSteiner X) (x y : X) : midpoint hS x y ∈ line x y := by
  by_cases hxy : x = y
  · subst hxy; rw [midpoint_self]; exact refl_left x x
  · simp only [midpoint, dite_eq_right hxy]
    exact (Classical.choose_spec (hS.isLong_three.exists_third_point hxy)).1

lemma midpoint_ne_left (hS : IsSteiner X) {x y : X} (hxy : x ≠ y) : midpoint hS x y ≠ x := by
  simp only [midpoint, dite_eq_right hxy]
  exact (Classical.choose_spec (hS.isLong_three.exists_third_point hxy)).2.1

lemma midpoint_ne_right (hS : IsSteiner X) {x y : X} (hxy : x ≠ y) : midpoint hS x y ≠ y := by
  simp only [midpoint, dite_eq_right hxy]
  exact (Classical.choose_spec (hS.isLong_three.exists_third_point hxy)).2.2

lemma line_eq_triple_midpoint (hS : IsSteiner X) (x y : X) :
    line x y = {x, y, midpoint hS x y} := by
  by_cases hxy : x = y
  · subst hxy; rw [line_self, midpoint_self]; ext; simp
  · apply Subset.antisymm _ (fun z hz => by
      rcases hz with rfl | rfl | rfl
      · exact refl_left z y
      · exact refl_right x z
      · exact midpoint_mem_line hS x y)
    intro z hz
    by_contra hz_not
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz_not
    have h4le : (4 : Cardinal.{u}) ≤ #(line x y) :=
      mk_quad_eq_four hxy (midpoint_ne_left hS hxy).symm (Ne.symm hz_not.1)
        (midpoint_ne_right hS hxy).symm (Ne.symm hz_not.2.1) (Ne.symm hz_not.2.2) ▸
        Cardinal.mk_le_mk_of_subset (fun t ht => by
          rcases ht with rfl | rfl | rfl | rfl
          · exact refl_left t y
          · exact refl_right x t
          · exact midpoint_mem_line hS x y
          · exact hz)
    rw [hS.mk_line_pair hxy] at h4le
    exact not_lt_of_ge h4le (by norm_num)

lemma midpoint_eq_of_mem (hS : IsSteiner X) {x y z : X}
    (hz : z ∈ line x y) (hzx : z ≠ x) (hzy : z ≠ y) : midpoint hS x y = z := by
  rw [line_eq_triple_midpoint hS x y] at hz
  rcases hz with rfl | rfl | rfl
  · exact (hzx rfl).elim
  · exact (hzy rfl).elim
  · rfl

lemma midpoint_comm (hS : IsSteiner X) (x y : X) : midpoint hS x y = midpoint hS y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · exact midpoint_eq_of_mem hS (line_comm x y ▸ midpoint_mem_line hS y x)
      (midpoint_ne_right hS (Ne.symm hxy)) (midpoint_ne_left hS (Ne.symm hxy))

lemma midpoint_invol (hS : IsSteiner X) (x y : X) : midpoint hS x (midpoint hS x y) = y := by
  by_cases hxy : x = y
  · subst hxy; simp [midpoint_self]
  · have hmx : midpoint hS x y ≠ x := midpoint_ne_left hS hxy
    have hmy : midpoint hS x y ≠ y := midpoint_ne_right hS hxy
    have hy_in : y ∈ line x (midpoint hS x y) :=
      mem_line_right_of_mem (midpoint_mem_line hS x y) hmx.symm
    exact midpoint_eq_of_mem hS hy_in (Ne.symm hxy) hmy.symm

/-- **Theorem 4.2.8 (1 & 3)**: The midpoint operation on a Steiner liner `X` is an
involutory idempotent commutative magma, and a subset `F ⊆ X` is flat iff it is a
submagma of `(X, midpoint hS)`. -/
theorem midpoint_magma_and_isFlat_iff (hS : IsSteiner X) :
    IsInvolOp (midpoint hS) ∧ IsIdempOp (midpoint hS) ∧ IsCommOp (midpoint hS) ∧
    ∀ F : Set X, IsFlat F ↔ IsSubmagma (midpoint hS) F := by
  refine ⟨midpoint_invol hS, midpoint_self hS, midpoint_comm hS, fun F => ?_⟩
  constructor
  · intro hF x hx y hy
    exact hF x hx y hy (midpoint_mem_line hS x y)
  · intro hSub x hx y hy z hz
    rw [line_eq_triple_midpoint hS x y] at hz
    rcases hz with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hSub x hx y hy

/-- **Theorem 4.2.8 (2)**: Every involutory idempotent commutative magma `(M, op)` defines
a Steiner liner via `L x y z ↔ y ∈ {x, z, op x z}`. -/
theorem isSteiner_of_invol_idemp_comm_magma {M : Type u} (op : M → M → M)
    (hInv : IsInvolOp op) (hIdemp : IsIdempOp op) (hComm : IsCommOp op) :
    ∃ inst : Liner M,
      (∀ x y z : M, inst.L x y z ↔ y ∈ ({x, z, op x z} : Set M)) ∧
      @IsSteiner M inst := by
  have hne_left : ∀ {a b : M}, a ≠ b → op a b ≠ a := fun {a b} hab h =>
    hab (by have := hInv a b; rw [h, hIdemp] at this; exact this)
  let inst : Liner M := ofThirdPoint op hComm (fun {_ _} _ => hInv _ _) hne_left
  refine ⟨inst, fun x y z => ?_, ?_⟩
  · change (y = x ∨ y = z ∨ (x ≠ z ∧ y = op x z)) ↔ y ∈ ({x, z, op x z} : Set M)
    simp only [mem_insert_iff, mem_singleton_iff]
    by_cases hxz : x = z
    · subst hxz; simp [hIdemp x]
    · simp [hxz]
  · unfold IsSteiner
    rw [@isKBalancedWith_two_iff M inst 3]
    rintro _ ⟨a, b, hab, rfl⟩
    exact ofThirdPoint_mk_line op hComm (fun {_ _} _ => hInv _ _) hne_left hab

/-- The loop multiplication `x * y := e ∘ (x ∘ y)` on a Steiner liner `X` with identity `e`. -/
noncomputable def steinerLoopOp (hS : IsSteiner X) (e : X) (x y : X) : X :=
  midpoint hS e (midpoint hS x y)

/-- **Proposition 4.2.9**: For every point `e` of a Steiner liner `X`, `steinerLoopOp hS e`
turns `X` into a commutative loop of exponent `3` with identity `e`. -/
theorem steinerLoopOp_isCommLoop_exp3 (hS : IsSteiner X) (e : X) :
    IsCommOp (steinerLoopOp hS e) ∧
    IsLoopOp (steinerLoopOp hS e) e ∧
    HasExpThreeOp (steinerLoopOp hS e) e := by
  have hcomm : IsCommOp (steinerLoopOp hS e) := fun x y => by
    simp only [steinerLoopOp, midpoint_comm hS x y]
  have hunital : IsUnitalOp (steinerLoopOp hS e) e := fun x => by
    have h1 : steinerLoopOp hS e e x = x := midpoint_invol hS e x
    exact ⟨hcomm x e ▸ h1, h1⟩
  have hquasi : IsQuasigroupOp (steinerLoopOp hS e) := by
    intro a b
    have hleft : ∃! x, steinerLoopOp hS e a x = b := by
      refine ⟨midpoint hS a (midpoint hS e b), ?_, fun y hy => ?_⟩
      · simp only [steinerLoopOp, midpoint_invol hS]
      · dsimp only at hy
        calc y = midpoint hS a (midpoint hS a y) := (midpoint_invol hS a y).symm
          _ = midpoint hS a (midpoint hS e (midpoint hS e (midpoint hS a y))) := by
              rw [midpoint_invol hS e (midpoint hS a y)]
          _ = midpoint hS a (midpoint hS e b) := by rw [← hy]; rfl
    refine ⟨hleft, ?_⟩
    rcases hleft with ⟨x, hx, huniq⟩
    exact ⟨x, (hcomm x a).trans hx, fun y hy => huniq y ((hcomm a y).trans hy)⟩
  have hexp3 : HasExpThreeOp (steinerLoopOp hS e) e := by
    intro x
    have hxx : steinerLoopOp hS e x x = midpoint hS e x := by
      simp only [steinerLoopOp, midpoint_self hS]
    have h1 : steinerLoopOp hS e (steinerLoopOp hS e x x) x = e := by
      rw [hxx, steinerLoopOp, midpoint_comm hS (midpoint hS e x) x,
        midpoint_comm hS e x, midpoint_invol hS x e, midpoint_self hS]
    exact ⟨h1, (hcomm x _).trans h1⟩
  exact ⟨hcomm, ⟨hunital, hquasi⟩, hexp3⟩

/-- **Proposition 4.2.10**: For a subset `F` of a Steiner liner `X` and `e ∈ F`,
the following are equivalent:
(1) `F` is flat in `X`;
(2) `F` is a subloop of `X_e`;
(3) `F` is a submagma of `X_e`;
(4) `F` is a submagma of `(X, midpoint hS)`. -/
theorem steiner_isFlat_tfae (hS : IsSteiner X) {F : Set X} {e : X} (he : e ∈ F) :
    List.TFAE
      [ IsFlat F
      , IsSubloop (steinerLoopOp hS e) F
      , IsSubmagma (steinerLoopOp hS e) F
      , IsSubmagma (midpoint hS) F ] := by
  have h14 := (midpoint_magma_and_isFlat_iff hS).2.2.2 F
  have h12 : IsFlat F → IsSubloop (steinerLoopOp hS e) F := by
    intro hF
    have hSub : IsSubmagma (midpoint hS) F := h14.mp hF
    refine ⟨fun x hx y hy => hSub e he _ (hSub x hx y hy), fun a ha b hb => ?_⟩
    have hx : midpoint hS a (midpoint hS e b) ∈ F := hSub a ha _ (hSub e he b hb)
    have hax : steinerLoopOp hS e a (midpoint hS a (midpoint hS e b)) = b := by
      simp only [steinerLoopOp, midpoint_invol hS]
    exact ⟨⟨_, hx, hax⟩, ⟨_, hx, (steinerLoopOp_isCommLoop_exp3 hS e).1 _ a ▸ hax⟩⟩
  have h23 : IsSubloop (steinerLoopOp hS e) F → IsSubmagma (steinerLoopOp hS e) F := fun h => h.1
  have h34 : IsSubmagma (steinerLoopOp hS e) F → IsSubmagma (midpoint hS) F := by
    intro hSub a ha b hb
    have hab : steinerLoopOp hS e a b ∈ F := hSub a ha b hb
    have hsq : steinerLoopOp hS e (steinerLoopOp hS e a b) (steinerLoopOp hS e a b) =
        midpoint hS a b := by
      simp only [steinerLoopOp, midpoint_self hS, midpoint_invol hS]
    exact hsq ▸ hSub _ hab _ hab
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 4 := h34
  tfae_have 4 → 1 := h14.mpr
  tfae_finish

/-! ### Projective Steiner liners (Theorem 4.2.12) -/

/-- **Theorem 4.2.12**: For a Steiner liner `X`, the following are equivalent:
(1) `X` is projective;
(2) `X` is `0`-parallel;
(3) `X` is `3`-balanced with `|X|₃ = 7`;
(4) for any pairwise distinct `x, y, z : X`, `(x ∘ y) ∘ (x ∘ z) = y ∘ z`. -/
theorem projective_steiner_tfae (hS : IsSteiner X) :
    List.TFAE
      [ IsProjective X
      , IsKParallel X 0
      , IsKBalancedWith X 3 7
      , ∀ x y z : X, x ≠ y → x ≠ z → y ≠ z →
          midpoint hS (midpoint hS x y) (midpoint hS x z) = midpoint hS y z ] := by
  have h12 : IsProjective X ↔ IsKParallel X 0 := isKParallel_zero_iff_isProjective.symm
  have h13 : IsProjective X ↔ IsKBalancedWith X 3 7 := by
    have h := isProjective_iff_isKBalancedWith_three_of_isKBalancedWith_two (k := 3)
      (by simpa [IsSteiner] using hS)
    simpa using h
  have h24 : IsKParallel X 0 →
      ∀ x y z : X, x ≠ y → x ≠ z → y ≠ z →
        midpoint hS (midpoint hS x y) (midpoint hS x z) = midpoint hS y z := by
    intro hPar0 x y z hxy hxz hyz
    have hProj : IsProjective X := isKParallel_zero_iff_isProjective.mp hPar0
    by_cases hz_xy : z ∈ line x y
    · have hxy_z : midpoint hS x y = z := midpoint_eq_of_mem hS hz_xy hxz.symm hyz.symm
      have hxz_y : midpoint hS x z = y := by
        rw [← hxy_z, midpoint_invol hS]
      rw [hxy_z, hxz_y, midpoint_comm hS]
    · set P : Set X := flatHull (insert z (line x y))
      have hP : IsPlane P := isPlane_flatHull_insert ⟨x, y, hxy, rfl⟩ hz_xy
      have hxP : x ∈ P := subset_flatHull _ (Or.inr (refl_left x y))
      have hyP : y ∈ P := subset_flatHull _ (Or.inr (refl_right x y))
      have hzP : z ∈ P := subset_flatHull _ (Or.inl rfl)
      have hxyP : midpoint hS x y ∈ P := hP.1 x hxP y hyP (midpoint_mem_line hS x y)
      have hxzP : midpoint hS x z ∈ P := hP.1 x hxP z hzP (midpoint_mem_line hS x z)
      have hm_ne : midpoint hS x y ≠ midpoint hS x z := fun h =>
        hyz (by rw [← midpoint_invol hS x y, h, midpoint_invol hS x z])
      rcases hProj.inter_nonempty_of_subset_plane hP ⟨y, z, hyz, rfl⟩
          ⟨midpoint hS x y, midpoint hS x z, hm_ne, rfl⟩
          (hP.1 y hyP z hzP) (hP.1 _ hxyP _ hxzP) with ⟨p, hp_yz, hp_mm⟩
      have hpy : p ≠ y := by
        intro h
        rw [h] at hp_mm
        have hline : line (midpoint hS x y) (midpoint hS x z) = line x y :=
          (line_eq_of_mem (refl_left _ _) hp_mm (midpoint_ne_right hS hxy)).symm.trans
            (line_eq_of_mem (midpoint_mem_line hS x y) (refl_right x y)
              (midpoint_ne_right hS hxy))
        have hxz_xy : midpoint hS x z ∈ line x y := hline ▸ refl_right _ _
        exact hz_xy (midpoint_invol hS x z ▸
          isFlat_line x y x (refl_left x y) _ hxz_xy (midpoint_mem_line hS x _))
      have hpz : p ≠ z := by
        intro h
        rw [h] at hp_mm
        have hline : line (midpoint hS x y) (midpoint hS x z) = line x z :=
          (line_eq_of_mem (refl_right _ _) hp_mm (midpoint_ne_right hS hxz)).symm.trans
            (line_eq_of_mem (midpoint_mem_line hS x z) (refl_right x z)
              (midpoint_ne_right hS hxz))
        have hxy_xz : midpoint hS x y ∈ line x z := hline ▸ refl_left _ _
        have hy_xz : y ∈ line x z :=
          midpoint_invol hS x y ▸ isFlat_line x z x (refl_left x z) _ hxy_xz
            (midpoint_mem_line hS x _)
        exact hz_xy (mem_line_right_of_mem hy_xz hxy)
      have hp_eq1 : p = midpoint hS y z := (midpoint_eq_of_mem hS hp_yz hpy hpz).symm
      have hp_ne_m1 : p ≠ midpoint hS x y := fun h => by
        rw [h] at hp_yz
        have hline : line x y = line y z :=
          (line_eq_of_mem (midpoint_mem_line hS x y) (refl_right x y)
            (midpoint_ne_right hS hxy)).symm.trans
            (line_eq_of_mem hp_yz (refl_left y z) (midpoint_ne_right hS hxy))
        exact hz_xy (hline ▸ refl_right y z)
      have hp_ne_m2 : p ≠ midpoint hS x z := fun h => by
        rw [h] at hp_yz
        have hline : line x z = line y z :=
          (line_eq_of_mem (midpoint_mem_line hS x z) (refl_right x z)
            (midpoint_ne_right hS hxz)).symm.trans
            (line_eq_of_mem hp_yz (refl_right y z) (midpoint_ne_right hS hxz))
        have hy_xz : y ∈ line x z := hline ▸ refl_left y z
        exact hz_xy (mem_line_right_of_mem hy_xz hxy)
      exact (midpoint_eq_of_mem hS hp_mm hp_ne_m1 hp_ne_m2).trans hp_eq1
  have h41 : (∀ x y z : X, x ≠ y → x ≠ z → y ≠ z →
        midpoint hS (midpoint hS x y) (midpoint hS x z) = midpoint hS y z) →
      IsProjective X := by
    intro h4 o x y p hpxy u ⟨huoy, hup⟩
    by_cases hpox : p ∈ line o x
    · exact ⟨p, refl_right u p, hpox⟩
    by_cases hpoy : p ∈ line o y
    · have hline : line u p = line o y := line_eq_of_mem huoy hpoy hup
      exact ⟨o, hline ▸ refl_left o y, refl_left o x⟩
    by_cases huy : u = y
    · subst huy
      have hpy : p ≠ u := fun h => hpoy (h ▸ refl_right o u)
      exact ⟨x, mem_line_left_of_mem hpxy hpy.symm, refl_right o x⟩
    by_cases huo : u = o
    · subst huo
      exact ⟨u, refl_left u p, refl_left u x⟩
    have hpy : p ≠ y := fun h => hpoy (h ▸ refl_right o y)
    have hpx : p ≠ x := fun h => hpox (h ▸ refl_right o x)
    have hyo : y ≠ o := fun h => hpox (line_comm x o ▸ (h ▸ hpxy))
    have hyu : y ≠ u := Ne.symm huy
    have hyp : y ≠ p := Ne.symm hpy
    have hmyu : midpoint hS y u = o := by
      have ho_yu : o ∈ line y u :=
        mem_line_left_of_mem (line_comm o y ▸ huoy) hyu
      exact midpoint_eq_of_mem hS ho_yu hyo.symm (Ne.symm huo)
    have hmyp : midpoint hS y p = x :=
      midpoint_eq_of_mem hS (mem_line_left_of_mem hpxy hpy.symm)
        (fun h => hpy (by rw [h, line_self] at hpxy; exact hpxy)) hpx.symm
    have heq := h4 y u p hyu hyp hup
    rw [hmyu, hmyp] at heq
    exact ⟨midpoint hS u p, midpoint_mem_line hS u p, heq ▸ midpoint_mem_line hS o x⟩
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 → 4 := h24
  tfae_have 4 → 1 := h41
  tfae_finish

end SteinerLiners

end Liner
