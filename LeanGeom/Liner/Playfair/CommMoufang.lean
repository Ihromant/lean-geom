import LeanGeom.Liner.Playfair.Steiner
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Commutative Moufang Loops (Chapter 4, §4.3)

Formalization of Proposition 4.3.1 through Corollary 4.3.15:
inverses, Moufang's theorem, associator identities in exponent 3,
central quotients, and the 81-element non-associative 3-generated loop.
-/

open Set Cardinal

universe u

namespace Liner

section MoufangBasic

variable {M : Type u} {op : M → M → M} {e : M}

lemma IsQuasigroupOp.left_cancel (hQ : IsQuasigroupOp op) {a x y : M}
    (h : op a x = op a y) : x = y :=
  (hQ a (op a y)).1.unique h rfl

lemma IsQuasigroupOp.right_cancel (hQ : IsQuasigroupOp op) {a x y : M}
    (h : op x a = op y a) : x = y :=
  (hQ a (op y a)).2.unique h rfl

/-- The inverse function `x ↦ x⁻¹` in a loop `(M, op, e)`. -/
noncomputable def loopInv (hL : IsLoopOp op e) (x : M) : M :=
  Classical.choose (hL.2 x e).2

lemma loopInv_mul (hL : IsLoopOp op e) (x : M) : op (loopInv hL x) x = e :=
  (Classical.choose_spec (hL.2 x e).2).1

lemma loopInv_unique_left (hL : IsLoopOp op e) {x y : M} (h : op y x = e) :
    y = loopInv hL x :=
  (hL.2 x e).2.unique h (loopInv_mul hL x)

/-- **Proposition 4.3.1**: Inverse laws in a Moufang loop. -/
theorem moufang_inv_props (hL : IsLoopOp op e) (hM : IsMoufangOp op) :
    (∀ x, op x (loopInv hL x) = e) ∧
    (∀ x, op (loopInv hL x) x = e) ∧
    (∀ x, loopInv hL (loopInv hL x) = x) ∧
    (∀ x y, op (loopInv hL x) (op x y) = y) ∧
    (∀ x y, op (op y x) (loopInv hL x) = y) := by
  have hlinv : ∀ x y, op (loopInv hL x) (op x y) = y := by
    intro x y
    have h1 : op y (loopInv hL x) = op (op (loopInv hL x) (op x y)) (loopInv hL x) := by
      calc op y (loopInv hL x)
          = op e (op y (loopInv hL x)) := ((hL.1 _).2).symm
        _ = op (op (loopInv hL x) x) (op y (loopInv hL x)) := by rw [loopInv_mul hL x]
        _ = op (op (loopInv hL x) (op x y)) (loopInv hL x) := hM (loopInv hL x) x y
    exact (hL.2.right_cancel h1).symm
  have hmul_inv : ∀ x, op x (loopInv hL x) = e := by
    intro x
    have h1 : op (loopInv hL x) e = op (loopInv hL x) (op x (loopInv hL x)) := by
      rw [(hL.1 _).1, hlinv x (loopInv hL x)]
    exact (hL.2.left_cancel h1).symm
  have hinv_inv : ∀ x, loopInv hL (loopInv hL x) = x := by
    intro x
    exact (loopInv_unique_left hL (hmul_inv x)).symm
  have hrinv : ∀ x y, op (op y x) (loopInv hL x) = y := by
    intro x y
    have h1 : op e (loopInv hL y) =
        op (op (loopInv hL y) (op (op y x) (loopInv hL x))) (loopInv hL y) := by
      calc op e (loopInv hL y)
          = loopInv hL y := (hL.1 _).2
        _ = op x (op (loopInv hL x) (loopInv hL y)) := by
            have := hlinv (loopInv hL x) (loopInv hL y)
            rw [hinv_inv] at this; exact this.symm
        _ = op (op (loopInv hL y) (op y x)) (op (loopInv hL x) (loopInv hL y)) := by
            rw [hlinv y x]
        _ = op (op (loopInv hL y) (op (op y x) (loopInv hL x))) (loopInv hL y) :=
            hM (loopInv hL y) (op y x) (loopInv hL x)
    have h2 : e = op (loopInv hL y) (op (op y x) (loopInv hL x)) := hL.2.right_cancel h1
    have h3 : op (loopInv hL y) y = op (loopInv hL y) (op (op y x) (loopInv hL x)) :=
      (loopInv_mul hL y).trans h2
    exact (hL.2.left_cancel h3).symm
  exact ⟨hmul_inv, loopInv_mul hL, hinv_inv, hlinv, hrinv⟩

/-- **Lemma 4.3.2**: In a commutative Moufang loop, `(xx)y = x(xy)` and `y(xx) = (yx)x`. -/
lemma commMoufang_sq_assoc (hC : IsCommOp op) (hL : IsLoopOp op e) (hM : IsMoufangOp op)
    (x y : M) :
    op (op x x) y = op x (op x y) ∧ op y (op x x) = op (op y x) x := by
  have ⟨_, _, hinv_inv, hlinv, hrinv⟩ := moufang_inv_props hL hM
  have h1 : op (op x x) y = op x (op x y) := by
    calc op (op x x) y
        = op (op x x) (op (op y (loopInv hL x)) x) := by
            have := hrinv (loopInv hL x) y
            rw [hinv_inv] at this; rw [this]
      _ = op (op x (op x (op y (loopInv hL x)))) x := hM x x (op y (loopInv hL x))
      _ = op (op x (op x (op (loopInv hL x) y))) x := by rw [hC y (loopInv hL x)]
      _ = op (op x y) x := by
            have := hlinv (loopInv hL x) y
            rw [hinv_inv] at this; rw [this]
      _ = op x (op x y) := hC (op x y) x
  have h2 : op y (op x x) = op (op y x) x := by
    calc op y (op x x) = op (op x x) y := hC y (op x x)
      _ = op x (op x y) := h1
      _ = op (op y x) x := by rw [hC x y, hC x (op y x)]
  exact ⟨h1, h2⟩

/-- **Lemma 4.3.3**: In a commutative Moufang loop, any triple with at most 2 distinct
elements associates. -/
lemma commMoufang_assoc_of_two (hC : IsCommOp op) (hL : IsLoopOp op e) (hM : IsMoufangOp op)
    {x y z : M} (h : x = y ∨ y = z ∨ x = z) :
    op (op x y) z = op x (op y z) := by
  rcases h with rfl | rfl | rfl
  · exact (commMoufang_sq_assoc hC hL hM x z).1
  · exact (commMoufang_sq_assoc hC hL hM y x).2.symm
  · rw [hC (op x y) x, hC y x]

/-- **Proposition 4.3.4**: A commutative loop is Moufang iff `(xx)(yz) = (xy)(xz)`. -/
theorem commLoop_isMoufang_iff (hC : IsCommOp op) (hL : IsLoopOp op e) :
    IsMoufangOp op ↔ ∀ x y z, op (op x x) (op y z) = op (op x y) (op x z) := by
  constructor
  · intro hM x y z
    calc op (op x x) (op y z)
        = op (op y z) (op x x) := hC _ _
      _ = op (op (op y z) x) x := (commMoufang_sq_assoc hC hL hM x (op y z)).2
      _ = op (op x (op y z)) x := by rw [hC (op y z) x]
      _ = op (op x y) (op z x) := (hM x y z).symm
      _ = op (op x y) (op x z) := by rw [hC z x]
  · intro h x y z
    have hxa : ∀ a, op (op x a) x = op (op x x) a := fun a => by
      calc op (op x a) x = op (op x a) (op x e) := by rw [(hL.1 x).1]
        _ = op (op x x) (op a e) := (h x a e).symm
        _ = op (op x x) a := by rw [(hL.1 a).1]
    calc op (op x y) (op z x) = op (op x y) (op x z) := by rw [hC z x]
      _ = op (op x x) (op y z) := (h x y z).symm
      _ = op (op x (op y z)) x := (hxa (op y z)).symm

/-- **Lemma 4.3.5**: The fixed-point set of a loop endomorphism is a subloop. -/
lemma isSubloop_fixedPoints (hL : IsLoopOp op e) {f : M → M}
    (hf : ∀ x y, f (op x y) = op (f x) (f y)) :
    IsSubloop op {x | f x = x} := by
  refine ⟨fun x hx y hy => by change f (op x y) = op x y; rw [hf, hx, hy], fun a ha b hb => ?_⟩
  rcases (hL.2 a b).1 with ⟨x, hx, huniq1⟩
  rcases (hL.2 a b).2 with ⟨y, hy, huniq2⟩
  have hfx : f x = x := huniq1 (f x) (by dsimp only; rw [← ha, ← hf, hx, hb])
  have hfy : f y = y := huniq2 (f y) (by dsimp only; rw [← ha, ← hf, hy, hb])
  exact ⟨⟨x, hfx, hx⟩, ⟨y, hfy, hy⟩⟩

/-- **Lemma 4.3.6**: In a commutative Moufang loop, `{z | (ab)z = a(bz)}` is a subloop. -/
lemma isSubloop_assoc_right (hC : IsCommOp op) (hL : IsLoopOp op e) (hM : IsMoufangOp op)
    (a b : M) :
    IsSubloop op {z | op (op a b) z = op a (op b z)} := by
  have hsq : ∀ c x y, op (op c c) (op x y) = op (op c x) (op c y) :=
    (commLoop_isMoufang_iff hC hL).mp hM
  have ⟨_, _, _, hlinv, _⟩ := moufang_inv_props hL hM
  let h : M → M := fun z => op (loopInv hL b) (op (loopInv hL a) (op (op a b) z))
  let H : M → M := fun z =>
    op (op (loopInv hL b) (loopInv hL b))
      (op (op (loopInv hL a) (loopInv hL a)) (op (op (op a b) (op a b)) z))
  have hH_mul : ∀ x y, H (op x y) = op (h x) (h y) := fun x y => by
    dsimp only [H, h]
    rw [hsq (op a b) x y, hsq (loopInv hL a), hsq (loopInv hL b)]
  have hhe : h e = e := by
    simp only [h, (hL.1 _).1, hlinv, loopInv_mul hL b]
  have hH_eq : ∀ x, H x = h x := fun x => by
    calc H x = H (op x e) := by rw [(hL.1 x).1]
      _ = op (h x) (h e) := hH_mul x e
      _ = h x := by rw [hhe, (hL.1 _).1]
  have hendo : ∀ x y, h (op x y) = op (h x) (h y) := fun x y => by
    rw [← hH_eq, hH_mul]
  have hset : {z | op (op a b) z = op a (op b z)} = {z | h z = z} := by
    ext z; simp only [mem_ofPred_eq, h]
    constructor
    · intro hz; rw [hz, hlinv, hlinv]
    · intro hz
      apply hL.2.left_cancel (a := loopInv hL a)
      apply hL.2.left_cancel (a := loopInv hL b)
      rw [hz, hlinv, hlinv]
  rw [hset]
  exact isSubloop_fixedPoints hL hendo

/-- **Lemma 4.3.7**: In a commutative Moufang loop, `(ab)c = a(bc)` implies `(ba)c = b(ac)`. -/
lemma commMoufang_assoc_swap (hC : IsCommOp op) (hL : IsLoopOp op e) (hM : IsMoufangOp op)
    {a b c : M} (h : op (op a b) c = op a (op b c)) :
    op (op b a) c = op b (op a c) := by
  have ⟨hmul_inv, hinv_mul, hinv_inv, _, hrinv⟩ := moufang_inv_props hL hM
  have hsq : ∀ x y z, op (op x x) (op y z) = op (op x y) (op x z) :=
    (commLoop_isMoufang_iff hC hL).mp hM
  have hsub := isSubloop_assoc_right hC hL hM a b
  have he_mem : e ∈ {z | op (op a b) z = op a (op b z)} := by
    change op (op a b) e = op a (op b e)
    rw [(hL.1 _).1, (hL.1 _).1]
  rcases (hsub.2 c h e he_mem).1 with ⟨c', hc', hcc'⟩
  have hc'_eq : c' = loopInv hL c := hL.2.left_cancel (hcc'.trans (hmul_inv c).symm)
  have hcinv : op (op a b) (loopInv hL c) = op a (op b (loopInv hL c)) := hc'_eq ▸ hc'
  calc op (op b a) c
      = op (op (op a b) c) (op (loopInv hL c) c) := by
          rw [hC b a, hinv_mul c, (hL.1 _).1]
    _ = op (op (op a b) (loopInv hL c)) (op c c) := by
          rw [hC (op a b) c, hC (loopInv hL c) c, ← hsq c (op a b) (loopInv hL c), hC (op c c)]
    _ = op (op a (op b (loopInv hL c))) (op c c) := by rw [hcinv]
    _ = op (op a c) (op (op b (loopInv hL c)) c) := by
          rw [hC _ (op c c), hsq c a (op b (loopInv hL c)), hC c a, hC c (op b (loopInv hL c))]
    _ = op (op a c) b := by
          have := hrinv (loopInv hL c) b
          rw [hinv_inv] at this; rw [this]
    _ = op b (op a c) := hC (op a c) b

/-- **Lemma 4.3.8**: If `(ab)c = a(bc)` in a commutative Moufang loop, then every triple
from `{a, b, c}` associates. -/
lemma commMoufang_assoc_perm (hC : IsCommOp op) (hL : IsLoopOp op e) (hM : IsMoufangOp op)
    {a b c : M} (h : op (op a b) c = op a (op b c)) :
    ∀ x ∈ ({a, b, c} : Set M), ∀ y ∈ ({a, b, c} : Set M), ∀ z ∈ ({a, b, c} : Set M),
      op (op x y) z = op x (op y z) := by
  have hbac : op (op b a) c = op b (op a c) := commMoufang_assoc_swap hC hL hM h
  have hcba : op (op c b) a = op c (op b a) := by
    rw [hC (op c b) a, hC c b, ← h, hC a b, hC (op b a) c]
  have hcab : op (op c a) b = op c (op a b) := by
    rw [hC (op c a) b, hC c a, ← hbac, hC b a, hC (op a b) c]
  have hbca : op (op b c) a = op b (op c a) := commMoufang_assoc_swap hC hL hM hcba
  have hacb : op (op a c) b = op a (op c b) := commMoufang_assoc_swap hC hL hM hcab
  intro x hx y hy z hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl
  all_goals first
    | exact h | exact hbac | exact hcba | exact hcab | exact hbca | exact hacb
    | exact commMoufang_assoc_of_two hC hL hM (Or.inl rfl)
    | exact commMoufang_assoc_of_two hC hL hM (Or.inr (Or.inl rfl))
    | exact commMoufang_assoc_of_two hC hL hM (Or.inr (Or.inr rfl))

/-- The smallest subloop of `(M, op)` containing `S`. -/
def subloopGen (op : M → M → M) (S : Set M) : Set M :=
  ⋂₀ {T : Set M | S ⊆ T ∧ IsSubloop op T}

lemma subset_subloopGen (S : Set M) : S ⊆ subloopGen op S :=
  fun _ hx _ hT => hT.1 hx

lemma subloopGen_min {S T : Set M} (hST : S ⊆ T) (hT : IsSubloop op T) :
    subloopGen op S ⊆ T :=
  fun _ hx => hx T ⟨hST, hT⟩

lemma isSubloop_subloopGen (hL : IsLoopOp op e) (S : Set M) :
    IsSubloop op (subloopGen op S) := by
  refine ⟨fun x hx y hy T hT => hT.2.1 x (hx T hT) y (hy T hT), fun a ha b hb => ?_⟩
  rcases (hL.2 a b).1 with ⟨x, hx, huniq1⟩
  rcases (hL.2 a b).2 with ⟨y, hy, huniq2⟩
  refine ⟨⟨x, fun T hT => ?_, hx⟩, ⟨y, fun T hT => ?_, hy⟩⟩
  · rcases (hT.2.2 a (ha T hT) b (hb T hT)).1 with ⟨x', hx'T, hax'⟩
    exact huniq1 x' hax' ▸ hx'T
  · rcases (hT.2.2 a (ha T hT) b (hb T hT)).2 with ⟨y', hy'T, hy'a⟩
    exact huniq2 y' hy'a ▸ hy'T

lemma mem_subloop_e (hL : IsLoopOp op e) {S : Set M} (hS : IsSubloop op S)
    {a : M} (ha : a ∈ S) : e ∈ S := by
  rcases (hS.2 a ha a ha).1 with ⟨x, hxS, hax⟩
  have hxe : x = e := hL.2.left_cancel (hax.trans (hL.1 a).1.symm)
  exact hxe ▸ hxS

lemma mem_subloop_inv (hL : IsLoopOp op e) {S : Set M} (hS : IsSubloop op S)
    {a : M} (ha : a ∈ S) : loopInv hL a ∈ S := by
  have he : e ∈ S := mem_subloop_e hL hS ha
  rcases (hS.2 a ha e he).2 with ⟨y, hyS, hya⟩
  exact (loopInv_unique_left hL hya) ▸ hyS

/-- **Theorem 4.3.9 (Moufang)**: If `(ab)c = a(bc)` in a commutative Moufang loop, then
the subloop generated by `{a, b, c}` is associative. -/
theorem moufang_theorem (hC : IsCommOp op) (hL : IsLoopOp op e) (hM : IsMoufangOp op)
    {a b c : M} (h : op (op a b) c = op a (op b c)) :
    ∀ x ∈ subloopGen op ({a, b, c} : Set M),
    ∀ y ∈ subloopGen op ({a, b, c} : Set M),
    ∀ z ∈ subloopGen op ({a, b, c} : Set M),
      op (op x y) z = op x (op y z) := by
  set S := subloopGen op ({a, b, c} : Set M)
  have hperm := commMoufang_assoc_perm hC hL hM h
  have hstep : ∀ u ∈ ({a, b, c} : Set M), ∀ v ∈ ({a, b, c} : Set M), ∀ z ∈ S,
      op (op u v) z = op u (op v z) := by
    intro u hu v hv z hz
    have hsub : S ⊆ {w | op (op u v) w = op u (op v w)} :=
      subloopGen_min (fun w hw => hperm u hu v hv w hw) (isSubloop_assoc_right hC hL hM u v)
    exact hsub hz
  have hmid : ∀ u ∈ ({a, b, c} : Set M), ∀ x ∈ S, ∀ z ∈ S,
      op (op x u) z = op x (op u z) := by
    intro u hu x hx z hz
    have hsub : S ⊆ {w | op (op x u) w = op x (op u w)} := by
      refine subloopGen_min (fun v hv => ?_) (isSubloop_assoc_right hC hL hM x u)
      have h1 : op (op v u) x = op v (op u x) := hstep v hv u hu x hx
      exact commMoufang_assoc_perm hC hL hM h1 x (Or.inr (Or.inr rfl))
        u (Or.inr (Or.inl rfl)) v (Or.inl rfl)
    exact hsub hz
  intro x hx y hy z hz
  have hsub : S ⊆ {w | op (op x z) w = op x (op z w)} := by
    refine subloopGen_min (fun u hu => ?_) (isSubloop_assoc_right hC hL hM x z)
    have h1 : op (op x u) z = op x (op u z) := hmid u hu x hx z hz
    exact commMoufang_assoc_perm hC hL hM h1 x (Or.inl rfl)
      z (Or.inr (Or.inr rfl)) u (Or.inr (Or.inl rfl))
  have hxz_y : op (op x z) y = op x (op z y) := hsub hy
  exact commMoufang_assoc_perm hC hL hM hxz_y x (Or.inl rfl)
    y (Or.inr (Or.inr rfl)) z (Or.inr (Or.inl rfl))

end MoufangBasic

/-! ## Associator and exponent-3 identities (Lemma 4.3.10) -/

section ExpThree

variable {M : Type u} {op : M → M → M} {e : M}

/-- The associator `[x, y, z] = ((xy)z)(x(yz))⁻¹`. -/
noncomputable def associator (hL : IsLoopOp op e) (x y z : M) : M :=
  op (op (op x y) z) (loopInv hL (op x (op y z)))

lemma associator_eq_e_iff (hL : IsLoopOp op e) (hM : IsMoufangOp op) (x y z : M) :
    associator hL x y z = e ↔ op (op x y) z = op x (op y z) := by
  have ⟨hmul_inv, _, _, _, _⟩ := moufang_inv_props hL hM
  constructor
  · intro h
    exact hL.2.right_cancel (h.trans (hmul_inv (op x (op y z))).symm)
  · intro h
    unfold associator; rw [h, hmul_inv]

lemma loopInv_eq_sq_of_exp3 (hL : IsLoopOp op e) (hE : HasExpThreeOp op e) (x : M) :
    loopInv hL x = op x x :=
  (loopInv_unique_left hL (hE x).1).symm

lemma loopInv_mul_of_commMoufang (hC : IsCommOp op) (hL : IsLoopOp op e) (hM : IsMoufangOp op)
    (x y : M) :
    loopInv hL (op x y) = op (loopInv hL x) (loopInv hL y) := by
  have ⟨hmul_inv, hinv_mul, _, _, _⟩ := moufang_inv_props hL hM
  set S := subloopGen op ({x, y, e} : Set M)
  have hS : IsSubloop op S := isSubloop_subloopGen hL _
  have hassoc := moufang_theorem hC hL hM (a := x) (b := y) (c := e) (by
    rw [(hL.1 _).1, (hL.1 _).1])
  have hx : x ∈ S := subset_subloopGen _ (Or.inl rfl)
  have hy : y ∈ S := subset_subloopGen _ (Or.inr (Or.inl rfl))
  have hix : loopInv hL x ∈ S := mem_subloop_inv hL hS hx
  have hiy : loopInv hL y ∈ S := mem_subloop_inv hL hS hy
  have hprod : op (op (loopInv hL x) (loopInv hL y)) (op x y) = e := by
    rw [hassoc _ hix _ hiy _ (hS.1 _ hx _ hy), hC (loopInv hL y) (op x y),
      hassoc _ hx _ hy _ hiy, hmul_inv y, (hL.1 x).1, hinv_mul x]
  exact (loopInv_unique_left hL hprod).symm

/-- **Lemma 4.3.10**: Associator identities in a commutative Moufang loop of exponent 3. -/
theorem commMoufang_exp3_associator (hC : IsCommOp op) (hL : IsLoopOp op e)
    (hM : IsMoufangOp op) (hE : HasExpThreeOp op e) (x y z : M) :
    associator hL x y z = associator hL (loopInv hL z) (loopInv hL y) (loopInv hL x) ∧
    associator hL x y z = associator hL x (loopInv hL z) y ∧
    associator hL x y (associator hL x y z) = e := by
  have ⟨_, _, hinv_inv, hlinv, hrinv⟩ := moufang_inv_props hL hM
  have hsq : ∀ a b c, op (op a a) (op b c) = op (op a b) (op a c) :=
    (commLoop_isMoufang_iff hC hL).mp hM
  have hinv_sq : ∀ a, loopInv hL a = op a a := loopInv_eq_sq_of_exp3 hL hE
  have hinv_mul_op : ∀ a b, loopInv hL (op a b) = op (loopInv hL a) (loopInv hL b) :=
    loopInv_mul_of_commMoufang hC hL hM
  have hdistL : ∀ a b c, op a (op b c) = op (op (loopInv hL a) b) (op (loopInv hL a) c) := by
    intro a b c
    have ha4 : op (loopInv hL a) (loopInv hL a) = a := by
      rw [← hinv_sq, hinv_inv]
    rw [← hsq (loopInv hL a) b c, ha4]
  have hdistR : ∀ a b c, op (op a b) c = op (op a (loopInv hL c)) (op b (loopInv hL c)) := by
    intro a b c
    rw [hC (op a b) c, hdistL c a b, hC (loopInv hL c) a, hC (loopInv hL c) b]
  have h1 : associator hL x y z =
      associator hL (loopInv hL z) (loopInv hL y) (loopInv hL x) := by
    unfold associator
    rw [hinv_mul_op, hinv_mul_op, hinv_mul_op, hinv_mul_op,
      hinv_inv, hinv_inv, hinv_inv,
      hC (op (op x y) z), hC (loopInv hL x) (op (loopInv hL y) (loopInv hL z)),
      hC (loopInv hL y) (loopInv hL z), hC x y, hC (op y x) z]
  have h2 : associator hL x y z = associator hL x (loopInv hL z) y := by
    unfold associator
    rw [hinv_mul_op x (op y z), hinv_mul_op y z,
      hinv_mul_op x (op (loopInv hL z) y), hinv_mul_op (loopInv hL z) y, hinv_inv z]
    calc op (op (op x y) z) (op (loopInv hL x) (op (loopInv hL y) (loopInv hL z)))
        = op (op (op x y) (op x (op y z))) (op z (op x (op y z))) := by
            rw [hdistR (op x y) z (op (loopInv hL x) (op (loopInv hL y) (loopInv hL z))),
              hinv_mul_op, hinv_mul_op, hinv_inv, hinv_inv, hinv_inv]
      _ = op (op (op (op (loopInv hL x) (loopInv hL y)) x)
                 (op (op (loopInv hL x) (loopInv hL y)) (op y z)))
             (op (op (loopInv hL z) x) (op (loopInv hL z) (op z y))) := by
            rw [hdistL (op x y) x (op y z), hinv_mul_op x y,
              hdistL z x (op y z), hC y z]
      _ = op (op (loopInv hL y) (op (op (loopInv hL x) (loopInv hL y)) (op y z)))
             (op (op (loopInv hL z) x) y) := by
            have hxy_x : op (op (loopInv hL x) (loopInv hL y)) x = loopInv hL y := by
              rw [hC (loopInv hL x) (loopInv hL y)]
              have := hrinv (loopInv hL x) (loopInv hL y)
              rwa [hinv_inv] at this
            rw [hxy_x, hlinv z y]
      _ = op (op (op y (op (loopInv hL x) (loopInv hL y))) (op y (op y z)))
             (op (op (loopInv hL z) x) y) := by
            rw [hdistL (loopInv hL y) (op (loopInv hL x) (loopInv hL y)) (op y z), hinv_inv y]
      _ = op (op (loopInv hL x) (op (loopInv hL y) z)) (op (op (loopInv hL z) x) y) := by
            have hy_xy : op y (op (loopInv hL x) (loopInv hL y)) = loopInv hL x := by
              rw [hC (loopInv hL x) (loopInv hL y)]
              have := hlinv (loopInv hL y) (loopInv hL x)
              rwa [hinv_inv] at this
            have hy_yz : op y (op y z) = op (loopInv hL y) z := by
              rw [← (commMoufang_sq_assoc hC hL hM y z).1, ← hinv_sq y]
            rw [hy_xy, hy_yz]
      _ = op (op (op x (loopInv hL z)) y) (op (loopInv hL x) (op z (loopInv hL y))) := by
            rw [hC (op (loopInv hL x) (op (loopInv hL y) z)), hC (loopInv hL z) x,
              hC (loopInv hL y) z]
  have h3 : associator hL x y (associator hL x y z) = e := by
    rw [associator_eq_e_iff hL hM]
    have hlhs : op (op x y) (associator hL x y z) = op (op x (loopInv hL z)) (op y z) := by
      unfold associator
      rw [hinv_mul_op x (op y z), hinv_mul_op y z]
      calc op (op x y) (op (op (op x y) z) (op (loopInv hL x) (op (loopInv hL y) (loopInv hL z))))
          = op (op (op (loopInv hL x) (loopInv hL y)) (op (op x y) z))
               (op (op (loopInv hL x) (loopInv hL y))
                   (op (loopInv hL x) (op (loopInv hL y) (loopInv hL z)))) := by
              rw [hdistL (op x y), hinv_mul_op x y]
        _ = op z (op (op (op x y) (loopInv hL x)) (op (op x y) (op (loopInv hL y)
          (loopInv hL z)))) := by
              rw [← hinv_mul_op x y, hlinv (op x y) z,
                hdistL (loopInv hL (op x y)) (loopInv hL x) (op (loopInv hL y) (loopInv hL z)),
                hinv_inv (op x y)]
        _ = op z (op y (op (op x y) (op (loopInv hL y) (loopInv hL z)))) := by
              have : op (op x y) (loopInv hL x) = y := by rw [hC x y]; exact hrinv x y
              rw [this]
        _ = op z (op (op (loopInv hL y) (op x y))
                     (op (loopInv hL y) (op (loopInv hL y) (loopInv hL z)))) := by
              rw [hdistL y (op x y) (op (loopInv hL y) (loopInv hL z))]
        _ = op z (op x (op y (loopInv hL z))) := by
              have h1' : op (loopInv hL y) (op x y) = x := by rw [hC x y]; exact hlinv y x
              have h2' : op (loopInv hL y) (op (loopInv hL y) (loopInv hL z)) =
                op y (loopInv hL z) := by
                rw [← (commMoufang_sq_assoc hC hL hM (loopInv hL y) (loopInv hL z)).1,
                  ← hinv_sq (loopInv hL y), hinv_inv y]
              rw [h1', h2']
        _ = op (op (loopInv hL z) x) (op (loopInv hL z) (op y (loopInv hL z))) :=
              hdistL z x (op y (loopInv hL z))
        _ = op (op x (loopInv hL z)) (op y z) := by
              have h2' : op (loopInv hL z) (op y (loopInv hL z)) = op y z := by
                rw [hC y (loopInv hL z),
                  ← (commMoufang_sq_assoc hC hL hM (loopInv hL z) y).1,
                  ← hinv_sq (loopInv hL z), hinv_inv z, hC z y]
              rw [hC (loopInv hL z) x, h2']
    have hrhs : op x (op y (associator hL x y z)) = op (op y z) (op x (loopInv hL z)) := by
      unfold associator
      rw [hinv_mul_op x (op y z), hinv_mul_op y z]
      calc op x (op y (op (op (op x y) z) (op (loopInv hL x) (op (loopInv hL y) (loopInv hL z)))))
          = op x (op (op (loopInv hL y) (op (op x y) z))
                     (op (loopInv hL y) (op (loopInv hL x) (op (loopInv hL y)
                     (loopInv hL z))))) := by
              rw [hdistL y]
        _ = op x (op (op (op y (op x y)) (op y z))
                     (op (op y (loopInv hL x)) (op y (op (loopInv hL y) (loopInv hL z))))) := by
              rw [hdistL (loopInv hL y) (op x y) z,
              hdistL (loopInv hL y) (loopInv hL x), hinv_inv y]
        _ = op x (op (op (op x (loopInv hL y)) (op y z)) (op (op y (loopInv hL x))
          (loopInv hL z))) := by
              have ha : op y (op x y) = op x (loopInv hL y) := by
                rw [hC x y, ← (commMoufang_sq_assoc hC hL hM y x).1, ← hinv_sq y, hC]
              have hb : op y (op (loopInv hL y) (loopInv hL z)) = loopInv hL z := by
                have := hlinv (loopInv hL y) (loopInv hL z)
                rwa [hinv_inv] at this
              rw [ha, hb]
        _ = op x (op (op (op y (loopInv hL x)) (loopInv hL z))
                     (op (op y z) (op x (loopInv hL y)))) := by
              rw [hC (op (op x (loopInv hL y)) (op y z)), hC (op x (loopInv hL y)) (op y z)]
        _ = op x (op (op (op (op (loopInv hL y) x) z) (op y z))
                     (op (op (op (loopInv hL y) x) z) (op x (loopInv hL y)))) := by
              rw [hdistL (op (op y (loopInv hL x)) (loopInv hL z)),
                hinv_mul_op (op y (loopInv hL x)) (loopInv hL z),
                hinv_mul_op y (loopInv hL x), hinv_inv x, hinv_inv z]
        _ = op x (op (op (op (op (loopInv hL y) x) (op (loopInv hL y) (loopInv hL z)))
                         (op z (op (loopInv hL y) (loopInv hL z))))
                     (op (op (loopInv hL x) y) z)) := by
              have hleft : op (op (op (loopInv hL y) x) z) (op y z) =
                  op (op (op (loopInv hL y) x) (op (loopInv hL y) (loopInv hL z)))
                     (op z (op (loopInv hL y) (loopInv hL z))) := by
                rw [hdistR (op (loopInv hL y) x) z (op y z), hinv_mul_op y z]
              have hright : op (op (op (loopInv hL y) x) z) (op x (loopInv hL y)) =
                  op (op (loopInv hL x) y) z := by
                rw [hC x (loopInv hL y), hC (op (op (loopInv hL y) x) z),
                  ← (commMoufang_sq_assoc hC hL hM (op (loopInv hL y) x) z).1,
                  ← hinv_sq (op (loopInv hL y) x), hinv_mul_op (loopInv hL y) x,
                  hinv_inv y, hC y (loopInv hL x)]
              rw [hleft, hright]
        _ = op x (op (op (op (op (loopInv hL y) x) (op (loopInv hL y) (loopInv hL z)))
          (loopInv hL y)) (op (op (loopInv hL x) y) z)) := by
              have hz_yz : op z (op (loopInv hL y) (loopInv hL z)) = loopInv hL y := by
                rw [hC (loopInv hL y) (loopInv hL z)]
                have := hlinv (loopInv hL z) (loopInv hL y)
                rwa [hinv_inv] at this
              rw [hz_yz]
        _ = op x (op (op (op y (op x (loopInv hL z))) (loopInv hL y))
                     (op (op (loopInv hL x) y) z)) := by
              rw [← hdistL y x (loopInv hL z)]
        _ = op x (op (op x (loopInv hL z)) (op (op (loopInv hL x) y) z)) := by
              rw [hC y (op x (loopInv hL z)), hrinv y (op x (loopInv hL z))]
        _ = op (op (loopInv hL x) (op x (loopInv hL z)))
               (op (loopInv hL x) (op (op (loopInv hL x) y) z)) := hdistL x _ _
        _ = op (loopInv hL z) (op (op x (op (loopInv hL x) y)) (op x z)) := by
              rw [hlinv x (loopInv hL z), hdistL (loopInv hL x) (op (loopInv hL x) y) z,
                hinv_inv x]
        _ = op (loopInv hL z) (op y (op x z)) := by
              have : op x (op (loopInv hL x) y) = y := by
                have := hlinv (loopInv hL x) y
                rwa [hinv_inv] at this
              rw [this]
        _ = op (op z y) (op z (op x z)) := by
              rw [hdistL (loopInv hL z) y (op x z), hinv_inv z]
        _ = op (op y z) (op x (loopInv hL z)) := by
              have : op z (op x z) = op x (loopInv hL z) := by
                rw [hC x z, ← (commMoufang_sq_assoc hC hL hM z x).1, ← hinv_sq z, hC]
              rw [hC z y, this]
    rw [hlhs, hrhs, hC]
  exact ⟨h1, h2, h3⟩

end ExpThree

/-! ## Centre, central quotients, and 3-generated loops (4.3.11–4.3.15) -/

section CentreAndThreeGen

variable {M : Type u} {op : M → M → M} {e : M}

/-- The centre of a loop `(M, op)`. -/
def loopCentre (op : M → M → M) : Set M :=
  {z | ∀ x y, op (op x y) z = op x (op y z) ∧ op x z = op z x}

/-- Restriction of `op` to a subloop `S`. -/
def subloopOp {S : Set M} (hS : IsSubloop op S) (x y : S) : S :=
  ⟨op x.1 y.1, hS.1 x.1 x.2 y.1 y.2⟩

lemma subloopOp_isComm (hC : IsCommOp op) {S : Set M} (hS : IsSubloop op S) :
    IsCommOp (subloopOp hS) :=
  fun x y => Subtype.ext (hC x.1 y.1)

lemma subloopOp_isLoop (hL : IsLoopOp op e) {S : Set M} (hS : IsSubloop op S) (heS : e ∈ S) :
    IsLoopOp (subloopOp hS) ⟨e, heS⟩ := by
  refine ⟨fun x => ⟨Subtype.ext (hL.1 x.1).1, Subtype.ext (hL.1 x.1).2⟩, fun a b => ?_⟩
  rcases (hS.2 a.1 a.2 b.1 b.2).1 with ⟨x, hxS, hax⟩
  rcases (hS.2 a.1 a.2 b.1 b.2).2 with ⟨y, hyS, hya⟩
  exact ⟨⟨⟨x, hxS⟩, Subtype.ext hax, fun x' hx' =>
      Subtype.ext (hL.2.left_cancel ((congrArg Subtype.val hx').trans hax.symm))⟩,
    ⟨⟨y, hyS⟩, Subtype.ext hya, fun y' hy' =>
      Subtype.ext (hL.2.right_cancel ((congrArg Subtype.val hy').trans hya.symm))⟩⟩

lemma subloopOp_isMoufang (hM : IsMoufangOp op) {S : Set M} (hS : IsSubloop op S) :
    IsMoufangOp (subloopOp hS) :=
  fun x y z => Subtype.ext (hM x.1 y.1 z.1)

lemma subloopOp_hasExpThree (hE : HasExpThreeOp op e) {S : Set M} (hS : IsSubloop op S)
    (heS : e ∈ S) : HasExpThreeOp (subloopOp hS) ⟨e, heS⟩ :=
  fun x => ⟨Subtype.ext (hE x.1).1, Subtype.ext (hE x.1).2⟩

/-- Equivalence relation `x ≈ y ↔ ∃ h ∈ H, op x h = y` for a central subloop `H`. -/
def centralSetoid (hL : IsLoopOp op e) (hM : IsMoufangOp op)
    {H : Set M} (hH : IsSubloop op H) (heH : e ∈ H) (hHZ : H ⊆ loopCentre op) :
    Setoid M where
  r x y := ∃ h ∈ H, op x h = y
  iseqv := by
    have ⟨_, _, _, _, hrinv⟩ := moufang_inv_props hL hM
    refine ⟨fun x => ⟨e, heH, (hL.1 x).1⟩, ?_, ?_⟩
    · rintro x y ⟨h, hh, rfl⟩
      exact ⟨loopInv hL h, mem_subloop_inv hL hH hh, hrinv h x⟩
    · rintro x y z ⟨h, hh, rfl⟩ ⟨g, hg, rfl⟩
      exact ⟨op h g, hH.1 h hh g hg, ((hHZ hg x h).1).symm⟩

/-- Quotient multiplication on `Quotient (centralSetoid ...)`. -/
def quotientOp (hC : IsCommOp op) (hL : IsLoopOp op e) (hM : IsMoufangOp op)
    {H : Set M} (hH : IsSubloop op H) (heH : e ∈ H) (hHZ : H ⊆ loopCentre op) :
    Quotient (centralSetoid hL hM hH heH hHZ) →
    Quotient (centralSetoid hL hM hH heH hHZ) →
    Quotient (centralSetoid hL hM hH heH hHZ) :=
  Quotient.lift₂ (fun x y => ⟦op x y⟧) (by
    rintro x₁ y₁ x₂ y₂ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    apply Quotient.sound
    refine ⟨op g h, hH.1 g hg h hh, ?_⟩
    calc op (op x₁ y₁) (op g h)
        = op (op (op x₁ y₁) g) h := ((hHZ hh (op x₁ y₁) g).1).symm
      _ = op (op (op x₁ g) y₁) h := by
          rw [hC (op x₁ g) y₁, ← (hHZ hg y₁ x₁).1, hC y₁ x₁]
      _ = op (op x₁ g) (op y₁ h) := (hHZ hh (op x₁ g) y₁).1)

/-- **Proposition 4.3.12**: The quotient of a commutative Moufang loop by a central subloop
is a commutative Moufang loop. -/
theorem quotientLoop_isCommMoufang (hC : IsCommOp op) (hL : IsLoopOp op e) (hM : IsMoufangOp op)
    {H : Set M} (hH : IsSubloop op H) (heH : e ∈ H) (hHZ : H ⊆ loopCentre op) :
    let qop := quotientOp hC hL hM hH heH hHZ
    let qe : Quotient (centralSetoid hL hM hH heH hHZ) := ⟦e⟧
    IsCommOp qop ∧ IsLoopOp qop qe ∧ IsMoufangOp qop := by
  have ⟨_, _, _, hlinv, _⟩ := moufang_inv_props hL hM
  let s := centralSetoid hL hM hH heH hHZ
  let qop := quotientOp hC hL hM hH heH hHZ
  have hqC : IsCommOp qop := fun a b =>
    Quotient.inductionOn₂ a b fun x y => congrArg (Quotient.mk s) (hC x y)
  have hqU : IsUnitalOp qop ⟦e⟧ := fun a =>
    Quotient.inductionOn a fun x =>
      ⟨congrArg (Quotient.mk s) (hL.1 x).1, congrArg (Quotient.mk s) (hL.1 x).2⟩
  have hqQ : IsQuasigroupOp qop := by
    intro a b
    refine Quotient.inductionOn₂ a b fun x y => ?_
    rcases (hL.2 x y).1 with ⟨u, hxu, _⟩
    have hleft : ∃! q, qop ⟦x⟧ q = ⟦y⟧ := by
      refine ⟨⟦u⟧, congrArg (Quotient.mk s) hxu, fun q hq => ?_⟩
      refine Quotient.inductionOn q (fun v hv => ?_) hq
      rcases Quotient.exact hv with ⟨h, hh, hxv⟩
      have hvh : op v h = u :=
        hL.2.left_cancel (((hHZ hh x v).1).symm.trans (hxv.trans hxu.symm))
      exact Quotient.sound ⟨h, hh, hvh⟩
    refine ⟨hleft, ?_⟩
    rcases hleft with ⟨q, hq, huniq⟩
    exact ⟨q, (hqC q ⟦x⟧).trans hq, fun q' hq' => huniq q' ((hqC ⟦x⟧ q').trans hq')⟩
  have hqM : IsMoufangOp qop := fun a b c =>
    Quotient.inductionOn₃ a b c fun x y z => congrArg (Quotient.mk s) (hM x y z)
  exact ⟨hqC, ⟨hqU, hqQ⟩, hqM⟩

/-- **Theorem 4.3.13**: In a commutative Moufang loop of exponent 3, the associator
`[x, y, z]` belongs to the centre of the subloop generated by `{x, y, z}`. -/
theorem associator_mem_centre_subloopGen (hC : IsCommOp op) (hL : IsLoopOp op e)
    (hM : IsMoufangOp op) (hE : HasExpThreeOp op e) (x y z : M) :
    let S := subloopGen op ({x, y, z} : Set M)
    ∀ s ∈ S, ∀ t ∈ S, op (op s t) (associator hL x y z) = op s (op t (associator hL x y z)) := by
  set S := subloopGen op ({x, y, z} : Set M)
  set a := associator hL x y z
  have h_xy_a : op (op x y) a = op x (op y a) :=
    (associator_eq_e_iff hL hM x y a).mp (commMoufang_exp3_associator hC hL hM hE x y z).2.2
  have h_ax_y : op (op a x) y = op a (op x y) :=
    commMoufang_assoc_perm hC hL hM h_xy_a a (Or.inr (Or.inr rfl)) x (Or.inl rfl)
      y (Or.inr (Or.inl rfl))
  have ha_eq2 : a = associator hL x (loopInv hL z) y :=
    (commMoufang_exp3_associator hC hL hM hE x y z).2.1
  have h_xz'_a : op (op x (loopInv hL z)) a = op x (op (loopInv hL z) a) :=
    (associator_eq_e_iff hL hM x (loopInv hL z) a).mp
      (ha_eq2 ▸ (commMoufang_exp3_associator hC hL hM hE x (loopInv hL z) y).2.2)
  have h_ax_z : op (op a x) z = op a (op x z) := by
    have hG := moufang_theorem hC hL hM h_xz'_a
    have hS' := isSubloop_subloopGen hL ({x, loopInv hL z, a} : Set M)
    have hx' : x ∈ subloopGen op ({x, loopInv hL z, a} : Set M) :=
      subset_subloopGen _ (Or.inl rfl)
    have hz' : loopInv hL z ∈ subloopGen op ({x, loopInv hL z, a} : Set M) :=
      subset_subloopGen _ (Or.inr (Or.inl rfl))
    have ha' : a ∈ subloopGen op ({x, loopInv hL z, a} : Set M) :=
      subset_subloopGen _ (Or.inr (Or.inr rfl))
    have hz_in : z ∈ subloopGen op ({x, loopInv hL z, a} : Set M) := by
      have h := mem_subloop_inv hL hS' hz'
      rwa [(moufang_inv_props hL hM).2.2.1 z] at h
    exact hG a ha' x hx' z hz_in
  have h_ax_s : ∀ s ∈ S, op (op a x) s = op a (op x s) := by
    have hsub : S ⊆ {s | op (op a x) s = op a (op x s)} :=
      subloopGen_min (fun s hs => by
        rcases hs with rfl | rfl | rfl
        · exact commMoufang_assoc_of_two hC hL hM (Or.inr (Or.inl rfl))
        · exact h_ax_y
        · exact h_ax_z) (isSubloop_assoc_right hC hL hM a x)
    exact fun s hs => hsub hs
  -- Similarly for y and z:
  have h_ay_s : ∀ s ∈ S, op (op a y) s = op a (op y s) := by
    have h_ay_x : op (op a y) x = op a (op y x) :=
      commMoufang_assoc_perm hC hL hM h_xy_a a (Or.inr (Or.inr rfl))
        y (Or.inr (Or.inl rfl)) x (Or.inl rfl)
    have ha_zy : a = associator hL (loopInv hL z) (loopInv hL y) (loopInv hL x) :=
      (commMoufang_exp3_associator hC hL hM hE x y z).1
    have h_z'y'_a : op (op (loopInv hL z) (loopInv hL y)) a =
        op (loopInv hL z) (op (loopInv hL y) a) :=
      (associator_eq_e_iff hL hM _ _ a).mp
        (ha_zy ▸ (commMoufang_exp3_associator hC hL hM hE
          (loopInv hL z) (loopInv hL y) (loopInv hL x)).2.2)
    have h_ay_z : op (op a y) z = op a (op y z) := by
      have hG := moufang_theorem hC hL hM h_z'y'_a
      have hS' := isSubloop_subloopGen hL ({loopInv hL z, loopInv hL y, a} : Set M)
      have hz' : loopInv hL z ∈ subloopGen op ({loopInv hL z, loopInv hL y, a} : Set M) :=
        subset_subloopGen _ (Or.inl rfl)
      have hy' : loopInv hL y ∈ subloopGen op ({loopInv hL z, loopInv hL y, a} : Set M) :=
        subset_subloopGen _ (Or.inr (Or.inl rfl))
      have ha' : a ∈ subloopGen op ({loopInv hL z, loopInv hL y, a} : Set M) :=
        subset_subloopGen _ (Or.inr (Or.inr rfl))
      have hz_in := (moufang_inv_props hL hM).2.2.1 z ▸ mem_subloop_inv hL hS' hz'
      have hy_in := (moufang_inv_props hL hM).2.2.1 y ▸ mem_subloop_inv hL hS' hy'
      exact hG a ha' y hy_in z hz_in
    have hsub : S ⊆ {s | op (op a y) s = op a (op y s)} :=
      subloopGen_min (fun s hs => by
        rcases hs with rfl | rfl | rfl
        · exact h_ay_x
        · exact commMoufang_assoc_of_two hC hL hM (Or.inr (Or.inl rfl))
        · exact h_ay_z) (isSubloop_assoc_right hC hL hM a y)
    exact fun s hs => hsub hs
  have h_az_s : ∀ s ∈ S, op (op a z) s = op a (op z s) := by
    have h_az_x : op (op a z) x = op a (op z x) :=
      commMoufang_assoc_perm hC hL hM h_ax_z a (Or.inl rfl) z (Or.inr (Or.inr rfl))
        x (Or.inr (Or.inl rfl))
    have h_az_y : op (op a z) y = op a (op z y) :=
      commMoufang_assoc_perm hC hL hM (h_ay_s z (subset_subloopGen _ (Or.inr (Or.inr rfl))))
        a (Or.inl rfl) z (Or.inr (Or.inr rfl)) y (Or.inr (Or.inl rfl))
    have hsub : S ⊆ {s | op (op a z) s = op a (op z s)} :=
      subloopGen_min (fun s hs => by
        rcases hs with rfl | rfl | rfl
        · exact h_az_x
        · exact h_az_y
        · exact commMoufang_assoc_of_two hC hL hM (Or.inr (Or.inl rfl)))
        (isSubloop_assoc_right hC hL hM a z)
    exact fun s hs => hsub hs
  dsimp only
  intro s hs t ht
  have hsub : S ⊆ {w | op (op a s) w = op a (op s w)} :=
    subloopGen_min (fun w hw => by
      rcases hw with rfl | rfl | rfl
      · exact commMoufang_assoc_perm hC hL hM (h_ax_s s hs) a (Or.inl rfl)
          s (Or.inr (Or.inr rfl)) w (Or.inr (Or.inl rfl))
      · exact commMoufang_assoc_perm hC hL hM (h_ay_s s hs) a (Or.inl rfl)
          s (Or.inr (Or.inr rfl)) w (Or.inr (Or.inl rfl))
      · exact commMoufang_assoc_perm hC hL hM (h_az_s s hs) a (Or.inl rfl)
          s (Or.inr (Or.inr rfl)) w (Or.inr (Or.inl rfl)))
      (isSubloop_assoc_right hC hL hM a s)
  exact commMoufang_assoc_perm hC hL hM (hsub ht)
    s (Or.inr (Or.inl rfl)) t (Or.inr (Or.inr rfl)) a (Or.inl rfl)

/-- Helper: power `x^k` for `k : Fin 3` in an exponent-3 loop. -/
def powFin3 (op : M → M → M) (e : M) (x : M) : Fin 3 → M
  | ⟨0, _⟩ => e
  | ⟨1, _⟩ => x
  | ⟨2, _⟩ => op x x

/-- Cardinality of a commutative associative loop of exponent 3 generated by `u, v, w` is `≤ 27`,
and equals `27` if no generator is in the subgroup generated by the others. -/
private lemma card_commGroup_exp3_three_gen_le {G : Type u} {gop : G → G → G} {ge : G}
    (hC : IsCommOp gop) (hA : IsAssocOp gop) (hL : IsLoopOp gop ge) (hE : HasExpThreeOp gop ge)
    (u v w : G) (hgen : subloopGen gop ({u, v, w} : Set G) = Set.univ) :
    let f : Fin 3 × Fin 3 × Fin 3 → G := fun ⟨i, j, k⟩ =>
      gop (gop (powFin3 gop ge u i) (powFin3 gop ge v j)) (powFin3 gop ge w k)
    Function.Surjective f ∧ #G ≤ 27 := by
  intro f
  have hpow_add : ∀ (x : G) (i j : Fin 3),
      gop (powFin3 gop ge x i) (powFin3 gop ge x j) = powFin3 gop ge x (i + j) := by
    have hA' : ∀ a b c : G, gop (gop a b) c = gop a (gop b c) := hA
    intro x ⟨i, hi⟩ ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
      simp [powFin3, hA', (hL.1 _).1, (hL.1 _).2, (hE x).2]
  have h4 : ∀ a b c d : G, gop (gop a b) (gop c d) = gop (gop a c) (gop b d) := fun a b c d => by
    calc gop (gop a b) (gop c d)
        = gop a (gop b (gop c d)) := hA a b (gop c d)
      _ = gop a (gop (gop b c) d) := by rw [← hA b c d]
      _ = gop a (gop (gop c b) d) := by rw [hC b c]
      _ = gop a (gop c (gop b d)) := by rw [hA c b d]
      _ = gop (gop a c) (gop b d) := (hA a c (gop b d)).symm
  have hf_mul : ∀ p q : Fin 3 × Fin 3 × Fin 3,
      gop (f p) (f q) = f (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2) := by
    rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩
    dsimp only [f]
    rw [h4, h4 (powFin3 gop ge u i₁), hpow_add u, hpow_add v, hpow_add w]
  have hrange_subloop : IsSubloop gop (Set.range f) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
      exact ⟨(p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2), (hf_mul p q).symm⟩
    · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
      let r : Fin 3 × Fin 3 × Fin 3 := (q.1 - p.1, q.2.1 - p.2.1, q.2.2 - p.2.2)
      have hfin3 : ∀ a b : Fin 3, a + (b - a) = b := by decide
      have hEq : (p.1 + r.1, p.2.1 + r.2.1, p.2.2 + r.2.2) = q :=
        Prod.ext (hfin3 p.1 q.1) (Prod.ext (hfin3 p.2.1 q.2.1) (hfin3 p.2.2 q.2.2))
      have hsol : gop (f p) (f r) = f q :=
        (hf_mul p r).trans (congrArg f hEq)
      exact ⟨⟨f r, ⟨r, rfl⟩, hsol⟩, ⟨f r, ⟨r, rfl⟩, (hC (f r) (f p)).trans hsol⟩⟩
  have hgen_sub : ({u, v, w} : Set G) ⊆ Set.range f := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨(1, 0, 0), by simp [f, powFin3, (hL.1 _).1]⟩
    · exact ⟨(0, 1, 0), by simp [f, powFin3, (hL.1 _).1, (hL.1 _).2]⟩
    · exact ⟨(0, 0, 1), by simp [f, powFin3, (hL.1 _).1, (hL.1 _).2]⟩
  have hsurj : Function.Surjective f := by
    intro g
    have hg : g ∈ subloopGen gop ({u, v, w} : Set G) := by rw [hgen]; trivial
    exact subloopGen_min hgen_sub hrange_subloop hg
  have hle : #G ≤ 27 := by
    let f' : ULift.{u} (Fin 3 × Fin 3 × Fin 3) → G := fun x => f x.down
    have hsurj' : Function.Surjective f' := by
      intro g
      obtain ⟨p, hp⟩ := hsurj g
      exact ⟨⟨p⟩, hp⟩
    calc #G ≤ #(ULift.{u} (Fin 3 × Fin 3 × Fin 3)) := Cardinal.mk_le_of_surjective hsurj'
      _ = 27 := by simp
  exact ⟨hsurj, hle⟩

/-- **Theorem 4.3.14**: In a commutative Moufang loop of exponent 3, if `[x, y, z] ≠ e`,
then the subloop `S` generated by `{x, y, z}` has cardinality `81`, and for any distinct
`u, v ∈ {x, y, z}`, the subloop generated by `{u, v, [x, y, z]}` is an associative subgroup
of cardinality `27`. -/
theorem commMoufang_exp3_three_gen_card (hC : IsCommOp op) (hL : IsLoopOp op e)
    (hM : IsMoufangOp op) (hE : HasExpThreeOp op e) {x y z : M}
    (ha_ne : associator hL x y z ≠ e) :
    let S := subloopGen op ({x, y, z} : Set M)
    let a := associator hL x y z
    #S = 81 ∧
    ∀ u ∈ ({x, y, z} : Set M), ∀ v ∈ ({x, y, z} : Set M), u ≠ v →
      #(subloopGen op ({u, v, a} : Set M)) = 27 := by
  set S := subloopGen op ({x, y, z} : Set M)
  set a := associator hL x y z
  have hS : IsSubloop op S := isSubloop_subloopGen hL _
  have hxS : x ∈ S := subset_subloopGen _ (Or.inl rfl)
  have hyS : y ∈ S := subset_subloopGen _ (Or.inr (Or.inl rfl))
  have hzS : z ∈ S := subset_subloopGen _ (Or.inr (Or.inr rfl))
  have heS : e ∈ S := mem_subloop_e hL hS hxS
  have haS : a ∈ S :=
    hS.1 _ (hS.1 _ (hS.1 _ hxS _ hyS) _ hzS) _
      (mem_subloop_inv hL hS (hS.1 _ hxS _ (hS.1 _ hyS _ hzS)))
  -- Subloop structure on S
  let sop := subloopOp hS
  let se : S := ⟨e, heS⟩
  have hsC : IsCommOp sop := subloopOp_isComm hC hS
  have hsL : IsLoopOp sop se := subloopOp_isLoop hL hS heS
  have hsM : IsMoufangOp sop := subloopOp_isMoufang hM hS
  have hsE : HasExpThreeOp sop se := subloopOp_hasExpThree hE hS heS
  -- Central subgroup A = {e, a, a²} in S
  let sa : S := ⟨a, haS⟩
  let A : Set S := {se, sa, sop sa sa}
  have hA_sub : IsSubloop sop A := by
    have hpow : ∀ i j : Fin 3, sop (powFin3 sop se sa i) (powFin3 sop se sa j) =
        powFin3 sop se sa (i + j) := by
      have h22 : sop (sop sa sa) (sop sa sa) = sa := by
        rw [commMoufang_assoc_of_two hsC hsL hsM (Or.inl rfl), (hsE sa).2, (hsL.1 sa).1]
      intro ⟨i, hi⟩ ⟨j, hj⟩
      interval_cases i <;> interval_cases j <;>
        simp [powFin3, (hsL.1 _).1, (hsL.1 _).2, (hsE sa).1, (hsE sa).2, h22]
    have hA_eq : A = Set.range (powFin3 sop se sa) := by
      ext t; simp only [A, mem_insert_iff, mem_singleton_iff, mem_range]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · rintro ⟨⟨i, hi⟩, rfl⟩
        interval_cases i <;> simp [powFin3]
    rw [hA_eq]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact ⟨i + j, (hpow i j).symm⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      have hsol : sop (powFin3 sop se sa i) (powFin3 sop se sa (j - i)) =
          powFin3 sop se sa j := by
        rw [hpow, (by decide : ∀ a b : Fin 3, a + (b - a) = b) i j]
      exact ⟨⟨_, ⟨_, rfl⟩, hsol⟩, ⟨_, ⟨_, rfl⟩, (hsC _ _).trans hsol⟩⟩
  have hAZ : A ⊆ loopCentre sop := by
    have haZ : ∀ s t : S, sop (sop s t) sa = sop s (sop t sa) := fun s t =>
      Subtype.ext (associator_mem_centre_subloopGen hC hL hM hE x y z s.1 s.2 t.1 t.2)
    rintro c (rfl | rfl | rfl) s t
    · exact ⟨by rw [(hsL.1 _).1, (hsL.1 _).1], hsC _ _⟩
    · exact ⟨haZ s t, hsC _ _⟩
    · refine ⟨?_, hsC _ _⟩
      calc sop (sop s t) (sop sa sa)
          = sop (sop (sop s t) sa) sa := (haZ (sop s t) sa).symm
        _ = sop (sop s (sop t sa)) sa := by rw [haZ s t]
        _ = sop s (sop (sop t sa) sa) := haZ s (sop t sa)
        _ = sop s (sop t (sop sa sa)) := by rw [haZ t sa]
  -- Quotient S / A
  let sA := centralSetoid hsL hsM hA_sub (Or.inl rfl) hAZ
  let Q := Quotient sA
  let qop := quotientOp hsC hsL hsM hA_sub (Or.inl rfl) hAZ
  let qe : Q := ⟦se⟧
  have ⟨hqC, hqL, hqM⟩ := quotientLoop_isCommMoufang hsC hsL hsM hA_sub (Or.inl rfl) hAZ
  have hqE : HasExpThreeOp qop qe := fun q =>
    Quotient.inductionOn q fun s =>
      ⟨congrArg (Quotient.mk sA) (hsE s).1, congrArg (Quotient.mk sA) (hsE s).2⟩
  -- S / A is generated by ⟦x⟧, ⟦y⟧, ⟦z⟧ and is associative
  let qx : Q := ⟦⟨x, hxS⟩⟧
  let qy : Q := ⟦⟨y, hyS⟩⟧
  let qz : Q := ⟦⟨z, hzS⟩⟧
  have hq_xyz : qop (qop qx qy) qz = qop qx (qop qy qz) := by
    symm
    apply Quotient.sound
    refine ⟨sa, Or.inr (Or.inl rfl), ?_⟩
    apply Subtype.ext
    change op (op x (op y z)) a = op (op x y) z
    rw [hC (op x (op y z)) a]
    have h1 := (moufang_inv_props hL hM).2.2.2.2 (loopInv hL (op x (op y z))) (op (op x y) z)
    rwa [(moufang_inv_props hL hM).2.2.1] at h1
  have hq_gen : subloopGen qop ({qx, qy, qz} : Set Q) = Set.univ := by
    apply Subset.antisymm (subset_univ _)
    intro q _
    refine Quotient.inductionOn q fun s => ?_
    have hpre : IsSubloop op {t : M | ∃ ht : t ∈ S,
      (⟦⟨t, ht⟩⟧ : Q) ∈ subloopGen qop {qx, qy, qz}} := by
      have hQsub := isSubloop_subloopGen hqL ({qx, qy, qz} : Set Q)
      refine ⟨?_, ?_⟩
      · rintro u ⟨huS, huQ⟩ v ⟨hvS, hvQ⟩
        exact ⟨hS.1 u huS v hvS, hQsub.1 _ huQ _ hvQ⟩
      · rintro u ⟨huS, huQ⟩ v ⟨hvS, hvQ⟩
        rcases (hS.2 u huS v hvS).1 with ⟨w, hwS, huw⟩
        rcases (hQsub.2 _ huQ _ hvQ).1 with ⟨q', hq'Q, hqq'⟩
        have hqw : (⟦⟨w, hwS⟩⟧ : Q) = q' := by
          apply hqL.2.left_cancel (a := (⟦⟨u, huS⟩⟧ : Q))
          rw [hqq']
          exact congrArg (Quotient.mk sA) (Subtype.ext huw)
        exact ⟨⟨w, ⟨hwS, hqw ▸ hq'Q⟩, huw⟩, ⟨w, ⟨hwS, hqw ▸ hq'Q⟩, (hC w u).trans huw⟩⟩
    have hsub : S ⊆ {t : M | ∃ ht : t ∈ S, (⟦⟨t, ht⟩⟧ : Q) ∈ subloopGen qop {qx, qy, qz}} :=
      subloopGen_min (by
        rintro t (rfl | rfl | rfl)
        · exact ⟨hxS, subset_subloopGen _ (Or.inl rfl)⟩
        · exact ⟨hyS, subset_subloopGen _ (Or.inr (Or.inl rfl))⟩
        · exact ⟨hzS, subset_subloopGen _ (Or.inr (Or.inr rfl))⟩) hpre
    exact (hsub s.2).2
  have hqA : IsAssocOp qop := fun a' b' c' =>
    moufang_theorem hqC hqL hqM hq_xyz a' (by rw [hq_gen]; trivial)
      b' (by rw [hq_gen]; trivial) c' (by rw [hq_gen]; trivial)
  -- The surjection f : Fin 3 × Fin 3 × Fin 3 → Q is injective (hence #Q = 27)
  have ⟨hsurj, _⟩ := card_commGroup_exp3_three_gen_le hqC hqA hqL hqE qx qy qz hq_gen
  let f : Fin 3 × Fin 3 × Fin 3 → Q := fun ⟨i, j, k⟩ =>
    qop (qop (powFin3 qop qe qx i) (powFin3 qop qe qy j)) (powFin3 qop qe qz k)
  have hpow_add : ∀ (g : Q) (i j : Fin 3),
      qop (powFin3 qop qe g i) (powFin3 qop qe g j) = powFin3 qop qe g (i + j) := by
    have hqL1 : ∀ x : Q, qop x qe = x ∧ qop qe x = x := hqL.1
    have hqA' : ∀ a b c : Q, qop (qop a b) c = qop a (qop b c) := hqA
    intro g ⟨i, hi⟩ ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
      simp [powFin3, hqA', (hqL1 _).1, (hqL1 _).2, (hqE g).2]
  have h4 : ∀ a b c d : Q, qop (qop a b) (qop c d) = qop (qop a c) (qop b d) := by
    have hqC' : ∀ a b : Q, qop a b = qop b a := hqC
    intro a b c d
    rw [hqA, ← hqA b c d, hqC' b c, hqA c b d, ← hqA]
  have hf_mul : ∀ p q : Fin 3 × Fin 3 × Fin 3,
      qop (f p) (f q) = f (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2) := by
    rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩
    dsimp only [f]
    rw [h4, h4 (powFin3 qop qe qx i₁), hpow_add, hpow_add, hpow_add]
  have hker_triv : ∀ i j k : Fin 3, f (i, j, k) = qe → i = 0 ∧ j = 0 ∧ k = 0 := by
    have hkill : ∀ {u v w : M} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S),
        ({x, y, z} : Set M) ⊆ {u, v, w} →
        ∀ (i j : Fin 3),
          (⟦⟨w, hw⟩⟧ : Q) =
            qop (powFin3 qop qe ⟦⟨u, hu⟩⟧ i) (powFin3 qop qe ⟦⟨v, hv⟩⟧ j) →
          False := by
      intro u v w huS hvS hwS hxyz i j hqeq
      have huva : op (op u v) a = op u (op v a) :=
        associator_mem_centre_subloopGen hC hL hM hE x y z u huS v hvS
      have hG_assoc := moufang_theorem hC hL hM huva
      set G := subloopGen op ({u, v, a} : Set M)
      have hG : IsSubloop op G := isSubloop_subloopGen hL _
      have huG : u ∈ G := subset_subloopGen _ (Or.inl rfl)
      have hvG : v ∈ G := subset_subloopGen _ (Or.inr (Or.inl rfl))
      have haG : a ∈ G := subset_subloopGen _ (Or.inr (Or.inr rfl))
      have heG : e ∈ G := mem_subloop_e hL hG huG
      have hpowG : ∀ {t : M}, t ∈ G → ∀ n : Fin 3, powFin3 op e t n ∈ G := by
        intro t ht ⟨n, hn⟩
        interval_cases n
        · exact heG
        · exact ht
        · exact hG.1 t ht t ht
      have hpow_q : ∀ (t : S) (n : Fin 3),
          powFin3 qop qe (⟦t⟧ : Q) n = ⟦⟨powFin3 op e t.1 n, by
            rcases n with ⟨n, hn⟩; interval_cases n
            · exact heS
            · exact t.2
            · exact hS.1 t.1 t.2 t.1 t.2⟩⟧ := by
        intro t ⟨n, hn⟩; interval_cases n <;> rfl
      rw [hpow_q ⟨u, huS⟩ i, hpow_q ⟨v, hvS⟩ j] at hqeq
      rcases Quotient.exact hqeq.symm with ⟨h, hhA, hwh⟩
      have hhG : h.1 ∈ G := by
        rcases hhA with rfl | rfl | rfl
        · exact heG
        · exact haG
        · exact hG.1 a haG a haG
      have hwG : w ∈ G := by
        have hval : op (op (powFin3 op e u i) (powFin3 op e v j)) h.1 = w :=
          congrArg Subtype.val hwh
        exact hval ▸ hG.1 _ (hG.1 _ (hpowG huG i) _ (hpowG hvG j)) _ hhG
      have hmemG : ∀ t ∈ ({x, y, z} : Set M), t ∈ G := fun t ht => by
        rcases hxyz ht with rfl | rfl | rfl
        · exact huG
        · exact hvG
        · exact hwG
      have hxG := hmemG x (Or.inl rfl)
      have hyG := hmemG y (Or.inr (Or.inl rfl))
      have hzG := hmemG z (Or.inr (Or.inr rfl))
      exact ha_ne ((associator_eq_e_iff hL hM x y z).mpr (hG_assoc x hxG y hyG z hzG))
    intro i j k hijk
    by_cases hk : k ≠ 0
    · exfalso
      have hinv : ∃ c : Fin 3, c * k = 1 := by
        rcases k with ⟨k, hk'⟩; interval_cases k
        · exact (hk rfl).elim
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      rcases hinv with ⟨c, hc⟩
      have hmul : ∀ n : Fin 3,
          f (n * i, n * j, n * k) = qe := by
        have hqL1 : ∀ x : Q, qop x qe = x := fun x => (hqL.1 x).1
        have h0 : ∀ a : Fin 3, (0 : Fin 3) * a = 0 := by decide
        have h1 : ∀ a : Fin 3, (1 : Fin 3) * a = a := by decide
        have h2 : ∀ a : Fin 3, (2 : Fin 3) * a = a + a := by decide
        intro ⟨n, hn⟩; interval_cases n
        · change f (0 * i, 0 * j, 0 * k) = qe
          rw [h0, h0, h0]
          simp [f, powFin3, hqL1]
        · change f (1 * i, 1 * j, 1 * k) = qe
          rw [h1, h1, h1]
          exact hijk
        · change f (2 * i, 2 * j, 2 * k) = qe
          rw [h2, h2, h2]
          have := hf_mul (i, j, k) (i, j, k)
          rw [hijk, hqL1] at this
          exact this.symm
      have h1 := hmul c
      rw [hc] at h1
      have hqz : qz = qop (powFin3 qop qe qx (-(c * i))) (powFin3 qop qe qy (-(c * j))) := by
        have hqL1 : ∀ x : Q, qop x qe = x ∧ qop qe x = x := hqL.1
        have hneg : ∀ a : Fin 3, -a + a = 0 := by decide
        have h2 := (hf_mul (-(c * i), -(c * j), 0) (c * i, c * j, 1)).symm.trans
          (congrArg (qop (f (-(c * i), -(c * j), 0))) h1)
        rw [hneg, hneg, (by decide : (0 : Fin 3) + 1 = 1), (hqL1 _).1] at h2
        simpa [f, powFin3, (hqL1 _).1, (hqL1 _).2] using h2
      exact hkill hxS hyS hzS Subset.rfl (-(c * i)) (-(c * j)) hqz
    · push Not at hk; subst hk
      by_cases hj : j ≠ 0
      · exfalso
        have hinv : ∃ c : Fin 3, c * j = 1 := by
          rcases j with ⟨j, hj'⟩; interval_cases j
          · exact (hj rfl).elim
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        rcases hinv with ⟨c, hc⟩
        have hmul : ∀ n : Fin 3, f (n * i, n * j, 0) = qe := by
          have hqL1 : ∀ x : Q, qop x qe = x := fun x => (hqL.1 x).1
          have h0 : ∀ a : Fin 3, (0 : Fin 3) * a = 0 := by decide
          have h1 : ∀ a : Fin 3, (1 : Fin 3) * a = a := by decide
          have h2 : ∀ a : Fin 3, (2 : Fin 3) * a = a + a := by decide
          intro ⟨n, hn⟩; interval_cases n
          · change f (0 * i, 0 * j, 0) = qe
            rw [h0, h0]
            simp [f, powFin3, hqL1]
          · change f (1 * i, 1 * j, 0) = qe
            rw [h1, h1]
            exact hijk
          · change f (2 * i, 2 * j, 0) = qe
            rw [h2, h2]
            have := hf_mul (i, j, 0) (i, j, 0)
            rw [hijk, hqL1] at this
            exact this.symm
        have h1 := hmul c
        rw [hc] at h1
        have hqy : qy = qop (powFin3 qop qe qx (-(c * i))) (powFin3 qop qe qz 0) := by
          have hqL1 : ∀ x : Q, qop x qe = x ∧ qop qe x = x := hqL.1
          have hneg : ∀ a : Fin 3, -a + a = 0 := by decide
          have h2 := (hf_mul (-(c * i), 0, 0) (c * i, 1, 0)).symm.trans
            (congrArg (qop (f (-(c * i), 0, 0))) h1)
          rw [hneg, (by decide : (0 : Fin 3) + 1 = 1), (by decide : (0 : Fin 3) + 0 = 0),
            (hqL1 _).1] at h2
          simpa [f, powFin3, (hqL1 _).1, (hqL1 _).2] using h2
        exact hkill hxS hzS hyS (by intro t ht; rcases ht with rfl | rfl | rfl <;> simp)
          (-(c * i)) 0 hqy
      · push Not at hj; subst hj
        by_cases hi : i ≠ 0
        · exfalso
          have hinv : ∃ c : Fin 3, c * i = 1 := by
            rcases i with ⟨i, hi'⟩; interval_cases i
            · exact (hi rfl).elim
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
          rcases hinv with ⟨c, hc⟩
          have hqL1 : ∀ x : Q, qop x qe = x ∧ qop qe x = x := hqL.1
          have hmul : ∀ n : Fin 3, f (n * i, 0, 0) = qe := by
            have h0 : ∀ a : Fin 3, (0 : Fin 3) * a = 0 := by decide
            have h1 : ∀ a : Fin 3, (1 : Fin 3) * a = a := by decide
            have h2 : ∀ a : Fin 3, (2 : Fin 3) * a = a + a := by decide
            intro ⟨n, hn⟩; interval_cases n
            · change f (0 * i, 0, 0) = qe
              rw [h0]
              simp [f, powFin3, (hqL1 _).1]
            · change f (1 * i, 0, 0) = qe
              rw [h1]
              exact hijk
            · change f (2 * i, 0, 0) = qe
              rw [h2]
              have := hf_mul (i, 0, 0) (i, 0, 0)
              rw [hijk, (hqL1 _).1] at this
              exact this.symm
          have h1 := hmul c
          rw [hc] at h1
          have hqx : qx = qop (powFin3 qop qe qy 0) (powFin3 qop qe qz 0) := by
            simpa [f, powFin3, (hqL1 _).1, (hqL1 _).2] using h1
          exact hkill hyS hzS hxS (by intro t ht; rcases ht with rfl | rfl | rfl <;> simp)
            0 0 hqx
        · push Not at hi; exact ⟨hi, rfl, rfl⟩
  have hfinj : Function.Injective f := by
    have hqL1 : ∀ x : Q, qop x qe = x := fun x => (hqL.1 x).1
    have hneg : ∀ a : Fin 3, -a + a = 0 := by decide
    have hsub : ∀ a b : Fin 3, -b + a = a - b := by decide
    have hsub0 : ∀ a b : Fin 3, a - b = 0 → a = b := by decide
    intro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ heq
    have hdiff : f (i₁ - i₂, j₁ - j₂, k₁ - k₂) = qe := by
      have h1 := (hf_mul (-i₂, -j₂, -k₂) (i₁, j₁, k₁)).symm.trans
        ((congrArg (qop (f (-i₂, -j₂, -k₂))) heq).trans
          (hf_mul (-i₂, -j₂, -k₂) (i₂, j₂, k₂)))
      rw [hsub, hsub, hsub, hneg, hneg, hneg] at h1
      have h0 : f (0, 0, 0) = qe := by simp [f, powFin3, hqL1]
      exact h1.trans h0
    have ⟨hi, hj, hk⟩ := hker_triv _ _ _ hdiff
    exact Prod.ext (hsub0 _ _ hi) (Prod.ext (hsub0 _ _ hj) (hsub0 _ _ hk))
  have hQ_card : #Q = 27 := by
    let f' : ULift.{u} (Fin 3 × Fin 3 × Fin 3) → Q := fun x => f x.down
    have hbij' : Function.Bijective f' :=
      ⟨fun ⟨a⟩ ⟨b⟩ h => congrArg ULift.up (hfinj h),
       fun q => let ⟨p, hp⟩ := hsurj q; ⟨⟨p⟩, hp⟩⟩
    rw [← Cardinal.mk_congr (Equiv.ofBijective f' hbij')]
    simp
  have hA_card : #A = 3 := by
    have ha_ne_se : sa ≠ se := fun h => ha_ne (congrArg Subtype.val h)
    have ha2_ne_se : sop sa sa ≠ se := fun h => by
      have h1 : op a a = e := congrArg Subtype.val h
      have h2 : a = e := by
        have := (hE a).1; rw [h1, (hL.1 a).2] at this; exact this
      exact ha_ne h2
    have ha2_ne_sa : sop sa sa ≠ sa := fun h => by
      have h1 : op a a = a := congrArg Subtype.val h
      have h2 : a = e := hL.2.left_cancel (h1.trans (hL.1 a).1.symm)
      exact ha_ne h2
    exact mk_triple_eq_three ha_ne_se.symm ha2_ne_se.symm ha2_ne_sa.symm
  -- Bijection Q × A ≃ S gives #S = 27 * 3 = 81
  let sec : Q → S := fun q => Quotient.out q
  let φ : Q × A → S := fun ⟨q, h⟩ => sop (sec q) h.1
  have hφ_bij : Function.Bijective φ := by
    constructor
    · rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ heq
      have hq : q₁ = q₂ := by
        have h1 : (⟦sop (sec q₁) h₁.1⟧ : Q) = ⟦sec q₁⟧ := by
          symm; exact Quotient.sound (s := sA) ⟨h₁.1, h₁.2, rfl⟩
        have h2 : (⟦sop (sec q₂) h₂.1⟧ : Q) = ⟦sec q₂⟧ := by
          symm; exact Quotient.sound (s := sA) ⟨h₂.1, h₂.2, rfl⟩
        calc q₁ = ⟦sec q₁⟧ := (Quotient.out_eq q₁).symm
          _ = ⟦sop (sec q₁) h₁.1⟧ := h1.symm
          _ = ⟦sop (sec q₂) h₂.1⟧ := congrArg (Quotient.mk sA) heq
          _ = ⟦sec q₂⟧ := h2
          _ = q₂ := Quotient.out_eq q₂
      subst hq
      exact Prod.ext rfl (Subtype.ext (hsL.2.left_cancel heq))
    · intro s
      have hrel : sA.r (sec ⟦s⟧) s := Quotient.exact (Quotient.out_eq ⟦s⟧)
      rcases hrel with ⟨h, hh, hsh⟩
      exact ⟨(⟦s⟧, ⟨h, hh⟩), hsh⟩
  have hS_card : #S = 81 := by
    calc #S = #(Q × A) := (Cardinal.mk_congr (Equiv.ofBijective φ hφ_bij)).symm
      _ = #Q * #A := by simp [Cardinal.mk_prod]
      _ = 27 * 3 := by rw [hQ_card, hA_card]
      _ = 81 := by norm_num
  -- Part (3): for distinct u, v ∈ {x, y, z}, #(subloopGen op {u, v, a}) = 27
  refine ⟨hS_card, fun u hu v hv huv => ?_⟩
  have huS : u ∈ S := subset_subloopGen _ hu
  have hvS : v ∈ S := subset_subloopGen _ hv
  have huva : op (op u v) a = op u (op v a) :=
    associator_mem_centre_subloopGen hC hL hM hE x y z u huS v hvS
  set H := subloopGen op ({u, v, a} : Set M)
  have hH : IsSubloop op H := isSubloop_subloopGen hL _
  have huH : u ∈ H := subset_subloopGen _ (Or.inl rfl)
  have hvH : v ∈ H := subset_subloopGen _ (Or.inr (Or.inl rfl))
  have haH : a ∈ H := subset_subloopGen _ (Or.inr (Or.inr rfl))
  have heH : e ∈ H := mem_subloop_e hL hH huH
  let hop := subloopOp hH
  let he' : H := ⟨e, heH⟩
  have hhC : IsCommOp hop := subloopOp_isComm hC hH
  have hhL : IsLoopOp hop he' := subloopOp_isLoop hL hH heH
  have hhE : HasExpThreeOp hop he' := subloopOp_hasExpThree hE hH heH
  have hhA : IsAssocOp hop := fun p q r =>
    Subtype.ext (moufang_theorem hC hL hM huva p.1 p.2 q.1 q.2 r.1 r.2)
  have hh_gen : subloopGen hop ({⟨u, huH⟩, ⟨v, hvH⟩, ⟨a, haH⟩} : Set H) = Set.univ := by
    apply Subset.antisymm (subset_univ _)
    intro t _
    have hpre : IsSubloop op {w : M | ∃ hw : w ∈ H, (⟨w, hw⟩ : H) ∈
        subloopGen hop ({⟨u, huH⟩, ⟨v, hvH⟩, ⟨a, haH⟩} : Set H)} := by
      have hSub := isSubloop_subloopGen hhL ({⟨u, huH⟩, ⟨v, hvH⟩, ⟨a, haH⟩} : Set H)
      refine ⟨?_, ?_⟩
      · rintro p ⟨hpH, hp⟩ q ⟨hqH, hq⟩
        exact ⟨hH.1 p hpH q hqH, hSub.1 _ hp _ hq⟩
      · rintro p ⟨hpH, hp⟩ q ⟨hqH, hq⟩
        rcases (hH.2 p hpH q hqH).1 with ⟨w, hwH, hpw⟩
        rcases (hSub.2 _ hp _ hq).1 with ⟨w', hw', hpw'⟩
        have hww' : (⟨w, hwH⟩ : H) = w' :=
          hhL.2.left_cancel ((Subtype.ext hpw).trans hpw'.symm)
        exact ⟨⟨w, ⟨hwH, hww' ▸ hw'⟩, hpw⟩, ⟨w, ⟨hwH, hww' ▸ hw'⟩, (hC w p).trans hpw⟩⟩
    have hsub : H ⊆ {w : M | ∃ hw : w ∈ H, (⟨w, hw⟩ : H) ∈
        subloopGen hop ({⟨u, huH⟩, ⟨v, hvH⟩, ⟨a, haH⟩} : Set H)} :=
      subloopGen_min (by
        rintro w (rfl | rfl | rfl)
        · exact ⟨huH, subset_subloopGen _ (Or.inl rfl)⟩
        · exact ⟨hvH, subset_subloopGen _ (Or.inr (Or.inl rfl))⟩
        · exact ⟨haH, subset_subloopGen _ (Or.inr (Or.inr rfl))⟩) hpre
    exact (hsub t.2).2
  have ⟨hsurjH, _⟩ := card_commGroup_exp3_three_gen_le hhC hhA hhL hhE
    ⟨u, huH⟩ ⟨v, hvH⟩ ⟨a, haH⟩ hh_gen
  let g : Fin 3 × Fin 3 × Fin 3 → H := fun ⟨i, j, k⟩ =>
    hop (hop (powFin3 hop he' ⟨u, huH⟩ i) (powFin3 hop he' ⟨v, hvH⟩ j)) (powFin3 hop he' ⟨a, haH⟩ k)
  have hHS : H ⊆ S := subloopGen_min (by
    rintro w (rfl | rfl | rfl)
    · exact huS
    · exact hvS
    · exact haS) hS
  have hginj : Function.Injective g := by
    intro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ heq
    -- Project to Q: kills a, leaves u and v, so i₁ = i₂ and j₁ = j₂ by hfinj
    have hq_proj : ∀ (i j k : Fin 3),
          (⟦⟨(g (i, j, k)).1, hHS (g (i, j, k)).2⟩⟧ : Q) =
            qop (powFin3 qop qe ⟦⟨u, huS⟩⟧ i) (powFin3 qop qe ⟦⟨v, hvS⟩⟧ j) := by
        intro i j k
        have ha_q : (⟦⟨(powFin3 hop he' ⟨a, haH⟩ k).1,
          hHS (powFin3 hop he' ⟨a, haH⟩ k).2⟩⟧ : Q) = qe := by
          symm
          apply Quotient.sound (s := sA)
          rcases k with ⟨k, hk⟩; interval_cases k
          · exact ⟨se, Or.inl rfl, (hsL.1 se).2⟩
          · exact ⟨sa, Or.inr (Or.inl rfl), (hsL.1 sa).2⟩
          · exact ⟨sop sa sa, Or.inr (Or.inr rfl), (hsL.1 _).2⟩
        have hpow_q : ∀ (t : H) (n : Fin 3),
            (⟦⟨(powFin3 hop he' t n).1, hHS (powFin3 hop he' t n).2⟩⟧ : Q) =
              powFin3 qop qe ⟦⟨t.1, hHS t.2⟩⟧ n := by
          intro t ⟨n, hn⟩; interval_cases n <;> rfl
        have hq_op : ∀ x y : H,
            (⟦⟨(hop x y).1, hHS (hop x y).2⟩⟧ : Q) =
              qop ⟦⟨x.1, hHS x.2⟩⟧ ⟦⟨y.1, hHS y.2⟩⟧ := fun _ _ => rfl
        have hqL1 : ∀ x : Q, qop x qe = x := fun x => (hqL.1 x).1
        dsimp only [g]
        rw [hq_op, hq_op, hpow_q ⟨u, huH⟩ i, hpow_q ⟨v, hvH⟩ j, ha_q, hqL1]
    have hqeq := congrArg (fun t : H => (⟦⟨t.1, hHS t.2⟩⟧ : Q)) heq
    rw [hq_proj, hq_proj] at hqeq
    have hij : i₁ = i₂ ∧ j₁ = j₂ := by
      have hqL1 : ∀ t : Q, qop t qe = t ∧ qop qe t = t := hqL.1
      have hqC' : ∀ a b : Q, qop a b = qop b a := hqC
      rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> subst u <;> subst v
      · exact absurd rfl huv
      · have h : (i₁, j₁, (0 : Fin 3)) = (i₂, j₂, 0) := by
          apply hfinj
          simpa [f, powFin3, qx, qy, qz, (hqL1 _).1, (hqL1 _).2] using hqeq
        exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h⟩
      · have h : (i₁, (0 : Fin 3), j₁) = (i₂, 0, j₂) := by
          apply hfinj
          simpa [f, powFin3, qx, qy, qz, (hqL1 _).1, (hqL1 _).2] using hqeq
        exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.2) h⟩
      · rw [hqC' (powFin3 _ _ _ i₁), hqC' (powFin3 _ _ _ i₂)] at hqeq
        have h : (j₁, i₁, (0 : Fin 3)) = (j₂, i₂, 0) := by
          apply hfinj
          simpa [f, powFin3, qx, qy, qz, (hqL1 _).1, (hqL1 _).2] using hqeq
        exact ⟨congrArg (fun p => p.2.1) h, congrArg Prod.fst h⟩
      · exact absurd rfl huv
      · have h : ((0 : Fin 3), i₁, j₁) = (0, i₂, j₂) := by
          apply hfinj
          simpa [f, powFin3, qx, qy, qz, (hqL1 _).1, (hqL1 _).2] using hqeq
        exact ⟨congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2) h⟩
      · rw [hqC' (powFin3 _ _ _ i₁), hqC' (powFin3 _ _ _ i₂)] at hqeq
        have h : (j₁, (0 : Fin 3), i₁) = (j₂, 0, i₂) := by
          apply hfinj
          simpa [f, powFin3, qx, qy, qz, (hqL1 _).1, (hqL1 _).2] using hqeq
        exact ⟨congrArg (fun p => p.2.2) h, congrArg Prod.fst h⟩
      · rw [hqC' (powFin3 _ _ _ i₁), hqC' (powFin3 _ _ _ i₂)] at hqeq
        have h : ((0 : Fin 3), j₁, i₁) = (0, j₂, i₂) := by
          apply hfinj
          simpa [f, powFin3, qx, qy, qz, (hqL1 _).1, (hqL1 _).2] using hqeq
        exact ⟨congrArg (fun p => p.2.2) h, congrArg (fun p => p.2.1) h⟩
      · exact absurd rfl huv
    rcases hij with ⟨rfl, rfl⟩
    have hk : powFin3 hop he' ⟨a, haH⟩ k₁ = powFin3 hop he' ⟨a, haH⟩ k₂ :=
      hhL.2.left_cancel heq
    have hk_eq : k₁ = k₂ := by
      have ha_ne_e : a ≠ e := ha_ne
      have ha2_ne_e : op a a ≠ e := fun h => ha_ne (by
        have := (hE a).1; rw [h, (hL.1 a).2] at this; exact this)
      have ha2_ne_a : op a a ≠ a := fun h => ha_ne (hL.2.left_cancel (h.trans (hL.1 a).1.symm))
      rcases k₁ with ⟨k₁, hk₁⟩; rcases k₂ with ⟨k₂, hk₂⟩
      have hval := congrArg Subtype.val hk
      interval_cases k₁ <;> interval_cases k₂ <;>
        simp [powFin3, he', hop, subloopOp,
          ha_ne_e, ha_ne_e.symm, ha2_ne_e, ha2_ne_e.symm, ha2_ne_a, ha2_ne_a.symm] at hval ⊢
    exact Prod.ext rfl (Prod.ext rfl hk_eq)
  let g' : ULift.{u} (Fin 3 × Fin 3 × Fin 3) → H := fun x => g x.down
  have hgbij' : Function.Bijective g' :=
    ⟨fun ⟨a⟩ ⟨b⟩ h => congrArg ULift.up (hginj h),
     fun h => let ⟨p, hp⟩ := hsurjH h; ⟨⟨p⟩, hp⟩⟩
  rw [← Cardinal.mk_congr (Equiv.ofBijective g' hgbij')]
  simp

/-- **Corollary 4.3.15**: Any two non-associative 3-generated commutative Moufang loops
of exponent 3 have cardinality `81` and are isomorphic. -/
theorem commMoufang_exp3_three_gen_iso
    {M₁ M₂ : Type u} {op₁ : M₁ → M₁ → M₁} {e₁ : M₁} {op₂ : M₂ → M₂ → M₂} {e₂ : M₂}
    (hC₁ : IsCommOp op₁) (hL₁ : IsLoopOp op₁ e₁)
    (hM₁ : IsMoufangOp op₁) (hE₁ : HasExpThreeOp op₁ e₁)
    (hNA₁ : ¬ IsAssocOp op₁)
    {x₁ y₁ z₁ : M₁} (hgen₁ : subloopGen op₁ ({x₁, y₁, z₁} : Set M₁) = Set.univ)
    (hC₂ : IsCommOp op₂) (hL₂ : IsLoopOp op₂ e₂)
    (hM₂ : IsMoufangOp op₂) (hE₂ : HasExpThreeOp op₂ e₂)
    (hNA₂ : ¬ IsAssocOp op₂)
    {x₂ y₂ z₂ : M₂} (hgen₂ : subloopGen op₂ ({x₂, y₂, z₂} : Set M₂) = Set.univ) :
    #M₁ = 81 ∧ #M₂ = 81 ∧ ∃ φ : M₁ ≃ M₂, ∀ a b : M₁, φ (op₁ a b) = op₂ (φ a) (φ b) := by
  have ha₁ : associator hL₁ x₁ y₁ z₁ ≠ e₁ := fun h =>
    hNA₁ fun a b c => moufang_theorem hC₁ hL₁ hM₁ ((associator_eq_e_iff hL₁ hM₁ x₁ y₁ z₁).mp h)
      a (by rw [hgen₁]; trivial) b (by rw [hgen₁]; trivial) c (by rw [hgen₁]; trivial)
  have ha₂ : associator hL₂ x₂ y₂ z₂ ≠ e₂ := fun h =>
    hNA₂ fun a b c => moufang_theorem hC₂ hL₂ hM₂ ((associator_eq_e_iff hL₂ hM₂ x₂ y₂ z₂).mp h)
      a (by rw [hgen₂]; trivial) b (by rw [hgen₂]; trivial) c (by rw [hgen₂]; trivial)
  have hM₁81 : #M₁ = 81 := by
    have h := (commMoufang_exp3_three_gen_card hC₁ hL₁ hM₁ hE₁ ha₁).1
    rwa [hgen₁, Cardinal.mk_univ] at h
  have hM₂81 : #M₂ = 81 := by
    have h := (commMoufang_exp3_three_gen_card hC₂ hL₂ hM₂ hE₂ ha₂).1
    rwa [hgen₂, Cardinal.mk_univ] at h
  let pop : M₁ × M₂ → M₁ × M₂ → M₁ × M₂ := fun p q => (op₁ p.1 q.1, op₂ p.2 q.2)
  let pe : M₁ × M₂ := (e₁, e₂)
  have hpC : IsCommOp pop := fun p q => Prod.ext (hC₁ p.1 q.1) (hC₂ p.2 q.2)
  have hpL : IsLoopOp pop pe := by
    refine ⟨fun p => ⟨Prod.ext (hL₁.1 p.1).1 (hL₂.1 p.2).1,
      Prod.ext (hL₁.1 p.1).2 (hL₂.1 p.2).2⟩, fun a b => ?_⟩
    rcases (hL₁.2 a.1 b.1).1 with ⟨u₁, hu₁, huniq1⟩
    rcases (hL₂.2 a.2 b.2).1 with ⟨u₂, hu₂, huniq2⟩
    rcases (hL₁.2 a.1 b.1).2 with ⟨v₁, hv₁, huniq3⟩
    rcases (hL₂.2 a.2 b.2).2 with ⟨v₂, hv₂, huniq4⟩
    exact ⟨⟨(u₁, u₂), Prod.ext hu₁ hu₂,
        fun u hu => Prod.ext (huniq1 u.1 (congrArg Prod.fst hu))
          (huniq2 u.2 (congrArg Prod.snd hu))⟩,
      ⟨(v₁, v₂), Prod.ext hv₁ hv₂,
        fun v hv => Prod.ext (huniq3 v.1 (congrArg Prod.fst hv))
          (huniq4 v.2 (congrArg Prod.snd hv))⟩⟩
  have hpM : IsMoufangOp pop := fun a b c => Prod.ext (hM₁ a.1 b.1 c.1) (hM₂ a.2 b.2 c.2)
  have hpE : HasExpThreeOp pop pe := fun p =>
    ⟨Prod.ext (hE₁ p.1).1 (hE₂ p.2).1, Prod.ext (hE₁ p.1).2 (hE₂ p.2).2⟩
  have hpa : associator hpL (x₁, x₂) (y₁, y₂) (z₁, z₂) ≠ pe := fun h =>
    ha₁ ((associator_eq_e_iff hL₁ hM₁ x₁ y₁ z₁).mpr
      (congrArg Prod.fst ((associator_eq_e_iff hpL hpM _ _ _).mp h)))
  set Y := subloopGen pop ({(x₁, x₂), (y₁, y₂), (z₁, z₂)} : Set (M₁ × M₂))
  have hY_sub : IsSubloop pop Y := isSubloop_subloopGen hpL _
  have hY81 : #Y = 81 := (commMoufang_exp3_three_gen_card hpC hpL hpM hpE hpa).1
  let p₁ : Y → M₁ := fun u => u.1.1
  let p₂ : Y → M₂ := fun u => u.1.2
  have hp₁_surj : Function.Surjective p₁ := by
    have hsub : IsSubloop op₁ (Set.range p₁) := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
        exact ⟨⟨pop u.1 v.1, hY_sub.1 u.1 u.2 v.1 v.2⟩, rfl⟩
      · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
        rcases (hY_sub.2 u.1 u.2 v.1 v.2).1 with ⟨w, hwY, huw⟩
        rcases (hY_sub.2 u.1 u.2 v.1 v.2).2 with ⟨w', hw'Y, hw'u⟩
        exact ⟨⟨w.1, ⟨⟨w, hwY⟩, rfl⟩, congrArg Prod.fst huw⟩,
          ⟨w'.1, ⟨⟨w', hw'Y⟩, rfl⟩, congrArg Prod.fst hw'u⟩⟩
    have hgen_sub : ({x₁, y₁, z₁} : Set M₁) ⊆ Set.range p₁ := by
      rintro t (rfl | rfl | rfl)
      · exact ⟨⟨(t, x₂), subset_subloopGen _ (Or.inl rfl)⟩, rfl⟩
      · exact ⟨⟨(t, y₂), subset_subloopGen _ (Or.inr (Or.inl rfl))⟩, rfl⟩
      · exact ⟨⟨(t, z₂), subset_subloopGen _ (Or.inr (Or.inr rfl))⟩, rfl⟩
    intro a
    exact subloopGen_min hgen_sub hsub (by rw [hgen₁]; trivial)
  have hp₂_surj : Function.Surjective p₂ := by
    have hsub : IsSubloop op₂ (Set.range p₂) := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
        exact ⟨⟨pop u.1 v.1, hY_sub.1 u.1 u.2 v.1 v.2⟩, rfl⟩
      · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
        rcases (hY_sub.2 u.1 u.2 v.1 v.2).1 with ⟨w, hwY, huw⟩
        rcases (hY_sub.2 u.1 u.2 v.1 v.2).2 with ⟨w', hw'Y, hw'u⟩
        exact ⟨⟨w.2, ⟨⟨w, hwY⟩, rfl⟩, congrArg Prod.snd huw⟩,
          ⟨w'.2, ⟨⟨w', hw'Y⟩, rfl⟩, congrArg Prod.snd hw'u⟩⟩
    have hgen_sub : ({x₂, y₂, z₂} : Set M₂) ⊆ Set.range p₂ := by
      rintro t (rfl | rfl | rfl)
      · exact ⟨⟨(x₁, t), subset_subloopGen _ (Or.inl rfl)⟩, rfl⟩
      · exact ⟨⟨(y₁, t), subset_subloopGen _ (Or.inr (Or.inl rfl))⟩, rfl⟩
      · exact ⟨⟨(z₁, t), subset_subloopGen _ (Or.inr (Or.inr rfl))⟩, rfl⟩
    intro b
    exact subloopGen_min hgen_sub hsub (by rw [hgen₂]; trivial)
  have : Finite M₁ := Cardinal.lt_aleph0_iff_finite.mp (hM₁81 ▸ Cardinal.natCast_lt_aleph0)
  have : Finite M₂ := Cardinal.lt_aleph0_iff_finite.mp (hM₂81 ▸ Cardinal.natCast_lt_aleph0)
  have hp₁_bij : Function.Bijective p₁ := by
    rcases Cardinal.eq.mp (hY81.trans hM₁81.symm) with ⟨e⟩
    have hinj_comp : Function.Injective (p₁ ∘ e.symm) :=
      Finite.injective_iff_surjective.mpr (hp₁_surj.comp e.symm.surjective)
    refine ⟨fun u v h => e.injective (hinj_comp ?_), hp₁_surj⟩
    simpa [Function.comp] using h
  have hp₂_bij : Function.Bijective p₂ := by
    rcases Cardinal.eq.mp (hY81.trans hM₂81.symm) with ⟨e⟩
    have hinj_comp : Function.Injective (p₂ ∘ e.symm) :=
      Finite.injective_iff_surjective.mpr (hp₂_surj.comp e.symm.surjective)
    refine ⟨fun u v h => e.injective (hinj_comp ?_), hp₂_surj⟩
    simpa [Function.comp] using h
  let e₁' : Y ≃ M₁ := Equiv.ofBijective p₁ hp₁_bij
  let e₂' : Y ≃ M₂ := Equiv.ofBijective p₂ hp₂_bij
  refine ⟨hM₁81, hM₂81, e₁'.symm.trans e₂', fun a b => ?_⟩
  let u : Y := e₁'.symm a
  let v : Y := e₁'.symm b
  let w : Y := ⟨pop u.1 v.1, hY_sub.1 u.1 u.2 v.1 v.2⟩
  have hw₁ : e₁' w = op₁ a b := by
    change op₁ (e₁' u) (e₁' v) = op₁ a b
    rw [e₁'.apply_symm_apply, e₁'.apply_symm_apply]
  have hw_eq : e₁'.symm (op₁ a b) = w := by rw [← hw₁, e₁'.symm_apply_apply]
  change e₂' (e₁'.symm (op₁ a b)) = op₂ (e₂' u) (e₂' v)
  rw [hw_eq]
  rfl

end CentreAndThreeGen

end Liner
