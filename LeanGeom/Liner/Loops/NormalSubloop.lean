import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import LeanGeom.Liner.Playfair.CommMoufang
import LeanGeom.Liner.Loops.MoufangTheorem

/-!
# Commutative Moufang Loops and Normal Subloops (Chapter 29, §29.10–29.11)

Formalization of Chapter 29, Sections 29.10 and 29.11:
- Thm 29.10.1: in a commutative Moufang loop, `a³` belongs to the centre.
- Def (§29.11), Ex 29.11.1: normal subsets `IsNormalSubset` and 3-condition characterization.
- Prop 29.11.2: coset partition, multiplication, and cancellation for normal subloops.
- Quotient loop `normalSubloopSetoid`, `normalQuotientOp`, `normalQuotientOp_isLoopOp`.
- Prop 29.11.3: a subloop is normal iff it is the kernel of a homomorphism into a loop.
- Prop 29.11.4: a subloop of index 2 in a finite inversive loop is normal.
- Def 29.11.5, Ex 29.11.6, Ex 29.11.8, Prop 29.11.9: characteristic subsets, involutions,
  and normality of the set of involutions in a Moufang loop.
-/

namespace Liner

section CommMoufangCube

variable {M : Type u}

/-- Theorem 29.10.1: for every element `a` of a commutative Moufang loop, `a³ = (a · a) · a`
belongs to the centre `loopCentre op`. -/
theorem cube_mem_loopCentre_of_commMoufang {op : M → M → M} {e : M}
    (hC : IsCommOp op) (hL : IsLoopOp op e) (hM : IsMoufangOp op) (a : M) :
    op (op a a) a ∈ loopCentre op := by
  have hInv : IsInversiveOp op := hM.isInversiveOp hL
  have hLR := (isInversiveOp_iff_left_and_right hL.1).mp hInv
  have hUI := (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL).mp
    (isInvertibleOp_of_left_or_right_inversive hL.1 (Or.inl hLR.1))
  let a' := twoSidedInv hUI a
  have hPA := (loopConj_isPseudoAutWithCompanion hL hM hUI a').2
  rw [twoSidedInv_twoSidedInv hUI a] at hPA
  have hconj_id : ∀ x : M, loopConj hL hUI a' x = x := fun x => by
    change op (twoSidedInv hUI a') (op x a') = x
    rw [twoSidedInv_twoSidedInv hUI a, hC a (op x a')]
    simpa [a', twoSidedInv_twoSidedInv hUI a] using rightInversive_twoSidedInv hL hLR.2 hUI a' x
  intro x y
  refine ⟨?_, hC x _⟩
  have h := hPA x y
  change op (loopConj hL hUI a' x) (op (loopConj hL hUI a' y) (op (op a a) a)) =
    op (loopConj hL hUI a' (op x y)) (op (op a a) a) at h
  rw [hconj_id x, hconj_id y, hconj_id (op x y)] at h
  exact h.symm

end CommMoufangCube

section NormalSubloop

variable {M : Type u}

/-- Elementwise product of two subsets `A · B := {a · b | a ∈ A, b ∈ B}`. -/
def setMul (op : M → M → M) (A B : Set M) : Set M :=
  {z | ∃ a ∈ A, ∃ b ∈ B, op a b = z}

/-- A subset `A` of a magma `(M, op)` is normal if `A(xy) = (Ax)y`, `(xA)y = x(Ay)`,
`x(yA) = (xy)A`, and `xA = Ax` for all `x, y ∈ M` (§29.11). -/
def IsNormalMagmaSubset (op : M → M → M) (A : Set M) : Prop :=
  ∀ x y : M,
    rightCoset op A (op x y) = rightCoset op (rightCoset op A x) y ∧
    rightCoset op (leftCoset op x A) y = leftCoset op x (rightCoset op A y) ∧
    leftCoset op x (leftCoset op y A) = leftCoset op (op x y) A ∧
    leftCoset op x A = rightCoset op A x

/-- Exercise 29.11.1: `A(xy) = (Ax)y` follows from the other three normality conditions. -/
theorem isNormalSubset_iff_three (op : M → M → M) (A : Set M) :
    IsNormalMagmaSubset op A ↔
      ∀ x y : M,
        rightCoset op (leftCoset op x A) y = leftCoset op x (rightCoset op A y) ∧
        leftCoset op x (leftCoset op y A) = leftCoset op (op x y) A ∧
        leftCoset op x A = rightCoset op A x := by
  constructor
  · intro h x y; exact ⟨(h x y).2.1, (h x y).2.2.1, (h x y).2.2.2⟩
  · intro h x y
    refine ⟨?_, (h x y).1, (h x y).2.1, (h x y).2.2⟩
    calc rightCoset op A (op x y)
        = leftCoset op (op x y) A := ((h (op x y) y).2.2).symm
      _ = leftCoset op x (leftCoset op y A) := ((h x y).2.1).symm
      _ = leftCoset op x (rightCoset op A y) := by rw [(h y x).2.2]
      _ = rightCoset op (leftCoset op x A) y := ((h x y).1).symm
      _ = rightCoset op (rightCoset op A x) y := by rw [(h x y).2.2]

/-- Helper: in a subloop `H` containing `e`, `hH = H` for all `h ∈ H`. -/
lemma leftCoset_eq_self_of_isSubloop {op : M → M → M} {H : Set M}
    (hH : IsSubloop op H) {h : M} (hh : h ∈ H) : leftCoset op h H = H := by
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩; exact hH.1 h hh a ha
  · intro hz
    rcases (hH.2 h hh z hz).1 with ⟨a, ha, haz⟩
    exact ⟨a, ha, haz⟩

/-- Helper: in a subloop `H` containing `e`, `H · H = H`. -/
lemma setMul_self_of_isSubloop {op : M → M → M} {e : M} (hU : IsUnitalOp op e)
    {H : Set M} (hH : IsSubloop op H) (heH : e ∈ H) : setMul op H H = H := by
  ext z
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact hH.1 a ha b hb
  · intro hz; exact ⟨e, heH, z, hz, (hU z).2⟩

/-- Proposition 29.11.2: coset properties of a normal subloop `H` of a loop `M`. -/
theorem normalSubloop_cosets {op : M → M → M} {e : M} (hL : IsLoopOp op e)
    {H : Set M} (hH : IsSubloop op H) (heH : e ∈ H) (hN : IsNormalMagmaSubset op H) :
    (∀ x y : M, y ∈ leftCoset op x H → leftCoset op x H = leftCoset op y H) ∧
    (∀ x y : M, leftCoset op x H = leftCoset op y H ∨
      Disjoint (leftCoset op x H) (leftCoset op y H)) ∧
    (∀ x y : M, setMul op (leftCoset op x H) (leftCoset op y H) = leftCoset op (op x y) H) ∧
    (∀ a x y : M,
      leftCoset op a (leftCoset op x H) = leftCoset op a (leftCoset op y H) ∨
      rightCoset op (leftCoset op x H) a = rightCoset op (leftCoset op y H) a →
      leftCoset op x H = leftCoset op y H) := by
  have h1 : ∀ x y : M, y ∈ leftCoset op x H → leftCoset op x H = leftCoset op y H := by
    intro x y hy
    rcases hy with ⟨h, hh, rfl⟩
    have hsub : leftCoset op (op x h) H = leftCoset op x H := by
      rw [← (hN x h).2.2.1, leftCoset_eq_self_of_isSubloop hH hh]
    exact hsub.symm
  have h2 : ∀ x y : M, leftCoset op x H = leftCoset op y H ∨
      Disjoint (leftCoset op x H) (leftCoset op y H) := by
    intro x y
    by_cases hne : (leftCoset op x H ∩ leftCoset op y H).Nonempty
    · rcases hne with ⟨z, hzx, hzy⟩
      left; rw [h1 x z hzx, ← h1 y z hzy]
    · right; exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)
  have h3 : ∀ x y : M,
      setMul op (leftCoset op x H) (leftCoset op y H) = leftCoset op (op x y) H := by
    intro x y
    ext z
    constructor
    · rintro ⟨_, ⟨h₁, hh₁, rfl⟩, _, ⟨h₂, hh₂, rfl⟩, rfl⟩
      have hmem1 : op (op x h₁) (op y h₂) ∈ leftCoset op (op x h₁) (leftCoset op y H) :=
        ⟨op y h₂, ⟨h₂, hh₂, rfl⟩, rfl⟩
      rw [(hN (op x h₁) y).2.2.1] at hmem1
      have hmem2 : op (op x h₁) y ∈ rightCoset op (leftCoset op x H) y :=
        ⟨op x h₁, ⟨h₁, hh₁, rfl⟩, rfl⟩
      rw [(hN x y).2.1, ← (hN y x).2.2.2, (hN x y).2.2.1] at hmem2
      rw [← h1 (op x y) (op (op x h₁) y) hmem2] at hmem1
      exact hmem1
    · rintro ⟨h, hh, rfl⟩
      have hmem : op (op x y) h ∈ leftCoset op x (leftCoset op y H) := by
        rw [(hN x y).2.2.1]; exact ⟨h, hh, rfl⟩
      rcases hmem with ⟨u, hu, hxu⟩
      exact ⟨x, ⟨e, heH, (hL.1 x).1⟩, u, hu, hxu⟩
  have h4 : ∀ a x y : M,
      leftCoset op a (leftCoset op x H) = leftCoset op a (leftCoset op y H) ∨
      rightCoset op (leftCoset op x H) a = rightCoset op (leftCoset op y H) a →
      leftCoset op x H = leftCoset op y H := by
    intro a x y hor
    rcases hor with hl | hr
    · have hx : op a x ∈ leftCoset op a (leftCoset op x H) :=
        ⟨x, ⟨e, heH, (hL.1 x).1⟩, rfl⟩
      rw [hl] at hx
      rcases hx with ⟨_, ⟨h, hh, rfl⟩, heq⟩
      have hxe : x = op y h := (hL.2 a _).1.unique heq.symm rfl
      exact (h1 y x ⟨h, hh, hxe.symm⟩).symm
    · have hx : op x a ∈ rightCoset op (leftCoset op x H) a :=
        ⟨x, ⟨e, heH, (hL.1 x).1⟩, rfl⟩
      rw [hr] at hx
      rcases hx with ⟨_, ⟨h, hh, rfl⟩, heq⟩
      have hxe : x = op y h := (hL.2 a _).2.unique heq.symm rfl
      exact (h1 y x ⟨h, hh, hxe.symm⟩).symm
  exact ⟨h1, h2, h3, h4⟩

/-- Equivalence relation `x ~ y ↔ xH = yH` for a normal subloop `H`. -/
def normalSubloopSetoid {op : M → M → M} {H : Set M} : Setoid M where
  r x y := leftCoset op x H = leftCoset op y H
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- Quotient operation on `M / H` for a normal subloop `H`. -/
def normalQuotientOp {op : M → M → M} {e : M} (hL : IsLoopOp op e)
    {H : Set M} (hH : IsSubloop op H) (heH : e ∈ H) (hN : IsNormalMagmaSubset op H) :
    Quotient (@normalSubloopSetoid M op H) → Quotient (@normalSubloopSetoid M op H) →
      Quotient (@normalSubloopSetoid M op H) :=
  Quotient.lift₂ (fun x y => Quotient.mk (@normalSubloopSetoid M op H) (op x y)) <| by
    intro x₁ y₁ x₂ y₂ hx hy
    apply Quotient.sound
    change leftCoset op (op x₁ y₁) H = leftCoset op (op x₂ y₂) H
    have h3 := (normalSubloop_cosets hL hH heH hN).2.2.1
    rw [← h3 x₁ y₁, ← h3 x₂ y₂, hx, hy]

/-- The quotient `M / H` by a normal subloop `H` is a loop with identity `⟦e⟧` (§29.11). -/
theorem normalQuotientOp_isLoopOp {op : M → M → M} {e : M} (hL : IsLoopOp op e)
    {H : Set M} (hH : IsSubloop op H) (heH : e ∈ H) (hN : IsNormalMagmaSubset op H) :
    IsLoopOp (normalQuotientOp hL hH heH hN)
      (Quotient.mk (@normalSubloopSetoid M op H) e) := by
  have hcos := normalSubloop_cosets hL hH heH hN
  refine ⟨fun q => ?_, fun qa qb => ?_⟩
  · rcases Quotient.exists_rep q with ⟨x, rfl⟩
    exact ⟨Quotient.sound (by change leftCoset op (op x e) H = leftCoset op x H; rw [(hL.1 x).1]),
      Quotient.sound (by change leftCoset op (op e x) H = leftCoset op x H; rw [(hL.1 x).2])⟩
  · rcases Quotient.exists_rep qa with ⟨a, rfl⟩
    rcases Quotient.exists_rep qb with ⟨b, rfl⟩
    refine ⟨?_, ?_⟩
    · rcases (hL.2 a b).1.exists with ⟨x, hax⟩
      refine ⟨Quotient.mk _ x, Quotient.sound (by rw [hax]), fun qy hqy => ?_⟩
      rcases Quotient.exists_rep qy with ⟨y, rfl⟩
      apply Quotient.sound
      have heq : leftCoset op (op a y) H = leftCoset op b H := Quotient.exact hqy
      rw [← hax, ← (hN a y).2.2.1, ← (hN a x).2.2.1] at heq
      exact hcos.2.2.2 a y x (Or.inl heq)
    · rcases (hL.2 a b).2.exists with ⟨x, hxa⟩
      refine ⟨Quotient.mk _ x, Quotient.sound (by rw [hxa]), fun qy hqy => ?_⟩
      rcases Quotient.exists_rep qy with ⟨y, rfl⟩
      apply Quotient.sound
      have heq : leftCoset op (op y a) H = leftCoset op b H := Quotient.exact hqy
      rw [← hxa] at heq
      have hr : rightCoset op (leftCoset op y H) a = rightCoset op (leftCoset op x H) a := by
        rw [(hN y a).2.1, (hN x a).2.1, ← (hN a y).2.2.2, (hN y a).2.2.1, (hN x a).2.2.1, heq]
      exact hcos.2.2.2 a y x (Or.inr hr)

/-- Proposition 29.11.3: a subloop `H` (with `e ∈ H`) of a loop `M` is normal iff it is the
kernel of a magma homomorphism into some loop `N`. -/
theorem isNormalSubset_iff_exists_hom_kernel {op : M → M → M} {e : M} (hL : IsLoopOp op e)
    {H : Set M} (hH : IsSubloop op H) (heH : e ∈ H) :
    IsNormalMagmaSubset op H ↔
      ∃ (N : Type u) (opN : N → N → N) (eN : N) (_ : IsLoopOp opN eN) (f : M → N),
        (∀ x y : M, f (op x y) = opN (f x) (f y)) ∧ H = {x | f x = eN} := by
  constructor
  · intro hN
    refine ⟨Quotient (@normalSubloopSetoid M op H), normalQuotientOp hL hH heH hN,
      Quotient.mk _ e, normalQuotientOp_isLoopOp hL hH heH hN, Quotient.mk _,
      fun _ _ => rfl, ?_⟩
    ext x
    constructor
    · intro hx
      apply Quotient.sound
      change leftCoset op x H = leftCoset op e H
      rw [leftCoset_eq_self_of_isSubloop hH hx, leftCoset_eq_self_of_isSubloop hH heH]
    · intro hx
      have heq : leftCoset op x H = leftCoset op e H := Quotient.exact hx
      have hxmem : x ∈ leftCoset op e H := by
        rw [← heq]; exact ⟨e, heH, (hL.1 x).1⟩
      rwa [leftCoset_eq_self_of_isSubloop hH heH] at hxmem
  · rintro ⟨N, opN, eN, hLN, f, hf, rfl⟩
    have hlcos : ∀ x : M, leftCoset op x {u | f u = eN} = {z | f z = f x} := by
      intro x; ext z
      constructor
      · rintro ⟨h, hh, rfl⟩; simp only [Set.mem_ofPred_eq] at hh ⊢; rw [hf, hh, (hLN.1 _).1]
      · intro hz
        rcases (hL.2 x z).1.exists with ⟨h, hxh⟩
        refine ⟨h, ?_, hxh⟩
        have h1 : opN (f x) (f h) = opN (f x) eN := by
          rw [← hf, hxh, hz, (hLN.1 _).1]
        exact (hLN.2 (f x) _).1.unique h1 rfl
    have hrcos : ∀ x : M, rightCoset op {u | f u = eN} x = {z | f z = f x} := by
      intro x; ext z
      constructor
      · rintro ⟨h, hh, rfl⟩; simp only [Set.mem_ofPred_eq] at hh ⊢; rw [hf, hh, (hLN.1 _).2]
      · intro hz
        rcases (hL.2 x z).2.exists with ⟨h, hhx⟩
        refine ⟨h, ?_, hhx⟩
        have h1 : opN (f h) (f x) = opN eN (f x) := by
          rw [← hf, hhx, hz, (hLN.1 _).2]
        exact (hLN.2 (f x) _).2.unique h1 rfl
    have hfib_l : ∀ x y : M, leftCoset op x {z | f z = f y} = {z | f z = opN (f x) (f y)} := by
      intro x y; ext z
      constructor
      · rintro ⟨u, hu, rfl⟩; simp only [Set.mem_ofPred_eq] at hu ⊢; rw [hf, hu]
      · intro hz
        rcases (hL.2 x z).1.exists with ⟨u, hxu⟩
        refine ⟨u, ?_, hxu⟩
        have h1 : opN (f x) (f u) = opN (f x) (f y) := by rw [← hf, hxu]; exact hz
        exact (hLN.2 (f x) _).1.unique h1 rfl
    have hfib_r : ∀ x y : M, rightCoset op {z | f z = f x} y = {z | f z = opN (f x) (f y)} := by
      intro x y; ext z
      constructor
      · rintro ⟨u, hu, rfl⟩; simp only [Set.mem_ofPred_eq] at hu ⊢; rw [hf, hu]
      · intro hz
        rcases (hL.2 y z).2.exists with ⟨u, huy⟩
        refine ⟨u, ?_, huy⟩
        have h1 : opN (f u) (f y) = opN (f x) (f y) := by rw [← hf, huy]; exact hz
        exact (hLN.2 (f y) _).2.unique h1 rfl
    rw [isNormalSubset_iff_three]
    intro x y
    refine ⟨?_, ?_, ?_⟩
    · rw [hlcos x, hrcos y, hfib_r x y, hfib_l x y]
    · rw [hlcos y, hfib_l x y, hlcos (op x y), hf x y]
    · rw [hlcos x, hrcos x]

/-- Proposition 29.11.4: a subloop `H` of index 2 (`Nat.card M = 2 * Nat.card H`) in a finite
inversive loop `M` is normal. -/
theorem isNormalSubset_of_index_two [Finite M] {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hInv : IsInversiveOp op)
    {H : Set M} (hH : IsSubloop op H) (heH : e ∈ H)
    (hcard : Nat.card M = 2 * Nat.card H) : IsNormalMagmaSubset op H := by
  classical
  have : Fintype M := Fintype.ofFinite M
  have hLR := (isInversiveOp_iff_left_and_right hL.1).mp hInv
  have hUI := (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL).mp
    (isInvertibleOp_of_left_or_right_inversive hL.1 (Or.inl hLR.1))
  have hHinv : ∀ h ∈ H, twoSidedInv hUI h ∈ H := by
    intro h hh
    rcases (hH.2 h hh e heH).2 with ⟨u, huH, huh⟩
    have heq : u = twoSidedInv hUI h := (hL.2 h e).2.unique huh (twoSidedInv_mul hUI h)
    rwa [← heq]
  have hH_left : ∀ x ∈ H, leftCoset op x H = H := fun _ hx => leftCoset_eq_self_of_isSubloop hH hx
  have hH_right : ∀ x ∈ H, rightCoset op H x = H := by
    intro x hx; ext z
    constructor
    · rintro ⟨a, ha, rfl⟩; exact hH.1 a ha x hx
    · intro hz; rcases (hH.2 x hx z hz).2 with ⟨a, ha, hax⟩; exact ⟨a, ha, hax⟩
  have hcompl_l : ∀ x ∉ H, leftCoset op x H = Hᶜ := by
    intro x hx
    have hdisj : Disjoint (leftCoset op x H) H := Set.disjoint_left.mpr fun z hz hzH => by
      rcases hz with ⟨h, hh, rfl⟩
      have hxH : x ∈ H := by
        rw [← rightInversive_twoSidedInv hL hLR.2 hUI h x]
        exact hH.1 _ hzH _ (hHinv h hh)
      exact hx hxH
    have hsub : (leftCoset op x H).toFinset ⊆ Hᶜ.toFinset := by
      intro z hz
      rw [Set.mem_toFinset] at hz ⊢
      exact Set.disjoint_left.mp hdisj hz
    have hcard_eq : (leftCoset op x H).toFinset.card = Hᶜ.toFinset.card := by
      have h1 : (leftCoset op x H).toFinset.card = H.toFinset.card := by
        rw [show (leftCoset op x H).toFinset = H.toFinset.image (leftShift op x) by
          ext z; rw [Set.mem_toFinset, Finset.mem_image]; simp [leftCoset, leftShift]]
        exact Finset.card_image_of_injective _ (hL.2.isCancelOp.1 x)
      have h2 : H.toFinset.card + Hᶜ.toFinset.card = Fintype.card M := by
        rw [show Hᶜ.toFinset = H.toFinsetᶜ by ext z; simp]
        exact Finset.card_add_card_compl H.toFinset
      have h3 : Fintype.card M = 2 * H.toFinset.card := by
        rw [← Nat.card_eq_fintype_card, hcard, Set.toFinset_card, Nat.card_eq_fintype_card]
      omega
    have hfin := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    ext z
    simpa [Set.mem_toFinset] using Finset.ext_iff.mp hfin z
  have hcompl_r : ∀ x ∉ H, rightCoset op H x = Hᶜ := by
    intro x hx
    have hdisj : Disjoint (rightCoset op H x) H := Set.disjoint_left.mpr fun z hz hzH => by
      rcases hz with ⟨h, hh, rfl⟩
      have hxH : x ∈ H := by
        rw [← leftInversive_twoSidedInv hL hLR.1 hUI h x]
        exact hH.1 _ (hHinv h hh) _ hzH
      exact hx hxH
    have hsub : (rightCoset op H x).toFinset ⊆ Hᶜ.toFinset := by
      intro z hz
      rw [Set.mem_toFinset] at hz ⊢
      exact Set.disjoint_left.mp hdisj hz
    have hcard_eq : (rightCoset op H x).toFinset.card = Hᶜ.toFinset.card := by
      have h1 : (rightCoset op H x).toFinset.card = H.toFinset.card := by
        rw [show (rightCoset op H x).toFinset = H.toFinset.image (rightShift op x) by
          ext z; rw [Set.mem_toFinset, Finset.mem_image]; simp [rightCoset, rightShift]]
        exact Finset.card_image_of_injective _ (hL.2.isCancelOp.2 x)
      have h2 : H.toFinset.card + Hᶜ.toFinset.card = Fintype.card M := by
        rw [show Hᶜ.toFinset = H.toFinsetᶜ by ext z; simp]
        exact Finset.card_add_card_compl H.toFinset
      have h3 : Fintype.card M = 2 * H.toFinset.card := by
        rw [← Nat.card_eq_fintype_card, hcard, Set.toFinset_card, Nat.card_eq_fintype_card]
      omega
    have hfin := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    ext z
    simpa [Set.mem_toFinset] using Finset.ext_iff.mp hfin z
  have himg_compl_l : ∀ x : M, leftCoset op x Hᶜ = (leftCoset op x H)ᶜ := fun x =>
    Set.image_compl_eq (leftShiftEquiv hL.2 x).bijective
  have himg_compl_r : ∀ x : M, rightCoset op Hᶜ x = (rightCoset op H x)ᶜ := fun x =>
    Set.image_compl_eq (rightShiftEquiv hL.2 x).bijective
  rw [isNormalSubset_iff_three]
  intro x y
  by_cases hx : x ∈ H <;> by_cases hy : y ∈ H
  · simp [hH_left x hx, hH_right y hy, hH_left y hy, hH_right x hx,
      hH_left (op x y) (hH.1 x hx y hy)]
  · have hxy : op x y ∉ H := by
      have : op x y ∈ rightCoset op H y := ⟨x, hx, rfl⟩
      rwa [hcompl_r y hy] at this
    simp [hH_left x hx, hcompl_r y hy, hcompl_l y hy, hH_right x hx,
      hcompl_l (op x y) hxy, himg_compl_l x]
  · have hxy : op x y ∉ H := by
      have : op x y ∈ leftCoset op x H := ⟨y, hy, rfl⟩
      rwa [hcompl_l x hx] at this
    simp [hcompl_l x hx, hH_right y hy, hH_left y hy, hcompl_r x hx,
      hcompl_l (op x y) hxy, himg_compl_r y]
  · have hx' : twoSidedInv hUI x ∉ H := fun h =>
      hx (by rw [← twoSidedInv_twoSidedInv hUI x]; exact hHinv _ h)
    have hxy : op x y ∈ H := by
      have hy_mem : y ∈ leftCoset op (twoSidedInv hUI x) H := by
        rw [hcompl_l _ hx']; exact hy
      rcases hy_mem with ⟨h, hh, rfl⟩
      have hli' : op x (op (twoSidedInv hUI x) h) = h := by
        simpa [twoSidedInv_twoSidedInv hUI x] using
          leftInversive_twoSidedInv hL hLR.1 hUI (twoSidedInv hUI x) h
      rwa [hli']
    simp [hcompl_l x hx, hcompl_r y hy, hcompl_l y hy, hcompl_r x hx,
      hH_left (op x y) hxy, himg_compl_r y, himg_compl_l x]

/-- A subset `S` of a magma `(M, op)` is characteristic if `α '' S = S` for every automorphism
`α` of `(M, op)` (Def 29.11.5). -/
def IsCharSubset (op : M → M → M) (S : Set M) : Prop :=
  ∀ α : Equiv.Perm M, (∀ x y : M, op (α x) (α y) = α (op x y)) → α '' S = S

/-- Exercise 29.11.6: every characteristic subgroup of a group is normal. -/
theorem isNormalSubset_of_isCharSubset_of_group {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hA : IsAssocOp op) {S : Set M} (hC : IsCharSubset op S) :
    IsNormalMagmaSubset op S := by
  have hInv : IsInversiveOp op := by
    refine (isInversiveOp_iff_left_and_right hL.1).mpr ⟨fun a => ?_, fun a => ?_⟩
    · rcases (hL.2 a e).2.exists with ⟨b, hba⟩
      exact ⟨b, fun x => by rw [← hA b a x, hba, (hL.1 x).2]⟩
    · rcases (hL.2 a e).1.exists with ⟨b, hab⟩
      exact ⟨b, fun x => by rw [hA x a b, hab, (hL.1 x).1]⟩
  have hUI := (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL).mp
    (isInvertibleOp_of_left_or_right_inversive hL.1
      (Or.inl ((isInversiveOp_iff_left_and_right hL.1).mp hInv).1))
  have hconj_aut : ∀ a : M, ∀ x y : M,
      op (loopConj hL hUI a x) (loopConj hL hUI a y) = loopConj hL hUI a (op x y) := by
    intro a x y
    change op (op (twoSidedInv hUI a) (op x a)) (op (twoSidedInv hUI a) (op y a)) =
      op (twoSidedInv hUI a) (op (op x y) a)
    rw [hA, ← hA (op x a), hA x a (twoSidedInv hUI a), mul_twoSidedInv hUI a, (hL.1 x).1, hA]
  have hcomm : ∀ x : M, leftCoset op x S = rightCoset op S x := by
    intro x
    have hfix : loopConj hL hUI (twoSidedInv hUI x) '' S = S :=
      hC (loopConj hL hUI (twoSidedInv hUI x)) (hconj_aut (twoSidedInv hUI x))
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' : loopConj hL hUI (twoSidedInv hUI x) s ∈ S := by
        rw [← hfix]; exact ⟨s, hs, rfl⟩
      refine ⟨loopConj hL hUI (twoSidedInv hUI x) s, hs', ?_⟩
      change op (op (twoSidedInv hUI (twoSidedInv hUI x)) (op s (twoSidedInv hUI x))) x = op x s
      rw [twoSidedInv_twoSidedInv hUI x, hA, hA, twoSidedInv_mul hUI x, (hL.1 s).1]
    · rintro ⟨s, hs, rfl⟩
      have hs' : loopConj hL hUI x s ∈ S := by
        rw [← hC (loopConj hL hUI x) (hconj_aut x)]; exact ⟨s, hs, rfl⟩
      refine ⟨loopConj hL hUI x s, hs', ?_⟩
      change op x (op (twoSidedInv hUI x) (op s x)) = op s x
      rw [← hA, mul_twoSidedInv hUI x, (hL.1 _).2]
  rw [isNormalSubset_iff_three]
  intro x y
  refine ⟨?_, ?_, hcomm x⟩
  · ext z
    simp only [rightCoset, leftCoset, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨op s y, ⟨s, hs, rfl⟩, (hA x s y).symm⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨op x s, ⟨s, hs, rfl⟩, hA x s y⟩
  · ext z
    simp only [leftCoset, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, hA x y s⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨op y s, ⟨s, hs, rfl⟩, (hA x y s).symm⟩

/-- The set of involutions `{x ∈ M | x ≠ e ∧ x · x = e}` of a unital magma. -/
def involutions (op : M → M → M) (e : M) : Set M :=
  {x | HasOrderTwo op e x}

/-- Exercise 29.11.8: the set of involutions of a unital magma is characteristic. -/
theorem involutions_isCharSubset {op : M → M → M} {e : M} (hU : IsUnitalOp op e) :
    IsCharSubset op (involutions op e) := by
  intro α hα
  have hαe : α e = e := by
    have h1 : op (α e) (α e) = α e := by rw [hα e e, (hU e).1]
    -- Use surjectivity of `α` to show `α e` is a two-sided identity, hence `α e = e`.
    have hl : ∀ y, op (α e) y = y := fun y => by
      rcases α.surjective y with ⟨x, rfl⟩
      rw [hα e x, (hU x).2]
    calc α e = op (α e) e := ((hU (α e)).1).symm
      _ = e := hl e
  ext y
  constructor
  · rintro ⟨x, ⟨hne, hxx⟩, rfl⟩
    refine ⟨fun h => hne (α.injective (h.trans hαe.symm)), ?_⟩
    rw [hα x x, hxx, hαe]
  · intro ⟨hne, hyy⟩
    rcases α.surjective y with ⟨x, rfl⟩
    refine ⟨x, ⟨fun h => hne (by rw [h, hαe]), ?_⟩, rfl⟩
    apply α.injective
    rw [← hα x x, hyy, hαe]

/-- Proposition 29.11.9: in a Moufang loop, the set of involutions is normal. -/
theorem involutions_isNormalSubset_of_isMoufangOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hM : IsMoufangOp op) :
    IsNormalMagmaSubset op (involutions op e) := by
  have hInv : IsInversiveOp op := hM.isInversiveOp hL
  have hUI := (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL).mp
    (isInvertibleOp_of_left_or_right_inversive hL.1
      (Or.inl ((isInversiveOp_iff_left_and_right hL.1).mp hInv).1))
  have hsemi_fix : ∀ α : Equiv.Perm M, IsSemiAut op e α → α '' involutions op e =
    involutions op e := by
    intro α hα
    have hmem : ∀ x ∈ involutions op e, α x ∈ involutions op e := by
      rintro x ⟨hne, hxx⟩
      refine ⟨fun h => hne (α.injective (h.trans hα.1.symm)), ?_⟩
      have h1 : op (α x) (op (α x) (α x)) = op (α x) e := by
        rw [← hα.2 x x, hxx, (hL.1 x).1, (hL.1 (α x)).1]
      exact (hL.2 (α x) _).1.unique h1 rfl
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hmem x hx
    · intro hy
      refine ⟨α⁻¹ y, ?_, by simp⟩
      have hαinv : IsSemiAut op e α⁻¹ := by
        refine ⟨(Equiv.Perm.eq_inv_iff_eq.mpr hα.1).symm, fun x y => ?_⟩
        apply α.injective
        rw [hα.2]
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      have h1 : α⁻¹ y ∈ involutions op e := by
        refine ⟨fun h => hy.1
          (by rw [← Equiv.apply_symm_apply α y]; exact congrArg α h |>.trans hα.1), ?_⟩
        have h2 : op (α⁻¹ y) (op (α⁻¹ y) (α⁻¹ y)) = op (α⁻¹ y) e := by
          rw [← hαinv.2 y y, hy.2, (hL.1 y).1, (hL.1 (α⁻¹ y)).1]
        exact (hL.2 (α⁻¹ y) _).1.unique h2 rfl
      exact h1
  rw [isNormalSubset_iff_three]
  intro a b
  -- `L_{a·b}⁻¹ L_a L_b` is an inner mapping, hence a semi-automorphism.
  let α₁ : Equiv.Perm M :=
    (leftShiftEquiv hL.2 (op a b))⁻¹ * leftShiftEquiv hL.2 a * leftShiftEquiv hL.2 b
  have hα₁_mem : α₁ ∈ innerMappingSubgroup hL := by
    refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inl ⟨op a b, rfl⟩)))
      (Subgroup.subset_closure (Or.inl ⟨a, rfl⟩)))
      (Subgroup.subset_closure (Or.inl ⟨b, rfl⟩)), ?_⟩
    apply (leftShiftEquiv hL.2 (op a b)).injective
    simp only [α₁, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    change op a (op b e) = op (op a b) e
    rw [(hL.1 b).1, (hL.1 _).1]
  have hα₁_fix : α₁ '' involutions op e = involutions op e :=
    hsemi_fix α₁ (innerMapping_isPseudoAut_and_isSemiAut hL hM hα₁_mem).2
  -- `R_b⁻¹ L_a⁻¹ R_b L_a` is an inner mapping, hence a semi-automorphism.
  let α₂ : Equiv.Perm M :=
    (rightShiftEquiv hL.2 b)⁻¹ * (leftShiftEquiv hL.2 a)⁻¹ *
      rightShiftEquiv hL.2 b * leftShiftEquiv hL.2 a
  have hα₂_mem : α₂ ∈ innerMappingSubgroup hL := by
    refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inr ⟨b, rfl⟩)))
      (Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inl ⟨a, rfl⟩))))
      (Subgroup.subset_closure (Or.inr ⟨b, rfl⟩)))
      (Subgroup.subset_closure (Or.inl ⟨a, rfl⟩)), ?_⟩
    apply (rightShiftEquiv hL.2 b).injective
    apply (leftShiftEquiv hL.2 a).injective
    simp only [α₂, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    change op (op a e) b = op a (op e b)
    rw [(hL.1 a).1, (hL.1 b).2]
  have hα₂_fix : α₂ '' involutions op e = involutions op e :=
    hsemi_fix α₂ (innerMapping_isPseudoAut_and_isSemiAut hL hM hα₂_mem).2
  -- `T_a = L_{a⁻¹} R_a` is an inner mapping, hence fixes `involutions op e`.
  have hTa_mem : loopConj hL hUI a ∈ innerMappingSubgroup hL := by
    refine ⟨Subgroup.mul_mem _
      (Subgroup.subset_closure (Or.inl ⟨twoSidedInv hUI a, rfl⟩))
      (Subgroup.subset_closure (Or.inr ⟨a, rfl⟩)), ?_⟩
    change op (twoSidedInv hUI a) (op e a) = e
    rw [(hL.1 a).2, twoSidedInv_mul hUI a]
  have hTa_fix : loopConj hL hUI a '' involutions op e = involutions op e :=
    hsemi_fix _ (innerMapping_isPseudoAut_and_isSemiAut hL hM hTa_mem).2
  refine ⟨?_, ?_, ?_⟩
  · -- `(aI)b = a(Ib)`
    have h := congrArg (fun S => leftShiftEquiv hL.2 a '' (rightShiftEquiv hL.2 b '' S)) hα₂_fix
    simp only [Set.image_image, α₂, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply] at h
    simp only [rightCoset, leftCoset, Set.image_image]
    exact h
  · -- `a(bI) = (ab)I`
    have h := congrArg (fun S => leftShiftEquiv hL.2 (op a b) '' S) hα₁_fix
    simp only [Set.image_image, α₁, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply] at h
    simp only [leftCoset, Set.image_image]
    exact h
  · -- `aI = Ia`
    have h := congrArg (fun S => leftShiftEquiv hL.2 a '' S) hTa_fix
    have hLR := (isInversiveOp_iff_left_and_right hL.1).mp hInv
    have hli' : ∀ x, op a (op (twoSidedInv hUI a) x) = x := fun x => by
      simpa [twoSidedInv_twoSidedInv hUI a] using
        leftInversive_twoSidedInv hL hLR.1 hUI (twoSidedInv hUI a) x
    simp only [Set.image_image, loopConj, Equiv.Perm.mul_apply] at h
    change leftShiftEquiv hL.2 a '' involutions op e = rightShiftEquiv hL.2 a '' involutions op e
    rw [← h]
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hli' _).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hli' _⟩

end NormalSubloop

end Liner
