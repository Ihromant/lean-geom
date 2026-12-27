import LeanGeom.Liner.Pappian.Basic

/-!
# 4-Pappian Liners (Chapter 21, §21.9)

This file formalizes Section 21.9 of *Liner Geometry*:
* `IsPappian.subliner_of_isClosed`
* `isPappian_tfae_closure` (Prop 21.9.1)
* `IsFourPappian` (Def 21.9.2)
-/

universe u

namespace Liner

open Cardinal

section Helpers

variable {X : Type u} [Liner X]

private lemma isClosed_closure (A : Set X) : IsClosed (closure A) :=
  isClosed_sInter fun _ hC => hC.1

private lemma subset_closure (A : Set X) : A ⊆ closure A :=
  fun _ hx => Set.mem_sInter.mpr fun _ hC => hC.2 hx

private lemma rank_eq_zero_or_two_iff_subliner' {C : Set X} (T : Set C) :
    (rank T = 0 ∨ rank T = 2) ↔
      (rank (Subtype.val '' T) = 0 ∨ rank (Subtype.val '' T) = 2) := by
  have h0 : rank T = 0 ↔ rank (Subtype.val '' T) = 0 := by
    constructor <;> intro h
    · by_contra hne
      have hneT : (Subtype.val '' T).Nonempty := by
        by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he
        exact hne (by rw [he, rank_empty])
      obtain ⟨_, ⟨x, hx, rfl⟩⟩ := hneT
      exact rank_ne_zero_of_nonempty ⟨x, hx⟩ h
    · by_contra hne
      have hneT : T.Nonempty := by
        by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he
        exact hne (by rw [he, rank_empty])
      obtain ⟨x, hx⟩ := hneT
      exact rank_ne_zero_of_nonempty (⟨x.1, x, hx, rfl⟩ : (Subtype.val '' T).Nonempty) h
  have h2 : rank T = 2 ↔ rank (Subtype.val '' T) = 2 := by
    constructor
    · intro hr
      have hnot1 : ¬ T.Subsingleton := by
        intro hsub
        have hle : rank T ≤ 1 :=
          le_trans (rank_le_mk T) (Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub)
        rw [hr] at hle; exact absurd hle (by norm_num)
      rw [Set.not_subsingleton_iff] at hnot1
      obtain ⟨x, hx, y, hy, hxy⟩ := hnot1
      obtain ⟨B, hTB, hB⟩ := exists_set_mk_eq_rank T
      rw [hr] at hB
      have hsub : Subtype.val '' T ⊆ flatHull (Subtype.val '' B) := by
        rintro _ ⟨z, hz, rfl⟩
        have hflat : IsFlat {w : C | w.1 ∈ flatHull (Subtype.val '' B)} :=
          fun u hu v hv w hw => isFlat_flatHull _ u.1 hu v.1 hv hw
        exact flatHull_minimal hflat (fun w hw => subset_flatHull _ ⟨w, hw, rfl⟩) (hTB hz)
      have hle2 : rank (Subtype.val '' T) ≤ 2 := by
        calc rank (Subtype.val '' T) ≤ #(Subtype.val '' B) := rank_le_mk_of_subset_flatHull hsub
          _ = #B := Cardinal.mk_image_eq Subtype.val_injective
          _ = 2 := hB
      have hge2 : (2 : Cardinal.{u}) ≤ rank (Subtype.val '' T) := by
        have hpair : ({x.1, y.1} : Set X) ⊆ Subtype.val '' T := by
          rintro z (rfl | rfl)
          · exact ⟨x, hx, rfl⟩
          · exact ⟨y, hy, rfl⟩
        have hr2 : rank ({x.1, y.1} : Set X) = 2 := by
          rw [← rank_flatHull, flatHull_pair]
          exact ((isLine_iff_isFlat_and_rank_eq_two _).mp
            ⟨x.1, y.1, Subtype.val_injective.ne hxy, rfl⟩).2
        rw [← hr2]; exact rank_mono hpair
      exact le_antisymm hle2 hge2
    · intro hr
      have hnot1 : ¬ (Subtype.val '' T).Subsingleton := by
        intro hsub
        have hle : rank (Subtype.val '' T) ≤ 1 :=
          le_trans (rank_le_mk _) (Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub)
        rw [hr] at hle; exact absurd hle (by norm_num)
      rw [Set.not_subsingleton_iff] at hnot1
      obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ := hnot1
      obtain ⟨B, hTB, hB⟩ := exists_set_mk_eq_rank (Subtype.val '' T)
      rw [hr] at hB
      obtain ⟨u, v, _, rfl⟩ := exists_pair_eq_of_two_le_mk_lt_three
        (le_of_eq hB.symm) (by rw [hB]; norm_num)
      rw [flatHull_pair] at hTB
      have hline_eq : line u v = line x.1 y.1 :=
        (line_eq_of_mem (hTB ⟨x, hx, rfl⟩) (hTB ⟨y, hy, rfl⟩) hxy).symm
      rw [hline_eq] at hTB
      have hTsub : T ⊆ line x y := fun z hz => hTB ⟨z, hz, rfl⟩
      have hle2 : rank T ≤ 2 :=
        le_trans (rank_mono hTsub) (le_of_eq ((isLine_iff_isFlat_and_rank_eq_two _).mp
          ⟨x, y, fun h => hxy (congrArg Subtype.val h), rfl⟩).2)
      have hge2 : (2 : Cardinal.{u}) ≤ rank T := by
        have hpair : ({x, y} : Set C) ⊆ T := by rintro z (rfl | rfl) <;> assumption
        have hr2 : rank ({x, y} : Set C) = 2 := by
          rw [← rank_flatHull, flatHull_pair]
          exact ((isLine_iff_isFlat_and_rank_eq_two _).mp
            ⟨x, y, fun h => hxy (congrArg Subtype.val h), rfl⟩).2
        rw [← hr2]; exact rank_mono hpair
      exact le_antisymm hle2 hge2
  tauto

/-- A closed subliner of a Pappian liner is Pappian. -/
theorem IsPappian.subliner_of_isClosed (hPap : IsPappian X) {C : Set X} (hC : IsClosed C) :
    IsPappian C := by
  intro L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
  have habX : a.1 ≠ b.1 := Subtype.val_injective.ne hab
  have hacX : a.1 ≠ c.1 := Subtype.val_injective.ne hac
  have hbcX : b.1 ≠ c.1 := Subtype.val_injective.ne hbc
  have ha'b'X : a'.1 ≠ b'.1 := Subtype.val_injective.ne ha'b'
  have ha'c'X : a'.1 ≠ c'.1 := Subtype.val_injective.ne ha'c'
  have hb'c'X : b'.1 ≠ c'.1 := Subtype.val_injective.ne hb'c'
  have hL_eq : L = line a b := (hconc.1.line_eq ha.1 hb.1 hab).symm
  have hL'_eq : L' = line a' b' := (hconc.2.1.line_eq ha'.1 hb'.1 ha'b').symm
  obtain ⟨o, ⟨hoL, hoL'⟩, _⟩ := hconc.2.2
  have hconcX : Concurrent (line a.1 b.1) (line a'.1 b'.1) :=
    Concurrent.of_inter_nonempty_ne ⟨a.1, b.1, habX, rfl⟩ ⟨a'.1, b'.1, ha'b'X, rfl⟩
      (fun h => ha.2 (by rw [hL'_eq]; change a.1 ∈ line a'.1 b'.1; rw [← h]; exact refl_left _ _))
      ⟨o.1, by rw [hL_eq] at hoL; exact hoL, by rw [hL'_eq] at hoL'; exact hoL'⟩
  have hnotL' : ∀ p : C, p ∉ L' → p.1 ∉ line a'.1 b'.1 := fun p hp h => hp (hL'_eq ▸ h)
  have hnotL : ∀ p : C, p ∉ L → p.1 ∉ line a.1 b.1 := fun p hp h => hp (hL_eq ▸ h)
  have hmemL : ∀ p : C, p ∈ L → p.1 ∈ line a.1 b.1 := fun p hp => by rw [hL_eq] at hp; exact hp
  have hmemL' : ∀ p : C, p ∈ L' → p.1 ∈ line a'.1 b'.1 := fun p hp => by
    rw [hL'_eq] at hp; exact hp
  have hcross_img : ∀ {u v u' v' : C}, u ∈ L \ L' → v ∈ L \ L' → u ≠ v →
      u' ∈ L' \ L → v' ∈ L' \ L →
      Subtype.val '' (line u v' ∩ line u' v : Set C) = line u.1 v'.1 ∩ line u'.1 v.1 := by
    intro u v u' v' hu hv huv hu' hv'
    ext w; simp only [Set.mem_image, Set.mem_inter_iff]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩; exact ⟨hq1, hq2⟩
    · rintro ⟨hw1, hw2⟩
      have hne1 : u.1 ≠ v'.1 := fun h => hu.2 (Subtype.ext h ▸ hv'.1)
      have hne2 : u'.1 ≠ v.1 := fun h => hu'.2 (Subtype.ext h ▸ hv.1)
      have hne_l : line u.1 v'.1 ≠ line u'.1 v.1 := fun heq => by
        have hLeq : line u'.1 v.1 = line a.1 b.1 :=
          (line_eq_of_mem (heq ▸ refl_left u.1 v'.1) (refl_right u'.1 v.1)
            (Subtype.val_injective.ne huv)).symm.trans
            (line_eq_of_mem (hmemL u hu.1) (hmemL v hv.1) (Subtype.val_injective.ne huv))
        exact hnotL u' hu'.2 (hLeq ▸ refl_left u'.1 v.1)
      have hwC : w ∈ C := hC u.1 u.2 v'.1 v'.2 u'.1 u'.2 v.1 v.2 hne1 hne2 hne_l ⟨hw1, hw2⟩
      exact ⟨⟨w, hwC⟩, ⟨hw1, hw2⟩, rfl⟩
  have hres := hPap (line a.1 b.1) (line a'.1 b'.1) hconcX
    a.1 b.1 c.1 a'.1 b'.1 c'.1
    ⟨refl_left _ _, hnotL' a ha.2⟩ ⟨refl_right _ _, hnotL' b hb.2⟩
    ⟨hmemL c hc.1, hnotL' c hc.2⟩ habX hacX hbcX
    ⟨refl_left _ _, hnotL a' ha'.2⟩ ⟨refl_right _ _, hnotL b' hb'.2⟩
    ⟨hmemL' c' hc'.1, hnotL c' hc'.2⟩ ha'b'X ha'c'X hb'c'X
  rw [rank_eq_zero_or_two_iff_subliner']
  simp only [Set.image_union]
  rw [hcross_img ha hb hab ha' hb', hcross_img ha hc hac ha' hc', hcross_img hb hc hbc hb' hc']
  exact hres

end Helpers

section Section21_9

variable {X : Type u} [Liner X]

/-- **Proposition 21.9.1.** For a liner `X`, the following are equivalent:
1. `X` is Pappian;
2. for every subset `A ⊆ X`, its closure `closure A` is a Pappian subliner of `X`;
3. for every 5-element subset `A ⊆ X`, its closure `closure A` is a Pappian subliner of `X`. -/
theorem isPappian_tfae_closure :
    List.TFAE [
      IsPappian X,
      ∀ A : Set X, IsPappian (closure A),
      ∀ A : Set X, #A = 5 → IsPappian (closure A)
    ] := by
  tfae_have 1 → 2 := fun hPap A => hPap.subliner_of_isClosed (isClosed_closure A)
  tfae_have 2 → 3 := fun h A _ => h A
  tfae_have 3 → 1 := by
    intro h5
    -- Helper: given x ∈ line a b' ∩ line a' b, prove rank T = 0 ∨ rank T = 2
    have hcore : ∀ (L L' : Set X), Concurrent L L' →
        ∀ (a b c a' b' c' x : X),
          a ∈ L \ L' → b ∈ L \ L' → c ∈ L \ L' →
          a ≠ b → a ≠ c → b ≠ c →
          a' ∈ L' \ L → b' ∈ L' \ L → c' ∈ L' \ L →
          a' ≠ b' → a' ≠ c' → b' ≠ c' →
          x ∈ line a b' ∩ line a' b →
          let T := (line a b' ∩ line a' b) ∪ (line a c' ∩ line a' c) ∪ (line b c' ∩ line b' c)
          rank T = 0 ∨ rank T = 2 := by
      intro L L' hconc a b c a' b' c' x ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c' hx
      have hne_cross : ∀ {u v : X}, u ∈ L \ L' → v ∈ L' \ L → u ≠ v :=
        fun hu hv h => hu.2 (h ▸ hv.1)
      have hxa : x ≠ a := fun h => ha'.2 ((by rw [← hconc.1.line_eq ha.1 hb.1 hab]; exact
        (line_eq_of_mem (h ▸ hx.2) (refl_right a' b) hab).symm : line a' b = L) ▸ refl_left a' b)
      have hxa' : x ≠ a' := fun h => ha.2 ((by rw [← hconc.2.1.line_eq ha'.1 hb'.1 ha'b']; exact
        (line_eq_of_mem (h ▸ hx.1) (refl_right a b') ha'b').symm : line a b' = L') ▸
        refl_left a b')
      have hxc : x ≠ c := fun h => hb'.2 ((by rw [← hconc.1.line_eq ha.1 hc.1 hac]; exact
        (line_eq_of_mem (refl_left a b') (h ▸ hx.1) hac).symm : line a b' = L) ▸ refl_right a b')
      have hxc' : x ≠ c' := fun h => hb.2 ((by rw [← hconc.2.1.line_eq ha'.1 hc'.1 ha'c']; exact
        (line_eq_of_mem (refl_left a' b) (h ▸ hx.2) ha'c').symm : line a' b = L') ▸
        refl_right a' b)
      let A : Set X := {x, a, a', c, c'}
      have hA5 : #A = 5 := by
        have h4 : #({a, a', c, c'} : Set X) = 4 :=
          mk_quad_eq_four (hne_cross ha ha') hac (hne_cross ha hc')
            (hne_cross hc ha').symm ha'c' (hne_cross hc hc')
        have hx_not : x ∉ ({a, a', c, c'} : Set X) := by
          rintro (rfl | rfl | rfl | rfl)
          · exact hxa rfl
          · exact hxa' rfl
          · exact hxc rfl
          · exact hxc' rfl
        rw [show A = insert x {a, a', c, c'} from rfl, Cardinal.mk_insert hx_not, h4]
        norm_num
      let C : Set X := closure A
      have hC_closed : IsClosed C := isClosed_closure A
      have hPapC : IsPappian C := h5 A hA5
      have hxC : x ∈ C := subset_closure A (by simp [A])
      have haC : a ∈ C := subset_closure A (by simp [A])
      have ha'C : a' ∈ C := subset_closure A (by simp [A])
      have hcC : c ∈ C := subset_closure A (by simp [A])
      have hc'C : c' ∈ C := subset_closure A (by simp [A])
      have hL_ac : line a c = L := hconc.1.line_eq ha.1 hc.1 hac
      have hL'_a'c' : line a' c' = L' := hconc.2.1.line_eq ha'.1 hc'.1 ha'c'
      obtain ⟨o, ⟨hoL, hoL'⟩, _⟩ := hconc.2.2
      have hoC : o ∈ C :=
        hC_closed a haC c hcC a' ha'C c' hc'C hac ha'c'
          (by rw [hL_ac, hL'_a'c']; exact fun h => ha.2 (h ▸ ha.1))
          ⟨hL_ac.symm ▸ hoL, hL'_a'c'.symm ▸ hoL'⟩
      have hbC : b ∈ C := by
        have h1 : line x a' = line a' b := by
          rw [line_comm x a']; exact line_eq_of_mem (refl_left a' b) hx.2 hxa'.symm
        have hne_l : line x a' ≠ line a c := fun h =>
          ha'.2 (hL_ac ▸ (h ▸ refl_right x a'))
        exact hC_closed x hxC a' ha'C a haC c hcC hxa' hac hne_l
          ⟨h1.symm ▸ refl_right a' b, hL_ac.symm ▸ hb.1⟩
      have hb'C : b' ∈ C := by
        have h1 : line x a = line a b' := by
          rw [line_comm x a]; exact line_eq_of_mem (refl_left a b') hx.1 hxa.symm
        have hne_l : line x a ≠ line a' c' := fun h =>
          ha.2 (hL'_a'c' ▸ (h ▸ refl_right x a))
        exact hC_closed x hxC a haC a' ha'C c' hc'C hxa ha'c' hne_l
          ⟨h1.symm ▸ refl_right a b', hL'_a'c'.symm ▸ hb'.1⟩
      let LC : Set C := line ⟨a, haC⟩ ⟨b, hbC⟩
      let L'C : Set C := line ⟨a', ha'C⟩ ⟨b', hb'C⟩
      have hLC_mem : ∀ p : C, p ∈ LC ↔ p.1 ∈ L := fun p => by
        change p.1 ∈ line a b ↔ p.1 ∈ L; rw [hconc.1.line_eq ha.1 hb.1 hab]
      have hL'C_mem : ∀ p : C, p ∈ L'C ↔ p.1 ∈ L' := fun p => by
        change p.1 ∈ line a' b' ↔ p.1 ∈ L'; rw [hconc.2.1.line_eq ha'.1 hb'.1 ha'b']
      have hconcC : Concurrent LC L'C :=
        Concurrent.of_inter_nonempty_ne
          ⟨⟨a, haC⟩, ⟨b, hbC⟩, fun h => hab (congrArg Subtype.val h), rfl⟩
          ⟨⟨a', ha'C⟩, ⟨b', hb'C⟩, fun h => ha'b' (congrArg Subtype.val h), rfl⟩
          (fun h => ha.2 ((hL'C_mem ⟨a, haC⟩).mp (h ▸ (refl_left (⟨a, haC⟩ : C) ⟨b, hbC⟩))))
          ⟨⟨o, hoC⟩, (hLC_mem _).mpr hoL, (hL'C_mem _).mpr hoL'⟩
      have hres := hPapC LC L'C hconcC
        ⟨a, haC⟩ ⟨b, hbC⟩ ⟨c, hcC⟩ ⟨a', ha'C⟩ ⟨b', hb'C⟩ ⟨c', hc'C⟩
        ⟨(hLC_mem _).mpr ha.1, fun h => ha.2 ((hL'C_mem _).mp h)⟩
        ⟨(hLC_mem _).mpr hb.1, fun h => hb.2 ((hL'C_mem _).mp h)⟩
        ⟨(hLC_mem _).mpr hc.1, fun h => hc.2 ((hL'C_mem _).mp h)⟩
        (fun h => hab (congrArg Subtype.val h))
        (fun h => hac (congrArg Subtype.val h))
        (fun h => hbc (congrArg Subtype.val h))
        ⟨(hL'C_mem _).mpr ha'.1, fun h => ha'.2 ((hLC_mem _).mp h)⟩
        ⟨(hL'C_mem _).mpr hb'.1, fun h => hb'.2 ((hLC_mem _).mp h)⟩
        ⟨(hL'C_mem _).mpr hc'.1, fun h => hc'.2 ((hLC_mem _).mp h)⟩
        (fun h => ha'b' (congrArg Subtype.val h))
        (fun h => ha'c' (congrArg Subtype.val h))
        (fun h => hb'c' (congrArg Subtype.val h))
      have hcross_img : ∀ {u v u' v' : C}, u.1 ∈ L \ L' → v.1 ∈ L \ L' → u.1 ≠ v.1 →
          u'.1 ∈ L' \ L → v'.1 ∈ L' \ L →
          Subtype.val '' (line u v' ∩ line u' v : Set C) = line u.1 v'.1 ∩ line u'.1 v.1 := by
        intro u v u' v' hu hv huv hu' hv'
        ext w; simp only [Set.mem_image, Set.mem_inter_iff]
        constructor
        · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩; exact ⟨hq1, hq2⟩
        · rintro ⟨hw1, hw2⟩
          have hne_l : line u.1 v'.1 ≠ line u'.1 v.1 := fun heq => by
            have hLeq : line u'.1 v.1 = L :=
              (line_eq_of_mem (heq ▸ refl_left u.1 v'.1) (refl_right u'.1 v.1) huv).symm.trans
                (hconc.1.line_eq hu.1 hv.1 huv)
            exact hu'.2 (hLeq ▸ refl_left u'.1 v.1)
          have hwC : w ∈ C := hC_closed u.1 u.2 v'.1 v'.2 u'.1 u'.2 v.1 v.2
            (hne_cross hu hv') (hne_cross hv hu').symm hne_l ⟨hw1, hw2⟩
          exact ⟨⟨w, hwC⟩, ⟨hw1, hw2⟩, rfl⟩
      rw [rank_eq_zero_or_two_iff_subliner'] at hres
      simp only [Set.image_union] at hres
      rw [hcross_img ha hb hab ha' hb', hcross_img ha hc hac ha' hc',
        hcross_img hb hc hbc hb' hc'] at hres
      exact hres
    intro L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
    by_cases hT : ((line a b' ∩ line a' b) ∪ (line a c' ∩ line a' c) ∪
        (line b c' ∩ line b' c)).Nonempty
    · rcases hT with ⟨x, (hx | hx) | hx⟩
      · exact hcore L L' hconc a b c a' b' c' x ha hb hc hab hac hbc ha' hb' hc'
          ha'b' ha'c' hb'c' hx
      · have hres := hcore L L' hconc a c b a' c' b' x ha hc hb hac hab hbc.symm ha' hc' hb'
          ha'c' ha'b' hb'c'.symm hx
        have heq : (line a c' ∩ line a' c) ∪ (line a b' ∩ line a' b) ∪ (line c b' ∩ line c' b) =
            (line a b' ∩ line a' b) ∪ (line a c' ∩ line a' c) ∪ (line b c' ∩ line b' c) := by
          rw [line_comm c b', line_comm c' b, Set.inter_comm (line b' c) (line b c')]
          ext u; simp only [Set.mem_union]; tauto
        dsimp only at hres ⊢
        rwa [heq] at hres
      · have hres := hcore L L' hconc b c a b' c' a' x hb hc ha hbc hab.symm hac.symm
          hb' hc' ha' hb'c' ha'b'.symm ha'c'.symm hx
        have heq : (line b c' ∩ line b' c) ∪ (line b a' ∩ line b' a) ∪ (line c a' ∩ line c' a) =
            (line a b' ∩ line a' b) ∪ (line a c' ∩ line a' c) ∪ (line b c' ∩ line b' c) := by
          rw [line_comm b a', line_comm b' a, Set.inter_comm (line a' b) (line a b'),
            line_comm c a', line_comm c' a, Set.inter_comm (line a' c) (line a c')]
          ext u; simp only [Set.mem_union]; tauto
        dsimp only at hres ⊢
        rwa [heq] at hres
    · rw [Set.not_nonempty_iff_eq_empty] at hT
      left; rw [hT, rank_empty]
  tfae_finish

/-- **Definition 21.9.2.** A liner `X` is *4-Pappian* if the closure of every 4-element subset
of `X` is a Pappian subliner of `X`. -/
def IsFourPappian (X : Type u) [Liner X] : Prop :=
  ∀ A : Set X, #A = 4 → IsPappian (closure A)

end Section21_9

end Liner
