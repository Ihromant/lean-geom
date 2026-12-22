import Mathlib.GroupTheory.QuotientGroup.Defs
import LeanGeom.Liner.Automorphisms.Translations
import LeanGeom.Liner.Thales

/-!
# Translation and Dilation Liners (Chapter 12, §12.3)

Formalizes §12.3:
- `IsTranslationLiner` (Def 12.3.1)
- `isTranslationLiner_of_rank_le_two` (Prop 12.3.2)
- `isBolyai_of_isTranslationLiner`, `isPlayfair_of_isTranslationLiner_of_isProclus` (Prop 12.3.3)
- `isThalesian_of_isTranslationLiner_of_isProclus` (Thm 12.3.4)
- `isTranslationLiner_traSubgroup_comm` (Cor 12.3.6)
- `dilPointSubgroup`, `isTranslationLiner_dil_eq_tra_mul_dilPoint`,
  `isTranslationLiner_dilPoint_equiv_quotient` (Prop 12.3.7)
- `IsDilationLiner` (Def 12.3.10)
-/

universe u

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-- Definition 12.3.1: A liner `X` is a translation liner if for every `x, y : X` there
exists a translation `T` with `T x = y`. -/
def IsTranslationLiner (X : Type u) [Liner X] : Prop :=
  ∀ x y : X, ∃ T : LinerEquiv X X, IsTranslation T ∧ T x = y

/-- Helper for Prop 12.3.2: any type with two distinct elements `e ≠ a` admits a
fixed-point-free equivalence `f : Y ≃ Y` with `f e = a`. -/
private theorem exists_fixedPointFree_equiv {Y : Type u} {e a : Y} (hea : e ≠ a) :
    ∃ f : Y ≃ Y, (∀ x : Y, f x ≠ x) ∧ f e = a := by
  classical
  have hex : ∃ g : Y ≃ Y, ∀ x : Y, g x ≠ x := by
    by_cases hfin : Finite Y
    · have := Fintype.ofFinite Y
      have hcard : 2 ≤ Fintype.card Y := Fintype.one_lt_card_iff.mpr ⟨e, a, hea⟩
      let eqv := Fintype.equivFin Y
      let n := Fintype.card Y
      have hn : 0 < n := by omega
      let shift : Fin n ≃ Fin n :=
        { toFun := fun i => ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩
          invFun := fun i => ⟨(i.1 + (n - 1)) % n, Nat.mod_lt _ hn⟩
          left_inv := fun i => by
            ext
            dsimp
            rw [Nat.mod_add_mod, show i.1 + 1 + (n - 1) = i.1 + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          right_inv := fun i => by
            ext
            dsimp
            rw [Nat.mod_add_mod, show i.1 + (n - 1) + 1 = i.1 + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.2] }
      refine ⟨eqv.trans (shift.trans eqv.symm), fun x hx => ?_⟩
      have h1 : shift (eqv x) = eqv x := by
        have := congrArg eqv hx
        simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using this
      have hval : ((eqv x).1 + 1) % n = (eqv x).1 := congrArg Fin.val h1
      have hlt := (eqv x).2
      by_cases hlast : (eqv x).1 + 1 < n
      · rw [Nat.mod_eq_of_lt hlast] at hval; omega
      · have hEq : (eqv x).1 + 1 = n := by omega
        rw [hEq, Nat.mod_self] at hval; omega
    · have : Infinite Y := not_finite_iff_infinite.mp hfin
      have hmk : #(Bool × Y) = #Y := by
        rw [Cardinal.mk_prod, Cardinal.mk_bool, Cardinal.lift_ofNat, Cardinal.lift_uzero]
        exact Cardinal.mul_eq_right (Cardinal.aleph0_le_mk Y)
          (le_trans (by norm_num) (Cardinal.aleph0_le_mk Y)) (by norm_num)
      obtain ⟨eqv⟩ := Cardinal.eq.mp hmk
      let flip : Bool × Y ≃ Bool × Y :=
        { toFun := fun p => (!p.1, p.2)
          invFun := fun p => (!p.1, p.2)
          left_inv := fun ⟨b, y⟩ => by simp
          right_inv := fun ⟨b, y⟩ => by simp }
      refine ⟨eqv.symm.trans (flip.trans eqv), fun x hx => ?_⟩
      have h1 : flip (eqv.symm x) = eqv.symm x := by
        have := congrArg eqv.symm hx
        simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using this
      have hb : (!(eqv.symm x).1) = (eqv.symm x).1 := congrArg Prod.fst h1
      cases h : (eqv.symm x).1 <;> simp [h] at hb
  obtain ⟨g, hg⟩ := hex
  have hxy : e ≠ g e := (hg e).symm
  let σ : Y ≃ Y := Equiv.swap (g e) a
  have hσ_e : σ e = e := Equiv.swap_apply_of_ne_of_ne hxy hea
  have hσ_y : σ (g e) = a := Equiv.swap_apply_left (g e) a
  refine ⟨σ.symm.trans (g.trans σ), fun x hx => ?_, ?_⟩
  · have : g (σ.symm x) = σ.symm x := by
      have := congrArg σ.symm hx
      simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using this
    exact hg (σ.symm x) this
  · simp only [Equiv.trans_apply]
    have hσ_inv_e : σ.symm e = e := σ.symm_apply_eq.mpr hσ_e.symm
    rw [hσ_inv_e]
    exact hσ_y

/-- Proposition 12.3.2: Every liner `X` of rank `≤ 2` is a translation liner. -/
theorem isTranslationLiner_of_rank_le_two
    (hrk : rank (Set.univ : Set X) ≤ 2) : IsTranslationLiner X := by
  intro e a
  by_cases hea : e = a
  · subst hea
    exact ⟨1, isTranslation_one, rfl⟩
  · have hall_line : ∀ {x z : X}, x ≠ z → line x z = Set.univ := fun {x z} hxz => by
      have hL : IsLine (line x z) := ⟨x, z, hxz, rfl⟩
      have h2 : rank (line x z) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
      have hrk2 : rank (Set.univ : Set X) = 2 :=
        le_antisymm hrk (h2 ▸ rank_mono (Set.subset_univ _))
      exact isKRanked_two (line x z) Set.univ (isFlat_line x z) isFlat_univ (Set.subset_univ _)
        (h2.trans hrk2.symm) (by rw [h2]; norm_num) (by rw [h2])
    obtain ⟨f, hfix, hfe⟩ := exists_fixedPointFree_equiv hea
    let T : LinerEquiv X X :=
      { toEquiv := f
        map_L_iff := by
          intro x y z
          by_cases hxz : x = z
          · subst hxz
            constructor
            · intro h; rw [f.injective (Liner.identity h)]; exact Liner.refl_left y y
            · intro h; rw [Liner.identity h]; exact Liner.refl_left (f y) (f y)
          · have hfxz : f x ≠ f z := fun h => hxz (f.injective h)
            have h1 : y ∈ line x z := hall_line hxz ▸ Set.mem_univ y
            have h2 : f y ∈ line (f x) (f z) := hall_line hfxz ▸ Set.mem_univ (f y)
            exact ⟨fun _ => h1, fun _ => h2⟩ }
    refine ⟨T, ⟨fun S hS => ?_, Or.inr ?_⟩, hfe⟩
    · obtain ⟨u, v, huv, rfl⟩ := hS
      rw [hall_line huv, Set.image_univ_of_surjective T.surjective]
      exact isParallel_refl Set.univ
    · ext x
      simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
      exact hfix x

/-- Proposition 12.3.3 (part 1): Every translation liner is Bolyai. -/
theorem isBolyai_of_isTranslationLiner (hTr : IsTranslationLiner X) : IsBolyai X := by
  intro P L hP hL hLP x ⟨hxP, hxL⟩
  obtain ⟨o, hoL, _, _, _⟩ := hL.exists_two_ne
  obtain ⟨T, hT, hTo⟩ := hTr o x
  refine ⟨T '' L, (T.isLine_image_iff L).mpr hL, ⟨o, hoL, hTo⟩, fun z hz => ⟨?_, ?_⟩⟩
  · have hsub : T '' L ⊆ flatHull (insert x L) := hT.1 L hL |>.1 x ⟨o, hoL, hTo⟩
    have hfl : flatHull (insert x L) ⊆ P :=
      flatHull_minimal hP.1 (Set.insert_subset hxP hLP)
    exact hfl (hsub hz)
  · intro hzL
    have heq : T '' L = L :=
      (isParallel_iff_eq_of_inter_nonempty ((T.isFlat_image_iff L).mpr (isFlat_of_isLine hL))
        (isFlat_of_isLine hL) ⟨z, hz, hzL⟩).mp (hT.1 L hL)
    exact hxL (heq ▸ ⟨o, hoL, hTo⟩)

/-- Proposition 12.3.3 (part 2): Every translation Proclus liner is Playfair. -/
theorem isPlayfair_of_isTranslationLiner_of_isProclus (hTr : IsTranslationLiner X)
    (hProcl : IsProclus X) : IsPlayfair X :=
  (playfair_bolyai_tfae.out 2 1).mp (And.intro hProcl (isBolyai_of_isTranslationLiner hTr))

/-- Theorem 12.3.4: Every translation Proclus liner is Thalesian. -/
theorem isThalesian_of_isTranslationLiner_of_isProclus (hTr : IsTranslationLiner X)
    (hProcl : IsProclus X) : IsThalesian X := by
  intro P A B C hP hA hB hC hAP hBP hCP hAB hAC hBC a ha a' ha' b hb b' hb' c hc c' hc'
    hab_disj hbc_disj
  have h3rk : IsKRanked X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).1
  have hbb' : b ≠ b' := fun h => not_mem_of_inter_eq_empty hab_disj (x := b)
    (pair_subset_line a b (Or.inr rfl)) (h ▸ pair_subset_line a' b (Or.inr rfl))
  have haa' : a ≠ a' := fun h => not_mem_of_inter_eq_empty hab_disj (x := a)
    (pair_subset_line a b (Or.inl rfl)) (h ▸ pair_subset_line a b' (Or.inl rfl))
  have hcc' : c ≠ c' := fun h => not_mem_of_inter_eq_empty hbc_disj (x := c)
    (pair_subset_line b c (Or.inr rfl)) (h ▸ pair_subset_line b' c (Or.inr rfl))
  obtain ⟨T, hT, hTb⟩ := hTr b b'
  have hTne : T ≠ 1 := fun h => hbb' (by rw [← hTb, h]; rfl)
  have hB_eq : B = line b b' := (hB.line_eq hb hb' hbb').symm
  have hT_map : ∀ {D : Set X} {d d' : X}, IsLine D → D ⊆ P → D ∩ B = ∅ →
      d ∈ D → d' ∈ D → line d b ∩ line d' b' = ∅ → T d = d' := by
    intro D d d' hD hDP hDB hd hd' hdb_disj
    have hpar_DB : IsParallel D B :=
      (isParallel_lines_iff h3rk hD hB).mpr
        ⟨(rank_mono (Set.union_subset hDP hBP)).trans hP.2.le, Or.inr hDB⟩
    have hpar_Td : IsParallel (line d (T d)) B := by
      rw [hB_eq, ← hTb]
      exact hT.orbitLines_isParallel h3rk hTne (line_mem_orbitLines T d) (line_mem_orbitLines T b)
    have hLd : IsLine (line d (T d)) := ⟨d, T d, (hT.apply_ne_self hTne d).symm, rfl⟩
    have hd_notB : d ∉ B := fun h => not_mem_of_inter_eq_empty hDB hd h
    have hline_D : line d (T d) = D := by
      have hsub_d : line d (T d) ⊆ P := by
        have h1 : line d (T d) ⊆ flatHull (insert d B) :=
          hpar_Td.1 d (pair_subset_line d (T d) (Or.inl rfl))
        exact h1.trans (flatHull_minimal hP.1 (Set.insert_subset (hDP hd) hBP))
      have hdisj_dB : line d (T d) ∩ B = ∅ :=
        ((isParallel_lines_iff h3rk hLd hB).mp hpar_Td).2.resolve_left
          (fun heq => hd_notB (heq ▸ pair_subset_line d (T d) (Or.inl rfl)))
      exact hProcl P B hP hB hBP d ⟨hDP hd, hd_notB⟩
        ⟨hLd, pair_subset_line d (T d) (Or.inl rfl),
          fun z hz => ⟨hsub_d hz, fun hzB => not_mem_of_inter_eq_empty hdisj_dB hz hzB⟩⟩
        ⟨hD, hd, fun z hz => ⟨hDP hz, fun hzB => not_mem_of_inter_eq_empty hDB hz hzB⟩⟩
    have hTd_D : T d ∈ D := hline_D ▸ pair_subset_line d (T d) (Or.inr rfl)
    have hdb_ne : d ≠ b := fun h => hd_notB (h ▸ hb)
    have hL_db : IsLine (line d b) := ⟨d, b, hdb_ne, rfl⟩
    have hL_d'b' : IsLine (line d' b') :=
      ⟨d', b', fun h => not_mem_of_inter_eq_empty hDB hd' (h ▸ hb'), rfl⟩
    have hL_Tdb' : IsLine (line (T d) b') := by
      rw [← hTb]; exact ⟨T d, T b, fun h => hdb_ne (T.injective h), rfl⟩
    have hpar_Tdb' : IsParallel (line (T d) b') (line d b) := by
      rw [← hTb, ← T.image_line d b]; exact hT.1 _ hL_db
    have hb'_not : b' ∉ line d b := fun h => not_mem_of_inter_eq_empty hdb_disj h
      (pair_subset_line d' b' (Or.inr rfl))
    have hdisj_Tdb' : line (T d) b' ∩ line d b = ∅ :=
      ((isParallel_lines_iff h3rk hL_Tdb' hL_db).mp hpar_Tdb').2.resolve_left
        (fun heq => hb'_not (heq ▸ pair_subset_line (T d) b' (Or.inr rfl)))
    have hline_db' : line (T d) b' = line d' b' := by
      refine hProcl P (line d b) hP hL_db (hP.1 d (hDP hd) b (hBP hb)) b'
        ⟨hBP hb', hb'_not⟩ ?_ ?_
      · refine ⟨hL_Tdb', pair_subset_line (T d) b' (Or.inr rfl), fun z hz => ⟨?_, ?_⟩⟩
        · exact hP.1 (T d) (hDP hTd_D) b' (hBP hb') hz
        · exact fun hz' => not_mem_of_inter_eq_empty hdisj_Tdb' hz hz'
      · refine ⟨hL_d'b', pair_subset_line d' b' (Or.inr rfl), fun z hz => ⟨?_, ?_⟩⟩
        · exact hP.1 d' (hDP hd') b' (hBP hb') hz
        · exact fun hz' => not_mem_of_inter_eq_empty hdb_disj hz' hz
    by_contra hne_Td
    have hD_eq : D = line d' b' := by
      rw [← hD.line_eq hTd_D hd' hne_Td]
      exact line_eq_of_mem (hline_db' ▸ pair_subset_line (T d) b' (Or.inl rfl))
        (pair_subset_line d' b' (Or.inl rfl)) hne_Td
    exact not_mem_of_inter_eq_empty hDB (hD_eq ▸ pair_subset_line d' b' (Or.inr rfl)) hb'
  have hTa : T a = a' := hT_map hA hAP hAB ha ha' hab_disj
  have hTc : T c = c' := hT_map hC hCP (by rw [Set.inter_comm]; exact hBC) hc hc'
    (by rw [line_comm c b, line_comm c' b']; exact hbc_disj)
  have hac_ne : a ≠ c := fun h => not_mem_of_inter_eq_empty hAC ha (h ▸ hc)
  have hL_ac : IsLine (line a c) := ⟨a, c, hac_ne, rfl⟩
  have hpar_ac : IsParallel (line a' c') (line a c) := by
    rw [← hTa, ← hTc, ← T.image_line a c]; exact hT.1 _ hL_ac
  by_contra hne_emp
  obtain ⟨z, hz1, hz2⟩ := Set.nonempty_iff_ne_empty.mpr hne_emp
  have heq : line a' c' = line a c :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _) ⟨z, hz2, hz1⟩).mp
      hpar_ac
  have hA_eq : A = line a c := by
    rw [← hA.line_eq ha ha' haa']
    exact line_eq_of_mem (pair_subset_line a c (Or.inl rfl))
      (heq ▸ pair_subset_line a' c' (Or.inl rfl)) haa'
  exact not_mem_of_inter_eq_empty hAC (hA_eq ▸ pair_subset_line a c (Or.inr rfl)) hc

/-- Corollary 12.3.6: The translation group of any translation proaffine regular liner
of rank `≥ 3` is commutative. -/
theorem isTranslationLiner_traSubgroup_comm (hTr : IsTranslationLiner X)
    (hPA : IsProaffine X) (hReg : IsRegular X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A B : LinerEquiv X X} (hA : IsTranslation A) (hB : IsTranslation B) :
    A * B = B * A := by
  have hne_X : Nonempty X := by
    by_contra h; rw [not_nonempty_iff] at h
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), rank_empty] at hrk
    exact absurd hrk (by norm_num)
  obtain ⟨o⟩ := hne_X
  have horb : {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x} = Set.univ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact hTr o x
  refine traSubgroup_comm hPA hReg (o := o) ?_ hA hB
  rw [horb]
  intro h2
  rw [h2] at hrk
  exact absurd hrk (by norm_num)

/-- The subgroup `Dil_o(X)` of dilations fixing a point `o : X`. -/
def dilPointSubgroup (hPA : IsProaffine X) (hReg : IsRegular X) (o : X) :
    Subgroup (LinerEquiv X X) where
  carrier := {D | IsDilation D ∧ D o = o}
  one_mem' := ⟨isDilation_one, rfl⟩
  mul_mem' {A B} hA hB := ⟨IsDilation.mul hPA hReg hA.1 hB.1, by
    change A (B o) = o; rw [hB.2, hA.2]⟩
  inv_mem' {A} hA := ⟨hA.1.inv, by
    change A.symm o = o
    exact (congrArg A.symm hA.2.symm).trans (A.symm_apply_apply o)⟩

/-- `Dil_o(X) ∩ Tra(X) = {1}`. -/
theorem dilPointSubgroup_inter_traSubgroup (hPA : IsProaffine X) (hReg : IsRegular X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) (o : X)
    {A : LinerEquiv X X} (hD : A ∈ dilPointSubgroup hPA hReg o)
    (hT : A ∈ traSubgroup hPA hReg hrk) : A = 1 := by
  by_contra hne
  exact hT.apply_ne_self hne o hD.2

/-- Proposition 12.3.7 (part 1): In a translation proaffine regular liner of rank `≥ 3`,
every dilation `D` factors as `D = T * H` and `D = H * T'` with `H ∈ Dil_o(X)` and
`T, T' ∈ Tra(X)`. -/
theorem isTranslationLiner_dil_eq_tra_mul_dilPoint (hTr : IsTranslationLiner X)
    (hPA : IsProaffine X) (hReg : IsRegular X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) (o : X)
    {D : LinerEquiv X X} (hD : IsDilation D) :
    ∃ H : LinerEquiv X X, H ∈ dilPointSubgroup hPA hReg o ∧
      (∃ T : LinerEquiv X X, T ∈ traSubgroup hPA hReg hrk ∧ D = T * H) ∧
      (∃ T' : LinerEquiv X X, T' ∈ traSubgroup hPA hReg hrk ∧ D = H * T') := by
  by_cases hDtr : IsTranslation D
  · exact ⟨1, (dilPointSubgroup hPA hReg o).one_mem,
      ⟨D, hDtr, (mul_one D).symm⟩, ⟨D, hDtr, (one_mul D).symm⟩⟩
  · have hHom : IsHomothety D :=
      ((isDilation_iff_isTranslation_or_isHomothety hrk D).mp hD).resolve_left hDtr
    have hDne : D ≠ 1 := fun h => hDtr (h ▸ isTranslation_one)
    obtain ⟨p, hp, _⟩ := hHom.2.resolve_left hDne
    obtain ⟨P, hP, hPo⟩ := hTr o p
    let H : LinerEquiv X X := P⁻¹ * D * P
    have hH_dil : IsDilation H := by
      have := hD.conj P⁻¹
      simpa only [inv_inv] using this
    have hHo : H o = o := by
      change P.symm (D (P o)) = o
      rw [hPo, hp, ← hPo]
      exact P.symm_apply_apply o
    have hH_mem : H ∈ dilPointSubgroup hPA hReg o := ⟨hH_dil, hHo⟩
    have hNorm := traSubgroup_normal hPA hReg hrk
    let G := traSubgroup hPA hReg hrk
    have hT_mem : P * (H * P⁻¹ * H⁻¹) ∈ G :=
      G.mul_mem hP (hNorm.conj_mem P⁻¹ (G.inv_mem hP) H)
    have hT'_mem : (H⁻¹ * P * H) * P⁻¹ ∈ G :=
      G.mul_mem (by simpa only [inv_inv] using hNorm.conj_mem P hP H⁻¹) (G.inv_mem hP)
    refine ⟨H, hH_mem, ⟨P * (H * P⁻¹ * H⁻¹), hT_mem, ?_⟩, ⟨(H⁻¹ * P * H) * P⁻¹, hT'_mem, ?_⟩⟩
    · simp only [H, mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left]
    · simp only [H, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]

/-- Proposition 12.3.7 (part 2): `Dil_o(X)` is isomorphic to `Dil(X) / Tra(X)`. -/
noncomputable def isTranslationLiner_dilPoint_equiv_quotient (hTr : IsTranslationLiner X)
    (hPA : IsProaffine X) (hReg : IsRegular X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) (o : X) :
    let dil := dilSubgroup hPA hReg
    let traInDil : Subgroup dil := (traSubgroup hPA hReg hrk).subgroupOf dil
    haveI : (traSubgroup hPA hReg hrk).Normal := traSubgroup_normal hPA hReg hrk
    haveI : traInDil.Normal := Subgroup.normal_subgroupOf
    (dilPointSubgroup hPA hReg o) ≃* (dil ⧸ traInDil) := by
  intro dil traInDil
  haveI : (traSubgroup hPA hReg hrk).Normal := traSubgroup_normal hPA hReg hrk
  haveI : traInDil.Normal := Subgroup.normal_subgroupOf
  let φ : dilPointSubgroup hPA hReg o →* dil ⧸ traInDil :=
    (QuotientGroup.mk' traInDil).comp
      (Subgroup.inclusion (fun _ h => h.1 : dilPointSubgroup hPA hReg o ≤ dil))
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro ⟨A, hA⟩ ⟨B, hB⟩ hab
    ext1
    have hmem : (⟨A, hA.1⟩ : dil)⁻¹ * ⟨B, hB.1⟩ ∈ traInDil :=
      (QuotientGroup.eq).mp hab
    have hAB_tr : IsTranslation (A⁻¹ * B) := hmem
    have hAB_pt : A⁻¹ * B ∈ dilPointSubgroup hPA hReg o :=
      (dilPointSubgroup hPA hReg o).mul_mem ((dilPointSubgroup hPA hReg o).inv_mem hA) hB
    have h1 : A⁻¹ * B = 1 := dilPointSubgroup_inter_traSubgroup hPA hReg hrk o hAB_pt hAB_tr
    exact (inv_mul_eq_one.mp h1)
  · intro q
    obtain ⟨⟨D, hD⟩, rfl⟩ := QuotientGroup.mk'_surjective traInDil q
    obtain ⟨H, hH, ⟨T, hT, hD_eq⟩, _⟩ :=
      isTranslationLiner_dil_eq_tra_mul_dilPoint hTr hPA hReg hrk o hD
    refine ⟨⟨H, hH⟩, ?_⟩
    change QuotientGroup.mk (⟨H, hH.1⟩ : dil) = QuotientGroup.mk (⟨D, hD⟩ : dil)
    rw [QuotientGroup.eq]
    change H⁻¹ * D ∈ traSubgroup hPA hReg hrk
    have hNorm := traSubgroup_normal hPA hReg hrk
    have : H⁻¹ * D = H⁻¹ * T * H := by rw [hD_eq, mul_assoc]
    rw [this]
    simpa only [inv_inv] using hNorm.conj_mem T hT H⁻¹

/-- Definition 12.3.10: A liner `X` is a dilation liner if for every distinct collinear points
`o, x, y` there exists a dilation `D` fixing `o` and mapping `x` to `y`. -/
def IsDilationLiner (X : Type u) [Liner X] : Prop :=
  ∀ o x y : X, o ≠ x → o ≠ y → x ≠ y → y ∈ line o x →
    ∃ D : LinerEquiv X X, IsDilation D ∧ D o = o ∧ D x = y

end Liner
