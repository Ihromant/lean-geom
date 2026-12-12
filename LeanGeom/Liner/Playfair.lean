import LeanGeom.Liner.Playfair.FourLongAffine
import LeanGeom.Liner.Playfair.Steiner
import LeanGeom.Liner.Playfair.CommMoufang
import LeanGeom.Liner.Playfair.Hall
import LeanGeom.Liner.Playfair.Regularity
import LeanGeom.Liner.Playfair.Teirlinck

/-!
# Regularity of Affine and Playfair Liners (Chapter 4, §4.1–4.6)

Barrel module re-exporting `LeanGeom.Liner.Playfair.*`.
All declarations live in `namespace Liner`. Liner results take `{X : Type u} [Liner X]`;
magma/loop definitions (`Steiner`, `CommMoufang`) take `{M : Type u}` and `op : M → M → M`.

## `FourLongAffine` (§4.1)
- `claim_4_1_2 (h4 : IsLong X 4) (hAff : IsAffine X) {o a b c α β} (ho hα hβ hc hab_αβ hoc_αβ) :`
  `IsKBalancedWith X 2 4 ∧ ∃ γ ∈ line o c ∩ line α b,`
  `line γ β ∩ line c b = ∅ ∧ line γ β ∩ line o a = ∅` (Claim 4.1.2)
- `claim_4_1_3 (h4) (hAff) {o a b c α β} (ho hα hβ hc hab_αβ hoc_αβ) :`
  `∃ a' b' γ δ, line o a = {o, a, α, a'} ∧ line o b = {o, b, β, b'} ∧ line o c = {o, c, γ, δ} ∧`
  `γ ∈ line α b ∩ line a b' ∧ δ ∈ line a β ∩ line a' b ∧ line γ β ∩ line c b = ∅` (Claim 4.1.3)
- `claim_4_1_4 (h4) (hAff) {o a b c α β} (ho hα hβ hc hab_αβ) : (line o c ∩ line α β).Nonempty`
  (Claim 4.1.4)
- `claim_4_1_5 (h4 : IsLong X 4) (hAff : IsAffine X) : IsKRegular X 3` (Claim 4.1.5)
- `claim_4_1_6 (h4) (hAff) {A Λ} (hA) (hΛ) {o} (hAΛ : A ∩ Λ = {o}) {x y} (hx hy hdisj) :`
  `line x y ⊆ lineUnion A Λ` (Claim 4.1.6)
- `claim_4_1_7 (h4) (hAff) (h3Reg) (hPlay) {A Λ} (hA) (hΛ) {o} (hAΛ) {x y} (hxA : x ∈ A) (hy) :`
  `line x y ⊆ lineUnion A Λ` (Claim 4.1.7)
- `isPlayfair_and_isRegular_of_isLong_four_isAffine (h4 : IsLong X 4) (hAff : IsAffine X) :`
  `IsPlayfair X ∧ IsRegular X` (Thm 4.1.1)

## `Steiner` (§4.2)
- Magma & loop definitions (on `{M : Type u}`):
  - `IsCommOp op : ∀ x y, op x y = op y x`
  - `IsAssocOp op : ∀ x y z, op (op x y) z = op x (op y z)`
  - `IsIdempOp op : ∀ x, op x x = x`
  - `IsInvolOp op : ∀ x y, op x (op x y) = y`
  - `IsSelfDistribOp op : ∀ x y z, op x (op y z) = op (op x y) (op x z)`
  - `IsUnitalOp op e : ∀ x, op x e = x ∧ op e x = x`
  - `IsQuasigroupOp op : ∀ a b, (∃! x, op a x = b) ∧ (∃! y, op y a = b)`
  - `IsLoopOp op e := IsUnitalOp op e ∧ IsQuasigroupOp op`
  - `IsMoufangOp op : ∀ x y z, op (op x y) (op z x) = op (op x (op y z)) x`
  - `HasExpThreeOp op e : ∀ x, op (op x x) x = e ∧ op x (op x x) = e`
  - `IsSubmagma op S : ∀ x ∈ S, ∀ y ∈ S, op x y ∈ S`
  - `IsSubloop op S : IsSubmagma op S ∧ ∀ a ∈ S, ∀ b ∈ S,`
  `(∃ x ∈ S, op a x = b) ∧ (∃ y ∈ S, op y a = b)`
- Steiner liners:
  - `IsSteiner X := IsKBalancedWith X 2 3` (Def 4.2.1); `IsSteiner.isLong_three (hS) : IsLong X 3`
  - `isProaffine_of_isSteiner (hS) : IsProaffine X` (Ex 4.2.2)
  - `isAffine_iff_isInjective_of_isSteiner (hS) : IsAffine X ↔ IsInjective X` (Ex 4.2.3)
  - `exists_affine_steiner_subliner_of_isLong_aleph0_plane (hInf : IsLong X ℵ₀)`
    `(hPlane : IsPlaneLiner X) : ∃ Y : Set X, IsBalanced Y ∧ IsAffine Y ∧ IsSteiner Y ∧`
    `#Y = ℵ₀ ∧ rank (Set.univ : Set Y) = ℵ₀ ∧ ∀ κ : Cardinal.{u}, 3 ≤ κ → IsKBalancedWith Y κ ℵ₀`
    (Cor 4.2.4)
  - `card_mod_six_of_finite_isSteiner [Finite X] [Nonempty X] (hS) :`
    `∃ n : ℕ, #X = n ∧ (n % 6 = 1 ∨ n % 6 = 3)` (Cor 4.2.5)
  - `steiner_plane_card_seven_or_nine (hS) (h3Reg) {P} (hP : IsPlane P) :`
    `(#P = 7 ∧ ∀ L, ... #(parallelLines P L x) = 0)∨(#P = 9 ∧ ∀ L, ... #(parallelLines P L x) = 1)`
    (Thm 4.2.7, per-plane)
  - `isKParallel_zero_or_one_of_isSteiner_isKRegular_three_isKBalanced_three (hS) (h3Reg) (hBal3) :`
    `(IsKParallel X 0 ∨ IsKParallel X 1) ∧ (IsProjective X ∨ IsAffine X)` (Thm 4.2.7, global)
- Midpoint & Steiner loop `X_e`:
  - `midpoint (hS) (x y : X) : X`
  - `midpoint_self (hS) (x) : midpoint hS x x = x`
  - `midpoint_mem_line (hS) (x y) : midpoint hS x y ∈ line x y`
  - `midpoint_ne_left (hS) {x y} (hxy) : midpoint hS x y ≠ x`
  - `midpoint_ne_right (hS) {x y} (hxy) : midpoint hS x y ≠ y`
  - `line_eq_triple_midpoint (hS) (x y) : line x y = {x, y, midpoint hS x y}`
  - `midpoint_eq_of_mem (hS) {x y z} (hz hzx hzy) : midpoint hS x y = z`
  - `midpoint_comm (hS) (x y) : midpoint hS x y = midpoint hS y x`
  - `midpoint_invol (hS) (x y) : midpoint hS x (midpoint hS x y) = y`
  - `midpoint_magma_and_isFlat_iff (hS) :`
    `IsInvolOp (midpoint hS) ∧ IsIdempOp (midpoint hS) ∧ IsCommOp (midpoint hS) ∧`
    `(∀ F, IsFlat F ↔ IsSubmagma (midpoint hS) F)` (Thm 4.2.8 (1 & 3))
  - `isSteiner_of_invol_idemp_comm_magma {M} (op) (hInv hIdemp hComm) :`
    `∃ inst : Liner M, (∀ x y z, inst.L x y z ↔ y ∈ {x, z, op x z}) ∧ @IsSteiner M inst`
    (Thm 4.2.8 (2))
  - `steinerLoopOp (hS) (e x y : X) : X` (`midpoint hS e (midpoint hS x y)`)
  - `steinerLoopOp_isCommLoop_exp3 (hS) (e) :`
    `IsCommOp (steinerLoopOp hS e) ∧ IsLoopOp (steinerLoopOp hS e) e`
    `∧ HasExpThreeOp (steinerLoopOp hS e) e`
    (Prop 4.2.9)
  - `steiner_isFlat_tfae (hS) {F} {e} (he : e ∈ F) :` (Prop 4.2.10)
    `[IsFlat F, IsSubloop (steinerLoopOp hS e) F,`
    `IsSubmagma (steinerLoopOp hS e) F, IsSubmagma (midpoint hS) F]`
  - `projective_steiner_tfae (hS) :` (Thm 4.2.12)
    `[IsProjective X, IsKParallel X 0, IsKBalancedWith X 3 7,`
    `∀ x y z, x ≠ y → x ≠ z → y ≠ z → (x∘y)∘(x∘z) = y∘z]`

## `CommMoufang` (§4.3, on `{M : Type u} {op : M → M → M} {e : M}`)
- Cancellation & inverses:
  - `IsQuasigroupOp.left_cancel (hQ) {a x y} (h : op a x = op a y) : x = y`
  - `IsQuasigroupOp.right_cancel (hQ) {a x y} (h : op x a = op y a) : x = y`
  - `loopInv (hL) (x) : M`; `loopInv_mul (hL) (x) : op (loopInv hL x) x = e`;
    `loopInv_unique_left (hL) {x y} (h : op y x = e) : y = loopInv hL x`
  - `moufang_inv_props (hL) (hM) :` (Prop 4.3.1)
    `(∀ x, op x x⁻¹ = e) ∧ (∀ x, op x⁻¹ x = e) ∧ (∀ x, (x⁻¹)⁻¹ = x) ∧`
    `(∀ x y, op x⁻¹ (op x y) = y) ∧ (∀ x y, op (op y x) x⁻¹ = y)`
- Basic identities & Moufang's theorem:
  - `commMoufang_sq_assoc (hC) (hL) (hM) (x y) :`
  `op (op x x) y = op x (op x y) ∧ op y (op x x) = op (op y x) x` (Lem 4.3.2)
  - `commMoufang_assoc_of_two (hC) (hL) (hM) {x y z}`
  `(h : x = y ∨ y = z ∨ x = z) : op (op x y) z = op x (op y z)` (Lem 4.3.3)
  - `commLoop_isMoufang_iff (hC) (hL) : IsMoufangOp op ↔ ∀ x y z,`
  `op (op x x) (op y z) = op (op x y) (op x z)` (Prop 4.3.4)
  - `isSubloop_fixedPoints (hL) {f} (hf) : IsSubloop op {x | f x = x}` (Lem 4.3.5)
  - `isSubloop_assoc_right (hC) (hL) (hM) (a b) : IsSubloop op {z | op (op a b) z = op a (op b z)}`
    (Lem 4.3.6)
  - `commMoufang_assoc_swap (hC) (hL) (hM) {a b c} (h) : op (op b a) c = op b (op a c)` (Lem 4.3.7)
  - `commMoufang_assoc_perm (hC) (hL) (hM) {a b c} (h) : ∀ x y z ∈ {a, b, c},`
  `op (op x y) z = op x (op y z)` (Lem 4.3.8)
  - `subloopGen (op) (S) : Set M`, `subset_subloopGen`, `subloopGen_min`, `isSubloop_subloopGen`,
    `mem_subloop_e`, `mem_subloop_inv`
  - `moufang_theorem (hC) (hL) (hM) {a b c} (h) : ∀ x y z ∈ subloopGen op {a, b, c},`
  `op (op x y) z = op x (op y z)` (Thm 4.3.9)
- Associators, centre, quotients, and 3-generated exponent-3 loops:
  - `associator (hL) (x y z) : M`; `associator_eq_e_iff (hL) (hM) (x y z) :`
  `associator hL x y z = e ↔ op (op x y) z = op x (op y z)`
  - `loopInv_eq_sq_of_exp3 (hL) (hE) (x) : loopInv hL x = op x x`
  - `loopInv_mul_of_commMoufang (hC) (hL) (hM) (x y) :`
  `loopInv hL (op x y) = op (loopInv hL x) (loopInv hL y)`
  - `commMoufang_exp3_associator (hC) (hL) (hM) (hE) (x y z) :` (Lem 4.3.10)
    `[x, y, z] = [z⁻¹, y⁻¹, x⁻¹] ∧ [x, y, z] = [x, z⁻¹, y] ∧ [x, y, [x, y, z]] = e`
  - `loopCentre (op) := {z | ∀ x y, op (op x y) z = op x (op y z) ∧ op x z = op z x}`
  - `subloopOp {S} (hS) (x y : S) : S`, `subloopOp_isComm`, `subloopOp_isLoop`,
    `subloopOp_isMoufang`, `subloopOp_hasExpThree`
  - `centralSetoid (hL) (hM) {H} (hH) (heH) (hHZ) : Setoid M`; `quotientOp`
  - `quotientLoop_isCommMoufang (hC) (hL) (hM) {H} (hH) (heH) (hHZ) :`
    `IsCommOp qop ∧ IsLoopOp qop ⟦e⟧ ∧ IsMoufangOp qop` (Prop 4.3.12)
  - `associator_mem_centre_subloopGen (hC) (hL) (hM) (hE) (x y z) :`
    `∀ s t ∈ subloopGen op {x, y, z}, op (op s t) [x, y, z] = op s (op t [x, y, z])` (Thm 4.3.13)
  - `powFin3 (op) (e) (x) : Fin 3 → M`
  - `commMoufang_exp3_three_gen_card (hC) (hL) (hM) (hE) {x y z} (ha_ne : [x, y, z] ≠ e) :`
    `#(subloopGen op {x, y, z}) = 81 ∧ ∀ u v ∈ {x, y, z},`
    `u ≠ v → #(subloopGen op {u, v, [x, y, z]}) = 27`
    (Thm 4.3.14)
  - `commMoufang_exp3_three_gen_iso (hC₁ hL₁ hM₁ hE₁ hNA₁ hgen₁) (hC₂ hL₂ hM₂ hE₂ hNA₂ hgen₂) :`
    `#M₁ = 81 ∧ #M₂ = 81 ∧ ∃ φ : M₁ ≃ M₂, ∀ a b : M₁, φ (op₁ a b) = op₂ (φ a) (φ b)` (Cor 4.3.15)

## `Hall` (§4.4)
- `IsHall X := IsSteiner X ∧ IsKBalancedWith X 3 9` (Def 4.4.1)
- `isHall_iff_isSteiner_and_isPlayfair : IsHall X ↔ IsSteiner X ∧ IsPlayfair X` (Thm 4.4.2)
- `mk_flatHull_triple_eq_nine_of_isMoufang (hS) {e x y} (hM) (hex : e ≠ x) (hy : y ∉ line e x) :`
  `#(flatHull {e, x, y}) = 9` (Claim 4.4.4)
- `hall_steiner_tfae (hS) :` (Thm 4.4.3)
  1. `IsHall X`
  2. `∀ x : X, ∀ L : Set X, IsLine L → IsLine (midpoint hS x '' L)`
  3. `IsSelfDistribOp (midpoint hS)`
  4. `∀ e : X, IsMoufangOp (steinerLoopOp hS e)`
- `mk_flatHull_quad_eq_27_of_isHall (hH) (h4 : IsKRanked X 4 ∨ IsKBalanced X 4) {e a b c}`
`(hr : rank {e, a, b, c} = 4) : #(flatHull {e, a, b, c}) = 27` (Claim 4.4.6)
- `hall_regular_tfae (hH) :` (Thm 4.4.5)
  `[IsRegular X, IsWeaklyRegular X, IsKRegular X 4, IsKRanked X 4, IsKBalanced X 4,`
  ` IsKBalancedWith X 4 27, ¬ ∃ F, IsFlat F ∧ rank F = 4 ∧ #F = 81,`
  `∀ e, IsAssocOp (steinerLoopOp hH.1 e)]`

## `Regularity` (§4.5)
- `playfair_regular_tfae (hPlay : IsPlayfair X) :` (Thm 4.5.1)
  `[IsRegular X, IsWeaklyRegular X, IsRanked X, IsBalanced X,`
  ` IsKRanked X 4 ∨ IsKBalanced X 4, ¬ ∃ F, IsFlat F ∧ rank F = 4 ∧ #F = 81]`
- `IsBiaffine X : ∀ o a c, ∀ b ∈ line a c, ∀ y ∈ line o b \ line a c,`
  `∃! p : X × X, p.1 ∈ line o a ∧ p.2 ∈ line o c ∧ y ∈ line p.1 p.2 ∧ line p.1 p.2 ∩ line a c = ∅`
  (Def 4.5.2)
- `isBiaffine_of_isPlayfair (hPlay) : IsBiaffine X`
- `isAffine_of_isBiaffine (hBi) : IsAffine X`
- `claim_4_5_4 (hBi) (hS) {o a c} (hac : a ≠ c) (ho : o ∉ line a c) : #(flatHull {o, a, c}) = 9`
  (Claim 4.5.4)
- `isPlayfair_of_isBiaffine_and_isLong_three (hBi) (h3) : IsPlayfair X`
- `isPlayfair_iff_isBiaffine_and_isLong_three (hcard : 2 < #X) :`
`IsPlayfair X ↔ IsBiaffine X ∧ IsLong X 3` (Thm 4.5.3)
- `isAffine_and_isRegular_iff_unique_parallel_quad :` (Ex 4.5.5)
  `(IsAffine X ∧ IsRegular X) ↔ ∀ o x y z, ∀ p ∈ flatHull {o, x, y, z} \ flatHull {o, x, y},`
  `∃! q, q ∈ line o z ∧ line p q ∩ flatHull {o, x, y} = ∅`

## `Teirlinck` (§4.6 & global Thm 4.2.7)
- `exists_projective_and_nonprojective_plane_inter_line (h3Rk : IsKRanked X 3)`
  `(hNotProj : ¬ IsProjective X) {P : Set X} (hP : IsPlane P) (hPproj : IsProjective P) :`
  `∃ P' A' : Set X, IsPlane P' ∧ IsPlane A' ∧ IsProjective P' ∧ ¬ IsProjective A' ∧`
  `IsLine (P' ∩ A')` (Lem 4.6.2)
- `isSteiner_of_planes_proj_or_playfair_of_not (h3 : IsLong X 3)`
  `(hPlanes : ∀ P : Set X, IsPlane P → IsProjective P ∨ IsPlayfair P)`
  `(hNotProj : ¬ IsProjective X) (hNotPlay : ¬ IsPlayfair X) : IsSteiner X` (Lem 4.6.3)
- `plane_isPlayfair_tfae_of_isSteiner (hS : IsSteiner X)`
  `(hPlanes : ∀ P : Set X, IsPlane P → IsProjective P ∨ IsPlayfair P) {P : Set X} (hP : IsPlane P):`
  (Lem 4.6.4)
  1. `IsPlayfair P`
  2. `∀ L : Set X, IsLine L → L ⊆ P → ∀ a ∈ P, IsLine (midpoint hS a '' L)`
  3. `∃ L : Set X, IsLine L ∧ L ⊆ P ∧ ∃ a ∈ P \ L, IsLine (midpoint hS a '' L)`
- `midpoint_image_proj_plane_tfae (hS : IsSteiner X)`
  `(hPlanes : ∀ P : Set X, IsPlane P → IsProjective P ∨ IsPlayfair P)`
  `{P : Set X} (hP : IsPlane P) (hPproj : IsProjective P) {a : X} (haP : a ∉ P) :` (Lem 4.6.5)
  1. `IsFlat (midpoint hS a '' P)`
  2. `IsPlane (midpoint hS a '' P) ∧ IsProjective (midpoint hS a '' P)`
  3. `∀ L : Set X, IsLine L → L ⊆ P → IsLine (midpoint hS a '' L)`
  4. `∃ L : Set X, IsLine L ∧ L ⊆ P ∧ IsLine (midpoint hS a '' L)`
- `isProjective_or_isPlayfair_iff_forall_isPlane (h3 : IsLong X 3) :`
  `(IsProjective X ∨ IsPlayfair X) ↔ ∀ P : Set X, IsPlane P → IsProjective P ∨ IsPlayfair P`
  (Thm 4.6.1)
- `isKParallel_zero_or_one_of_isSteiner_isKRegular_three (hS : IsSteiner X)`
  `(h3Reg : IsKRegular X 3) : (IsKParallel X 0 ∨ IsKParallel X 1) ∧ (IsProjective X ∨ IsPlayfair X)`
  (Thm 4.2.7)
- `isKBalanced_three_and_isKParallel_zero_or_one_of_isProclus (hPro : IsProclus X)`
  `(hBal2 : IsKBalanced X 2) (hLF : LineFinite X) :`
  `IsKBalanced X 3 ∧ (IsKParallel X 0 ∨ IsKParallel X 1)` (Cor 4.6.6)
- `isRegular_of_isLong_four_isProclus_isKBalanced_two_lineFinite (h4 : IsLong X 4)`
  `(hPro : IsProclus X) (hBal2 : IsKBalanced X 2) (hLF : LineFinite X) : IsRegular X` (Cor 4.6.7)
-/
