import LeanGeom.Data.FixBS.Basic
import LeanGeom.Data.FixBS.Mask
import LeanGeom.Data.FixBS.Shift
import LeanGeom.Data.FixBS.Card
import LeanGeom.Data.FixBS.Scan
import LeanGeom.Data.FixBS.Order
import LeanGeom.Data.FixBS.Choices

import LeanGeom.Data.FixBS.Basic
import LeanGeom.Data.FixBS.Mask
import LeanGeom.Data.FixBS.Shift
import LeanGeom.Data.FixBS.Card
import LeanGeom.Data.FixBS.Scan
import LeanGeom.Data.FixBS.Order
import LeanGeom.Data.FixBS.Choices

/-!
# Fixed-Size Bitsets (`FixBS`)

Barrel module re-exporting the full `FixBS` API (all declarations live in `namespace FixBS`).

## `Basic` — Core Representation & Bitwise Operations
- `wordLen (n : Nat) : Nat`
- `structure FixBS (n : Nat)` (`words : Array UInt64`, `h_size`, `h_unused`); `@[ext] FixBS.ext`
- `empty (n : Nat) : FixBS n`
- `get {n} (bs : FixBS n) (i : Fin n) : Bool`
- `set`, `clear`, `flip` : `{n} → FixBS n → Fin n → FixBS n`
- `union`, `intersection`, `diff`, `xor` : `{n} → FixBS n → FixBS n → FixBS n`
- `toFinset {n} (bs : FixBS n) : Finset (Fin n)`
- `@[simp] mem_toFinset : i ∈ bs.toFinset ↔ bs.get i = true`
- `@[simp]` `toFinset_empty`, `toFinset_set`, `toFinset_clear`, `toFinset_flip`,
  `toFinset_union`, `toFinset_intersection`, `toFinset_diff`, `toFinset_xor`

## `Mask` — Bitmasks, Ranges, Complement, Resize
- `wordMask (n i : Nat) : UInt64`; `rangeMask (fromIdx toIdx i : Nat) : UInt64`
- `complement {n} (bs : FixBS n) : FixBS n`
  - `@[simp] toFinset_complement : bs.complement.toFinset = Finset.univ \ bs.toFinset`
- `full (n : Nat) : FixBS n`
  - `@[simp] toFinset_full : (full n).toFinset = Finset.univ`
- `setRange`, `clearRange`, `flipRange` : `{n} → FixBS n → Nat → Nat → FixBS n`
  - `@[simp]` `get_setRange`, `get_clearRange`, `get_flipRange`
  - `@[simp]` `toFinset_setRange`, `toFinset_clearRange`, `toFinset_flipRange`
- `resize {n} (bs : FixBS n) (m : Nat) : FixBS m`
  - `@[simp] get_resize : (bs.resize m).get i = if h : i.val < n then bs.get ⟨i.val, h⟩ else false`
- `fixedFirst (n k : Nat) : FixBS n`
  - `@[simp] toFinset_fixedFirst : (fixedFirst n k).toFinset = univ.filter (·.val < k)`

## `Shift` — Shifts & Cyclic Rotations
- `shiftLeft`, `shiftRight` : `{n} → FixBS n → Nat → FixBS n`
  - `@[simp] get_shiftLeft`, `@[simp] get_shiftRight`
- `orShifted {n} (a b : FixBS n) (shift : Nat) : FixBS n` (`@[simp] get_orShifted`)
- `rotateRight {n} (bs : FixBS n) (cut : Nat) : FixBS n` (`@[simp] get_rotateRight`)
- `orModuleShifted`, `diffModuleShifted` : `{n} → FixBS n → FixBS n → Nat → FixBS n`
  - `@[simp] get_orModuleShifted`, `@[simp] get_diffModuleShifted`

## `Card` — Cardinality
- `card {n} (bs : FixBS n) : Nat`
  - `@[simp] card_eq : bs.card = bs.toFinset.card`
- `cardFrom {n} (bs : FixBS n) (fromIdx : Nat) : Nat`
  - `@[simp] cardFrom_eq : bs.cardFrom k = (bs.toFinset.filter (fun x => k ≤ x.val)).card`

## `Scan` — Bit Scanning, Singletons, List Conversion
- `isSingleton {n} (bs : FixBS n) : Bool`
  - `@[simp] isSingleton_iff : bs.isSingleton = true ↔ bs.toFinset.card = 1`
- `singleIntersection {n} (a b : FixBS n) : Bool`
  - `@[simp] singleIntersection_iff : a.singleIntersection b = true ↔ (a ∩ b).card = 1`
- `nextSetBit {n} (bs : FixBS n) (fromIdx : Nat) : Option (Fin n)`
  - `nextSetBit_eq_none`, `nextSetBit_eq_some`
- `firstSetBit {n} (bs : FixBS n) : Option (Fin n)`
  - `firstSetBit_eq_none`, `firstSetBit_eq_some`
- `nextClearBit {n} (bs : FixBS n) (fromIdx : Nat) : Option (Fin n)`
  - `nextClearBit_eq_none`, `nextClearBit_eq_some`
- `previousSetBit {n} (bs : FixBS n) (fromIdx : Nat) : Option (Fin n)`
  - `previousSetBit_eq_none`, `previousSetBit_eq_some`
- `lastSetBit {n} (bs : FixBS n) : Option (Fin n)`
  - `lastSetBit_eq_none`, `lastSetBit_eq_some`
- `length {n} (bs : FixBS n) : Nat`
  - `@[simp] length_eq_zero : bs.length = 0 ↔ bs.toFinset = ∅`
  - `length_le_iff : bs.length ≤ k ↔ ∀ x ∈ bs.toFinset, x.val < k`
  - `lt_length_of_mem : x ∈ bs.toFinset → x.val < bs.length`
- `toList {n} (bs : FixBS n) : List (Fin n)`
  - `@[simp] mem_toList : y ∈ bs.toList ↔ y ∈ bs.toFinset`
  - `toList_pairwise : bs.toList.Pairwise (· < ·)`; `toList_nodup : bs.toList.Nodup`
  - `@[simp] toFinset_toList : bs.toList.toFinset = bs.toFinset`
  - `@[simp] length_toList : bs.toList.length = bs.card`

## `Order` — Subset, Fullness, Lexicographic Order
- `isSubset {n} (a b : FixBS n) : Bool`
  - `@[simp] isSubset_iff : a.isSubset b = true ↔ a.toFinset ⊆ b.toFinset`
- `isFull {n} (bs : FixBS n) (desired : Nat) : Bool`
  - `@[simp] isFull_iff : bs.isFull d = true ↔ d ≤ n ∧ ∀ i : Fin n, i.val < d → i ∈ bs.toFinset`
- `compare {n} (a b : FixBS n) : Ordering`; `instance : Ord (FixBS n)`
  - `compare_swap`, `@[simp] compare_eq_eq : a.compare b = .eq ↔ a = b`
  - `compare_eq_lt`, `compare_eq_gt` (lexicographic: first differing bit `1` < `0`)

## `Choices` — `k`-Element Subset Enumeration
- `@[simp] card_fixedFirst (n k : Nat) : (fixedFirst n k).card = min k n`
- `toNatVal {n} (bs : FixBS n) : Nat`; `toNatVal_lt : bs.toNatVal < 2 ^ n`
- `nextChoice {n} (bs : FixBS n) : Option (FixBS n)`
  - `card_nextChoice`, `toNatVal_nextChoice`
- `choices (n k : Nat) : List (FixBS n)`
  - `card_of_mem_choices : bs ∈ choices n k → bs.card = k`
  - `choices_nodup (n k : Nat) : (choices n k).Nodup`
  - `mem_choices_iff {n k} {bs : FixBS n} : bs ∈ choices n k ↔ bs.card = k`
  - `length_choices (n k : Nat) : (choices n k).length = Nat.choose n k`
-/
