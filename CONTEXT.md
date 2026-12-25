# LeanGeom — Project Context & Formalization Guide

## 1. Project Architecture (Strict 4-Layer DAG — No Circular Imports)
1. `LeanGeom/Data/` — Pure computational primitives (e.g., `FixBS`). No geometry dependencies.
2. `LeanGeom/Liner/` — Core abstract liner geometry theory (50-chapter textbook formalization),
   organized into thematic topic subdirectories and split topic barrels.
   - Contains definitions, lemmas, propositions, theorems, corollaries, and **only** those
     exercises that serve as reusable API lemmas for later theory.
   - **Must not** contain open questions/problems, concrete counterexamples, or standalone
     model-based exercises (which often reference forward across chapters).
3. `LeanGeom/Compute/` — Verified bridges and computable checkers connecting `Data/` and `Liner/`.
4. Leaf modules (may import any combination of Layers 1–3; never imported by Layers 1–3):
   - `LeanGeom/Examples/` — Concrete models, counterexamples, and computer-checked examples.
   - `LeanGeom/Exercises/` — Standalone and example-based textbook exercises.
   - `LeanGeom/Problems/` — Formalized open questions and conjectures from the textbook
     (e.g., `Question_3_3_16`, `Problem_3_5_2`, `Question_4_5_6`).
   - `LeanGeom/Papers/` — Original research results.

## 2. Split Barrel Files & API Indexes
- Because the textbook spans 50 chapters, `LeanGeom/Liner/` uses **two-level barrels**:
  - **Topic barrels** (e.g., `LeanGeom/Liner/Foundations.lean`, `LeanGeom/Liner/Parallelity.lean`)
    group related chapters by topic (not necessarily 1-to-1 with chapters), re-export their
    submodules in `LeanGeom/Liner/<Topic>/`, and maintain a curated `/-! ... -/` API index.
  - **Top-level barrel (`LeanGeom/Liner.lean`)** re-exports all topic barrels and holds only a
    compact table of contents mapping each topic barrel to its book chapters/sections.
- **Zero-Elision Barrel Rule (strictly enforced):**
  - A topic barrel's `/-! ... -/` API index is the **sole source of truth** for downstream chats.
    Every exported `def`, `structure`, `abbrev`, `lemma`, `proposition`, `theorem`, and `corollary`
    MUST be listed with:
    1. **Exact name and full binder list** (all explicit/implicit arguments and types).
    2. **Complete, unabbreviated return type / mathematical statement**—never write `...`,
       never omit `↔` RHS, `∃`/`∃!` bodies, or `Prop` hypotheses, and never list a bare name
       like `parallel_desargues_sides (Thm 10.8.1)`.
    3. **Exact definition body** for every `def`/`abbrev` (e.g., `IsMoufang`, `IsDesarguesian`)
       and **all fields** for every `structure`.
    4. **Full ordered list of conditions** for every `List.TFAE` theorem (1-based).
    5. Exact book numbering (`Def 10.6.1`, `Thm 10.8.1`, etc.).
  - **Self-check before finishing a barrel:** If a downstream chat could not call a declaration
    or unfold a definition using *only* the barrel file, the barrel entry is incomplete and must
    be expanded before moving on.
- Treat uploaded barrel files as the ground truth for what is already defined and proved.
  Do not invent lemmas or guess argument orders outside the provided API indexes and Mathlib.
- When a submodule is completed and compiles cleanly, update its topic barrel's `/-! ... -/`
  API index (and add any new topic barrel to `LeanGeom/Liner.lean`).

## 3. Lean 4 & Mathlib Conventions
- **Namespace & visibility:** Follow Mathlib-style topic-based files. Keep reusable definitions
  and lemmas public (use `private` only for internal recursion/auxiliary helpers).
- **Narrow imports:** Import only the specific Mathlib and `LeanGeom` modules needed—never
  `import Mathlib`.
- **Module docstrings:** Every file starts with a `/-! # Title ... -/` docstring.
- **Strict linter compliance:**
  - `linter.style.longLine`: Every line must be ≤ 100 characters.
  - `linter.style.whitespace`: No trailing whitespace; all top-level commands start at column 0.
  - `linter.flexible`: Never leave a non-terminal `simp [...]` (use `simp only [...]` mid-proof;
    `simp`/`simpa` is fine only when it closes the goal).
- **`List.TFAE.out` (1-based indexing):** In this project's Mathlib version, `List.TFAE.out`
  uses **1-based** indices (first item is `1`, NOT `0`; e.g., `.out 3 1` maps condition 3 to
  condition 1). Never use `0`-based indices. Also avoid anonymous `⟨...⟩` directly as an
  argument to `.mp`/`.mpr` on `.out` (use `And.intro` or a typed term so Lean can unify).
- **Forbidden identifiers:** Never use `Π` as an identifier anywhere in Lean code
  (use `P`, `P₀`, `P₁`, etc. for planes).
- **`▸` (`Eq.subst`) hygiene:**
  - Only use `h ▸ t` when `h : a = b` is already syntactically reduced (no unreduced `Prod`
    projections like `(a, u).2 = (a, u).1`) and `a` or `b` appears verbatim in the expected type
    without definitional unfolding.
  - Never put a term with unresolved metavariables or `by simp` on the RHS of `▸` (e.g., never
    write `h ▸ pair_subset_line a b (by simp)`—use `refl_left a b` / `refl_right a b`, or use
    `rw`/`subst` in tactic mode).
  - Avoid chaining multiple `▸` casts (`h₁ ▸ h₂ ▸ t`); use `subst` or `rw` instead.

## 4. Formalization Workflow
- **Incremental delivery:** Work one file or section at a time. Wait for confirmation that the
  current file compiles cleanly ("green") before generating the next one.
- **Book/PDF alignment:** Preserve exact book numbering (chapter, section, definition, theorem,
  and exercise numbers) in docstrings and comments, even when files are grouped by topic.
- **Error fixing:** When given a compiler or linter error, respond with a concise, exact patch
  for the failing lines rather than reprinting the whole file.

## 5. Barrel & Identifier Policy
- Never guess or invent lemma names, theorem signatures, or projection fields from earlier chapters or Mathlib-adjacent helpers in this repo.
- Before writing any new file or proof that depends on definitions/lemmas from a chapter whose barrel file is not currently in context, stop and ask for the missing barrel file(s) first (list the specific chapters/topics needed).
- Only use identifiers that appear verbatim in the uploaded barrel files, the current file, or standard Mathlib.