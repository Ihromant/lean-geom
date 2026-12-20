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
- **Full-statement barrel rule (no bare signatures):**
  - Every entry in a topic barrel's `/-! ... -/` API index MUST include:
    1. Exact declaration name, explicit/implicit binders, and argument types where non-obvious.
    2. **Complete return type / mathematical statement** (full `↔` RHS, `∃` / `∃!` body,
       exact definition body for `def`, and `@[simp]` annotations if any).
    3. **Full ordered list of conditions for every `List.TFAE` theorem** (so callers know exact
       1-based indices for `.out i j` without guessing).
    4. Exact book numbering (`Def 6.1.1`, `Thm 6.5.1`, etc.).
  - Never abbreviate a theorem to just its name and parameter list.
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