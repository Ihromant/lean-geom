# LeanGeom — Project Context & Formalization Guide

## 1. Project Architecture (Strict 4-Layer DAG — No Circular Imports)
1. `LeanGeom/Data/` — Pure computational primitives (e.g., `FixBS`). No geometry dependencies.
2. `LeanGeom/Liner/` — Abstract liner geometry theory (50-chapter textbook formalization),
   organized into thematic topic subdirectories and split topic barrels.
3. `LeanGeom/Compute/` — Verified bridges and computable checkers connecting `Data/` and `Liner/`.
4. `LeanGeom/Examples/` & `LeanGeom/Papers/` — Leaf modules for exercises, counterexamples,
   computer-checked examples, and research results.

## 2. Split Barrel Files & API Indexes
- Because the textbook spans 50 chapters, `LeanGeom/Liner/` uses **two-level barrels**:
  - **Topic barrels** (e.g., `LeanGeom/Liner/Foundations.lean`) group related chapters by topic
    (not necessarily 1-to-1 with chapters), re-export their submodules in `LeanGeom/Liner/<Topic>/`,
    and maintain a curated `/-! ... -/` API index with exact signatures, implicit/explicit binders,
    `@[simp]` annotations, and book numbering (`§1.1`, `Theorem 2.3.5`, etc.).
  - **Top-level barrel (`LeanGeom/Liner.lean`)** re-exports all topic barrels and holds only a
    compact table of contents mapping each topic barrel to its book chapters/sections.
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

## 4. Formalization Workflow
- **Incremental delivery:** Work one file or section at a time. Wait for confirmation that the
  current file compiles cleanly ("green") before generating the next one.
- **Book/PDF alignment:** Preserve exact book numbering (chapter, section, definition, theorem,
  and exercise numbers) in docstrings and comments, even when files are grouped by topic.
- **Error fixing:** When given a compiler or linter error, respond with a concise, exact patch
  for the failing lines rather than reprinting the whole file.