# Lean files for "Lean and AI in Finance Research: How, When, and Why"

Murray Z. Frank, Carlson School of Management, University of Minnesota

This folder is a Lean project. It holds the eleven Lean files that the teaching
note uses, in the folder `LeanNote`.

The note itself is `lean_ai_teaching_note.pdf`, in the folder `teaching` of
https://github.com/mzfrank/lean-capital-structure

## Versions

- Lean: `leanprover/lean4:v4.37.0-rc1` (recorded in `lean-toolchain`)
- Mathlib: commit `d549d997ad84c5da4b128789b22de294b9e246ea` (recorded in
  `lakefile.toml` and `lake-manifest.json`)

## Setup

1. Install Lean by following https://lean-lang.org/install
2. Open a terminal in this folder and run

       lake exe cache get
       lake build

   The first command downloads a compiled copy of Mathlib. The second checks
   all eleven files. It prints some warnings, among them the ones that the
   note discusses, and it ends with "Build completed successfully".

3. To check a single file, name it:

       lake env lean LeanNote/Warmup.lean

4. Open this folder in VS Code (the folder itself, not a single file).

## The files

| File | Used in | Content |
|---|---|---|
| `FirstExample.lean` | Section 2 | A complete first example |
| `TeachAI.lean` | Section 7 | The examples from other parts of finance |
| `Warmup.lean` | Appendix A | Five statements to translate |
| `MM.lean` | Appendix C | Modigliani and Miller Proposition I |
| `HomeworkMMTaxes.lean` | Appendix C | A formalization for you to audit |
| `Tradeoff.lean` | Appendix D | The tradeoff theory in three claims |
| `Profit.lean` | Appendix E | Profitability and optimal debt |
| `AuditVersion1.lean` | Appendix F | Audit exercise |
| `AuditVersion2.lean` | Appendix F | Audit exercise |
| `AuditVersion3.lean` | Appendix F | Audit exercise |
| `AuditKey.lean` | Appendix G | Examples that support the solutions |

Each file can also be pasted by itself into the browser editor at
https://live.lean-lang.org
