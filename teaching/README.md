# Teaching note: Lean and AI in Finance Research

Murray Z. Frank, Carlson School of Management, University of Minnesota

A teaching note for finance PhD students on how, when, and why to use Lean
together with an AI. It draws on the paper in this repository and adds
examples from other parts of finance.

| | |
|---|---|
| **The note (PDF)** | [lean_ai_teaching_note.pdf](lean_ai_teaching_note.pdf) |
| **The Lean files, to download** | [lean_ai_note_project.zip](https://github.com/mzfrank/lean-capital-structure/raw/main/teaching/lean_ai_note_project.zip) |
| **The Lean files, to browse** | [lean_ai_note_project/LeanNote](lean_ai_note_project/LeanNote) |
| **LaTeX source of the note** | [lean_ai_teaching_note.tex](lean_ai_teaching_note.tex) |

The Lean files form a project of their own, separate from the replication
package in the rest of this repository. To use it, unpack the archive, open a
terminal in the folder, and run

    lake exe cache get
    lake build

The file `README.md` inside the project gives the versions of Lean and
Mathlib and lists the eleven files.

The note compiles with pdfLaTeX.
