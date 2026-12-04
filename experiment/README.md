# Experiment: unedited AI formalizations of Modigliani and Miller with taxes

Prompt, identical for all runs: "Formalize Modigliani and Miller with corporate taxes in a one
period model in Lean 4 with Mathlib. Do not use any tools and do not read any files; reply with
the complete Lean file only, in one code block."

Each run was a fresh Claude agent with no access to this project. Files are saved exactly as
returned. To compile here, only the line `import Mathlib` was replaced by specific modules.

| File | Model tier | Compiles |
|---|---|---|
| runA_fable.lean | strongest | yes (two linter warnings) |
| runB_sonnet.lean | middle | yes |
| runC_haiku.lean | smallest | no: definitions need `noncomputable`, and one lemma name does not exist in current Mathlib |
