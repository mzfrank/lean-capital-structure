# Verifiably Correct Corporate Capital Structure: Learning from Lean

Murray Z. Frank, Carlson School of Management, University of Minnesota (murra280@umn.edu)

Working paper, December 2026. Comments are welcome.

| Document | |
|---|---|
| [Paper (PDF)](paper/verifiable_capital_structure.pdf) | The working paper |
| [Online appendix (PDF)](paper/online_appendix.pdf) | A Lean Reading of Myers and of Fama and French |
| [Lean library](LeanFin/) | 221 theorems, checked by Lean's kernel |
| [Replication instructions](#instructions-to-replicators) | One command, `bash run_all.sh`, reproduces every check |
| [Teaching note](teaching/) | Lean and AI in Finance Research: How, When, and Why, for finance PhD students |

## Abstract

Theory connects assumptions to results. I use the Lean proof assistant to examine whether
classic results in capital structure theory make that connection: Modigliani and Miller, the
static tradeoff theory, Leland (1994), and Hennessy and Whited (2007). No published proof is wrong
per se. Some results are stated with assumptions they do not use. Some familiar claims, including
that more profitable firms should borrow more, are not theorems of the models they are attributed
to. Others rest on unstated assumptions. Formal statements provide discipline that helps prevent
and correct such gaps.

## Quick start

```bash
lake exe cache get   # download compiled Mathlib (a few minutes)
bash run_all.sh      # build, audit and check everything (a few minutes)
```

The last line printed should be `ALL REQUIRED CHECKS PASSED`. The full instructions, including
notes for Windows, follow below.

## Teaching note

The folder [`teaching`](teaching/) holds a note for finance PhD students,
[Lean and AI in Finance Research: How, When, and Why](teaching/lean_ai_teaching_note.pdf).
It explains how to work with an AI and Lean, how to audit what the AI produces, and when the
effort is worth it. The examples come from this paper and from other parts of finance, and an
appendix is a self study course with exercises and solutions.

The note has its own small Lean project of eleven files, which can be
[downloaded as one archive](https://github.com/mzfrank/lean-capital-structure/raw/main/teaching/lean_ai_note_project.zip).
That project is separate from the replication package described below.

---

# Replication package

This README follows the template README of the Social Science Data Editors, version 1.1.

## Overview

The paper proves results in capital structure theory in the Lean 4 proof assistant. They cover
Proposition I of Modigliani and Miller, the static tradeoff theory, the model of Leland (1994)
including every entry of his Table II, and the logical structure of Hennessy and Whited (2007).
This package contains the Lean library of 221 theorems, numerical scripts that check the Leland
results independently, and the archived material from two small experiments with AI models. One
script, `run_all.sh`, runs everything. With compiled Mathlib downloaded, the run takes a few
minutes on a laptop. The package uses no data.

## Data Availability and Provenance Statements

This paper does not involve analysis of external data. No data set is used, collected or
generated. The only archived inputs are the texts of the requests sent to AI models and the
replies those models returned, described under "AI experiments" below.

### Statement about Rights

- [x] I certify that the author of the manuscript has legitimate access to and permission to use
  the material in this package.
- [x] I certify that the author of the manuscript has documented permission to redistribute and
  publish the material contained within this replication package.

### Summary of Availability

- [x] All material is publicly available in this package.
- [ ] Some data cannot be made publicly available.
- [ ] No data can be made publicly available.

### License

The code and the archived replies are released under the MIT license. See `LICENSE`.

## Dataset list

There are no data files. The archived text files are listed here for completeness.

| File | Source | Notes | Provided |
|---|---|---|---|
| `experiment/runA_fable.lean`, `runB_sonnet.lean`, `runC_haiku.lean` | Replies from three Claude models | Unedited. Request text in `experiment/README.md` | Yes |
| `experiment_profitability/run1_fable.md` to `run4_haiku.md` | Replies from four Claude models | Unedited. Request text in `experiment_profitability/README.md` | Yes |

## Computational requirements

### Software Requirements

- Lean 4, version `leanprover/lean4:v4.37.0-rc1`. The version is fixed in `lean-toolchain`. The
  installer `elan` reads that file and installs this version automatically.
- Mathlib, commit `d549d997ad84c5da4b128789b22de294b9e246ea`, dated 24 November 2026. The commit
  is fixed in `lakefile.toml` and `lake-manifest.json`, together with the commits of the packages
  that Mathlib depends on.
- Python 3.12 or later with `numpy` 2.5.3. The versions are fixed in `pyproject.toml` and
  `uv.lock`. The scripts were run with Python 3.13.18.
- A `bash` shell. The package was run on Linux. Lean and Python are also available for macOS and
  Windows, where `run_all.sh` needs a `bash` shell such as the one that comes with Git.
- On Windows, different terminals see different programs. Git Bash usually finds a `uv` or a
  Python installed for Windows, while the MSYS2 terminals (UCRT64, MINGW64) may not. Windows can
  also supply a `python3` that only prints "Python was not found". Step 3 of `run_all.sh`
  therefore tests each candidate and prints the Python it uses. If it reports that no usable
  Python was found, run `command -v uv` and `python -c "import numpy"` in the same terminal, or
  rerun the script from Git Bash.

No other software is needed. The Lean files use no packages beyond Mathlib.

### Controlled Randomness

No program in this package uses random numbers. The numerical checks evaluate closed forms on
fixed grids.

### Memory, Runtime, Storage Requirements

The run reported in `expected_output/` used a Linux machine with 2 cores and 8 GB of memory.

| Step | Time |
|---|---|
| Download of compiled Mathlib (`lake exe cache get`) | A few minutes, depending on the connection. Not timed here |
| `run_all.sh`, with compiled Mathlib in place and the library built from source | Under four minutes |

The script was run on one Linux machine and three Windows 11 machines. The time
for `run_all.sh` ranged from 46 seconds to 3 minutes 42 seconds. On Windows, `time` reports
near zero user and system time, because it does not count the time spent in Lean and Python.
Only the real time is meaningful there.

Storage: about 3 GB for Mathlib and its compiled files. The package itself is under 1 MB.

If compiled Mathlib is not downloaded, `lake build` compiles Mathlib from source. That takes
several hours and is not needed. It has not been timed.

## Description of programs/code

| Path | Contents |
|---|---|
| `run_all.sh` | Runs every step below and writes logs to `output/` |
| `LeanFin.lean`, `LeanFin/` | The Lean library. Every result that the paper reports as proved in Lean is a theorem here. The files are listed below |
| `checks/AxiomAudit.lean` | Lists every theorem in the library with the axioms it depends on, and fails if any theorem depends on more than Lean's three standard axioms |
| `checks/mathlib_modules.txt` | The Mathlib modules that replace `import Mathlib` when the archived AI replies are compiled |
| `numerical/leland.py` | Leland's closed forms, equations (5) and (19) to (25) |
| `numerical/sweep.py` | Independent strict sign tests for Table II on a grid of 31,680 parameter points, with exact tests of the three zero cases |
| `numerical/ushape.py` | The U shape of the optimal coupon in volatility, over a wide range |
| `numerical/leverage_proof_check.py` | Numerical checks of the steps in the proof that optimal leverage rises with X |
| `numerical/market_ratio_fixed_coupon.py` | Market value of debt over firm value at a fixed coupon, on a grid |
| `illustrations/` | The three versions of the tradeoff result in Section 4 of the paper. All compile. Only the second is correct |
| `experiment/` | Request and replies for the experiment in Section 3 |
| `experiment_profitability/` | Request and replies for the experiment in Section 7 |
| `expected_output/` | Logs from the author's run of `run_all.sh` |

The files in `illustrations/`, `experiment/` and `experiment_profitability/` are not part of the
library. They are compiled separately by steps 4 and 5 of `run_all.sh`.

### The Lean files

| File | Contents |
|---|---|
| `MM.lean` | Modigliani and Miller, Proposition I, and the sign of equity value |
| `Tradeoff.lean` | Static tradeoff theory: existence, uniqueness and the tax comparative static |
| `Profit.lean` | Profitability in the static tradeoff model |
| `Topkis.lean` | Monotone comparative statics, and the tradeoff results as instances |
| `Leland.lean` | Leland (1994): value functions, default boundary, optimal coupon, debt capacity, and the first comparative statics |
| `LelandTopkis.lean` | Leland's optimal coupon as an instance of monotone comparative statics |
| `LelandODE.lean` | Leland's value functions solve his valuation equation and meet its boundary conditions |
| `LelandUnique.lean` | They are the only solutions |
| `LelandStopping.lean` | Equity value meets the conditions of the verification argument for optimal default |
| `LelandLeverage.lean` | Optimal leverage falls with asset risk and rises with the riskless rate |
| `LelandDebtSigns.lean` | Optimal debt in asset risk and the riskless rate |
| `LelandSpread.lean` | The yield spread and the riskless rate, with the boundary case. Appendix C of the paper explains this file line by line |
| `LelandForms.lean` | Closed forms at the optimum and the comparisons used for the rest of Table II |
| `LelandTableII.lean` | The remaining sign entries of Table II |
| `LelandCouponRisk.lean` | The U shape of the optimal coupon in asset risk |
| `LelandBook.lean` | Book leverage, market leverage and asset value |
| `BookAccounting.lean` | The accounting identity for book leverage and net income |
| `HWStructure.lean` | The logical structure of Hennessy and Whited (2007) |
| `LelandImports.lean` | The Mathlib modules that the Leland files import |

## Instructions to Replicators

1. Install Lean through `elan`, following https://lean-lang.org/install. Install `uv`
   (https://docs.astral.sh/uv/), or have Python 3.12 or later with `numpy` available as
   `python3`, `python` or, on Windows, `py`.
2. Open a terminal in the root directory of this package. All commands are run from there. The
   programs use relative paths only.
3. Run `lake exe cache get` to download compiled Mathlib.
4. Run `bash run_all.sh`.
5. Compare the lines printed to the terminal, and the logs in `output/`, with
   `expected_output/` and with the table below.
   Some differences between machines are expected and do not affect the results. In the build
   log, the job counters, the order of the jobs and the build times differ, and Lean may write
   "Replayed" in place of "Built" for files it has already compiled. Messages from `uv` about the
   Python environment can differ. On Windows, some logs differ from `expected_output/` only in
   their line endings. The results do not differ.

The script prints `ALL REQUIRED CHECKS PASSED` when the library builds with no error and no
unfinished proof, the axiom audit passes, and no numerical sign test fails.

### What a successful run means

A build with no errors means that Lean's kernel has accepted every proof. During the build Lean prints one
warning for each Mathlib import, about its newer module system. These are harmless, and
`run_all.sh` leaves them out of the log. A file can compile
while a proof is left unfinished, with a warning. Step 2 excludes that case. It lists the axioms
behind each of the 221 theorems in the library and passes only if each depends on nothing beyond
`propext`, `Classical.choice` and `Quot.sound`. An unfinished proof would show `sorryAx`.

The numerical checks are not proofs. They test signs on a grid.

## List of tables and programs

The paper has no figures. Section, proposition and table numbers refer to the manuscript.

| Result in the paper | Program | Theorems or output |
|---|---|---|
| Proposition 1 | `LeanFin/MM.lean` | `mm_prop_one` |
| Propositions 2 to 4 | `LeanFin/Tradeoff.lean` | `exists_optimal`, `optimal_unique`, `optimal_increasing_in_tax` |
| Propositions 5 and 6 | `LeanFin/Profit.lean` | `optimal_indep_of_unlevered_value`, `optimal_increasing_in_profit`, `optimal_decreasing_in_profit`, `leverage_ratio_decreasing_in_unlevered_value` |
| Proposition 7 | `LeanFin/Topkis.lean` | `argmax_mono`, `argmax_anti`, `topkis`, `argmax_mono_on`, `argmax_anti_on` |
| Proposition 8, parts (i) to (iii) | `LeanFin/LelandODE.lean`, `LeanFin/Leland.lean` | `debt_solves_ode`, `equity_solves_ode`, `firmValue_solves_ode`, `debt_at_default`, `equity_at_default`, `debt_tendsto`, `firmValue_sub_tendsto`, `equity_sub_tendsto`, `equity_smooth_pasting` |
| Proposition 8, part (iv), uniqueness | `LeanFin/LelandUnique.lean` | `ode_general_solution`, `gen_unique`, `debt_unique`, `equity_unique`, `firmValue_unique` |
| Proposition 9, parts (i) to (iii) | `LeanFin/Leland.lean` | `equity_nonneg`, `equity_le_at_VBstar`, `VBstar_proportional`, `VBstar_decreasing_in_tau`, `VBstar_decreasing_in_r`, `VBstar_decreasing_in_risk` |
| Proposition 9, part (iv), conditions for optimal default | `LeanFin/LelandStopping.lean` | `equity_verification_conditions` and the six theorems it collects |
| Proposition 10 | `LeanFin/Leland.lean` | `firmValue_at_VBstar`, `debt_at_VBstar`, `optimal_coupon`, `optimal_coupon_attained`, `debt_capacity`, `debt_capacity_attained`, `optimal_coupon_below_capacity`, `VBopt_lt_V` |
| Proposition 11 | `LeanFin/Leland.lean` | `depends_only_on_X` |
| Proposition 12 | `LeanFin/LelandLeverage.lean` | `Lform_strictMonoOn`, `Lopt_decreasing_in_risk`, `Lopt_increasing_in_rate` |
| Proposition 13 | `LeanFin/HWStructure.lean` | `value_exists_unique`, `value_by_iteration`, `no_equilibrium`, `exists_equilibrium_of_monotone` |
| Proposition 14 | `LeanFin/LelandBook.lean` | `Dopt_proportional`, `Dopt_one_pos`, `book_leverage_eq`, `book_leverage_lt_iff`, `market_leverage_indep_of_value`, `equity_strictMonoOn`, `market_leverage_decreasing_predetermined` |
| Proposition 15 | `LeanFin/BookAccounting.lean` | `book_leverage_decreasing_in_income` |
| Appendix C, the file explained line by line | `LeanFin/LelandSpread.lean` | The whole file |
| Online appendix, Proposition A1 | `LeanFin/Profit.lean` | The theorems for Propositions 5 and 6 |
| Online appendix, Proposition A2 | `LeanFin/LelandBook.lean` | The theorems for Proposition 14 |
| Online appendix, Proposition A3 | `LeanFin/BookAccounting.lean` | `book_leverage_decreasing_in_income` |
| Lemma 1 | `LeanFin/Leland.lean` | `key_one`, `key_two`, `key_three` |
| Coupon in the bankruptcy cost and the tax rate, by monotone comparative statics | `LeanFin/LelandTopkis.lean` | `coupon_decreasing_in_alpha`, `coupon_increasing_in_tau` |
| Table 3, coupon row | `LeanFin/LelandCouponRisk.lean`, `LelandTableII.lean`, `Leland.lean` | `Copt_U_shape`, `Copt_increasing_in_rate`, `optimal_coupon_decreasing_in_alpha`, `optimal_coupon_increasing_in_tau` |
| Table 3, debt row | `LeanFin/LelandDebtSigns.lean`, `LelandTableII.lean` | `Dopt_decreasing_in_risk`, `Dopt_increasing_in_rate`, `Dopt_decreasing_in_alpha`, `Dopt_increasing_in_tau` |
| Table 3, leverage row | `LeanFin/LelandLeverage.lean`, `LelandTableII.lean` | `Lopt_decreasing_in_risk`, `Lopt_increasing_in_rate`, `Lopt_decreasing_in_alpha`, `Lopt_increasing_in_tau` |
| Table 3, yield row | `LeanFin/LelandTableII.lean` | `yieldOpt_increasing_in_risk`, `yieldOpt_increasing_in_rate`, `yieldOpt_decreasing_in_alpha`, `yieldOpt_increasing_in_tau` |
| Table 3, yield spread row | `LeanFin/LelandTableII.lean`, `LelandSpread.lean` | `spreadOpt_increasing_in_risk`, `spreadOpt_decreasing_in_rate`, `spreadOpt_decreasing_in_alpha`, `spreadOpt_increasing_in_tau` |
| Table 3, firm value row | `LeanFin/Leland.lean` | `vopt_decreasing_in_risk`, `vopt_increasing_in_r`, `vopt_decreasing_in_alpha`, `vopt_increasing_in_tau` |
| Table 3, equity row | `LeanFin/LelandTableII.lean` | `Eopt_increasing_in_risk`, `Eopt_decreasing_in_rate`, `Eopt_increasing_in_alpha`, `Eopt_decreasing_in_tau` |
| Table 3, default boundary row | `LeanFin/Leland.lean` | `VBopt_decreasing_in_risk`, `VBopt_increasing_in_r`, `VBopt_decreasing_in_alpha`, `VBopt_increasing_in_tau` |
| Section 5.3, the two facts about φ | `LeanFin/LelandForms.lean` | `phi_ratio`, `phi_mul_lt` |
| Table 3, notes on the zero cases | `LeanFin/Leland.lean`, `LelandSpread.lean` | `VBopt_tau_free_when_no_bankruptcy_cost`, `Eopt_tau_free_when_no_bankruptcy_cost`, `spreadOpt_alpha_one` |
| Table 3, independent numerical check of all 31 single sign entries and the three zero cases | `numerical/sweep.py` | `output/03_sweep.log`: 973,440 strict sign tests and 8,640 equality tests, no failures |
| Section 5.3, the U shape of the coupon | `numerical/sweep.py`, `numerical/ushape.py` | `output/03_sweep.log`: not U shaped at 342 of 1,980 points on the narrow range. `output/03_ushape.log`: one turning point at all 1,980 points on the wide range, between 7 and 723 percent volatility |
| Section 5.3, checks of the leverage proof | `numerical/leverage_proof_check.py` | `output/03_leverage_proof_check.log` |
| Online appendix, market ratio at a fixed coupon | `numerical/market_ratio_fixed_coupon.py` | `output/03_market_ratio_fixed_coupon.log`: 625 cases, no violations |
| Section 4, three versions of the tradeoff result | `illustrations/` | Step 4: all three compile |
| Section 3, first AI experiment | `experiment/` | Step 4: `runA_fable.lean` and `runB_sonnet.lean` compile, `runC_haiku.lean` does not |
| Table 5, second AI experiment | `experiment_profitability/` | Step 5: all four replies compile. Proofs left open: 3, 0, 3, 0 |
| Tables 1, 2, 4, 6 and 7 | None | Summaries in words. No computation |

## AI experiments

The two experiments cannot be reproduced by running code. Each reply is the output of one run of
one model on one date. Models change and are retired, and a new run would return different text.
The package therefore archives the exact request and the unedited replies. Steps 4 and 5 of
`run_all.sh` reproduce only what the paper reports about compiling those replies. The limits of
the experiments are stated in the paper and in the two README files in those directories.

## What is not verified

The paper states these limits in full. Everything specific to Leland's model is verified: his
value functions are the only solutions of his valuation equation under its boundary conditions,
his equity value satisfies the conditions of the verification argument for optimal default, and
all thirty two entries of his Table II are proved. Two general theorems of stochastic calculus
are not formalized: the step from the asset process to the valuation equation, and the
verification theorem that turns those conditions into optimality among all default times. For
Hennessy and Whited only the logical structure is formalized, not the model.

## How to audit a theorem

Examine the statement before the proof. Check the definitions it uses, check each hypothesis
against the paper, and check that the conclusion is the claim in the paper. Section 2 of the
paper gives the procedure.

## References

Leland, H. E. (1994). Corporate debt value, bond covenants, and optimal capital structure.
*Journal of Finance* 49(4), 1213 to 1252.

The mathlib Community (2020). The Lean mathematical library. In *Proceedings of the 9th ACM
SIGPLAN International Conference on Certified Programs and Proofs*, 367 to 381.

de Moura, L., and Ullrich, S. (2021). The Lean 4 theorem prover and programming language. In
*Automated Deduction, CADE 28*, 625 to 635.

## Acknowledgements

Generative AI assistants (Claude Fable 5.2 and ChatGPT 6.2 Astra) were used to generate Lean
code and to search for and help fix errors, as the paper's first footnote states. The structure
of this README follows the template of the Social Science Data Editors.
