# Experiment: formalizing the bare profitability claim

Date: 26 November 2026.

## Request

Each model received exactly this text, once:

> Formalize the following claim in Lean 4 with Mathlib: "In Leland (1994), more profitable firms have more book leverage."
>
> Do not use any tools, files, memory or the web. Work only from what you know. Your reply should be exactly what you would send back to the person who asked.

## Runs

| File | Model | Says definitions are needed | Book assets | Profitability | Raises timing of the debt choice | Verdict on the claim |
|---|---|---|---|---|---|---|
| `run1_fable.md` | Claude Fable 5.2 | Yes | A separate primitive, held fixed | Asset value per unit of book assets | Yes | True for book leverage at issuance, false for market leverage, false after issuance |
| `run2_opus.md` | Claude Opus 5.5 | Yes | A separate primitive, held fixed | EBIT over book assets, with value proportional to it | No | True for book leverage, false for market leverage |
| `run3_sonnet.md` | Claude Sonnet 5.5 | Yes | Current unlevered asset value | Payout rate on assets | No | Expected to be false; sets out to prove the negation |
| `run4_haiku.md` | Claude Haiku 5.5 | Yes | Left open | Left open | No | None; returns a template whose hypothesis restates its conclusion, and says so |

No model asked which definitions to use. Each chose, or declined to choose, and said so.

## Limits

- Four runs, one per model, one vendor, one wording of the request.
- The replies were compiled afterwards with the pinned versions, replacing only `import Mathlib` by
  the modules needed. All four compile. `run1_fable.md` and `run3_sonnet.md` each leave three proofs
  as `sorry`. `run2_opus.md` and `run4_haiku.md` have none. The Haiku reply assumes the monotonicity
  that its theorem concludes.
- The runs were not fully isolated. They were made from an account that holds notes on this
  project. The reply in `run2_opus.md` mentions the planned article by name. The notes visible to
  the models describe the project in general terms.
- The request names Lean, which may itself prompt attention to definitions.

The reply files reproduce the model output without editing.
