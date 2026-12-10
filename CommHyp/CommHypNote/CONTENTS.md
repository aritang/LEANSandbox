# CommHypNote — contents and file map

**Queue competition** has its own note, `QueueCompetition/QueueCompetitionNote/` (Lean library
`QueueCompetition/QueueCompetitionLean/`), with its own `CONTENTS.md`. Both notes use the shared
`NoteTools/preamble.tex` and `NoteTools/sync_lean.py` (for the queue note, run with
`--note QueueCompetition/QueueCompetitionNote`).

**Rule.** Every note file mirrors one Lean file:
`CommHyp/CommHypNote/X/Y.tex` ↔ `CommHyp/CommHypLean/X/Y.lean`, with the same folders and file names.
Important definitions and theorems correspond one-to-one with Lean declarations. Each
formalized entry is followed by `\leanref{name}{file}` and a `leancode` block. A definition's
block shows the full definition; a theorem's block shows the statement, with the proof omitted.

**In the PDF.** The contents and the file map each start on their own page. The file map is
the tree of the Lean files covered by the note, with each file's note section and formalized
count. It is generated, so it never drifts. This file (CONTENTS.md) also lists the planned
files.

**Flags.** A reference to a declaration that does not exist is shown as a red box ("RED FLAG");
a quoted declaration whose proof contains `sorry` as an orange box ("ORANGE FLAG"). All flags
are listed under "Flags" after the file map in the PDF, and printed when the sync runs.
A declaration the user has approved carries the Lean comment `-- APPROVED (user, YYYY-MM-DD)`
above its docstring and is shown as a green box; red and orange take precedence over green.
Mathlib quotes and unmarked declarations stay grey.
The file map's "Formalized" column counts entries with at least one Lean reference that
resolves to a declaration without `sorry`.

**Keeping it in sync.**
- Run `python3 NoteTools/sync_lean.py` after any Lean change or any new note file. It
  copies every `leancode` block from the Lean source, regenerates the file map, and it lists Lean declarations that are neither in the
  note nor in "Not in the note" below.
- `--check` only reports. It exits with status 1 if anything is out of date.
- Build the PDF with `cd CommHyp/CommHypNote && latexmk`. This first runs `NoteTools/sync_lean.py` (set in
  `latexmkrc`), then LuaLaTeX, and writes `out/main.pdf`.

**Two columns (Part I only, for now).** Part I has two columns (package `paracol`); Parts II and
III are single column (`\singlecolumn{file}` in `main.tex`) until their countable side is
started. `Countable/InformationDesign/Problem.tex` is written but not shown. The left column is finite
(`FinDist`, `CommHyp/CommHypLean/`); the right column is countable (Mathlib's `PMF` used directly,
`CommHyp/CommHypLean/Countable/`), with each entry level with its finite counterpart. Real-valued state
spaces (ℝ, [0,1], ℝⁿ; Mathlib's `ProbabilityMeasure` and `Kernel`) are not in the note.
- `main.tex`: `\sidebyside{FinDist}{Countable/Distribution}` sets the two files side by side;
  `\sidebyside{Game}{}` leaves the right column empty.
- `Countable/X.tex` consists only of `\begin{counterpart}{key} ... \end{counterpart}` blocks,
  headed by `\colhead{title}` instead of `\section`; `\colhead` adds a line
  "Countable: title" under the section in the PDF contents. The finite file puts `\pair{key}` after an
  entry; the block with that key is set level with that entry. Keys are the finite labels
  without their prefix `def:`/`thm:`/`prop:`/... (e.g. `FinDist-bind`), plus `<File>-head` (beside the intro) and `<File>-end`
  (after the last entry, for countable-only entries).
- Right-column entries may quote Mathlib's own declarations:
  `\leanref{PMF}{.lake/packages/mathlib/Mathlib/...}`.

**Status legend.** ✅ written and formalized · 📝 written, not yet formalized · ✅📝 partly formalized · ⏳ planned (no file yet)

## Tree

```
CommHyp/CommHypNote/
├── CONTENTS.md                  this file
├── main.tex                     title, contents, \input of every written file
├── preamble.tex                 environments, macros, leancode blocks
├── latexmkrc                    LuaLaTeX, out/, builds main.tex
├── NoteTools/sync_lean.py           copies Lean statements into the note, writes the file map,
│                                reports gaps
├── generated/filemap.tex        file map shown after the contents (GENERATED, do not edit)
├── transcript/lecture1–9.tex    raw transcription of Kamenica's Lectures 1–9 (source archive,
│                                not in the PDF; entries are copied from here verbatim;
│                                local only, not in the repository)
│
│   Left column: finite (FinDist) · right column: countable (PMF), entry by entry
│
│   Part I — Mathematical preliminaries
├── FinDist.tex              ✅  ↔ CommHyp/CommHypLean/FinDist.lean      finite distributions
├── Order/
│   ├── Poset.tex            ⏳  L1    relations, preorder, poset, chain
│   ├── Lattice.tex          ⏳  L2–3  sup/inf, lattices
│   └── Partition.tex        ⏳  L3    partitions, refinement order
├── Distribution/
│   └── StochasticOrder.tex  ⏳  L1    FOSD, SOSD, MPS
├── Convex/
│   └── Envelope.tex         ⏳  L5    concave/quasi-concave envelopes
│
│   Part II — Games and the revelation principle
├── Game.tex                 ✅  ↔ CommHyp/CommHypLean/Game.lean         Bayesian games, devices, comm. equilibrium
├── Revelation.tex           ✅  ↔ CommHyp/CommHypLean/Revelation.lean   revelation principle
│
│   Part III — Information design
├── InformationDesign/
│   └── Problem.tex          ✅📝 L5–7  the problem; formulation A (decision rules, obedience,
│                                      revelation principle, LP) and B (splitting, v̂,
│                                      concavification); the link; tie-breaking and robustness
├── Decision/
│   └── Problem.tex          📝  L1    decision problem, value function
├── Information/
│   ├── Experiment.tex       📝  L2,6  experiment, posteriors, Bayes plausibility, splitting
│   ├── Blackwell.tex        ⏳  L2    value of information, ≥_B, garbling, Blackwell 1951
│   ├── Signal.tex           ⏳  L8    signals as partitions, refinement ⇒ Blackwell
│   └── Complements.tex      ⏳  L9    substitutes and complements
├── Knowledge/
│   └── CommonKnowledge.tex  ⏳  L3–4  common knowledge, Aumann, Geanakoplos–Polemarchakis
├── Communication/
│   ├── Game.tex             📝  L4    communication game, strategies, equilibrium
│   ├── CheapTalk.tex        ⏳  L4–5  babbling, uniform–quadratic, comparative cheap talk
│   ├── TransparentMotives.tex ⏳ L5   Lipnowski–Ravid
│   └── Verifiable.tex       ⏳  L5    Milgrom unraveling
├── Persuasion/
│   ├── Basic.tex            📝  L5–6  BP game, R-BR/S-BR, Sender's problem, v̂
│   ├── Concavification.tex  ⏳  L6    reformulation, v* = conc v̂(μ₀)
│   ├── PrivateInfo.tex      ⏳  L6    Receiver privately informed
│   ├── NonCommonPriors.tex  ⏳  L6    (its last claim is false as stated; see transcript NOTE)
│   ├── Costly.tex           ⏳  L7    posterior-separable costs
│   ├── Disclosure.tex       ⏳  L7    endogenous disclosure
│   ├── PriceDiscrimination.tex ⏳ L8  BBM triangle
│   ├── Robust.tex           📝  L8    robust prediction; planned: the "ball" result
│   └── Competition.tex      ⏳  L9    pointer to slides
├── RationalInattention/
│   └── CaplinDean.tex       ⏳  L7    datasets, NIAS, NIAC, representation theorem
│
│   Right-column files (countable)
└── Countable/
    ├── Distribution.tex     ✅        right of FinDist.tex: PMF (Mathlib); bridge FinDist ↔ PMF,
    │                                  PMF.E, bounded payoffs, expectation agrees
    └── InformationDesign/
        └── Problem.tex      📝        right of InformationDesign/Problem.tex: what changes on a
                                       countable state set (written, not shown: Part III is
                                       single column for now)
```

## Entries of the written files

Labels are `def:` / `thm:` / `prop:` / `lem:` / `rem:` plus the file or lecture and a slug. In the Lean
column, "—" means not yet formalized.

### Part I — Mathematical preliminaries, and Part II — Games and the revelation principle

| File | Label | Entry | Lean declaration |
|---|---|---|---|
| FinDist | `def:FinDist` | Finite distribution | `FinDist` |
| FinDist | `def:FinDist-pure` | Point mass | `FinDist.pure` |
| FinDist | `def:FinDist-bind` | Mixture (`>>=`, `⊚`) | `FinDist.bind` |
| FinDist | `def:FinDist-map` | Pushforward (`<$>`) | `FinDist.map` |
| FinDist | `def:FinDist-E` | Expectation (`𝔼[g ; μ]`) | `FinDist.E` |
| FinDist | `def:FinDist-pi` | Product of a family (`⨂`) | `FinDist.pi` |
| FinDist | `def:FinDist-prod` | Product of two (`⊗`) | `FinDist.prod` |
| Game | `def:Game-BayesGame` | Bayesian game | `BayesGame` |
| Game | `def:Game-Device` | Communication device | `Device` |
| Game | `def:Game-ReportRule` | Report rule | `ReportRule` |
| Game | `def:Game-ActionRule` | Action rule | `ActionRule` |
| Game | `def:Game-PureStrat` | Pure strategy | `PureStrat` |
| Game | `def:Game-MixStrategyProfile` | Mixed strategy profile | `MixStrategyProfile` |
| Game | `def:Game-play` | Play | `play` |
| Game | `def:Game-outcome` | Outcome | `outcome` |
| Game | `def:Game-payoff` | Payoff | `payoff` |
| Game | `def:Game-IsCommunicationEq` | Communication equilibrium | `IsCommunicationEq` |
| Game | `def:Game-IsCommunicationEqOutcome` | Comm.-equilibrium outcome | `IsCommunicationEqOutcome` |
| Game | `def:Game-DirectDevice` | Direct device | `DirectDevice` |
| Game | `def:Game-truthful` | Truthful strategy | `truthful` |
| Game | `def:Game-truthfulProfile` | Truthful profile | `truthfulProfile` |
| Revelation | `def:Revelation-canonical` | Canonical device | `canonical` |
| Revelation | `lem:Revelation-truthful` | Truthful outcome equivalence | `canonical_truthful_outcome_equivalence` |
| Revelation | `def:Revelation-deviate` | Mimicking strategy | `deviate` |
| Revelation | `def:Revelation-deviateMixed` | Mixed mimicking strategy | `deviateMixed` |
| Revelation | `lem:Revelation-deviation` | Deviation outcome equivalence | `canonical_deviation_outcome_equivalence` |
| Revelation | `thm:Revelation-canonical` | Revelation principle, canonical form | `revelation_principle_canonical` |
| Revelation | `thm:Revelation-existence` | Revelation principle, existence form | `revelation_principle` |
| Revelation | `thm:Revelation-iff` | Revelation principle | `revelation_principle_iff` |

### Part III — Information design

| File | Label | Entry | Lean declaration |
|---|---|---|---|
| InformationDesign/Problem | `def:InformationDesign-problem` | Information design problem | `InfoDesignProblem` (unapproved) |
| InformationDesign/Problem | `def:InformationDesign-structure` | Information structure | `InfoStructure` (unapproved) |
| InformationDesign/Problem | `def:InformationDesign-game` | Induced game, payoffs U_i and V | `InfoStrategy`, `actionLaw`, `InfoDesignProblem.playerPayoff`, `.designerPayoff` (unapproved) |
| InformationDesign/Problem | `def:InformationDesign-BNE` | Bayes–Nash equilibrium | `InfoDesignProblem.IsBayesNash` (unapproved) |
| InformationDesign/Problem | `def:InformationDesign-value` | Designer's problem | `InfoDesignProblem.designerValue` (unapproved) |
| InformationDesign/Problem | `def:InformationDesign-decision-rule` | Decision rule | — |
| InformationDesign/Problem | `def:InformationDesign-obedience` | Obedience | — |
| InformationDesign/Problem | `thm:InformationDesign-revelation` | Revelation principle (Bergemann–Morris) | — |
| InformationDesign/Problem | `prop:InformationDesign-LP` | The designer's problem is a linear program | — |
| InformationDesign/Problem | `def:InformationDesign-splitting` | Splitting (Bayes plausible) | — |
| InformationDesign/Problem | `def:InformationDesign-vhat` | Receiver's choice, sender's value v̂ | — |
| InformationDesign/Problem | `thm:InformationDesign-concavification` | Concavification (Kamenica–Gentzkow) | — |
| InformationDesign/Problem | `prop:InformationDesign-obedience-posterior` | Obedience = optimality at posteriors | — |
| InformationDesign/Problem | `rem:InformationDesign-robust` | Tie-breaking and robustness | — |
| Countable/InformationDesign/Problem | `rem:Countable-InformationDesign-changes`, `-obedience`, `-revelation`, `-LP`, `-concavification` | What changes on a countable set | — |
| Decision/Problem | `def:L1-decision-problem` | Decision problem | — |
| Decision/Problem | `def:L1-value-function` | Value function | — |
| Information/Experiment | `def:L2-experiment` | Experiment | `Experiment` (unapproved) |
| Information/Experiment | `def:L2-posterior-distribution` | Posterior, distribution of posteriors | — |
| Information/Experiment | `rem:L6-posteriors-average-to-prior` | Posteriors average to the prior | — |
| Information/Experiment | `def:L6-bayes-plausible` | Bayes plausibility | — |
| Information/Experiment | `thm:L6-splitting` | Splitting | — |
| Communication/Game | `def:L4-communication-game` | Communication game | — |
| Communication/Game | `def:L4-strategies-beliefs` | Strategies and beliefs | — |
| Communication/Game | `def:L4-equilibrium` | Equilibrium | — |
| Persuasion/Basic | `def:L5-bayesian-persuasion` | Bayesian persuasion game | — |
| Persuasion/Basic | `def:L5-normal-form-payoffs` | Normal-form payoffs U, V | — |
| Persuasion/Basic | `def:L5-r-br-s-br` | R-BR and S-BR | — |
| Persuasion/Basic | `rem:L5-normal-form-characterization` | Cheap talk vs. BP in normal form | — |
| Persuasion/Basic | `rem:L5-bp-weakly-better` | Sender does weakly better in BP | — |
| Persuasion/Basic | `def:L6-sender-problem` | Sender's problem | — |
| Persuasion/Basic | `def:L6-value-function` | Sender's value function v̂ | — |
| Persuasion/Robust | `rem:L8-robust-prediction-bp` | Robust prediction in BP | — |

### Right column (countable), Part I — Mathematical preliminaries

"Mathlib:" in the Lean column means the entry quotes Mathlib's own declaration.

| File | Label | Entry | Lean declaration |
|---|---|---|---|
| Countable/Distribution | `def:Countable-PMF` | Probability mass function | Mathlib: `PMF` |
| Countable/Distribution | `def:Countable-PMF-pure` | Point mass | Mathlib: `PMF.pure` |
| Countable/Distribution | `def:Countable-PMF-bind` | Mixture | Mathlib: `PMF.bind` |
| Countable/Distribution | `def:Countable-PMF-map` | Pushforward | Mathlib: `PMF.map` |
| Countable/Distribution | `def:Countable-PMF-ofFintype` | PMF on a finite set | Mathlib: `PMF.ofFintype` |
| Countable/Distribution | `def:Countable-toPMF` | FinDist → PMF | `FinDist.toPMF` |
| Countable/Distribution | `def:Countable-ofPMF` | PMF → FinDist | `FinDist.ofPMF` |
| Countable/Distribution | `prop:Countable-equivPMF` | FinDist and PMF agree (inverse maps) | `FinDist.ofPMF_toPMF`, `FinDist.toPMF_ofPMF` |
| Countable/Distribution | `prop:Countable-toPMF-pure` | Point masses agree | `FinDist.toPMF_pure` |
| Countable/Distribution | `prop:Countable-toPMF-bind` | Mixtures agree | `FinDist.toPMF_bind` |
| Countable/Distribution | `prop:Countable-toPMF-map` | Pushforwards agree | `FinDist.toPMF_map` |
| Countable/Distribution | `def:Countable-PMF-E` | Expectation | `PMF.E` |
| Countable/Distribution | `rem:Countable-E-convergence` | Convergence of expectations (bounded payoffs) | — |
| Countable/Distribution | `def:Countable-IsBoundedPayoff` | Bounded payoff | `IsBoundedPayoff` |
| Countable/Distribution | `prop:Countable-summable-E` | Bounded payoffs have convergent expectations | `PMF.summable_E` |
| Countable/Distribution | `prop:Countable-E` | Expectation agrees | `FinDist.E_toPMF` |

Remarks and examples are left out unless they state something needed. The remarks kept
above each carry a `% Kept ...` comment that gives the reason.

## Parked until Part III

Removed from `Countable/Distribution.tex` at the user's request on 2026-12-07; to be re-added when
information design (distributions of posteriors, splitting, concavification) is written.

- `def:Countable-StdSimplex` — Finitely supported distribution: weights `w(x) ≥ 0` on any set
  `X`, nonzero at finitely many `x`, summing to 1. Mathlib:
  `\leanref{Convexity.StdSimplex}{.lake/packages/mathlib/Mathlib/Geometry/Convex/ConvexSpace/Defs.lean}`.
- `rem:Countable-StdSimplex-posteriors` — Distributions of posteriors: `Δ(Ω)` is infinite even
  for finite `Ω`, so `τ ∈ Δ(Δ(Ω))` is not a `FinDist`; with finitely many signals it is a
  finitely supported distribution on `Δ(Ω)`, with countably many a `PMF` on `Δ(Ω)`.
- `def:Countable-toStdSimplex` (planned) — on a finite set every `FinDist` is a finitely
  supported distribution with the same weights, and conversely.

## Not in the note

Low-level Lean declarations deliberately left out of the note. Names starting with `_`, and
`private` ones, are skipped automatically.

- `CommHyp/CommHypLean/FinDist.lean`, the monad laws: `FinDist.bind_assoc`, `FinDist.bind_comm`,
  `FinDist.pure_bind`, `FinDist.map_id'`, `FinDist.pi_pure`, `FinDist.bind_map`,
  `FinDist.map_bind`, `FinDist.map_map`, `FinDist.prod_bind`, `FinDist.pi_update_bind`
