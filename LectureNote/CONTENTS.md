# LectureNote — contents and file map

**Rule.** Every note file mirrors one Lean file:
`LectureNote/X/Y.tex` ↔ `CommHyp/X/Y.lean`, with the same folders and file names.
Important definitions and theorems correspond one-to-one with Lean declarations. Each
formalized entry is followed by `\leanref{name}{file}` and a `leancode` block. A definition's
block shows the full definition; a theorem's block shows the statement, with the proof omitted.

**In the PDF.** The contents and the file map each start on their own page. The file map is
the tree of the Lean files covered by the note, with each file's note section and formalized
count. It is generated, so it never drifts. This file (CONTENTS.md) also lists the planned
files.

**Keeping it in sync.**
- Run `python3 LectureNote/tools/sync_lean.py` after any Lean change or any new note file. It
  copies every `leancode` block from the Lean source, regenerates the file map, and it lists Lean declarations that are neither in the
  note nor in "Not in the note" below.
- `--check` only reports. It exits with status 1 if anything is out of date.
- Build the PDF with `cd LectureNote && latexmk`. This runs LuaLaTeX and writes `out/main.pdf`.

**Status legend.** ✅ written and formalized · 📝 written, not yet formalized · ⏳ planned (no file yet)

## Tree

```
LectureNote/
├── CONTENTS.md                  this file
├── main.tex                     title, contents, \input of every written file
├── preamble.tex                 environments, macros, leancode blocks
├── latexmkrc                    LuaLaTeX, out/, builds main.tex
├── tools/sync_lean.py           copies Lean statements into the note, writes the file map,
│                                reports gaps
├── generated/filemap.tex        file map shown after the contents (GENERATED, do not edit)
├── transcript/lecture1–9.tex    raw transcription of Kamenica's Lectures 1–9 (source archive,
│                                not in the PDF; entries are copied from here verbatim)
│
│   Part I — Mathematical preliminaries
├── FinDist.tex              ✅  ↔ CommHyp/FinDist.lean      finite distributions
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
├── Game.tex                 ✅  ↔ CommHyp/Game.lean         Bayesian games, devices, comm. equilibrium
├── Revelation.tex           ✅  ↔ CommHyp/Revelation.lean   revelation principle
│
│   Part III — Information design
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
└── RationalInattention/
    └── CaplinDean.tex       ⏳  L7    datasets, NIAS, NIAC, representation theorem
```

## Entries of the written files

Labels are `def:` / `thm:` / `lem:` / `rem:` plus the file or lecture and a slug. In the Lean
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
| Decision/Problem | `def:L1-decision-problem` | Decision problem | — |
| Decision/Problem | `def:L1-value-function` | Value function | — |
| Information/Experiment | `def:L2-experiment` | Experiment | — |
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

Remarks and examples are left out unless they state something needed. The five remarks kept
above each carry a `% Kept ...` comment that gives the reason.

## Not in the note

Low-level Lean declarations deliberately left out of the note. Names starting with `_`, and
`private` ones, are skipped automatically.

- `CommHyp/FinDist.lean`, the monad laws: `FinDist.bind_assoc`, `FinDist.bind_comm`,
  `FinDist.pure_bind`, `FinDist.map_id'`, `FinDist.pi_pure`, `FinDist.bind_map`,
  `FinDist.map_bind`, `FinDist.map_map`, `FinDist.prod_bind`, `FinDist.pi_update_bind`
