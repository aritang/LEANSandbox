# Economics in Lean: two "without loss of generality" theorems, and how the project was run

*Final project report, Formalization for the Working Mathematician (December 2026).*
*Repository: <https://github.com/aritang/LEANSandbox>.*
*Notes (PDF): [information economics](../LectureNote/out/main.pdf),
[queue competition](../QueueCompetitionNote/out/main.pdf).*

## Summary

I formalized two pieces of economic theory in Lean 4 with Mathlib. Both are "without loss of
generality" results: they say that a large class of strategies can be replaced by a small,
structured one.

1. **The revelation principle for communication equilibria** (Myerson 1982, Forges 1986). Any
   equilibrium outcome achieved with any communication device is also achieved by truthful play
   with a direct device. This is fully proved in Lean, with no `sorry`, together with the
   finite probability library it needs.
2. **A reduction theorem for competing queues**, from a seminar model. A queue's
   history-dependent service policy can be replaced by a simple "slot rule" exactly when the
   policy uses only what its waiting customers can carry. The model is formalized, and part of
   it is proved in Lean. The theorem itself is proved on paper; its Lean statement compiles
   with `sorry`.

An AI assistant (Claude Code) wrote most of the Lean proofs. My work was:

- choosing the mathematics and the model;
- approving every definition and statement;
- designing a workflow in which that review is cheap.

Two principles guided the design:

- **Intuition.** In economics a result is worth what its reader understands of it. So the main
  text is a LaTeX note, with the Lean code under each result.
- **Cost.** AI makes producing proofs cheap; my time to check them is the scarce input. So I
  review what the kernel cannot check, namely definitions and statements, and I organize the
  project so that this review is fast.

The sections cover:

1. the mathematics;
2. the formalization choices, including what Lean forced me to decide;
3. the workflow;
4. trust;
5. what can be checked;
6. lessons.

## 1. The mathematics

### 1.1 The revelation principle (proved in Lean)

**Setting.**

- *Players and types.* There are finitely many players $i$. Each has a finite type set $T_i$
  and a finite action set $A_i$.
- *Bayesian game.* A Bayesian game $G$ is a prior $p$ on type profiles
  $t \in \prod_i T_i$, together with payoffs $u_i(a, t)$.
- *Device.* A communication device $d$ has finite message sets $M_i$ and signal sets $R_i$.
  Given a message profile $m$, it draws a signal profile from
  $d(m) \in \Delta(\prod_i R_i)$, so signals may be correlated.
- *Strategies.* A pure strategy of player $i$ is a report rule $T_i \to M_i$ together with an
  action rule $T_i \times M_i \times R_i \to A_i$. A mixed strategy is a distribution over pure
  strategies, drawn independently across players.
- *Outcome.* Together these give $\mathrm{outcome}(d, \pi, t) \in \Delta(\prod_i A_i)$, the
  law of the action profile when the types are $t$.
- *Equilibrium.* A profile $\pi$ is a *communication equilibrium* of $G$ with $d$ if no player
  can raise their expected payoff by switching to another mixed strategy.
- *Direct device and truthful play.* A device is *direct* if $M_i = T_i$ and $R_i = A_i$.
  *Truthful* play reports the true type and plays the recommended action.

**Theorem** (`revelation_principle_iff`). Let $\mu : \prod_i T_i \to \Delta(\prod_i A_i)$. Then
$\mu$ is the outcome of a communication equilibrium with some device if and only if there is a
direct device $d'$ such that:

- truthful play is a communication equilibrium with $d'$, and
- $\mathrm{outcome}(d', \mathrm{truthful}, t) = \mu(t)$ for every $t$.

```lean
theorem revelation_principle_iff
    (G : BayesGame T A)
    (μ : (∀ j : ι, T j) → FinDist (∀ j : ι, A j)) :
    IsCommunicationEqOutcome G μ
      ↔ ∃ (d' : DirectDevice T A),
          IsCommunicationEq G d' truthfulProfile
          ∧ ∀ (t : ∀ j : ι, T j), outcome d' truthfulProfile t = μ t
```

**Proof idea.**

1. *The canonical device.* Start from an equilibrium $\pi$ with device $d$. The canonical
   direct device $d^*$ takes the reported types $t$ and draws the recommended actions from
   $\mathrm{outcome}(d, \pi, t)$. In effect it runs the players' strategies and the device on
   their behalf.
2. *Truthful play.* Truthful play with $d^*$ gives the same outcome as $\pi$ with $d$.
3. *Deviations.* A deviation with $d^*$ misreports the type and then transforms the
   recommendation. It has a copy with $d$: feed the misreported type to one's own strategy, then
   apply the same transformation. So the deviation pays the same as a deviation with $d$, and
   that one does not gain.
4. *The converse* is immediate, since a direct device is a device.

In Lean the economics takes a few lines; the work is in the probability bookkeeping. The key
lemma, `FinDist.pi_update_bind`, says that in an independent product, one player's draw can be
split off and replaced.

![The revelation principle in the note: a short proof in prose, the Lean statement under each theorem](figures/note-revelation.png)

*Figure 1. The revelation principle as the note presents it. Each theorem has a short proof in
prose, followed by its Lean statement. Green means I approved it.*

### 1.2 Competing queues: reduction to slot rules (model in Lean, theorem on paper)

**Model.**

- *Queues and arrivals.* Two queues, $A$ and $B$, each serve at rate 1. Customers arrive at
  rate $\lambda < 2$.
- *Service rules.* Each queue announces a *service rule*. The rule says:
  - which *slot* (a natural-number label) an arriving customer gets;
  - whom to serve next;
  - how the labels of the customers still waiting change after a service.

  First come, first served (FCFS) uses the slots $0, \ldots, k-1$ and serves slot 0.
- *Customers.* An arriving customer sees both queues and joins the one with the shorter
  expected wait. That wait depends on where later customers go, so the customers' choices form
  an equilibrium among themselves.
- *Payoff.* A queue's payoff is its long-run share of arrivals.
- *The question.* The seminar asks for the best response to FCFS. A candidate is the *ledger
  rule*: offer an arriving customer the worst free slot that still beats FCFS's offer, and keep
  the better slots free for later arrivals.

**Results.**

- *Conservation* (proved in Lean). Whatever the rules, the queue lengths are a fixed function of
  the record of events and joins. Two consequences:
  - when both queues are empty, every slot model has forgotten its past;
  - against FCFS, $B$'s slots always form a block $\{0, \ldots, k_B - 1\}$.
- *Ledger against FCFS* (proved on paper; Lean statement with `sorry`). In equilibrium,
  customers simply compare the two offered slots. The waits at the two queues are ordered by
  first-order stochastic dominance.
- *Reduction to slot rules* (proved on paper; Lean statements with `sorry`). In general a queue
  may use any history-dependent policy.
  - *The theorem.* Such a policy has the same outcome as some slot rule, for every behaviour of
    the customers, if and only if it depends on the history only through (roughly) the record
    of the current busy period. Such a policy is called *ticket-measurable*.
  - *The construction.* It encodes that record into the slot labels themselves, using binary
    codes of finite sets and Cantor pairing. This is the "ticket rule".
  - *Sharpness.* There are explicit policies outside the class that no slot rule can copy.

So the reduction is "like a revelation principle, but not exactly". It shrinks the strategy
space without loss, but only on a class that it characterizes.

## 2. Formalization choices, and what Lean made me decide

**Distributions.** For finite sets I built my own `FinDist`. Its weights are real numbers,
nonnegative, and sum to 1. It comes with point mass, mixture (`bind`), image, expectation and
independent products, and I proved their laws by hand (28 declarations).

- *What this buys.* Expectations of signed payoffs are finite real sums, and the statements
  read like the textbook.
- *Mathlib's alternative.* Mathlib's `PMF` takes values in `ℝ≥0∞` and uses infinite sums.
- *The bridge.* A countable layer proves that the two conversions `FinDist ↔ PMF` are mutually
  inverse on finite sets. They also preserve point masses, mixtures, images and expectations,
  so every finite result is a special case of a countable one.
- *The queue model*, whose state space is countable, uses `PMF` directly.

**Strategies and equilibrium.**

- A mixed strategy is a distribution over pure strategies. A profile is their independent
  product (`FinDist.pi`).
- An equilibrium is a `Prop` that quantifies over all mixed deviations.
- "Outcome of some equilibrium with some device" quantifies over the message and signal
  *types* (`∃ (M R : ι → Type)`, with `Fintype` instances).

**Conventions that Lean brought into the open.** Each one became an explicit, documented
choice.

- *Infinite sums.* Lean assigns 0 to a series that does not converge. So on countable spaces I
  take expectations only of bounded payoffs, and this is a stated assumption.
- *Suprema.* Lean defines the supremum of an empty set of reals to be 0. Two quantities are
  suprema over equilibria: the designer's value in information design, and a queue's favorable
  share. Their definitions say what happens when there is no equilibrium.
- *Truncated subtraction.* FCFS relabels slot $k$ as $k - 1$, and in `ℕ`, $0 - 1 = 0$. So FCFS
  failed my first condition on service rules, "the relabelling is one-to-one". The correct
  condition is one-to-one on the slots that a service can leave behind.
- *Limits that may not exist.* A queue's payoff is a long-run average that need not converge.
  As an almost-sure limit, it might even be random.
  - The Lean model therefore works with lower and upper shares (liminf and limsup).
  - A best response must beat every alternative's upper share with its own lower share.
- *Totality.* A service rule must name whom to serve even at an empty queue. That value is
  never used, and the note says so.

**Continuous time.** The queue model runs in continuous time, but the Lean model is the chain
at event times. That the two agree (uniformization) is proved on paper only.

**Invariants inside the definitions.** A `ServiceRule` carries proofs as fields:

- the placement is a free slot;
- the served slot is occupied;
- the relabelling is one-to-one where it must be.

So every rule is valid by construction. The ledger is built from FCFS as
`{ ServiceRule.fcfs with place := … }`.

**Statements follow Lean.** I restated the revelation principle in the note binder by binder, as
in Lean. The notation $\mu(\cdot \mid t)$ became $\mathrm{outcome}(d, \pi, t)$, because the old
notation hid which device and which strategies are meant.

## 3. How I worked: an AI assistant under review

**The note leads.** The main text is a LaTeX note.

- *Mirroring.* Each note file mirrors one Lean file: `LectureNote/X/Y.tex` ↔
  `CommHyp/X/Y.lean`.
- *Lean boxes.* Under each formalized entry, the note shows the Lean declaration: definitions in
  full, theorems as statements.
- *Generated, not typed.* A script, [sync_lean.py](../LectureNote/tools/sync_lean.py), runs on
  every build. It copies these boxes from the source and writes a map of the Lean files. It
  colours each box:
  - **red** if the declaration is missing;
  - **orange** if it contains `sorry`;
  - **green** once I have approved it.

So reviewing the project means reading one PDF, which cannot misquote the code.

I began with `leanblueprint` and replaced it with this note on 7 December. A blueprint is built
to coordinate a formalization as a dependency graph. I wanted a linear text that I can read like
lecture notes.

![Part I of the note: finite FinDist on the left, countable PMF on the right](figures/note-two-columns.png)

*Figure 2. A page of Part I. Left: finite distributions (`FinDist`). Right: the countable
counterpart (Mathlib's `PMF`), with the bridge results and a quote from Mathlib (`PMF.pure`).
Green boxes are approved declarations.*

**The rules** are in [CLAUDE.md](../CLAUDE.md), which the assistant reads at the start of each
session.

1. *Nothing enters a Lean file without my approval.*
   - The assistant first shows the exact statement, with one line on its economic meaning.
   - It writes the declaration and its proof only after I approve.
   - It asks again if the proof needs a helper lemma or a change of statement.
2. *Approval is visible.* An approved declaration carries `-- APPROVED (user, date)`, and its
   box turns green. The mark is removed if the statement changes.
3. *Explicit style.*
   - Binder types are written out.
   - Functions are called by their full names (`FinDist.bind μ f`).
   - Proofs carry `-- Step n:` comments.
   - Every declaration has a docstring.

   This is longer than idiomatic Lean, but I can read it.
4. *No silent changes.* Nothing is deleted or renamed without approval. Every change is logged
   in [HISTORY.md](../HISTORY.md), together with the decision behind it.

`HISTORY.md` and the `CONTENTS.md` of each note (the planned tree of files) are the project's
memory, since the assistant starts each session without one. This is far more written down than
my usual pencil-and-paper work, where the model lives in my head.

**Who did what.**

- *Me:*
  - what to formalize and how to model it. Examples: customers observe both queues and
    minimize their expected wait; how ties are broken; bounded payoffs on countable spaces; the
    final form of the ledger rule;
  - every approval and rejection;
  - the workflow, the layout of the note, and the rules above.
- *The assistant:*
  - drafts of definitions and proofs;
  - the tooling, built to my specification;
  - numerical experiments;
  - independent review passes over the note.

Two episodes show how the split worked.

1. *Unreviewed files.* Early on, the assistant wrote five files in one go (cheap talk,
   persuasion and others). They compiled, but I could not vouch for the definitions. On
   7 December I deleted them and restarted under the approval rule.
2. *The ledger rule.* My verbal version ("place the arrival in a free slot at or below FCFS's
   offer") turned out to be ambiguous when formalized: which free slot? With the lowest one,
   the rule is just FCFS. I then fixed the rule as four explicit cases.

**Cheap checks.**

- *Numbers before proofs.* Before proving anything about the queue model, a brute-force
  computation tested an earlier version of the model. It worked on a truncated Markov decision
  problem. It showed that the best response to FCFS is close to the ledger rule, but not equal
  to it. The note makes no claim that the ledger is a best response.
- *Hidden `sorry`.* `#print axioms` finds the drafts that depend on a `sorry` anywhere below
  them, not only those with `sorry` in their own text.

## 4. Trust

For a Lean result, trust splits in two:

- *The proof.* The kernel checks it.
- *The statement.* Nothing checks that it means what I intend. A wrong definition yields a
  correct theorem about the wrong thing.

For the revelation principle, both halves can be made concrete.

*The proof.*

```
#print axioms revelation_principle_iff
'revelation_principle_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's standard axioms, so no `sorry` occurs anywhere below the theorem.

*The statement.* To trust `revelation_principle_iff`, a reader must check 20 definitions, about
100 lines of code:

- *from `Game.lean`:* `BayesGame`, `Device`, `DirectDevice`, `PureStrat` with its report and
  action rules, `MixStrategyProfile`, `play`, `outcome`, `payoff`, `IsCommunicationEq`,
  `IsCommunicationEqOutcome`, `truthful`, `truthfulProfile`;
- *from `FinDist.lean`:* `FinDist`, with `pure`, `bind`, `map`, `E` and `pi`.

The `Game.lean` definitions carry my approval mark. The `FinDist` definitions predate the
approval rule and are not marked yet. They are the open item in this chain.

Across the project, different parts are trusted for different reasons:

| Object | Why I trust it | My cost |
|---|---|---|
| Lean proofs with no `sorry` below them | Kernel check; `#print axioms` | None |
| Definitions and statements | My review, recorded by the approval mark | High: this is where my time goes |
| Lean boxes in the note | Generated from the code; `sync_lean.py --check` | None |
| Prose of the note against the Lean statement | Side-by-side reading | Medium |
| Results proved on paper only | Proof, plus numerical checks where possible | Medium, and weaker |
| Lean, Mathlib | Pinned versions; community review | None |

Open questions:

- *Marks are only comments.* Nothing stops a statement from changing under its mark. A check
  could store a fingerprint of each approved statement and flag any change.
- *Marks record no details.* A mark does not record *what* I checked.
- *AI reviews are not verification.* Independent AI reviews catch real errors, but they may
  share blind spots, so I do not count them as verification.

## 5. Status: what can be checked

| Result | Where | Status |
|---|---|---|
| Finite distributions and their laws; the countable bridge | [FinDist.lean](../CommHyp/FinDist.lean), [Countable/Distribution.lean](../CommHyp/Countable/Distribution.lean) | Proved, no `sorry`. Bridge approved; `FinDist` not yet marked |
| Bayesian games; the revelation principle (three forms) | [Game.lean](../CommHyp/Game.lean), [Revelation.lean](../CommHyp/Revelation.lean) | Proved, no `sorry`, approved |
| The information design problem | [InformationDesign/Problem.lean](../CommHyp/InformationDesign/Problem.lean), [Information/Experiment.lean](../CommHyp/Information/Experiment.lean) | 9 definitions drafted, not yet reviewed |
| Queue model: the environment | [QueueCompetition/Problem.lean](../QueueCompetition/Problem.lean) | 3 definitions, approved |
| Rest of the queue model; conservation; history-dependent policies | Drafts, not in the repository | 72 definitions; 14 results proved in Lean |
| Ledger against FCFS; the reduction theorem and its key lemmas | Drafts, not in the repository | 15 statements with `sorry`; proved on paper |
| Uniformization; sharpness | Queue note | Paper only; the sharpness numbers were checked with exact fractions and by simulation |

The queue drafts stay outside the repository until I approve them. The queue note shows them in
blue (compiles, complete proofs) or purple (`sorry`).

**To check:**

1. Run `lake exe cache get`.
2. Run
   `lake build CommHyp.Revelation CommHyp.Countable.Distribution CommHyp.InformationDesign.Problem QueueCompetition`.
3. Build the notes with `cd LectureNote && latexmk` and `cd QueueCompetitionNote && latexmk`.

**Next.**

- *Information economics.* Review the information-design definitions. Then formalize a robust
  version of Bayesian persuasion: the sender commits only to a ball of experiments, and the
  receiver evaluates the worst case. The lecture notes do not cover this, so it would be new.
- *Queues.* Review the model drafts, then prove the reduction theorem in Lean.

## 6. Lessons

- **Review statements first.** Proofs are where AI help is safest, because the kernel checks
  them. Definitions are where errors hide, so they get my time.
- **Unreviewed output is a liability.** The five deleted files compiled, and they were still
  worthless to me.
- **Lean's conventions are modelling questions.** Junk values, truncated subtraction and limits
  that need not exist each exposed a choice that the paper version leaves implicit. Each is now
  a stated assumption.
- **In hindsight**, I would:
  - mark approvals from the first day (hence the `FinDist` gap);
  - keep drafts in the repository, in a separate folder;
  - build the whole library on every push from the start. That would have caught an import
    file that went stale.

## Reading guide

- **The notes:** [LectureNote/out/main.pdf](../LectureNote/out/main.pdf) (21 pages) and
  [QueueCompetitionNote/out/main.pdf](../QueueCompetitionNote/out/main.pdf) (38 pages).
- **The main theorem:** [CommHyp/Revelation.lean](../CommHyp/Revelation.lean). Its proof steps
  are commented.
- **Rules and record:** [CLAUDE.md](../CLAUDE.md) and [HISTORY.md](../HISTORY.md).
