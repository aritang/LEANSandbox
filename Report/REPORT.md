# Economics in Lean: how the project is organized

*Final project report, Formalization for the Working Mathematician (December 2026).*
*Repository: <https://github.com/aritang/LEANSandbox>.*

This report is about how the project is built: its layout, its tools and its working method,
and the reasons for them. It is not a report on new mathematics.

In short, I formalize parts of economic theory in Lean 4 with Mathlib:

- the revelation principle for communication equilibria;
- the set-up of information design (from Kamenica's lecture notes *Topics in Information
  Economics*, Lectures 1–9);
- a queue competition model from a seminar.

An AI assistant (Claude Code) wrote most of the Lean code, under a review process that I set up.
That process, and the rest of the organization, follows from two principles:

1. **Intuition.** In economics, a result is worth what its reader understands of it. I need to
   understand each statement and, to some extent, its proof. A certified theorem I cannot
   explain is of little use to me.
2. **Cost.** AI makes producing mathematics and code cheap. My time to read and check it is the
   scarce input. "Garbage in, garbage out" also works the other way: in a well-organized,
   well-referenced project the assistant does very good work. So I plan the project around what
   I can afford to check.

## 1. What is in the repository

There are two Lean libraries, and each has its own LaTeX note.

| Topic | Lean file | Note | Status |
|---|---|---|---|
| Finite distributions `FinDist`: point mass, mixture (`bind`), image, expectation, products, monad laws | [CommHyp/FinDist.lean](../CommHyp/FinDist.lean) | Information-economics note, Part I, left column | 28 declarations, no `sorry`. Written before the approval rule (§3), so not marked yet |
| Countable distributions: a bridge between `FinDist` and Mathlib's `PMF`, and expectation of bounded payoffs | [CommHyp/Countable/Distribution.lean](../CommHyp/Countable/Distribution.lean) | Part I, right column | 11 declarations, all approved |
| Bayesian games, communication devices, communication equilibrium | [CommHyp/Game.lean](../CommHyp/Game.lean) | Part II | 16 declarations, approved |
| Revelation principle (Myerson 1982, Forges 1986) | [CommHyp/Revelation.lean](../CommHyp/Revelation.lean) | Part II | 11 declarations, approved, no `sorry` |
| The information design problem | [CommHyp/InformationDesign/Problem.lean](../CommHyp/InformationDesign/Problem.lean), [CommHyp/Information/Experiment.lean](../CommHyp/Information/Experiment.lean) | Part III | 9 declarations drafted, waiting for my review |
| Queue competition: two queues compete for customers by announcing service rules | [QueueCompetition/Problem.lean](../QueueCompetition/Problem.lean) | [Queue competition note](../QueueCompetitionNote/) | 3 declarations approved and in the library. 72 more definitions are drafts: 14 results proved, 15 stated with `sorry` |

The notes are [LectureNote/out/main.pdf](../LectureNote/out/main.pdf) (21 pages) and
[QueueCompetitionNote/out/main.pdf](../QueueCompetitionNote/out/main.pdf) (38 pages).

The next goal on the information-economics side is a robust version of Bayesian persuasion. The
sender commits only to a ball of experiments, and the receiver evaluates the worst case in that
ball. The lecture notes do not cover this, so it would be new.

## 2. The note leads, Lean follows

The main text is a LaTeX note, not the Lean code. Economics is read in prose, and the intuition
lives there. The Lean code is the check on it.

**One file to one file.** Each note file mirrors one Lean file: `LectureNote/X/Y.tex` ↔
`CommHyp/X/Y.lean`. Each formalized entry gives the mathematical statement first, with its Lean
declaration underneath. Definitions are shown in full; theorems are shown as statements, without
their proofs. The proofs in the note are short arguments meant to convey the idea. Figure 2 has
an example: "A deviation's payoff under d\* equals its mimic's payoff under d, which is at most
the equilibrium payoff…".

**The Lean boxes are generated, not typed.** A script,
[LectureNote/tools/sync_lean.py](../LectureNote/tools/sync_lean.py) (about 440 lines), copies
each referenced declaration from the Lean source into the note. It also:

- writes a file map (the tree of Lean files, with the number of formalized entries in each);
- colours each box:
  - **red:** the referenced declaration does not exist;
  - **orange:** its text contains `sorry`;
  - **green:** I have approved it;
- lists the Lean declarations that the note does not mention.

The script runs before every LaTeX build, and a `--check` mode reports whether anything is out of
date. One script serves both notes.

**Why.** The note cannot misquote the code, so reviewing the project means reading one PDF,
which is the cheapest form of review for me. The colours show gaps (missing, unproved,
unreviewed) without my having to read everything. I started with `leanblueprint` and replaced it
with this note on 7 December. A blueprint is built to coordinate a formalization as a dependency
graph. I wanted a linear text that I can read like lecture notes, with the Lean statement next
to each result.

**Finite on the left, countable on the right.** Part I has two columns (Figure 1). On the left,
distributions on finite sets use the hand-built `FinDist`, where every expectation is a finite
sum. Intuition is easiest there, and proofs reduce to finite algebra. On the right, distributions
on countable sets use Mathlib's `PMF` directly. Bridge theorems show that the finite case is a
special case: the two conversions are mutually inverse and preserve point masses, mixtures,
images and expectations. Mathlib's own declarations are quoted in grey boxes, straight from
`.lake/packages/mathlib`.

![Part I of the note: finite FinDist on the left, countable PMF on the right; green = approved, grey = not marked or Mathlib](figures/note-two-columns.png)

*Figure 1. A page of Part I. Left: finite distributions. Right: the countable counterpart, with
the bridge results and a Mathlib quote (`PMF.pure`). Green boxes are approved declarations.*

![The revelation principle in the note, each theorem followed by its Lean statement](figures/note-revelation.png)

*Figure 2. The revelation principle (Part II): a short proof in prose, and the Lean statement
under each theorem.*

## 3. Working with an AI assistant

The rules are in [CLAUDE.md](../CLAUDE.md), which the assistant reads at the start of every
session:

1. **Nothing goes into a Lean file without my approval.** For each `def`, `structure`,
   `theorem`, etc., the assistant first shows the exact statement and one line on what it means
   in economic terms. It writes the declaration and its proof only after I approve. If the proof
   needs a helper lemma or a change of statement, it asks again.
2. **Approval is visible.** An approved declaration carries the comment
   `-- APPROVED (user, YYYY-MM-DD)`, and its box in the note turns green. If the statement
   changes, the mark is removed until I approve the new version.
3. **Explicit style.** Binder types are written out, functions are called by their full names
   (`FinDist.bind μ f`, not `μ.bind f`), proofs carry `-- Step n:` comments, and every
   declaration has a docstring. A `Short form:` comment gives the idiomatic version. This is
   longer than idiomatic Lean, but easier for me to check.
4. **Nothing is deleted or renamed without approval, and every change is logged** in
   [HISTORY.md](../HISTORY.md).

**Why I review statements, not proofs.** Lean's kernel checks proofs. Nothing checks that a
definition says what I mean: a wrong definition gives a correct theorem about the wrong thing.
So my reading time goes to definitions and statements, where a mistake can pass the type checker
unnoticed.

**What happened before the rule.** Early on, the assistant wrote five files in one go (cheap
talk, persuasion, expectations, and others). They compiled, but I could not vouch for the
definitions. On 7 December I deleted them and started again under the approval rule. Code I
have not read is a liability, not progress.

**Drafts.** For the queue model the assistant drafts ahead of my review. Drafts stay outside the
library and appear in the note as a blue box (compiles, complete proofs) or a purple box
(`sorry`, or depends on a result with `sorry`). Once approved, a box turns green. I can review
in reading order and in batches, inside the note.

**Other checks that cost me little:**

- **Independent reviews.** Several fresh AI sessions read a section of the note independently.
  A further pass checks each finding against the text, and I see only the findings that
  survive. In one round, 7 of 17 findings were kept.
- **Numerical experiments before proofs.** For the queue model, a brute-force computation on a
  truncated Markov decision problem showed that the best response to first come, first served
  is close to the "ledger" rule from the seminar, but not equal to it. That changed what I tried
  to prove.
- **Sorry-dependence through the whole proof chain.** `#print axioms` reports when a result
  depends on a `sorry` anywhere below it, not only when `sorry` appears in its own text.

**Where Lean changed the economics.** Formalizing forced decisions that the paper versions leave
implicit:

- In Lean, the sum of a non-summable series is 0. So on countable spaces I take expectations only
  of bounded payoffs. That is now a stated modelling assumption with a remark in the note.
- The revelation principle in the note was restated to follow the Lean statement binder by
  binder. The notation μ(·|t) became `outcome(d, π, t)`, because the old notation hid which
  device and which strategies are meant.
- The queue model runs in continuous time, and a queue's payoff is defined as an almost-sure
  limit. That limit could be random, in which case it is not a number. The Lean model works with
  the chain at event times and measures payoffs by lower and upper arrival shares, which are
  always numbers. Whether the limit can be random is recorded as the one open question.

## 4. The project as an engineering project

With pencil and paper I usually keep the model in my head. Here everything is written out
in files, more fully than I would maintain an ordinary economics project, for two reasons. The
assistant has no memory from one session to the next, and every piece has to be checkable by
someone who was not there.

- **GitHub.** The whole project is synced on GitHub, including notes, PDFs, the change log and
  the assistant's rules. Continuous integration builds the Lean code on every push.
- **[HISTORY.md](../HISTORY.md).** 38 dated entries. Each lists the definitions and
  propositions added, changed or removed, the build status, and the decision behind the change,
  quoting my instruction. It is the project's memory: each new session reads it and continues
  from there.
- **CONTENTS.md** (one per note, e.g. [LectureNote/CONTENTS.md](../LectureNote/CONTENTS.md)):
  the planned tree of files, every entry and its Lean name, and what is left out of the note
  and why.
- **[reference/](../reference/).** The sources:
  - Kamenica's lecture notes and game theory notes (kept locally, not published), and the
    seminar slides;
  - three existing Lean libraries for economics, pinned as references and consulted, not
    copied: MathEconLib, its pull request #450, and D. Lyng's Econlib.

  I chose to build my own information design layer, phrased so that it extends from finite to
  countable state spaces, rather than port one of these libraries.

## 5. Trust (work in progress)

I have not settled how to think about trust. My current view is that different parts of the
project are trusted for different reasons, at different costs to me:

| Object | Why I trust it | Cost to me |
|---|---|---|
| Lean proofs with no `sorry` anywhere below them | Checked by the kernel (`#print axioms`) | None beyond running the check |
| Lean definitions and statements | My review and the approval mark | High: this is where my time goes |
| Lean boxes in the note | Generated from the code; `--check` | None |
| The prose of the note matches the Lean statement | Side-by-side reading | Medium |
| Results proved only on paper (some queue results) | Proof sketch, plus numerical checks | Medium, and weaker |
| Lean, Mathlib | Pinned versions; community review | None |

Open questions:

- **What does an approval mark certify?** Today it means "I read the statement and agree that it
  says what the note says." It does not record what I checked.
- **A mark is only a comment.** Nothing stops a statement from changing under it. A check could
  store a fingerprint of each approved statement and flag any change.
- **How much should AI review count?** Independent sessions catch real errors, but they may
  share blind spots.
- **When is a paper proof with numerical evidence enough** for the purposes of an economics
  paper, and when does a result need a Lean proof?

## 6. Effort and status

**Timeline:**

- **2 November:** start.
- **19 November:** revelation principle complete, with no `sorry`.
- **7 December:** reorganization. I introduced the approval rule, replaced the blueprint with the
  note, rewound the unreviewed files, and added the countable layer.
- **8–10 December:** the queue competition project. Model decisions included rational customers
  and tie-breaking rules; then the drafts, numerical checks and the first approvals.

**Size:**

| Item | Size |
|---|---|
| Lean in the libraries | about 1,100 lines |
| Queue drafts awaiting review | about 1,400 lines |
| Information-economics note | about 3,400 lines of LaTeX, plus 1,700 lines transcribing the source lectures (kept locally) |
| Queue note | about 2,200 lines of LaTeX |

**Where the effort went.** Most of it went into reading and deciding:

- approving or rejecting statements;
- choosing the model (what customers observe, how ties are broken, bounded payoffs);
- sending back text I could not follow.

The organization above exists to make that reading as cheap as possible.

## How to read the repository

- **Start with the PDFs:** [LectureNote/out/main.pdf](../LectureNote/out/main.pdf) and
  [QueueCompetitionNote/out/main.pdf](../QueueCompetitionNote/out/main.pdf).
- **Main theorem:** [CommHyp/Revelation.lean](../CommHyp/Revelation.lean).
- **Rules and record:** [CLAUDE.md](../CLAUDE.md) and [HISTORY.md](../HISTORY.md).
- **Build:** see [README.md](../README.md). Run `lake exe cache get`, then
  `lake build QueueCompetition` and `lake build CommHyp.Revelation`. For the notes, run
  `cd LectureNote && latexmk`.
