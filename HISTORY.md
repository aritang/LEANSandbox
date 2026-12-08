# History

Newest entry first. Each entry records definitions and propositions added, changed, or removed,
plus successful builds and other changes (versions, docs). Proof-only changes are not recorded.

---

## 2026-12-07 — Subscript zero in Lean code no longer reads like θ

**Definitions:** none (Lean unchanged; the field stays `μ₀`)

**Propositions:** none (Lean unchanged)

**Misc:**
- `LectureNote/preamble.tex`: DejaVu Sans Mono draws zero with an inner dot, so `μ₀` looked
  like `μθ` in the code blocks. `₀` is now drawn from DejaVu Sans (plain oval zero) via
  `newunicodechar`; it occurs only in Lean code.

---

## 2026-12-07 — Definition 4.1 as a tuple

**Definitions:** none (Lean unchanged)

**Propositions:** none (Lean unchanged)

**Misc:**
- `LectureNote/InformationDesign/Problem.tex`, `def:InformationDesign-problem`: written as the
  tuple `P = ⟨Ω, μ₀, N, (A_i)_{i∈N}, (u_i)_{i∈N}, v⟩` with one item per component (user's
  preferred style), and a sentence mapping it to Lean (`Ω`, `N` = `ι`, `A` are the parameters of
  `InfoDesignProblem ι Ω A`; `μ₀`, `u`, `v` its fields).

---

## 2026-12-07 — Part II approved

**Definitions:** none (Lean statements unchanged)

**Propositions:** none (Lean statements unchanged)

**Misc:**
- The user approved everything in Part II. Approval marks `-- APPROVED (user, 2026-12-07)`
  (comment lines only) added above every declaration of `CommHyp/Game.lean` (16, including the
  private `PureStrat._equivProd` and the `Fintype` instance) and `CommHyp/Revelation.lean` (11,
  including the helpers `_resample_bind`, `_play_canonical_update`, `_play_deviate`), and above
  the `variable` lines of both files. All Part II Lean blocks in the note are green.
- `LectureNote/tools/sync_lean.py`: a `variables` block is green when a mark sits right above
  the file's first `variable` line.

**Status:** `lake build CommHyp.Revelation` passed. PDF builds, `sync_lean.py --check` passes.

---

## 2026-12-07 — Parts II and III in a single column

**Definitions:** none (Lean unchanged)

**Propositions:** none (Lean unchanged)

**Misc:**
- `LectureNote/main.tex`: Parts II and III use `\singlecolumn{file}` (full width), at the user's
  request, since their countable side is not started; Part I keeps two columns.
  `LectureNote/Countable/InformationDesign/Problem.tex` is kept but not shown (comment in
  `main.tex` says how to restore it).
- `LectureNote/preamble.tex`: `\singlecolumn` (its `\pair` sync points do nothing); the right
  column uses `\sloppy` line breaking (no more overfull lines).
- `LectureNote/InformationDesign/Problem.tex`: the three displays split for the narrow column
  are one line again.
- `LectureNote/tools/sync_lean.py`: reads `\singlecolumn` for the file map.
- PDF: 21 pages, no overfull boxes; `sync_lean.py --check` passes.

---

## 2026-12-07 — Lean for Definitions 4.1, 4.3–4.6 (written at the user's request, not yet approved)

**Definitions:**
- New `CommHyp/Information/Experiment.lean`: `Experiment Ω S` (`Ω → FinDist S`).
- New `CommHyp/InformationDesign/Problem.lean`: `variable` lines; `InfoDesignProblem` (prior
  `μ₀`, player payoffs `u`, designer payoff `v`); `InfoStructure ι Ω S`
  (`Experiment Ω (∀ i, S i)`); `InfoStrategy S A i` (`S i → FinDist (A i)`); `actionLaw π σ ω`;
  `InfoDesignProblem.playerPayoff`, `.designerPayoff`, `.IsBayesNash`, `.designerValue`
  (`sSup` over finite signal sets, experiments and Bayes–Nash equilibria).
  None carries an approval mark: the user asked for them to be written before approval.

**Propositions:** none

**Misc:**
- Note: Lean blocks added to Definitions 4.1, 4.3–4.6 (grey, unapproved) and to
  `def:L2-experiment`; Definition 4.4 now names the action law
  `actionLaw(π, σ, ω) = Σ_s π(s | ω) ⊗_j σ_j(s_j)`; the `U_i` display is split over two lines.

**Status:** `lake build CommHyp.InformationDesign.Problem` passed, no warnings. PDF builds,
`sync_lean.py --check` passes.

---

## 2026-12-07 — Approval marks in Lean, green blocks in the note

**Definitions:** none (Lean statements unchanged)

**Propositions:** none (Lean statements unchanged)

**Misc:**
- Rule (user), recorded in `CLAUDE.md`: every approved declaration carries the comment
  `-- APPROVED (user, YYYY-MM-DD)` directly above its docstring; the mark is removed if the
  statement changes before re-approval.
- `CommHyp/Countable/Distribution.lean`: marks added (comment lines only) to the 11
  declarations the user approved on 2026-12-07: `FinDist.toPMF`, `FinDist.ofPMF`,
  `FinDist.ofPMF_toPMF`, `FinDist.toPMF_ofPMF`, `FinDist.toPMF_pure`, `FinDist.toPMF_bind`,
  `FinDist.toPMF_map`, `IsBoundedPayoff`, `PMF.E`, `PMF.summable_E`, `FinDist.E_toPMF`.
- `LectureNote/tools/sync_lean.py`: detects the mark and writes a green `leancodeapproved`
  block (red and orange take precedence); quoted blocks stop at a mark line.
- `LectureNote/preamble.tex`: `leancodeapproved` (green box).
- Not marked: `CommHyp/FinDist.lean`, `Game.lean`, `Revelation.lean` (approval status of the
  baseline not recorded; awaiting the user's decision).

**Status:** `lake build CommHyp.Countable.Distribution` passed. PDF builds, `sync_lean.py
--check` passes.

---

## 2026-12-07 — Part III opens with the formulation of information design

**Definitions:** none (Lean unchanged)

**Propositions:** none (Lean unchanged)

**Misc:**
- New `LectureNote/InformationDesign/Problem.tex` (mirrors planned
  `CommHyp/InformationDesign/Problem.lean`), first section of Part III: the information design
  problem (states, prior, players, actions, payoffs); information structures, induced game,
  designer's problem; formulation A (decision rule, obedience, revelation principle
  [Bergemann–Morris 2016] as a theorem, the LP as a proposition); formulation B for one receiver
  (splitting, receiver's choice with sender-preferred tie-break, v̂, concavification
  [Kamenica–Gentzkow 2011] as a theorem); the link "obedience = optimality at the posteriors"
  (proposition); remark on tie-breaking and the planned robust result.
- New right column `LectureNote/Countable/InformationDesign/Problem.tex`: what changes on a
  countable state set (infinite sums, bounded payoffs; revelation principle unchanged; the LP
  becomes infinite-dimensional but a maximum exists with finite actions and bounded payoffs;
  Carathéodory's |Ω| bound replaced by |A|).
- Revised at the user's request: the information structure, the induced game and Bayes–Nash
  equilibrium are three separate definitions (`def:InformationDesign-structure`, `-game`,
  `-BNE`); the induced game defines the payoffs `U_i(σ)` and `V(π, σ)` as explicit sums, which
  the BNE and the designer's problem use.
- `LectureNote/main.tex`: the new section first in Part III; bibliography adds
  Bergemann–Morris (2016) and Kamenica–Gentzkow (2011).
- `LectureNote/CONTENTS.md`: tree, entry table, `\pair` keys drop any label prefix.

---

## 2026-12-07 — Theorem 3.8 restated to follow the Lean statement

**Definitions:** none (Lean unchanged)

**Propositions:** none (Lean unchanged)

**Misc:**
- `LectureNote/Revelation.tex`, `thm:Revelation-iff`: restated to follow
  `revelation_principle_iff` binder by binder and conjunct by conjunct (game `G`, map `μ` from
  type profiles to distributions of action profiles, direct device `d'`, (1) truthful profile
  is a communication equilibrium of `G(d')`, (2) `outcome(d', truthful profile, t) = μ(t)` for
  every `t`), with references to the definitions used.
- `LectureNote/Game.tex`, `def:Game-outcome`: notation `outcome(d, π, t)` (was `μ(· | t)`, which
  did not name the device or the profile), so later statements can use it consistently.

---

## 2026-12-07 — Rule: proposition by default; theorem only for very important results

**Definitions:** none (Lean unchanged)

**Propositions:** none (Lean unchanged)

**Misc:**
- New rule (user), recorded in `CLAUDE.md`: in the note, a result is a `proposition` unless
  noted; only a very important result is a `theorem`; a direct key helper of a theorem is a
  `lemma`.
- Applied: in `LectureNote/Countable/Distribution.tex` the five bridge theorems and the lemma
  on convergent expectations became propositions; labels renamed `thm:Countable-*` /
  `lem:Countable-summable-E` → `prop:Countable-*`. Unchanged: the revelation principle (three
  theorems), its two helper lemmas, and the splitting theorem (L6).

---

## 2026-12-07 — Red and orange flags in the lecture note

**Definitions:** none (Lean unchanged)

**Propositions:** none (Lean unchanged)

**Misc:**
- `LectureNote/tools/sync_lean.py`: a `\leanref` to a declaration or file that does not exist
  becomes a red block (`leancodemissing`, titled "🚩 missing Lean declaration", message
  inside); a declaration whose own text contains `sorry`/`admit` (comments ignored) becomes an
  orange block (`leancodesorry`, titled "⚠️ proof contains sorry"). Emoji are drawn with the
  `twemojis` package (Apple Color Emoji crashes LuaLaTeX's font loader). Both are listed in the
  new generated file `LectureNote/generated/flags.tex` ("Flags", after the file map, in the
  contents, with section and page links; "No flags" when clean) and printed in the terminal.
  The `sorry` check is a text scan: it does not see a `sorry` inside a lemma that a proof uses.
- `LectureNote/preamble.tex`: `twemojis`; environments `leancodemissing`, `leancodesorry` (box
  `leanboxflag`, light title bar so the emoji stay visible).
- `LectureNote/main.tex`: `\input{generated/flags}` after the file map.
- Tests (user request): `\leanref{FinDist.doesNotExist}` (red) and `\leanref{demo_sorry}` to a
  scratch Lean file outside the repository whose proof is `sorry` (orange), at the end of
  `LectureNote/FinDist.tex`; both shown working, then removed.
- File map "Formalized" column: now counts entries with at least one reference that resolves to
  a declaration without `sorry` (several references in one entry count once; missing or
  `sorry` references do not count). Was: the number of `\leanref` lines. Now: FinDist 7 of 7,
  Countable/Distribution 15 of 16 (the convergence remark has no Lean counterpart).

---

## 2026-12-07 — Countable expectation with bounded payoffs; sync runs on every build

**Definitions:**
- `CommHyp/Countable/Distribution.lean`: `IsBoundedPayoff g` (`∃ B, ∀ a, |g a| ≤ B`);
  `PMF.E p g` (`∑' a, (p a).toReal * g a`).

**Propositions:**
- `PMF.summable_E`: for bounded `g`, the sum defining `PMF.E p g` converges.
- `FinDist.E_toPMF`: `PMF.E (FinDist.toPMF μ) g = FinDist.E μ g` (no boundedness: finite type).

**Misc:**
- Note, right column beside `FinDist.E`: entries `def:Countable-PMF-E`,
  `def:Countable-IsBoundedPayoff`, `lem:Countable-summable-E`, `thm:Countable-E` (restated as
  `E_{μ^PMF}[g] = E_μ[g]`), around the convergence remark.
- `LectureNote/latexmkrc`: runs `tools/sync_lean.py` before every build (also editor builds).

**Status:** `lake build CommHyp.Countable.Distribution` passed, no warnings; the new
declarations use only `propext`, `Classical.choice`, `Quot.sound`. PDF builds, `sync_lean.py
--check` passes.

---

## 2026-12-07 — StdSimplex entries parked until Part III

**Definitions:** none (Lean unchanged)

**Propositions:** none (Lean unchanged)

**Removed / renamed:**
- Note, `LectureNote/Countable/Distribution.tex`: removed the "Countable side only" block
  (`def:Countable-StdSimplex`, `rem:Countable-StdSimplex-posteriors`,
  `def:Countable-toStdSimplex`), at the user's request. Their content is parked in
  `LectureNote/CONTENTS.md` under "Parked until Part III".

**Misc:**
- `LectureNote/preamble.tex`: `\colhead` now adds a linked contents line "Countable: <title>"
  under the section, so the right column appears in the PDF contents.

---

## 2026-12-07 — Decision: countable expectations assume bounded payoffs

**Definitions:** none (Lean unchanged)

**Propositions:** none (Lean unchanged)

**Misc:**
- Decision (user): on countable sets, expectations are taken only of bounded payoffs
  (`|g x| ≤ B` for all `x`), because Lean assigns `0` to a divergent infinite sum. Every
  right-column theorem about expectations will assume boundedness.
- Note: new remark `rem:Countable-E-convergence` beside `FinDist.E` (right column) explaining
  the issue (St. Petersburg, order-dependent signed sums, Lean's `0` convention) and the decision.

---

## 2026-12-07 — `FinDist.toPMF`, `FinDist.ofPMF`, inverse and monad laws: bridge between finite and countable

**Definitions:**
- New file `CommHyp/Countable/Distribution.lean`: `FinDist.toPMF` — a finite distribution as a
  Mathlib `PMF` (same weights, read in `ℝ≥0∞` via `ENNReal.ofReal`, built with `PMF.ofFintype`).
- `FinDist.ofPMF` — a `PMF` on a finite type as a `FinDist` (weights `(p a).toReal`).

**Propositions:**
- `FinDist.ofPMF_toPMF`: `FinDist.ofPMF (FinDist.toPMF μ) = μ`.
- `FinDist.toPMF_ofPMF`: `FinDist.toPMF (FinDist.ofPMF p) = p`.
- `FinDist.toPMF_pure`: `FinDist.toPMF (FinDist.pure a) = PMF.pure a`.
- `FinDist.toPMF_bind`: `FinDist.toPMF (FinDist.bind μ f) = PMF.bind (FinDist.toPMF μ) (fun a => FinDist.toPMF (f a))`.
- `FinDist.toPMF_map`: `FinDist.toPMF (FinDist.map g μ) = PMF.map g (FinDist.toPMF μ)`.
  No hypotheses beyond `Fintype`.

**Misc:**
- Note: `thm:Countable-equivPMF` (inverse maps) formalized and moved beside `FinDist`; the
  compatibility with `pure`/`bind`/`map` split into three entries beside those rows
  (`thm:Countable-toPMF-pure`, `-bind`, `-map`), now formalized.
- Note: right column, `def:Countable-toPMF` (`FinDist.toPMF`) and `def:Countable-ofPMF`
  (`FinDist.ofPMF`) formalized.
- `LectureNote/tools/sync_lean.py`: an elided proof keeps the brackets it closes (`(by ⋯)`);
  skips `LectureNote/out/`.
- `CommHyp.lean` still imports the five deleted files, so `lake build CommHyp` still fails; it
  does not import the new file either.

**Status:** `lake build CommHyp.Countable.Distribution` passed, no warnings; both definitions
and all five theorems use only `propext`, `Classical.choice`, `Quot.sound`. PDF builds,
`sync_lean.py --check` passes.

---

## 2026-12-07 — Lecture note in two columns (finite | countable)

**Definitions:** none (Lean unchanged)

**Propositions:** none (Lean unchanged)

**Misc:**
- `LectureNote/main.tex`: every page has two columns (package `paracol`). Left column: finite
  (`FinDist`, `CommHyp/`); right column: countable (Mathlib's `PMF` used directly,
  `CommHyp/Countable/`), each entry level with its finite counterpart, empty where none exists.
  Topics are set with `\sidebyside{finite file}{countable file}`. (Earlier the same day the note
  was briefly split into two sequential halves, first with folder `General/`, renamed
  `Countable/` at the user's request; the user then asked for this two-column layout instead.)
- `LectureNote/preamble.tex`: `paracol`, shared counters, `counterpart` environment (stores a
  right-column block verbatim under a key), `\pair{key}`, `\sidebyside`, `\colhead`; margins
  0.7in; `\leanref` paths break at `/`.
- New `LectureNote/Countable/Distribution.tex` (right of `FinDist.tex`): quotes Mathlib's
  `PMF`, `PMF.ofFintype`, `PMF.pure`, `PMF.bind`, `PMF.map`, `Convexity.StdSimplex`; planned
  bridge entries FinDist ↔ PMF, expectation agrees, monad compatibility, FinDist → StdSimplex
  (not formalized).
- `LectureNote/FinDist.tex`: `\pair{...}` sync points after each entry (no content change).
- `LectureNote/tools/sync_lean.py`: quotes declarations from Mathlib files (strips universe
  annotations like `PMF.{u}`, recognizes `class`, stops at `attribute`/`grind_pattern`/...
  lines, does not report unquoted declarations of non-`CommHyp/` files); reads `\sidebyside`
  and `\colhead` for the file map.
- `LectureNote/CONTENTS.md`: two-column rule, `Countable/` tree, right-column entry table.
- PDF builds (`latexmk`), `sync_lean.py --check` passes.
---

## 2026-12-07 — MathEconLib, PR #450, and Lyng's Econlib added as reference

**Definitions:** none (Lean unchanged)

**Propositions:** none (Lean unchanged)

**Misc:**
- Shallow clone of MathEconLib (github.com/matheconlib/matheconlib, commit `6795adb`,
  2026-12-04, Apache-2.0, Lean v4.35.0) in `reference/ref-matheconlib/`. Reference only: it is
  not a `lake` dependency and is not imported.
- `.gitignore`: added `/reference/ref-matheconlib/` (other people's libraries stay local).
- Shallow clone of MathEconLib PR #450 branch `finite-bayesian-persuasion`
  (github.com/Arthur742Ramos/matheconlib, commit `1575a98`, 2026-12-05, draft) in
  `reference/ref-matheconlib-pr450/`: finite Bayesian persuasion, stacked on PR #395 (BCE).
- Shallow clone of Daniel Lyng's Econlib (github.com/danlyng/Econlib, commit `d7bd947`,
  2026-10-19, Apache-2.0, Lean v4.29.0) in `reference/ref-econlib-lyng/`: finite, continuous,
  moment, and duality persuasion under `Econlib/MechanismDesign/InformationDesign/Persuasion/`.
- `.gitignore`: added both clones.

---

## 2026-12-07 — Lecture note reorganized by topic (mirrors the Lean tree)

**Definitions:** none (Lean unchanged)

**Propositions:** none (Lean unchanged)

**Removed / renamed:**
- `LectureNote/notes.tex` → `LectureNote/main.tex`.
- `LectureNote/lecture1–9.tex` → `LectureNote/transcript/lecture1–9.tex`. They are kept as the
  source archive and are no longer part of the PDF.

**Misc:**
- New rule: `LectureNote/X/Y.tex` mirrors `CommHyp/X/Y.lean`. The full tree, written and
  planned, is kept in `LectureNote/CONTENTS.md`, along with an index of the entries in each
  written file and the Lean declarations deliberately left out of the note.
- Written note files. Part I mirrors the existing code: `FinDist.tex`, `Game.tex`,
  `Revelation.tex`, 29 entries with their Lean blocks. Part II, not yet formalized:
  `Decision/Problem.tex`, `Information/Experiment.tex`, `Communication/Game.tex`,
  `Persuasion/Basic.tex`, `Persuasion/Robust.tex`, 18 entries copied verbatim from the
  transcript. Examples and remarks are dropped unless needed; the 5 remarks kept say why in a
  comment.
- `LectureNote/tools/sync_lean.py`: copies every `leancode` block from the Lean source.
  Definitions are copied in full, with tactic proofs of side conditions shown as `by ⋯`;
  theorems are copied as statements only. It reports Lean declarations missing from the note;
  `--check` makes it fail instead of writing.
- `preamble.tex`: added `\src{Ln}` (source lecture tag), `\filemap` (file header naming the
  mirrored Lean file), and line wrapping in `leancode` (`fvextra`). Lean names in `\leanref` are
  printed verbatim (`\detokenize`). `latexmkrc` now builds `main.tex` only, and runs LuaLaTeX even when called as `latexmk -pdf`
  (VS Code LaTeX Workshop's build on save). `.vscode/settings.json`: LaTeX Workshop output
  directory set to `out/`.
- `README.md`: `LectureNote/` layout updated.

- Title page: sources removed from the author line; a References section at the end cites only
  Kamenica's lecture notes. File headers (`\filemap`) cite it automatically when they list
  lectures, and show no Sources row otherwise. Myerson/Forges mentions removed from
  `Game.tex` and `Revelation.tex`.

- Front matter: the title page, the contents, and the new file map each start on their own
  page. In the contents, sections are indented under parts and subsections under sections
  (`tocloft`).
- Parts regrouped: I Mathematical preliminaries (`FinDist`), II Games and the revelation principle
  (`Game`, `Revelation`), III Information design. File paths are unchanged.
- File map (`generated/filemap.tex`): the tree of the Lean files covered by the note, with each
  file's note section (linked) and formalized count. `sync_lean.py` generates it from `main.tex`
  and the Lean files. `\filemap` now also sets the label `file:<path>` that the map links to.
- `CONTENTS.md`: tree regrouped into the same three parts.

**Status:** `sync_lean.py --check` OK (every declaration accounted for). `latexmk` passes:
12 pages, no errors, warnings, or overfull boxes.

---

## 2026-12-07 — Lecture note; remove blueprint

**Definitions:** none

**Propositions:** none

**Removed / renamed:**
- Deleted `blueprint/` (leanblueprint sources and generated site), at the user's request. It is
  replaced by the lecture note.
- Renamed (by the user) `information_econ_lectures/` → `ref-information_econ_lectures/`, then
  moved it into `reference/` (now `reference/ref-information_econ_lectures/Lecture1–9.pdf`).
  `reference/` also holds `ref-GameTheoryLectureNotes/` (two PDFs).

**Misc:**
- Added `LectureNote/`: a LaTeX lecture note of all definitions and results in Kamenica's
  Lectures 1–9 (`notes.tex`, `preamble.tex`, `lecture1–9.tex`; build with `latexmk notes.tex`,
  LuaLaTeX, output in `LectureNote/out/`). Every formalized entry will be followed by its Lean
  declaration name and full Lean statement (one-to-one correspondence).
- `README.md`: file layout updated (blueprint removed, `LectureNote/` added,
  `reference/` added).
- Lectures 1–9 transcribed: 171 labelled entries (definitions, theorems, propositions, claims,
  remarks, examples). Typos and gaps in the source are flagged as `% NOTE:` comments, not fixed.
  Known false statement: Lecture 6's non-common-priors claim (`claim:L6-non-common-priors-martingale`)
  fails as written; it holds under the receiver's induced distribution of posteriors (see the NOTE).

**Status:** `latexmk notes.tex` passes: 28 pages, no errors, warnings, or undefined/duplicate labels.

---

## 2026-12-07 — Remove InfoEcon

**Definitions:** none

**Propositions:** none

**Removed / renamed:**
- Deleted `InfoEcon/` (`Design.lean`), at the user's request. It had been written without
  declaration-by-declaration approval, and it imported the deleted `CommHyp.Persuasion`.
  Information design will be rebuilt under the approval workflow in `CLAUDE.md`.

**Misc:**
- `lakefile.toml`: removed the `InfoEcon` library entry.
- `README.md`: removed `InfoEcon` from the file layout.
- Still open: `CommHyp.lean` imports the five deleted files, so `lake build CommHyp` fails.

---

## 2026-12-07 — Toolchain install, docs, rewind of five files

**Definitions:** none (after the rewind)

**Propositions:** none (after the rewind)

**Removed / renamed:**
- Added and then rewound (deleted): `CommHyp/Expectation.lean`, `PureDeviation.lean`,
  `FinDistMathlib.lean`, `CheapTalk.lean`, `Persuasion.lean`. These had not been reviewed
  declaration by declaration.

**Misc:**
- Installed elan 4.5.0 (`~/.elan`), Lean v4.34.1, and the prebuilt Mathlib cache (`.lake/`).
- `README.md`: added "Install from scratch" and "File layout".
- `CLAUDE.md`: created; every declaration needs approval before it is written.
- `HISTORY.md`: created (this file).
- `lakefile.toml`: registered the `InfoEcon` library (`InfoEcon/Design.lean`).
- Added `information_econ_lectures/Lecture1–9.pdf` (Kamenica, *Topics in Information Economics*).
- Open problem: `CommHyp.lean` still imports the five deleted files, and `InfoEcon/Design.lean`
  imports the deleted `CommHyp.Persuasion`, so `lake build` currently fails.

**Status:** `lake build CommHyp` passed (FinDist, Game, Revelation), before the five files were added.

---

## 2026-11-19 — Baseline: revelation principle complete

**Definitions:**
- `FinDist.lean`: `FinDist` (weights `w`, `nonneg`, `sum_one`); `FinDist.pure`, `bind`, `map`,
  `E` (expectation), `pi` (independent product of a family), `prod` (product of two);
  notation `>>=`, `⊚`, `<$>`, `𝔼[g ; μ]`, `⨂`, `⊗`.
- `Game.lean`: `BayesGame` (prior `p`, payoffs `u`); `Device` (signal distribution `q` given
  messages); `ReportRule`, `ActionRule`, `PureStrat`; `MixStrategyProfile`; `play`, `outcome`,
  `payoff`; `IsCommunicationEq`; `IsCommunicationEqOutcome`; `DirectDevice`; `truthful`,
  `truthfulProfile`.
- `Revelation.lean`: `canonical` (direct device built from `d` and `π`); `deviate`, `deviateMixed`.

**Propositions:**
- `FinDist.lean`: monad laws `bind_assoc`, `bind_comm`, `pure_bind`, `map_id'`, `pi_pure`,
  `bind_map`, `map_bind`, `map_map`, `prod_bind`; `pi_update_bind` (player `i`'s draw can be
  split off), with helpers `_sum_pi_split`, `_pi_weight_split`, `_pi_update_weight_split`,
  `_update_split`, `_sum_out`.
- `Revelation.lean`: `canonical_truthful_outcome_equivalence`,
  `canonical_deviation_outcome_equivalence` (helpers `_resample_bind`, `_play_canonical_update`,
  `_play_deviate`); `revelation_principle_canonical`, `revelation_principle`,
  `revelation_principle_iff`.

**Status:** builds, 0 sorry (commit `89138e3`).
