# History

Newest entry first. Each entry records definitions and propositions added, changed, or removed,
plus successful builds and other changes (versions, docs). Proof-only changes are not recorded.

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
