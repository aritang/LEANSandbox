# History

Newest entry first. Each entry records definitions and propositions added, changed, or removed,
plus successful builds and other changes (versions, docs). Proof-only changes are not recorded.

---

## 2026-12-10 — Report: final-pass fixes (user: "fix the inconsistency — summary is correct"; "cite the exact script (like auto pull, not an AI pull)"; "YES fix the overclaim"; "Reference it")

**Definitions:** none (see the two entries below for Lean).

**Propositions:** none.

**Misc:**
- `Report/report.tex`:
  - §1.2 is titled "(model in Lean; theorem stated, proof to be revised)", and the reduction
    bullet reads "(stated in Lean with `sorry`; proof to be revised)", as in the Summary.
    Conservation: "(proved in Lean; drafts awaiting my review)".
  - Section 3, part 3 names `NoteTools/sync_lean.py`: on every build it copies each declaration
    *the note refers to* (was "every Lean declaration") from the Lean source. It says that this
    is an automatic copy by the script, not by AI, that the drafts are copied by
    `NoteTools/fill_drafts.py`, and that the script lists unmentioned declarations.
  - Figure 1 is now referenced in §1.1.
  - Both figures re-extracted from the rebuilt note. Figure 2's `FinDist.map` box is green; the
    caption is updated ("Green boxes are approved declarations; grey is a quote from Mathlib").
  - The file tree lists `QueueCompetitionDrafts/`.
- Not changed (user): the author placeholder (later), part 1 of Section 3.

**Status:** `cd Report && latexmk` passes with no warnings; 6 pages.

---

## 2026-12-10 — `FinDist` approved (user: "APPROVE all the FinDist")

**Definitions:** unchanged; approval marks added (comment lines only).

**Propositions:** unchanged; approval marks added.

**Misc:**
- `CommHyp/CommHypLean/FinDist.lean`: the mark `-- APPROVED (user, 2026-12-10)` sits above
  every declaration (the structure `FinDist`; `pure`, `bind`, `map`, `E`, `pi`, `prod`; the six
  notations; the monad laws; `pi_update_bind` and its helpers) and above the file's first
  `variable` line. That is 29 marks. With this, all 20 definitions behind the statement of
  `revelation_principle_iff` are approved.
- `NoteTools/sync_lean.py`: a notation keeps its own approval mark and is still shown in the box
  of the definition above it (the copy steps over the mark).
- `CommHyp/CommHypNote/FinDist.tex`: its 8 Lean boxes are green; content unchanged.

**Status:** `lake build` passes. `sync_lean.py --check` is OK for both notes, and the note builds
with no warnings.

---

## 2026-12-10 — Queue drafts in the repository, as a separate library (user: "put the drafts in the repository (main)")

**Definitions:** none approved or changed. The drafts, unapproved, are now in the repository
apart from the library: `QueueCompetition/QueueCompetitionDrafts/` holds `Problem.lean` (was
the scratchpad `phase1/Base_v3.lean`), `Conservation.lean`, `HistoryPolicy.lean` and
`Reduction.lean`.

**Propositions:** none changed. In the drafts: 14 declarations use `sorry` and 15 depend on one
(`#print axioms`), as the note says.

**Misc:**
- New library `QueueCompetitionDrafts`:
  - `srcDir = "QueueCompetition"`; root `QueueCompetition/QueueCompetitionDrafts.lean`, with a
    module docstring saying what the drafts are.
  - Not a default target: plain `lake build` still builds only approved code. Build it with
    `lake build QueueCompetitionDrafts`; it compiles.
  - The drafts import each other (`QueueCompetitionDrafts.Problem`, …). The library
    `QueueCompetitionLean` never imports them.
- New `NoteTools/fill_drafts.py`, moved from the session scratchpad. It fills the queue note's
  draft boxes from the drafts and decides purple boxes by running `#print axioms` (via
  `lake env lean`) on every draft name. `--check` reports OK: no box changed.
- Queue note: every sentence that said the drafts are "outside the repository" or "not in the
  repository yet" now names the library `QueueCompetitionDrafts`. Changed: `main.tex` (comments,
  the paragraph on the kinds of Lean blocks, "Current state"), the Status paragraphs of
  `Conservation.tex`, `HistoryPolicy.tex`, `Reduction.tex` and `Problem.tex` ("in the library"),
  and `CONTENTS.md` (how to build and fill the drafts).
- `README.md` (layout, NoteTools) and `CLAUDE.md` (Toolchain) describe the drafts library and
  `fill_drafts.py`.
- Committed on `main`.

**Status:** `lake build` and `lake build QueueCompetitionDrafts` pass. `fill_drafts.py --check`
is OK, `sync_lean.py --check` is OK, and the queue note builds with no warnings.

---

## 2026-12-10 — Report: slides in the file tree (user: "add the slides line to the report tree")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`: the file tree lists `CommHypSlides/` (presentation slides) under
  `CommHyp/`, after `CommHypNote/`.

**Status:** `cd Report && latexmk` passes with no warnings.

---

## 2026-12-10 — Slides moved into the CommHyp folder (user: "yes move it to CommHyp/CommHypSlides. Built leftover is fine to keep")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Removed / renamed:**
- `CommHypLEANSynced/` → `CommHyp/CommHypSlides/` (`git mv`). These are the Beamer slides "The
  Revelation Principle in Lean 4" (MATH 36610, November 2026): `slide.tex`, `ariana.sty`,
  `bibfiles/`, and `out/` with its build files, all kept as they were. `slide.tex` refers to no
  file outside its folder, so the move does not affect its build; not rebuilt.

**Misc:**
- `README.md`: the slides are listed under `CommHyp/`.
- `.vscode/settings.json`: the comment names the slides instead of the old folder.
- `Report/report.tex` unchanged (its tree does not list the slides).

---

## 2026-12-10 — One folder per problem: Lean library and note side by side; shared `NoteTools/`; root imports fixed (user: "rename CommHyp as CommHypLEAN ... move CommHypLEAN and CommHypNote into CommHyp. Same for QueueCompetition"; then "YES, GO (Lean spelling) and other recommendation")

**Definitions:** none changed. Only `import` lines and module comments (`/-! … -/`) changed in
the Lean files. Declaration names come from `namespace`, not from module names, so every
declaration and every approval mark is unchanged.

**Propositions:** none changed.

**Removed / renamed** (all with `git mv`):
- `CommHyp/` (Lean) → `CommHyp/CommHypLean/`; `CommHyp.lean` → `CommHyp/CommHypLean.lean`;
  `CommHypNote/` → `CommHyp/CommHypNote/`.
- `QueueCompetition/` (Lean) → `QueueCompetition/QueueCompetitionLean/`; `QueueCompetition.lean` →
  `QueueCompetition/QueueCompetitionLean.lean`; `QueueCompetitionNote/` →
  `QueueCompetition/QueueCompetitionNote/`.
- `CommHypNote/tools/sync_lean.py` → `NoteTools/sync_lean.py`; `CommHypNote/preamble.tex` →
  `NoteTools/preamble.tex` (shared by both notes).
- The libraries are renamed: `CommHyp` → `CommHypLean`, `QueueCompetition` → `QueueCompetitionLean`.
  Their modules are renamed with them (`CommHyp.FinDist` → `CommHypLean.FinDist`, …).

**Misc:**
- Lean side:
  - `lakefile.toml`: each library has `srcDir` set to its problem folder and globs
    `CommHypLean.*` / `QueueCompetitionLean.*`; `defaultTargets = ["CommHypLean",
    "QueueCompetitionLean"]`.
  - Imports updated in the 6 Lean files: `CommHypLean.*`, and `QueueCompetitionLean.Problem`
    imports `CommHypLean.Countable.Distribution`.
  - The root `CommHypLean.lean` now imports the six existing modules. It used to import the
    five files deleted on 2026-12-07, which had made plain `lake build` fail. It also has a
    module docstring now.
- `NoteTools/sync_lean.py`:
  - it finds the root from `NoteTools/`, and its default note is `CommHyp/CommHypNote/`;
  - the file map groups by library folder, i.e. the folder with a same-named root file beside
    it;
  - it writes the CONTENTS.md path as `\path{…}`.
- Notes:
  - Each note's `latexmkrc` calls `NoteTools/sync_lean.py --note <its folder>`; each `main.tex`
    inputs `../../NoteTools/preamble`.
  - 305 path updates across both notes and their CONTENTS.md: note paths, Lean file paths,
    module names, `file:` labels and `\ref`s. Library names in the text became `CommHypLean`
    and `QueueCompetitionLean`.
  - `\filemap` now wraps long paths (`tabularx` with `\nolinkurl`; preamble loads `tabularx`).
    Long `\texttt` paths in the two `main.tex` files became `\path{…}`. The queue note's
    draft table names files only. Result: no overfull boxes.
- Paths and commands updated in: `.gitignore` (the transcript path, checked still ignored),
  `CLAUDE.md` (Toolchain), `README.md` (layout tree and build commands), `.vscode/settings.json`
  (comment).
- `Report/report.tex`:
  - the file tree shows the new structure (user), and the sentence below it now reads "Each
    problem gets its own folder … with a Lean library and a LaTeX note"; paths updated;
  - both figures re-extracted from the rebuilt note. Figure 2 is now the pushforward row
    (page 6), because the point-mass row now breaks across pages 5–6.
- Outside the repository:
  - the queue note's draft filler (`fill_drafts.py`) uses `NoteTools/` and the new draft
    paths; tested, OK, no change to the note;
  - the four draft Lean files import the new module names; not recompiled.

**Status:** plain `lake build` passes (both libraries). `#print axioms revelation_principle_iff`
lists only `propext`, `Classical.choice` and `Quot.sound`. `sync_lean.py --check` is OK for both
notes. Both notes and the report build with no errors, undefined references or overfull boxes.

---

## 2026-12-10 — `LectureNote/` renamed `CommHypNote/` (user: "rename LectureNote as CommHypNote")

**Definitions:** none (Lean unchanged; no Lean file mentioned the folder).

**Propositions:** none.

**Removed / renamed:**
- `LectureNote/` → `CommHypNote/` (`git mv`, so git records it as a rename). The pair
  `CommHyp/` ↔ `CommHypNote/` now matches `QueueCompetition/` ↔ `QueueCompetitionNote/`.
  Ignored contents (`out/` build files, `transcript/`) moved with it.

**Misc:**
- References updated, 79 in all. Only the standalone name was replaced, so
  `ref-GameTheoryLectureNotes` is unchanged.
  - the note's own files: each `.tex` header comment and `\filemap` argument, the
    `file:CommHypNote/...` labels and the `\ref`s to them, `main.tex`, `preamble.tex` comments,
    `CONTENTS.md`;
  - `CommHypNote/tools/sync_lean.py`: the default note folder `ROOT / "CommHypNote"`, the
    docstring, the GENERATED headers;
  - `QueueCompetitionNote/`: `latexmkrc` (path to the sync tool), `main.tex`
    (`\input{../CommHypNote/preamble}`, text, bibliography), `CONTENTS.md`, `generated/`;
  - `.gitignore` (`/CommHypNote/transcript/`, checked: the transcript is still ignored),
    `.vscode/settings.json`, `README.md`, `Report/report.tex` (file tree, a comment).
- Not changed: the older entries of this file, which keep the name the folder had at the time.
- Outside the repository: the queue note's draft filler (`fill_drafts.py`, session scratchpad)
  now imports the sync tool from `CommHypNote/tools/`; tested, no change to the note.
- Committed with it, two edits of the user's own in `Report/report.tex`: the queue theorem "is
  stated but to be revised and proved"; "The project files are organized as follows".

**Status:** `sync_lean.py --check` OK for both notes; `cd CommHypNote && latexmk`,
`cd QueueCompetitionNote && latexmk`, `cd Report && latexmk` pass with no undefined references
or warnings.

---

## 2026-12-10 — Report: pointer in part 4 deleted; typos fixed in the lessons (user: "yes delete it and fix the typos")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`, Section 3 part 4: "Section 4 gives an example" deleted (the example is
  gone).
- Section 4, the user's lesson text with typos fixed and the wording kept:
  - "in lean" → "in Lean";
  - "LEAN helps tremendously. And there are tones of nontrivial example I come along the way" →
    "Lean helps tremendously, and I came across tons of nontrivial examples along the way";
  - "I go over ... --- took a full caffeinated morning" → "I went over ... one by one. It took a
    full caffeinated morning";
  - "Eg finite distributions FinDist I implemented myself bridge to ... then gives" → "For
    example, the finite distributions FinDist that I implemented myself are bridged to
    Mathlib's PMF, which then gives the countable case".

**Status:** `cd Report && latexmk` passes with no warnings.

---

## 2026-12-10 — Report: citations removed; the user's own edits (user: "remove all the citations")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`: the last `\cite{Myerson1982, Forges1986}` is removed from the Summary.
  The report now has no citations and no bibliography.
- Committed with it, the user's own edits:
  - the bibliography and the Kamenica citation are removed;
  - the Structure paragraph became "File structure of the project", with the tree first;
  - part 1 of Section 3 is reworded;
  - Section 4: "What is still open" is removed, and the lessons are rewritten (the ledger
    example is gone).
- Still open: Section 3 part 4 says "Section 4 gives an example", but Section 4 no longer has
  one.

**Status:** `cd Report && latexmk` passes with no warnings; 5 pages.

---

## 2026-12-10 — Report: "Next" as a \paragraph heading (user)

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`, Section 4: `\noindent\textbf{Next.}` became `\paragraph{Next.}`. All three
  blocks of the section now use the same heading style.

**Status:** `cd Report && latexmk` passes with no warnings.

---

## 2026-12-10 — Report: "Lessons" and "What is still open" as \paragraph headings (user)

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`, Section 4: `\noindent\textbf{Lessons.}` and
  `\noindent\textbf{What is still open.}` became `\paragraph{...}`. "Next." is unchanged.

**Status:** `cd Report && latexmk` passes with no warnings.

---

## 2026-12-10 — Report: "What is still open" and "Next" rewritten (user: "bullets are too vague"; the user's list of open items and next steps)

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`, Section 4:
  - "What is still open" now has the user's two items.
    1. Proofs I could not write myself: so far, the formalized results have proofs the user can
       follow on paper. The test is a theorem beyond that, where the review of statements
       carries more weight.
    2. More effort on auditing statements: 20 definitions take a morning, and the queue drafts
       hold more than three times as many.

    Removed: the three bullets on approval marks (a mark is only a comment; it does not record
    what was checked) and on AI reviews.
  - "Next":
    - Short term: finish the two formalizations (information economics, following Kamenica's
      lectures, and the queue competition model).
    - Long term: find economic problems that are good for Lean, glossed as "statements short
      enough to audit, with proofs long enough that Lean's checking pays off".

    Removed: the robust version of persuasion, and the queue steps.

**Status:** `cd Report && latexmk` passes with no warnings.

---

## 2026-12-10 — Report: lesson 3 retitled (user)

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`, Section 4: lesson 3 is "Write my own small library, then generalize it by
  bridging to Mathlib" (was "Start concrete, then generalize through a bridge"). Body unchanged.

**Status:** `cd Report && latexmk` passes with no warnings.

---

## 2026-12-10 — Report: lesson 2 quotes the number of definitions to approve (user: "Just quote how many definitions I should go over one by one to approve. It takes a caffenated morning")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`, Section 4, lesson 2 "Review cost sits in the definitions": approving the
  statement of the revelation principle means going over its 20 definitions one by one, which
  takes a caffeinated morning (actual work). It is the only part Lean cannot do, and it makes
  proofs written by Claude Code affordable.
- Removed: the line counts (800 and 100) and the hindsight sentence on `FinDist`.

**Status:** `cd Report && latexmk` passes with no warnings.

---

## 2026-12-10 — Report: lesson 1 with one example explained (user: "resolving the ambiguities often surface important assumptions or question that mattered"; "Maybe just show one but explain clearly")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`, Section 4, lesson 1:
  - It now says that "resolving the ambiguities often surfaces important assumptions or questions
    that matter".
  - The four short examples are replaced by one, explained. The verbal ledger rule ("a free slot
    at or below the slot that FCFS would give it") must name one slot in Lean. Read as the
    lowest, it is FCFS; the ledger's idea is the highest free slot that still beats FCFS's
    offer, which led to the four explicit cases.
- Section 3, part 4: the ledger bullet is removed (it would repeat lesson 1) and replaced by a
  pointer to Section 4. Part 4 is now prose without bullets.

**Status:** `cd Report && latexmk` passes with no warnings.

---

## 2026-12-10 — Report: lesson 1 reframed as ambiguity in economic language (user: "isn't it just — LEAN is very good at identifying KEY ambiguity in language in economics?")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`, Section 4, lesson 1 is now "Lean is very good at exposing the key
  ambiguities in economic language" (was "Formalizing found problems in the models, not in the
  proofs"). "Exposing", not "identifying": making a definition precise forces the ambiguity
  out. Each example is now the ambiguous phrase and the question it left open:
  - the ledger rule's "a free slot at or below FCFS's offer";
  - "the relabelling is one-to-one";
  - "expected payoff" on a countable space;
  - `μ(·|t)`.

**Status:** `cd Report && latexmk` passes with no warnings.

---

## 2026-12-10 — Report: Lessons rewritten (user: "Lessons are bad they don't tell anything")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`, Section 4: the four generic lessons are replaced by three specific claims,
  each with its evidence.
  1. Formalizing found problems in the models, not in the proofs:
     - FCFS failed the user's own condition on service rules (`0 - 1 = 0`);
     - the verbal ledger rule was ambiguous, and in one reading it was just FCFS;
     - an expected payoff on a countable space could silently be 0;
     - the notation `μ(·|t)` hid the device and the strategies.
  2. Review cost sits in the definitions: the revelation principle uses three files (787 lines),
     and trusting its statement means reading the 20 definitions it rests on (about 100 lines).
     Hindsight: mark approvals from the first day (the `FinDist` definitions are not yet
     approved).
  3. Start concrete, then generalize through a bridge (`FinDist` → `PMF`).
- Dropped: "Review statements first", "Unreviewed output is a liability" (the five-files
  episode), and "Lean's conventions are modelling questions", which repeated Section 2.

**Status:** `cd Report && latexmk` passes with no warnings; 6 pages.

---

## 2026-12-10 — Report: "What is still open" moved to Section 4 (user)

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`:
  - "What is still open" (its three bullets unchanged) moved from the end of Section 3 into
    Section 4, between the lessons and "Next".
  - Section 4 now has three labelled blocks: Lessons, What is still open, Next.

**Status:** `cd Report && latexmk` passes with no warnings.

---

## 2026-12-10 — Report: Section 3 parts 2 and 3 cut down (user: "every statement ... is marked ... AI are configured to write the lean code READABLE. DONE!"; "3 Natural Language against code")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`, Section 3:
  - Part 2 "Statements: my approval" is now two sentences. Every definition and theorem that
    Claude Code writes is either marked `-- APPROVED (user, date)` or unmarked (= not yet
    approved). Claude Code is configured in `CLAUDE.md` to write readable Lean.
    - Written as "unmarked", not "marked 'unapproved'": the repository has no explicit
      "unapproved" label.
    - Removed: the statement-first rule, the 20 definitions behind the main theorem, and the
      episode of the five deleted files.
  - Part 3 is "Natural language against code" (was "Prose against code: the note"), in three
    sentences: mirroring; the script that copies and colours; the note cannot misquote the code
    (Figure 2). Removed: the file-pattern example, the bullet list of colours, the list of
    unmentioned declarations, the blueprint sentence.
- Lessons: the bullet "Unreviewed output is a liability" now tells the five-files episode
  itself, because part 2 no longer does.

**Status:** `cd Report && latexmk` passes with no warnings; 6 pages.

---

## 2026-12-10 — Report: Section 3 part 1 cut to one line (user: "Just make it one line ... it's standard")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`: part 1 is now "Proofs: nothing left unproved. `#print axioms` shows that
  the main theorem rests only on Lean's three standard axioms, with no `sorry` anywhere below
  it." Removed: the explanation of `sorry` and `sorryAx`, the code block with the output, and the
  sentence on the drafts.

**Status:** `cd Report && latexmk` passes with no warnings.

---

## 2026-12-10 — Report: "writes the tooling to my specification" made concrete (user: "I don't get it")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`, Section 3 opening: "Claude Code drafts the definitions and proofs. It also
  wrote the script that copies the Lean code into the note (part 3 below); I decided what the
  script should do." (was "... and writes the tooling to my specification").

**Status:** `cd Report && latexmk` passes with no warnings.

---

## 2026-12-10 — Report: computations no longer mentioned; Section 3 part 1 rewritten (user: "JUST DON'T mention anything about the computation for now"; "Proofs: the kernel — even I don't know what it means")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`:
  - Every mention of numerical computations is removed: "runs numerical experiments" in the
    roles; the brute-force bullet and "numerical checks" in part 4, now titled "The model:
    tested by formalizing".
  - The word "kernel" is replaced by "Lean" (Summary, Section 3 opening, Lessons).
  - Section 3 opening: "Lean checks every proof, but it cannot check that a statement says what
    I mean". The roles now read "review each definition and statement before approving it".
  - Part 1 is "Proofs: checking that nothing is left unproved". It explains `sorry` (an
    unproved step that Lean only warns about), the case of a lemma with `sorry` below a
    complete-looking theorem, and how `#print axioms` catches both (`sorryAx`).
  - Fixed: `#print` rendered as `##print`.
  - Included: the user's own edits (the line with the note PDFs and the sentence on the queue
    drafts are commented out).
- `QueueCompetitionNumerics/` (copies of the three brute-force scripts, made under the
  approved option 1) is in the working tree, not committed, until the user decides.

**Status:** `cd Report && latexmk` passes with no warnings; 7 pages.

---

## 2026-12-10 — Report: statement-first rule reworded (user)

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`, Section 3, "Statement first": "Claude Code shows each statement, together
  with an explanation of it in natural language" (was "with a one-line economic meaning").

**Status:** `cd Report && latexmk` passes with no warnings.

---

## 2026-12-10 — Report: Section 3 is "Workflow design that surfaces the trust decisions" (user)

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`: Section 3 retitled. The user proposed "... surface all the trust
  decisions". It became "surfaces" (the subject is singular), and "all" was dropped because the
  section's "What is still open" lists decisions that are not recorded yet.
- The opening now says that the workflow makes each decision about trust visible (what is
  trusted, on what grounds, who decided). Each part "surfaces one kind of trust decision" (was
  "secures one link").

**Status:** `cd Report && latexmk` passes with no warnings; 7 pages.

---

## 2026-12-10 — Report: Section 3 reorganized as "Workflow design that builds trust" (user)

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`, Section 3 (was "Workflow and trust"):
  - It opens with the gap: the kernel checks proofs, but not statements. The roles of Claude
    Code and the user are now one sentence (was "Who did what").
  - Five numbered parts, each named by what it secures:
    1. proofs: the kernel (`#print axioms`);
    2. statements: approval (the rules of `CLAUDE.md`, the 20 definitions behind the main
       theorem, the rewind as evidence);
    3. prose against code: the note (mirroring, `sync_lean.py`, colours, Figure 2);
    4. the model: checks before proofs (the ambiguity in the ledger rule, the brute-force
       numbers, paper-only results);
    5. decisions: the record (`HISTORY.md`).
  - Closes with "What is still open".
  - Content unchanged apart from the reordering.

**Status:** `cd Report && latexmk` passes with no warnings; 7 pages.

---

## 2026-12-10 — Report: Section 2.3 removed (user: "Proofs stored inside definitions — doesn't make sense at all")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`:
  - Removed §2.3 "Proofs stored inside definitions" (the draft `ServiceRule` structure and its
    explanation).
  - Section 2 is now "Two formalization choices" (distributions; junk values).
  - The ℕ-subtraction bullet no longer points to §2.3. It now says that the condition asks only
    for one-to-one on the slots that remain after a service.

**Status:** `cd Report && latexmk` passes with no warnings; 7 pages.

---

## 2026-12-10 — Report: Section 1 retitled (user)

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`: Section 1 is "The two economic problems being formalized" (was "What is
  formalized").

**Status:** `cd Report && latexmk` passes with no warnings.

---

## 2026-12-10 — Report: shorter note on the queue drafts (user: "too much detail. What should the professor know?")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`, Structure paragraph: the sentence with the draft counts (72 definitions,
  14 proved, 15 with `sorry`) became "Most of the queue code is still in drafts awaiting my
  review. The queue note shows them, but the repository holds only the approved part."

**Status:** `cd Report && latexmk` passes with no warnings.

---

## 2026-12-10 — Report: "Each problem gets a Lean library" (user)

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`, the Structure paragraph: "The project has two Lean libraries, ..." became
  "Each problem gets a Lean library: `CommHyp/` ... and `QueueCompetition/` .... Each library
  has a LaTeX note that mirrors it file by file."

**Status:** `cd Report && latexmk` passes with no warnings.

---

## 2026-12-10 — Markdown report and PNG figures deleted; build commands out of the report (user: "delete REPORT.md and the old PNG figures"; "Delete ... To check ... and the lake code")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Removed:** `Report/REPORT.md`, `Report/figures/note-revelation.png`,
`Report/figures/note-two-columns.png`. The LaTeX report (`Report/report.tex`) and its PDF figures
replace them.

**Misc:**
- `Report/report.tex`: the "To check, from the repository root:" line and its block of `lake`
  commands, after the file tree, are deleted.

**Status:** `cd Report && latexmk` passes with no warnings; 8 pages.

---

## 2026-12-10 — Report: seminar citation removed; file tree trimmed (user: "remove the seminar citation too"; "TOO MUCH information on the right hand side")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`:
  - The citation of the queue model's source is removed from the Summary, and its
    bibliography entry is deleted. The report no longer mentions the seminar.
  - The file tree now shows only where the mathematics lives, and that each Lean library has a
    note mirroring it, with a few words per line. Removed: the status labels, page counts,
    `tools/sync_lean.py`, `Report/` and `reference/`.

**Status:** `cd Report && latexmk` passes with no warnings; 8 pages.

---

## 2026-12-10 — Report: three representative formalization choices; file tree in the Summary (user: "choose several representative ones (3-4)"; "Don't mention seminar"; "delete [the table] ... show the content (file tree txt)")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`, Section 2 is now "Three formalization choices":
  1. distributions: own `FinDist` (structure shown) or Mathlib's `PMF`, and the bridge between
     them;
  2. junk values: infinite sums, `sSup ∅`, subtraction on ℕ, limits;
  3. proofs stored inside definitions: the draft `ServiceRule` structure shown, and how FCFS's
     `0 - 1 = 0` surfaced through its `reassign_injOn` field.

  Dropped: strategies and equilibrium, continuous time, and statements following Lean.
- §1.2: no mention of the seminar. The question is the best response to FCFS (not known); the
  ledger rule is "one candidate that has been studied". Removed: "like a revelation principle,
  but ...". The Summary keeps the citation for the model but no longer says "seminar".
- §1.3 "What is proved where" (the table) deleted. The Summary ends with a "Structure"
  paragraph and an annotated file tree with the status of each file, then the build command.
- `\emergencystretch` set to avoid overfull lines around long paths.

**Status:** `cd Report && latexmk` passes with no warnings; 8 pages.

---

## 2026-12-10 — Report cut to four sections; wording fixes (user: "section 1-5 are a little too verbose ... maximize 4 sections")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/report.tex`, the user's wording:
  - "Claude Code" (was "An AI assistant (Claude Code)");
  - reviewing each definition and statement "with the aim of approving all of them (not all are
    approved yet)";
  - "Two principles guide what I choose to focus my work on";
  - "My time to check the model formulation and the Lean definitions is the scarce input".
- Body cut from six sections to four:
  1. What is formalized, with the table of what is proved where and the build command;
  2. Formalization choices;
  3. Workflow and trust (the old workflow and trust sections);
  4. Lessons and next steps.
- Dropped: the trust table, the reading-guide section, the build commands for the notes, and
  the nested bullets of the setting. The status table is merged to six rows. The rules now say
  that code written ahead of review (the information-design definitions) stays grey.
- `Report/REPORT.md` no longer matches the LaTeX source (its deletion awaits the user).

**Status:** `cd Report && latexmk` passes with no warnings; 7 pages (was 10).

---

## 2026-12-10 — Report in LaTeX, with vector figures (user: "write the report in latex so I can compile it ... pure pdf imports")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- New `Report/report.tex`: the report of the previous entry, in LaTeX. It is now the source
  of the report.
  - Same LuaLaTeX and font set-up as the notes (DejaVu Sans Mono with a fallback for Lean's
    Unicode). Lean code in green boxes.
  - New: a short bibliography (Myerson 1982, Forges 1986, Kamenica, Root) and a placeholder
    `\studentname` for the author.
- New `Report/latexmkrc` (LuaLaTeX, `out/`, `report.tex`) and `Report/.gitignore` (`out/` is
  ignored, except `out/report.pdf`, which is tracked). Build: `cd Report && latexmk`.
- Figures are vector PDF: pages 13 and 5 of `LectureNote/out/main.pdf` were extracted with
  Ghostscript to `Report/figures/note-revelation.pdf` and `note-two-columns.pdf`, then cropped
  in LaTeX with `trim`/`clip`.
  - Figure 1: Theorems 3.7–3.8 with their Lean statements.
  - Figure 2: the point-mass row of Part I, both columns.
- `README.md` links to `Report/out/report.pdf` and the source. Still in the repository:
  `Report/REPORT.md` and the PNG figures (deletion awaits the user's approval).

**Status:** `cd Report && latexmk` passes, with no warnings and no overfull boxes; 10 pages.

---

## 2026-12-10 — Report rewritten from a grader's point of view (user: "imagine you're the math professor ... Edit it")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Report/REPORT.md` rewritten. It now leads with the mathematics:
  - both results framed as "without loss of generality" reductions;
  - the revelation principle stated in mathematical terms, with its Lean statement and the
    idea of the proof;
  - the queue model and its results, each marked with where it is proved.
- New sections:
  - formalization choices and what Lean forced (junk values, truncated subtraction in FCFS's
    relabelling, liminf and limsup shares, continuous time, invariants as structure fields);
  - who did what, with two episodes (the rewind; the ambiguity in the ledger rule);
  - trust made concrete for `revelation_principle_iff`: the `#print axioms` output, and the 20
    definitions (about 100 lines) that a reader must check. Not yet marked: the `FinDist`
    definitions;
  - a table of what can be checked in the repository, as opposed to drafts and paper;
  - lessons.
- Dropped: counts of lines and process statistics. Figures renumbered: Figure 1 is the
  revelation principle, Figure 2 the two-column page.

**Status:** the build command in the report
(`lake build CommHyp.Revelation CommHyp.Countable.Distribution CommHyp.InformationDesign.Problem QueueCompetition`)
passes.

---

## 2026-12-10 — History rewritten: lecture notes removed from every commit (user: "remove their trace on github")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- Backup of the full old history: `~/LEANSandbox-history-backup-2026-12-10.bundle` (outside the
  repository; restore with `git clone <bundle>`).
- `git filter-branch` on `main` and `countable-distributions` removed
  `reference/ref-information_econ_lectures/`, `reference/ref-GameTheoryLectureNotes/` and
  `LectureNote/transcript/` from every commit. The files of the latest commit are unchanged, and
  the local copies are kept.
- Commits from 7 December on have new IDs (old → new): `4cd37d8` → `e7fe69d`, `13848ff` →
  `2a43a89`, `43e9464` → `036419f`, `8ab168c` → `ef2e064`, `552c6f5` → `7e437b1`, `405c45f` →
  `ac2f167`, `007187a` → `0fdfefc`, `3fb862c` → `a725ca5`, `827d262` → `73e27fc`. Earlier commits
  (up to `89138e3`) are unchanged. Citations in this file updated.
- `main` and `countable-distributions` force-pushed to GitHub. `main` still points to the
  rewritten 7 December commit (`e7fe69d`).

---

## 2026-12-10 — Lecture notes taken off GitHub (user: "ALL the lecture notes should not be online")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Removed from the repository (files kept locally, now in `.gitignore`):**
- `reference/ref-information_econ_lectures/Lecture1–9.pdf` (Kamenica's lecture notes).
- `reference/ref-GameTheoryLectureNotes/` (two PDFs).
- `LectureNote/transcript/lecture1–9.tex` (word-for-word transcription of Kamenica's
  lectures; the note builds without it).

**Misc:**
- `README.md`, `LectureNote/CONTENTS.md`, `Report/REPORT.md`: these are marked "local only".
- Still online: the files remained in older commits (they entered in `4cd37d8`, then the tip of
  `main`; `e7fe69d` after the rewrite of the next entry). Purged by that rewrite. Not touched:
  the seminar slide photos `reference/ref-queueCompetition/`.

**Status:** both notes build without the transcript; `sync_lean.py --check` OK.

---

## 2026-12-10 — Project report for the Lean course; references as submodules; note PDFs tracked (user: "push EVERYTHING to Github (maybe not other people's library)")

**Definitions:** none (Lean unchanged).

**Propositions:** none.

**Misc:**
- New `Report/REPORT.md` (with `Report/figures/`: two pages rendered from the lecture note):
  a short report for the course "Formalization for the working mathematician" on how the
  project is organized and why (two principles: intuition, cost of review). It covers the note
  leading with generated Lean boxes, the approval workflow with the AI assistant, record
  keeping, trust (work in progress), and effort and status. Draft for the user to revise.
- `.gitmodules` added. The three reference clones (`reference/ref-matheconlib`,
  `ref-matheconlib-pr450`, `ref-econlib-lyng`) were committed in `0fdfefc` (`007187a` before the rewrite) as bare git links
  without URLs. They are now proper submodules: links to the upstream repositories at the
  pinned commits, with no code copied.
- `LectureNote/.gitignore`, `QueueCompetitionNote/.gitignore`: `out/` is still ignored except
  `out/main.pdf`, so both PDFs are on GitHub.
- `README.md`: link to the report and the two PDFs at the top; `Report/` and the submodules
  added to the file layout.
- Found, not fixed (awaiting the user): `CommHyp.lean` still imports the five files deleted on
  2026-12-07 and lacks `Countable/Distribution`, `Information/Experiment`,
  `InformationDesign/Problem`. So `lake build CommHyp` (and CI) fails, though every file builds
  on its own. The queue drafts and `fill_drafts.py` exist only in a session scratchpad, not in
  the repository.

**Status:** each module of `CommHyp` and `QueueCompetition` builds on its own. Both notes build
(21 and 38 pages); `sync_lean.py --check` OK for both.

---

## 2026-12-10 — Queue note: slide-dependent sentences removed; tie-breaks a standalone assumption (user: "clean up the slide sentences")

**Definitions:** none in the repository (Lean unchanged).

**Propositions:** none.

**Misc:**
- `Problem.tex`: item 4 of `def:QueueCompetition-process` is now the standalone
  `ass:QueueCompetition-ties` (Tie-breaks; user); references to `U_n` point to it; the unused
  notation `ω` dropped.
- Slide-dependent sentences removed or restated as plain definitions (user rule: where the
  slides are vague, define it cleanly): the provenance paragraph of the introduction (now "based
  on [1]; main modelling choices are Assumptions ..."); every "our reading" marker; the slide-13
  glosses in the dynamics and the service rule; "Our addition"; the "Slides 12–13 define ... no
  equilibrium" sentence. Kept as plain statements: the independence of the service draws (now in
  the dynamics), that `ρ_q` sees only the remaining slots (FCFS and the ledger are not excluded),
  that the joining strategy conditions on the state only. `Δ(Y)` notation replaced by `PMF(Y)`.
- `HistoryPolicy.tex` intro and the draft `HistoryPolicy.lean` module docstring no longer cite
  slide 13. `main.tex`: "Open modelling choices" reduced to the one open question (random payoff
  limit). `CONTENTS.md` updated.
- Reviewed by three independent readers and a verifier (17 findings, 7 kept and applied).
- General state before the slot state (user: "state the general definition of state BEFORE
  slots and states; move it up if it's already written"): `def:QueueCompetition-history`
  (Histories, customers present `C_q(h)`) moved from `HistoryPolicy.tex` to `Problem.tex`, with
  its draft declarations `EventRecord`, `History`, `History.numArrivals`, `History.present`
  (moved in the drafts from `HistoryPolicy.lean` to `Problem.lean`; unchanged). New
  `def:QueueCompetition-general-state` (States: the history is the general state; a structured
  state is a summary updated event by event; using one, queues and customers act only on it;
  the slot state is the one of §1). `def:QueueCompetition-state` now presents slots as the
  structured state: a one-to-one labelling `ℓ_q : C_q → ℕ₀`, `S_q = ℓ_q(C_q)`. Drafts recompiled
  together: 0 errors, same 15 `sorry`-dependent declarations.

**Status:** queue note builds; `sync_lean.py --check` OK.

---

## 2026-12-10 — Queue model: first approved declarations written; idle-service assumption

**Definitions:** `QueueCompetition/Problem.lean` replaced (user: "yes replace it"). It now holds
only the approved `Queue`, `Queue.other`, `QueueProblem` (marked `-- APPROVED (user,
2026-12-10)`). Removed (earlier, unapproved version, superseded by the draft): the instances
`Fintype Queue`, `Fintype QueueEvent`, and `QueueEvent`, `QueueState`, `ServiceRule`, the old
`QueueProblem` (field `join`), `QueueProblem.arrive`, `serve`, `.eventWeight`, `.eventLaw`,
`.step`, `.stateLaw`, `.joinProb`, `.IsArrivalShare`, `.IsEquilibrium`, `ServiceRule.fcfs`,
`ServiceRule.ledger` (no theorems). The instance `Fintype Queue` awaits approval.

**Propositions:** none.

**Misc:**
- `Problem.tex`: the three blocks of `def:QueueCompetition-problem` are `\leanref` blocks
  (green); Status paragraph updated. The paragraph after `ass:QueueCompetition-idle` ("the slides
  do not say ...; in Lean it is the case of `serve` ...") deleted (user: confusing; where the
  slides are vague, define it cleanly).
- `main.tex` "Current state" and `CONTENTS.md` updated (repository holds the approved part; the
  draft of `Problem.lean` has 32 definitions left).

**Status:** `lake build QueueCompetition` passed.

---

## 2026-12-10 — Queue note: current state in `main.tex` (user: "update the current state of main.tex")

**Definitions:** none in the repository (Lean unchanged).

**Propositions:** none.

**Misc:**
- `QueueCompetitionNote/main.tex`: the introduction no longer says that every Lean block is
  generated by `sync_lean.py`; it now distinguishes repository code (copied by `sync_lean.py`,
  which also writes the file map and flags, and counts only repository code) from drafts (blue:
  complete proofs; purple: `sorry`, or uses a result with `sorry`). New front-matter section
  "Current state (10 December 2026)":
  - the repository holds only the earlier `QueueCompetition/Problem.lean`, not shown;
  - a table of the four draft files: 75 definitions, 14 results proved, 15 not proved yet
    (104 declarations, plus two instances);
  - what is proved in Lean, on paper with `sorry` statements, and on paper only;
  - next steps;
  - four open modelling choices: random payoff limit, what `ρ` sees, state-only joining,
    sources of FCFS / the ledger / the best-response problem.
- `QueueCompetitionNote/Problem.tex`: the instance `Fintype QueueEvent` (needed by
  `PMF.ofFintype` in `QueueProblem.eventLaw`) is now described; only `Fintype Queue` was before.
- `QueueCompetitionNote/CONTENTS.md`: tree entry of `main.tex`; "Current state" is maintained by
  hand.
- `QueueCompetitionNote/Problem.tex`, `def:QueueCompetition-problem`: the sentence "How customers
  choose a queue is not a primitive: it is an equilibrium" deleted (user: out of place in the
  environment's definition; the section introduction already says how customers choose).
- `Problem.tex`, `def:QueueCompetition-process`: arrivals and services reworded with a subject
  (user: "WHAT arrive with a Poisson process?"). New `ass:QueueCompetition-idle` (idle services
  are lost; service capacity is perishable), standalone, replacing the clause "a service event
  at an empty queue does nothing" (user); slides 12–13 do not cover it. Listed with the other
  assumptions in the section introduction.
- Approved (user, 2026-12-10): `Queue`, `Queue.other`, `QueueProblem` (the Lean blocks of
  `def:QueueCompetition-problem`). Marked `-- APPROVED` in the draft; the draft docstring of
  `QueueProblem` lost the sentence "How customers join is not part of the environment", as in
  the note. Approved drafts are shown green (`leancodeapproved`); `main.tex` says so. Not yet
  written into the repository: the old `QueueCompetition/Problem.lean` has a different
  `QueueProblem` (field `join`) that its other declarations use.
- Counts checked against `#print axioms` of the four drafts compiled together (0 errors;
  15 declarations depend on `sorryAx`).

**Status:** queue note builds (39 pages, no undefined references, no overfull lines).

---

## 2026-12-09 — Queue note, model section: verified second round of clarity fixes

**Definitions:** none in the repository (Lean unchanged).

**Propositions:** none.

**Misc:**
- The audit of `QueueCompetitionNote/Problem.tex` resumed on the revised text: five section
  merges and ten verifiers (one for necessity, one for accuracy, per section). 92 of the 214
  findings were already resolved by the first round. 56 issues were kept and 11 disputed (none
  dropped by both verifiers), 12 of them problems introduced by the first round.
- Applied: 55 kept issues plus 7 disputed ones (accuracy checker's wording), and a short Status
  paragraph. Highlights: the uniformization claim in the introduction corrected (it is
  conditional); every Lean block's notation explained where it appears (`deriving`, the
  `Fintype Queue` instance, `Function.update`, `Finset.erase`/`image`, `PMF.map`/`bind`,
  `Option.getD`, `PMF.support`, `Set.InjOn`, `ENNReal`, `Filter.liminf`/`limsup`, `sSup`);
  the tagged chain spelled out block by block; the wait defined without counting the customer
  "in the chain"; bind notation defined; the ledger's "worst matching slot" and the remark on
  the lowest slot corrected; slide attributions made explicit (slide 13's history-dependent
  remark, "triggers"); the provenance of FCFS, the ledger, joining and the best-response problem
  stated; "selection" disambiguated; equilibrium details (sel on both sides, own shares must
  converge); what the Lean statements of the ledger proposition cover and what they do not.
- Not applied: two cosmetic disputed edits; a new modelling assumption (customers observe nothing
  but the state) and the question of a random almost sure payoff limit, left to the user.

**Status:** queue note builds (37 pages, no undefined references, no overfull lines);
`sync_lean.py --note QueueCompetitionNote --check` OK.

---

## 2026-12-09 — Queue note, model section: context-free sentences removed; Lean blocks show the revised draft (user: "either show it, explain clearly its function, or just don't show it at all")

**Definitions:** none in the repository. `QueueCompetitionNote/Problem.tex` now shows the revised
Lean draft of the model (38 declarations, "Lean (draft)" blocks) instead of the earlier repository
file: new blocks for `offer`, `arriveAt`, `serveAt`, `JoiningStrategy`, `CanArise`, `serveTagged`,
`taggedStep`, `taggedLaw`, `expectedWait`, `Queue.pickLower`, `IsJoiningEq`, `vsFCFS`,
`favorableLowerShare`, `favorableUpperShare`, `IsBestResponseToFCFS`, `IsJoiningSelection`,
`slotJoin`, and the three ledger-vs-FCFS statements.

**Propositions:** none.

**Misc:**
- Audit of `Problem.tex` by five independent readers (214 findings); fixes applied: the sentences
  about the old Lean (`P.join`, the earlier ledger placement, the earlier share definition)
  deleted; "Continuous time is not formalized" replaced by what is in continuous time and what
  Lean models; "no rule/deviation is dropped" explained; the tie-break sentence corrected (the
  coin is drawn only at arrivals); prose added for every Lean block (dynamics maps, the
  `Option Queue` encoding, `CanArise` cases, the tagged chain, `pickLower`, `vsFCFS`,
  `IsJoiningSelection`, `slotJoin`); provenance stated (FCFS and the ledger are not on slides
  12–13); slots, the empty start, the tie-breaks' independence and the almost sure payoff limit
  stated (marked "our reading" where they interpret the slides); FCFS direction ("down one slot")
  and truncated subtraction made explicit; the payoff/uniformization claim corrected.
- Status paragraphs of `Conservation.tex`, `HistoryPolicy.tex`, `Reduction.tex` no longer mention
  scratchpads or other sessions; the reduction remark explains the ledger variant and the LP bound.
- Draft blocks are colored by `sorry` dependence (`#print axioms`), so `ledger_isJoiningEq_iff`
  is purple.

**Status:** queue note builds (35 pages, no undefined references); `sync_lean.py --check` OK.
Lean in the repository unchanged.

---

## 2026-12-09 — Queue note: reduction to slot rules, drafts shown for approval (user: "put them and the proved theorem in the note first")

**Definitions:** none in the repository. Drafts (scratchpad, awaiting approval), shown in the note
under "Lean (draft)":
- `QueueCompetition/Conservation.lean` (planned; 19 declarations, compile without `sorry`):
  `stateLength`, `lengthArrive`, `lengthServe`, `OutcomeRecord`, `outcomeLength`,
  `QueueProblem.outcomeLaw`, `LengthJoiningStrategy`, `QueueProblem.lengthStep`,
  `QueueProblem.lengthLaw`.
- `QueueCompetition/HistoryPolicy.lean` (planned; 24 declarations, compile without `sorry`):
  `EventRecord`, `History`, `History.numArrivals`, `History.present`, `HistoryPolicy`,
  `HistoryJoiningStrategy`, `historyServe`, `QueueProblem.historyStep`, `.historyLawFrom`,
  `.historyLaw`, `historyJoinProb`, `.historyShareAverage`, `.historyLowerShare`,
  `.historyUpperShare`, `HistoryCanArise`, `.historyExpectedWait`, `.IsHistoryJoiningEq`,
  `.historyFavorableLowerShare`, `.historyFavorableUpperShare`, `slotReplay`, `slotCustomer`,
  `ServiceRule.toHistoryPolicy` (rename to `HistoryPolicy.ofRuleProfile` proposed).
- `QueueCompetition/Reduction.lean` (planned; new): `ticketCode`, `ticketPlace`,
  `ticketReassign`, `ServiceRule.ofTickets`, `ticketReplay`, `vsFCFSHistory`,
  `HistoryPolicy.IsTicketMeasurable`, `QueueProblem.recordFavorableLowerShare`,
  `.recordFavorableUpperShare` (compile without `sorry`).

**Propositions:** none in the repository. Drafts: conservation (`stateLength_eq_outcomeLength`,
`map_stateLength_stateLaw`), regeneration (`state_eq_empty_of_outcomeLength_eq_zero`),
`fcfs_B_eq_range` and six helpers (proved); `slotReplay_bijOn`,
`History.lt_numArrivals_of_mem_present`, `lt_ticketPlace`, `ticketReassign_injective` (proved);
statements only (`sorry`): the reduction theorem `exists_serviceRule_iff_isTicketMeasurable`,
`historyLaw_eq_of_isTicketMeasurable`, `sSup_recordFavorableLowerShare`,
`sSup_recordFavorableUpperShare`, and the lemmas `exists_slot_eq_comp_ticket`,
`historyLawFrom_eq_of_historyServe_eq`, `map_slotReplay_historyLaw`, `historyExpectedWait_lift`,
`canArise_iff_exists_history`, `isJoiningEq_iff_isHistoryJoiningEq`, `historyLowerShare_lift`,
`slotReplay_ofTickets`.

**Misc:**
- New note files `QueueCompetitionNote/Conservation.tex`, `HistoryPolicy.tex`, `Reduction.tex`,
  each laid out as definitions (and assumptions), then the main result(s), then key helpers.
  `Reduction.tex`: `thm:QueueCompetition-reduction` (representation iff ticket-measurable; same
  law of histories and equilibria; favorable-share suprema equal), with paper proof;
  `prop:QueueCompetition-record` (tickets = busy-period record), `prop:QueueCompetition-sharpness`
  (π*, π**), a remark on scope and open questions; lemmas `lem:QueueCompetition-bijOn`,
  `-universality`, `-law-congr`, `-lift`.
- `QueueCompetitionNote/main.tex`: inputs the three files; local environments `leancodedraft`
  (blue: draft, compiles) and `leancodeplanned` (purple: statement, proof `sorry`) with header
  `\leandraft{name}{planned file}`, filled from the scratchpad drafts (not by `sync_lean.py`).

**Status:** queue note builds (31 pages, no undefined references); `sync_lean.py --note
QueueCompetitionNote` OK. Lean in the repository unchanged.

---

## 2026-12-08 — Regression check of the Lean revision (v2, v3)

**Definitions:** none in the repository. Current draft: scratchpad `revision/Problem.lean` (= v3;
v1 and v2 kept beside it). v3 change after the check: the deviation premise of
`QueueProblem.IsEquilibrium` reads "the deviation profile has a joining equilibrium" (equivalent
under the selection conjunct); docstrings note that a best response and an equilibrium need the
incumbent's own shares to have a limit (take the deviation `r = R q`).

**Propositions:** none in the repository.

**Misc:**
- The reviewers' lemmas were ported to v2 and then to v3 and proved there (39 theorems, no
  `sorry`, axioms propext/choice/Quot.sound only): `serveTagged` and the tagged chain project to
  `serve` and the chain; a waiting customer's slot is occupied; B's slots are contiguous and B
  offers `k_B` at states that can arise; `W_B = 1` at an empty FCFS queue (exact); the new ledger
  placement on concrete states (two by `decide`); the chain and the tagged chain stay among states
  that can arise; strategies that agree there give the same waits, equilibrium condition, share
  averages, lower and upper shares; the old vacuity attack fails the selection conjunct; the iff
  follows from the key lemma, and then every joining equilibrium of ledger vs FCFS has the shares
  of slot comparison.

**Status:** all checks compile with `-DautoImplicit=false`. Lean in the repository unchanged.

---

## 2026-12-08 — Payoffs without the limit: lower and upper shares (user: "this should be fixed")

**Definitions:** none in the repository. Draft v3 (scratchpad `revision/Problem_v3.lean`):
`QueueProblem.IsArrivalShare` (limit required) replaced by `QueueProblem.shareAverage` (the
average `a_n`), `QueueProblem.lowerShare` (`liminf a_n`) and `QueueProblem.upperShare`
(`limsup a_n`); `QueueProblem.favorableShare` replaced by `QueueProblem.favorableLowerShare` and
`QueueProblem.favorableUpperShare`; `QueueProblem.IsBestResponseToFCFS`: every alternative's
favorable upper share ≤ the rule's favorable lower share; `QueueProblem.IsEquilibrium` (no share
argument any more): every deviation's upper share ≤ the incumbent's lower share. Checked in Lean:
when the averages converge to `s`, `lowerShare = upperShare = s`.

**Propositions:** none.

**Misc:**
- `QueueCompetitionNote/Problem.tex`: `def:QueueCompetition-payoff` says the slides' limit need
  not exist; `def:QueueCompetition-share` defines the share average, lower and upper shares
  (arrival share = their common value when the averages converge); uniformization item 2,
  `ass:QueueCompetition-selection`, `def:QueueCompetition-best-response` and
  `def:QueueCompetition-equilibrium` rewritten accordingly (no rule or deviation is dropped when a
  limit fails to exist). The Lean blocks still show the earlier, limit-based version (pending).

**Status:** queue note builds (no warnings), sync check passes. Lean in the repository unchanged.

---

## 2026-12-08 — Review of the Lean revision (rational customers); note fixes

**Definitions:** none in the repository (the Lean revision is a draft in the session scratchpad,
`revision/Problem.lean`, v2, awaiting approval).

**Propositions:** none in the repository.

**Misc:**
- Independent review (5 reviewers + 1 skeptic): faithfulness to the note, Lean engineering
  (5 sanity lemmas proved, plus an exact value `W_B = 1` at an empty FCFS queue), economics,
  independent design, numerics (timed out; its checks were covered by a Monte Carlo test on 65
  states and an exhaustive case check on 1498 states). Confirmed important findings: the
  competition-game equilibrium was vacuous (unconstrained selection); the fair coin at ties fixes
  the ledger's equilibrium and the level of the shares (ties to A would give A about 0.716 at
  λ = 0.5, but FCFS vs FCFS would too). Finding: the ledger as formalized earns essentially FCFS's
  share (0.5003 at λ = 0.5, 0.5010 at λ = 1).
- Draft v2 (scratchpad): key lemma (waits ordered as slots, every β) and `W_B = k_B + 1` proposed
  as statements, the iff proved from the key lemma; ledger placement via `Finset.max'`; helpers
  `offer`, `serveAt`; `CanArise` (was `ReachableUnder`) with constructor docstrings;
  `JoiningStrategy` (was `JoinStrategy`); `IsJoiningSelection` and `IsEquilibrium` with an
  admissible selection; docstrings (`W ∈ [1, ∞]`, supremum not attained); full names.
- `QueueCompetitionNote/Problem.tex`: Assumption item 7 (fair tie-break, flagged as decisive);
  `W ∈ [1, ∞]`; ties incl. infinite waits go to the coin; the selection's supremum may not be
  attained and is 0 with no equilibrium; the competition-game selection must pick a joining
  equilibrium whenever one exists (with the reason); the ledger proposition's uniqueness rests on
  the fair coin; `ρ_q` does not see the served slot (our reading).

**Status:** queue note builds (no warnings), `sync_lean.py --note QueueCompetitionNote --check`
passes. Lean in the repository unchanged.

---

## 2026-12-08 — Queue competition split off: own Lean library and own note

**Definitions:** none changed (the Lean file moved unchanged except its module header).

**Propositions:** none.

**Misc (the user's choices):**
- Lean: `CommHyp/QueueCompetition/Problem.lean` moved to `QueueCompetition/Problem.lean`, a new
  library `QueueCompetition` (`lakefile.toml`: `[[lean_lib]] QueueCompetition`,
  `globs = ["QueueCompetition.*"]`, added to `defaultTargets`; root file `QueueCompetition.lean`).
  It still imports `CommHyp.Countable.Distribution` for `PMF.E`. Module header now points to the
  new note. The file was never committed, so this is a plain move.
- Note: `LectureNote/QueueCompetition/Problem.tex` moved to `QueueCompetitionNote/Problem.tex`, a
  standalone note (own `main.tex` → `out/main.pdf`, `latexmkrc`, `.gitignore`, `CONTENTS.md`,
  `generated/`). Its `\filemap` and 17 `\leanref`s point to `QueueCompetition/Problem.lean`; the
  two references into the other note (`def:Countable-PMF`, `rem:InformationDesign-robust`) are now
  citations of it (`InfoEconNote`). Bibliography: `QueueSlides` (Joe Root), `InfoEconNote`.
- `LectureNote/main.tex`: Part IV and the `QueueSlides` entry removed; a sentence points to the
  new note. `LectureNote/CONTENTS.md`: Part IV tree and table removed (they live in
  `QueueCompetitionNote/CONTENTS.md`), pointer added.
- `LectureNote/tools/sync_lean.py` serves both notes: new option `--note DIR`; the file map groups
  rows by Lean library (not only `CommHyp/`); the completeness check covers the Lean files that the
  note's own files mirror (`\filemap`), instead of every `CommHyp/` file; inputs outside the note
  folder (such as the shared preamble) are skipped. Output for `LectureNote/` is unchanged.
- One HISTORY.md for both projects (user). README.md: build commands and file layout.
  CLAUDE.md, Toolchain: the build commands of the new library and note.
- Temporary copies of the two moved files stay at the old paths (untracked) while a background
  review still reads them; to be deleted when it finishes.

**Status:** `lake build QueueCompetition` passed. Both PDFs build without warnings
(`QueueCompetitionNote/out/main.pdf`: 12 pages); `sync_lean.py --check` passes for both notes.

---

## 2026-12-08 — Part IV: free preemption, states that can arise, clearer service rule

**Definitions:** none in Lean (the repository file is unchanged; a revised draft is under review
in the scratchpad, not in `CommHyp/`).

**Propositions:** none in Lean.

**Misc:**
- `LectureNote/QueueCompetition/Problem.tex`:
  - `ass:QueueCompetition-model`: new item 6, free preemption (the user's choice (a)).
  - New `def:QueueCompetition-reachable` (states that can arise under `R`: reached from the empty
    state with arrivals joining any queue). `def:QueueCompetition-joining-eq` now asks for
    equilibrium behaviour only at those states. Reason: at states that cannot arise (e.g.
    `S_A = {2}`, `S_B = {0,2,3}`), slot comparison is not the equilibrium choice, so the
    proposition was false under the old all-states definition.
  - `prop:QueueCompetition-slot-wait` restated: a joining strategy is a joining equilibrium for
    ledger vs FCFS iff it agrees with slot comparison at every state that can arise; the proof
    ends with the example above.
  - `def:QueueCompetition-wait`: tail-sum formula `E[τ] = Σ_{n≥0} P(τ > n)`, values in `[0, ∞]`.
  - `ass:QueueCompetition-selection` and `def:QueueCompetition-best-response`: the A-favorable
    share is the supremum of A's arrival shares over joining equilibria.
    `def:QueueCompetition-equilibrium`: defined relative to a selection of joining strategies.
  - Clarity (user's questions): `def:QueueCompetition-rule` rewritten — reassignment
    `ρ_q(T, S_{-q})` acts on the set `T = S_q \ {k}` left after the service, a service is
    described in two steps, and the injectivity condition is stated with the FCFS example;
    `def:QueueCompetition-dynamics` and `def:QueueCompetition-FCFS` use the same letters.
    `def:QueueCompetition-state` displays the state space `𝒳`; `def:QueueCompetition-joining`
    recalls it and explains `β`.
- `LectureNote/CONTENTS.md`: unchanged rows still apply; new row below.

**Status:** PDF builds (no warnings), `sync_lean.py --check` passes. Lean unchanged.

---

## 2026-12-08 — Part IV rewritten: rational customers

**Definitions:** none in Lean (the draft is unchanged; it still takes the joining rule as the
field `QueueProblem.join` and has the old ledger placement — both revisions pending).

**Propositions:** none in Lean.

**Misc:**
- `LectureNote/QueueCompetition/Problem.tex` rewritten after the user's decisions: customers
  observe the full state, queues commit to their rules, customers minimize expected time to their
  own service event (risk neutral), A-favorable selection of the joining equilibrium (marked as
  an assumption). Environment is now ⟨Q, λ⟩ (β no longer a primitive). New:
  `ass:QueueCompetition-model` (observation, commitment, preferences, no balking/reneging/
  jockeying, no idling), `def:QueueCompetition-joining`, `def:QueueCompetition-wait`,
  `def:QueueCompetition-joining-eq`, `ass:QueueCompetition-selection`,
  `def:QueueCompetition-best-response`. `prop:QueueCompetition-slot-wait` restated: under
  ledger vs FCFS, slot comparison is the unique joining equilibrium (whatever later arrivals do).
  Kernel, arrival share and uniformization now use the joining strategy β. Preemption (implicit,
  costless) left open, not in the note yet.
- `LectureNote/preamble.tex`: new `assumption` environment. `LectureNote/tools/sync_lean.py`:
  counts `assumption` entries.
- `LectureNote/CONTENTS.md`: Part IV table rewritten.

**Status:** PDF builds (no warnings), `sync_lean.py --check` passes, no flags. Lean unchanged.

---

## 2026-12-08 — Ledger against FCFS (note written; Lean change proposed, not written)

**Definitions:** none changed in Lean. Proposed for approval (typechecked in a scratch file):
`ServiceRule.ledger` placement changed from "largest free `j ≤ k_B`" to "largest free
`l < k_B`, else lowest free slot" (the user's four cases); new `slotJoin`, `ledgerVsFCFS`,
`QueueProblem.ofSlotJoin`.

**Propositions:** none in Lean.

**Misc:**
- `LectureNote/QueueCompetition/Problem.tex`: `def:QueueCompetition-ledger` rewritten with the
  user's cases (worst matching slot `j*`; `j* < k_B` wins; `j* = k_B` and best free slot → fair
  tie; `j* = k_B` and a better free slot `l` → offer the largest such `l`, win; no free slot
  `≤ k_B` → lose) and the equivalent formula. New subsection "Ledger against FCFS":
  `def:QueueCompetition-slotJoin`, `prop:QueueCompetition-slot-wait` (our addition: the
  offered slot bounds the service index, so slot comparison = waiting-time comparison in FOSD).
  The Lean block under the ledger still shows the old placement until the change is approved.
- `LectureNote/CONTENTS.md`: rows and tree line updated.

**Status:** PDF builds (no warnings), `sync_lean.py --check` passes. Lean unchanged.

---

## 2026-12-08 — Lean for Part IV (written at the user's request, not yet approved)

**Definitions:**
- New `CommHyp/QueueCompetition/Problem.lean`: `Queue` (with `Fintype` instance),
  `Queue.other`, `QueueEvent` (with `Fintype` instance), `QueueState`, `ServiceRule` (fields
  `place`, `select`, `reassign` and their conditions; `reassign_injOn` only on the slots a
  service leaves), `QueueProblem` (`arrRate`, `join`), `QueueProblem.arrive`, `serve`,
  `QueueProblem.eventWeight`, `QueueProblem.eventLaw`, `QueueProblem.step`,
  `QueueProblem.stateLaw`, `QueueProblem.joinProb`, `QueueProblem.IsArrivalShare`,
  `QueueProblem.IsEquilibrium`, `ServiceRule.fcfs`, `ServiceRule.ledger`. No approval marks.

**Propositions:** none.

**Misc:**
- `LectureNote/QueueCompetition/Problem.tex`: `\leanref` + `leancode` blocks after each
  definition (10 of 13 entries formalized; the process, the continuous-time payoffs and
  `prop:QueueCompetition-uniformization` are not).
- `LectureNote/tools/sync_lean.py`: recognizes `inductive` declarations.
- `LectureNote/CONTENTS.md`: Part IV rows name the Lean declarations (unapproved).

**Status:** `lake build CommHyp.QueueCompetition.Problem` passed (no warnings). PDF builds,
`sync_lean.py --check` passes, no flags.

---

## 2026-12-08 — Seminar author in the bibliography

**Definitions:** none (Lean unchanged)

**Propositions:** none (Lean unchanged)

**Misc:**
- `LectureNote/main.tex`, bibliography entry `QueueSlides`: author Joe Root added.

---

## 2026-12-08 — FCFS and the ledger rule (note written; Lean proposed, not written)

**Definitions:** none in Lean. Proposed for approval (typechecked in a scratch file outside the
repository): `ServiceRule.fcfs`, `ServiceRule.ledger`; and a changed proposal for the field
`ServiceRule.reassign_injOn` (injective only on the slots a service can leave behind,
`S.erase k` for `k` in the support of `select S S'`, instead of on every set; FCFS's
`k ↦ k - 1` fails the old condition on `{0, 1}`).

**Propositions:** none in Lean.

**Misc:**
- `LectureNote/QueueCompetition/Problem.tex`: new subsection "FCFS and the ledger rule" with
  `def:QueueCompetition-FCFS` and `def:QueueCompetition-ledger` (the user's rule: put the
  arrival in a free slot `j ≤ k_B = |S_B|` if there is one, else in `min(ℕ₀ \ S_A)`; FCFS
  otherwise). Our reading: the *largest* such `j` (with the smallest, the rule reduces to FCFS
  placement). `def:QueueCompetition-rule`: the injectivity of `ρ_q` is stated as above, and the
  FCFS example there now points to the new definition.
- `LectureNote/CONTENTS.md`: two new rows, tree line updated.

**Status:** PDF builds (no warnings), `sync_lean.py --check` passes. Lean unchanged.

---

## 2026-12-08 — Part IV: queue competition (note written; Lean proposed, not written)

**Definitions:** none in Lean. Proposed for approval (typechecked in a scratch file outside the
repository, not in `CommHyp/`): `Queue`, `Queue.other`, `QueueEvent`, `QueueState`,
`ServiceRule`, `QueueProblem`, `QueueProblem.arrive`, `serve`, `QueueProblem.eventWeight`,
`QueueProblem.eventLaw`, `QueueProblem.step`, `QueueProblem.stateLaw`,
`QueueProblem.joinProb`, `QueueProblem.IsArrivalShare`, `QueueProblem.IsEquilibrium`, and
`Fintype` instances for `Queue` and `QueueEvent`.

**Propositions:** none in Lean.

**Misc:**
- New `LectureNote/QueueCompetition/Problem.tex` (↔ planned
  `CommHyp/QueueCompetition/Problem.lean`), from slides 12–13 in
  `reference/ref-queueCompetition`: environment ⟨Q, λ, β⟩, random process, slots and states,
  service rules (α, σ, ρ), dynamics, payoffs; the chain at event times (transition kernel,
  state law, joining probability, arrival share), `prop:QueueCompetition-uniformization`; the
  competition game. Points the slides leave open are marked "our reading": the joining rule β,
  finiteness of S_q, the type of ρ_q, independent selection draws, the equilibrium.
- `LectureNote/main.tex`: new `\part{Queue competition}` (single column); intro paragraph
  mentions Part IV; bibliography entry `QueueSlides`.
- `LectureNote/CONTENTS.md`: tree and entries table for Part IV.

**Status:** PDF builds (no warnings), `sync_lean.py --check` passes. Lean unchanged.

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
