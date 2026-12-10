# Working rules for this repository

## Supervision: nothing goes into a Lean file without approval
The user reviews every Lean declaration. Before writing or changing any of
`def`, `structure`, `abbrev`, `instance`, `variable`, `lemma`, `theorem`, `notation`:

1. Show the exact statement (name, binders, type, and for definitions the body) and a one-line
   meaning in economic terms.
2. Wait for the user's OK. Do not write it into a file before that.
3. After approval, write it and the proof. If the proof needs a helper lemma, or the statement
   has to change to make the proof go through, stop and get approval again.
   Mark every approved declaration with the comment line `-- APPROVED (user, YYYY-MM-DD)`
   directly above its docstring (for `variable` lines: above the file's first `variable` line);
   the lecture note then shows its block in green. If the
   statement later changes, remove the mark until the user approves again. Never add the mark
   to a declaration the user has not approved.
4. Never delete or rename files or declarations without approval.

## Code style
- Explicit code first: binder types written out, functions called by full name
  (`FinDist.bind μ f`, not `μ.bind f`). Then a `Short form:` comment where useful.
- Proofs carry `-- Step n:` comments.
- Every declaration has a docstring saying what it is.

## Lecture note: theorem, proposition, lemma
Unless noted otherwise, a result goes in the note as a `proposition`. Only a very important
result is a `theorem`; a direct key helper of a theorem is a `lemma`. Labels follow:
`prop:` / `thm:` / `lem:`. (Lean has no `proposition` keyword; this is about the note.)

## Record keeping
Log every change in `HISTORY.md` (format: see that file).

## Toolchain
`lake` is at `~/.elan/bin`. Build both libraries with `lake build` from the repository root.
Each problem has one folder with its Lean library and its note, mirrored file by file:
- `CommHyp/`: library `CommHypLean` (`CommHyp/CommHypLean/`, `lake build CommHypLean`); note
  `CommHyp/CommHypNote/` (build with `cd CommHyp/CommHypNote && latexmk`).
- `QueueCompetition/`: library `QueueCompetitionLean` (`QueueCompetition/QueueCompetitionLean/`,
  `lake build QueueCompetitionLean`); note `QueueCompetition/QueueCompetitionNote/` (build with
  `cd QueueCompetition/QueueCompetitionNote && latexmk`). Drafts not yet approved live in the
  separate library `QueueCompetitionDrafts` (`QueueCompetition/QueueCompetitionDrafts/`; not a
  default target, `lake build QueueCompetitionDrafts`), never imported by `QueueCompetitionLean`;
  `python3 NoteTools/fill_drafts.py` copies them into the note.
- `NoteTools/`: the notes' shared preamble, `sync_lean.py` and `fill_drafts.py`.
