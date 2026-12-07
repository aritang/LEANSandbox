# Working rules for this repository

## Supervision: nothing goes into a Lean file without approval
The user reviews every Lean declaration. Before writing or changing any of
`def`, `structure`, `abbrev`, `instance`, `variable`, `lemma`, `theorem`, `notation`:

1. Show the exact statement (name, binders, type, and for definitions the body) and a one-line
   meaning in economic terms.
2. Wait for the user's OK. Do not write it into a file before that.
3. After approval, write it and the proof. If the proof needs a helper lemma, or the statement
   has to change to make the proof go through, stop and get approval again.
4. Never delete or rename files or declarations without approval.

## Code style
- Explicit code first: binder types written out, functions called by full name
  (`FinDist.bind μ f`, not `μ.bind f`). Then a `Short form:` comment where useful.
- Proofs carry `-- Step n:` comments.
- Every declaration has a docstring saying what it is.

## Record keeping
Log every change in `HISTORY.md` (format: see that file).

## Toolchain
`lake` is at `~/.elan/bin`. Build with `lake build CommHyp` from the repository root.
