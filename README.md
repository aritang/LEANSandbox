# LEANSandbox

**Project report:** [Report/out/report.pdf](Report/out/report.pdf) (source
[Report/report.tex](Report/report.tex); build with `cd Report && latexmk`) explains what the
project formalizes, how it is organized, and why. The notes:
[CommHyp/CommHypNote/out/main.pdf](CommHyp/CommHypNote/out/main.pdf) (information economics) and
[QueueCompetition/QueueCompetitionNote/out/main.pdf](QueueCompetition/QueueCompetitionNote/out/main.pdf)
(queue competition).

## Install from scratch (macOS)

1. **Lean toolchain manager (`elan`).** It reads `lean-toolchain` and installs the matching Lean and Lake.
   ```bash
   curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh
   ```
   Open a new terminal afterwards (the installer adds `~/.elan/bin` to `PATH` in `~/.zprofile`).
2. **VS Code extension.** Install **Lean 4** (publisher `leanprover`) from the Extensions panel.
3. **Mathlib, prebuilt.** From the project root:
   ```bash
   cd ~/LEANSandbox
   lake exe cache get     # download compiled Mathlib (~5 GB; do not skip, local compile takes hours)
   lake build                        # compile both libraries (CommHypLean, QueueCompetitionLean)
   lake build CommHypLean            # only the information-economics library
   lake build QueueCompetitionLean   # only the queue competition library
   ```
4. **Open the root folder** (the one with `lakefile.toml`) in VS Code: `code ~/LEANSandbox`.

After changing the Mathlib version in `lakefile.toml`, run `lake update` and then `lake exe cache get` again.

## File layout

```
LEANSandbox/
├── lakefile.toml            # libraries (CommHypLean, QueueCompetitionLean) and the Mathlib dependency
├── lean-toolchain           # Lean version (v4.34.1)
├── lake-manifest.json       # pinned dependency versions (generated)
├── README.md
├── HISTORY.md               # change log: definitions, propositions, builds, misc
├── CLAUDE.md                # working rules for Claude (approval of every declaration)
├── Report/                  # project report: report.tex (build: cd Report && latexmk,
│                            #   LuaLaTeX, out/report.pdf); figures/ = pages of the notes
├── CommHyp/                 # problem 1: information economics (Lean library, its note, slides)
│   ├── CommHypLean.lean     #   root of the CommHypLean library: imports its files
│   ├── CommHypLean/         #   Lean, modules CommHypLean.*
│   │   ├── FinDist.lean     #     finite distributions: pure, bind, map, E, pi, prod, monad laws
│   │   ├── Countable/       #     countable distributions (Mathlib's PMF), bridge to FinDist
│   │   ├── Game.lean        #     Bayesian games, devices, strategies, IsCommunicationEq
│   │   ├── Revelation.lean  #     revelation principle (Myerson 1982, Forges 1986)
│   │   ├── Information/     #     experiments
│   │   └── InformationDesign/ #   the information design problem
│   ├── CommHypNote/         #   LaTeX note: CommHypNote/X/Y.tex mirrors CommHypLean/X/Y.lean
│   │   ├── CONTENTS.md      #     map of all note files (written and planned) and their entries
│   │   ├── main.tex         #     build: cd CommHyp/CommHypNote && latexmk (LuaLaTeX, out/main.pdf)
│   │   ├── generated/       #     file map and flags (generated; do not edit)
│   │   ├── transcript/      #     raw transcription of Lectures 1–9 (local only, not in the repository)
│   │   └── FinDist.tex, Game.tex, Revelation.tex, Countable/, Decision/, Information/, ...
│   └── CommHypSlides/       #   slides "The Revelation Principle in Lean 4" (slide.tex; build output in out/)
├── QueueCompetition/        # problem 2: competing queues (Lean library + its note)
│   ├── QueueCompetitionLean.lean  # root of the QueueCompetitionLean library
│   ├── QueueCompetitionLean/      # Lean, modules QueueCompetitionLean.*; imports CommHypLean's
│   │   └── Problem.lean           #   countable layer (PMF.E)
│   ├── QueueCompetitionDrafts.lean, QueueCompetitionDrafts/
│   │                              # drafts awaiting approval: separate library, not a default
│   │                              #   target (`lake build QueueCompetitionDrafts`); never imported
│   │                              #   by QueueCompetitionLean
│   └── QueueCompetitionNote/      # LaTeX note: Y.tex mirrors QueueCompetitionLean/Y.lean
│       ├── CONTENTS.md, main.tex  #   build: cd QueueCompetition/QueueCompetitionNote && latexmk
│       └── Problem.tex, Conservation.tex, HistoryPolicy.tex, Reduction.tex
├── NoteTools/               # shared by both notes
│   ├── preamble.tex         #   environments, macros, `leancode` blocks
│   ├── sync_lean.py         #   copies Lean statements into a note, writes its file map and flags
│   └── fill_drafts.py       #   copies the queue drafts into the queue note (blue/purple boxes)
├── reference/               # reference material (read-only sources)
│   ├── ref-information_econ_lectures/
│   │   └── Lecture1–9.pdf   #   Kamenica, Topics in Information Economics (local only)
│   ├── ref-GameTheoryLectureNotes/
│   │   └── *.pdf            #   game theory lecture notes (local only)
│   ├── ref-queueCompetition/
│   │   └── queue1–2.jpeg    #   Joe Root, queue competition seminar, slides 12–13
│   └── ref-matheconlib/, ref-matheconlib-pr450/, ref-econlib-lyng/
│                            #   other Lean libraries, as git submodules (links to the
│                            #   upstream repositories at a pinned commit; code not copied).
│                            #   Fetch with `git submodule update --init`
├── .github/workflows/       # CI: build and release
└── .lake/                   # build output and downloaded packages (generated, not tracked)
```

## Creating a subproject

Run everything from `~/LEANSandbox`. Folder names must start with a **capital letter** and contain no spaces or hyphens, because they become module names.

**1. Create the folder and a file**

```bash
mkdir ProjC
touch ProjC/Basic.lean
```

That's enough to start working. VS Code checks any `.lean` file inside `~/LEANSandbox/` live, using the project's toolchain and Mathlib, so `import Mathlib` works right away.

**2. Register it in `lakefile.toml`** (only needed when you want either of these)

- one file to import another, e.g. `import ProjC.Defs` (without this you get an "unknown module" error)
- `lake build` to compile the folder

```toml
[[lean_lib]]
name = "ProjC"
globs = ["ProjC.+"]
```

`ProjC.+` means every `.lean` file inside `ProjC/`, including nested subfolders.

Rule of thumb: skip this for a single scratch file; do it for any project that will have more than one file.

**3. Build** (optional; not needed for interactive work)

```bash
lake build ProjC
```

## GitHub configuration

To set up your new GitHub repository, follow these steps:

* Under your repository name, click **Settings**.
* In the **Actions** section of the sidebar, click "General".
* Check the box **Allow GitHub Actions to create and approve pull requests**.
* Click the **Pages** section of the settings sidebar.
* In the **Source** dropdown menu, select "GitHub Actions".

After following the steps above, you can remove this section from the README file.
