# LEANSandbox

**Project report:** [Report/out/report.pdf](Report/out/report.pdf) (source
[Report/report.tex](Report/report.tex); build with `cd Report && latexmk`) explains what the
project formalizes, how it is organized, and why. The notes: [CommHypNote/out/main.pdf](CommHypNote/out/main.pdf) (information
economics) and [QueueCompetitionNote/out/main.pdf](QueueCompetitionNote/out/main.pdf) (queue
competition).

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
   lake build CommHyp            # compile the information-economics library
   lake build QueueCompetition   # compile the queue competition library
   ```
4. **Open the root folder** (the one with `lakefile.toml`) in VS Code: `code ~/LEANSandbox`.

After changing the Mathlib version in `lakefile.toml`, run `lake update` and then `lake exe cache get` again.

## File layout

```
LEANSandbox/
├── lakefile.toml            # libraries (CommHyp, QueueCompetition) and the Mathlib dependency
├── lean-toolchain           # Lean version (v4.34.1)
├── lake-manifest.json       # pinned dependency versions (generated)
├── README.md
├── HISTORY.md               # change log: definitions, propositions, builds, misc
├── CLAUDE.md                # working rules for Claude (approval of every declaration)
├── Report/                  # project report: report.tex (build: cd Report && latexmk,
│                            #   LuaLaTeX, out/report.pdf); figures/ = pages of the notes
├── CommHyp.lean             # root of the CommHyp library: imports its files
├── CommHyp/                 # communication equilibrium and the revelation principle
│   ├── FinDist.lean         #   finite distributions: pure, bind, map, E, pi, prod, monad laws
│   ├── Game.lean            #   Bayesian games, devices, strategies, IsCommunicationEq
│   └── Revelation.lean      #   revelation principle (Myerson 1982, Forges 1986)
├── QueueCompetition.lean    # root of the QueueCompetition library: imports its files
├── QueueCompetition/        # queue competition (two queues choose service rules; customers
│   └── Problem.lean         #   join in equilibrium); imports CommHyp's countable layer (PMF.E)
├── CommHypNote/             # lecture note; CommHypNote/X/Y.tex mirrors CommHyp/X/Y.lean
│   ├── CONTENTS.md          #   map of all note files (written and planned) and their entries
│   ├── main.tex             #   build with `cd CommHypNote && latexmk` (LuaLaTeX, out/main.pdf)
│   ├── preamble.tex         #   environments, macros, `leancode` blocks
│   ├── tools/sync_lean.py   #   copies Lean statements into the note, writes the file map
│   ├── generated/           #   file map (generated; do not edit)
│   ├── transcript/          #   raw transcription of Lectures 1–9 (source archive, not in the PDF;
│   │                        #   local only, not in the repository)
│   ├── FinDist.tex, Game.tex, Revelation.tex
│   └── Decision/, Information/, Communication/, Persuasion/
├── QueueCompetitionNote/    # note for QueueCompetition/; QueueCompetitionNote/Y.tex mirrors
│   ├── CONTENTS.md          #   QueueCompetition/Y.lean; build with `cd QueueCompetitionNote && latexmk`
│   ├── main.tex, latexmkrc  #   (uses CommHypNote/preamble.tex and CommHypNote/tools/sync_lean.py)
│   ├── Problem.tex
│   └── generated/           #   file map (generated; do not edit)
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
├── CommHypLEANSynced/       # slides (slide.tex; build output in out/)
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
