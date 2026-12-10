#!/usr/bin/env python3
"""Fill the draft Lean blocks of the queue competition note from the draft files.

Drafts are Lean declarations that are not approved yet. They live in the separate library
QueueCompetitionDrafts (QueueCompetition/QueueCompetitionDrafts/), never in QueueCompetitionLean.
A draft block in a file of QueueCompetition/QueueCompetitionNote/ is

    \\leandraft{<name>}{<planned repo path>}
    \\begin{leancodedraft} ... \\end{leancodedraft}       (compiles, complete proofs: blue)
or  \\begin{leancodeplanned} ... \\end{leancodeplanned}   (sorry, or uses a result with sorry: purple)
or  \\begin{leancodeapproved} ... \\end{leancodeapproved} (approved, not yet moved: green)

The planned repo path is the file of QueueCompetitionLean the declaration will move to; the code
is copied from the draft file with the same name, with the same extraction as sync_lean.py
(definitions in full, theorems as statements).

Whether a draft uses `sorry` anywhere below it is decided by `#print axioms` (a `sorryAx` in the
output), run with `lake env lean` on every name of a draft block; build the drafts first with
`lake build QueueCompetitionDrafts`. With --no-axioms, only the text of the declaration itself
is searched for `sorry`.

Usage (from anywhere):  python3 NoteTools/fill_drafts.py [--check] [--no-axioms] [--tex FILE]
                                                         [--dump PLANNED_PATH]
  --check     do not write; exit 1 if any block is out of date or anything is missing.
  --tex FILE  only this note file.
  --dump P    print every declaration of the draft of planned path P.
"""
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

TOOLS = pathlib.Path(__file__).resolve().parent
REPO = TOOLS.parent
sys.path.insert(0, str(TOOLS))
import sync_lean as S  # noqa: E402

NOTE = REPO / "QueueCompetition" / "QueueCompetitionNote"
DRAFT_DIR = REPO / "QueueCompetition" / "QueueCompetitionDrafts"
PLANNED = "QueueCompetition/QueueCompetitionLean/"  # planned repo paths start with this
BLOCK = re.compile(r"(\\leandraft\{([^}]*)\}\{([^}]*)\}\s*\n)"
                   r"\\begin\{leancode(?:draft|planned|missing|approved)\}(?:\{[^}]*\})?\n(.*?)"
                   r"\\end\{leancode(?:draft|planned|missing|approved)\}", re.S)


def draft_file(planned):
    """The draft file for a planned repo path, or None."""
    if not planned.startswith(PLANNED):
        return None
    f = DRAFT_DIR / planned[len(PLANNED):]
    return f if f.exists() else None


def sorry_dependent(names):
    """The names whose `#print axioms` output lists sorryAx; None if Lean could not be run."""
    lake = shutil.which("lake") or str(pathlib.Path.home() / ".elan" / "bin" / "lake")
    if not pathlib.Path(lake).exists():
        return None
    with tempfile.TemporaryDirectory() as tmp:
        f = pathlib.Path(tmp) / "DraftAxioms.lean"
        f.write_text("import QueueCompetitionDrafts\n" +
                     "".join(f"#print axioms {n}\n" for n in sorted(names)))
        out = subprocess.run([lake, "env", "lean", str(f)], cwd=REPO, capture_output=True,
                             text=True, env=dict(os.environ))
    found, dep = set(), set()
    for line in (out.stdout + out.stderr).splitlines():
        m = re.match(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        if m:
            found.add(m.group(1))
            if "sorryAx" in m.group(2):
                dep.add(m.group(1))
        elif re.match(r"'([^']+)' does not depend on any axioms", line):
            found.add(line.split("'")[1])
    if not found:
        return None
    return dep


def main():
    if "--dump" in sys.argv:
        f = draft_file(sys.argv[sys.argv.index("--dump") + 1])
        lines, decls = S.declarations(f)
        for name, (kind, i) in decls.items():
            print(f"=== {name} ({kind}){' SORRY' if S.has_sorry(lines, i) else ''}")
            print(S.extract(lines, kind, i))
        return
    check = "--check" in sys.argv
    texs = sorted(NOTE.glob("*.tex"))
    if "--tex" in sys.argv:
        texs = [pathlib.Path(sys.argv[sys.argv.index("--tex") + 1]).resolve()]
    problems, stale, cache, used = [], [], {}, {}

    names = {m.group(2).strip() for tex in texs for m in BLOCK.finditer(tex.read_text())}
    sorry_names = None if "--no-axioms" in sys.argv else sorry_dependent(names)
    if sorry_names is None:
        problems.append("#print axioms not run (no Lean, or the drafts are not built): "
                        "colours use the textual sorry test only")

    for tex in texs:
        src = tex.read_text()

        def repl(m):
            head, name, planned = m.group(1), m.group(2).strip(), m.group(3).strip()
            f = draft_file(planned)
            if f is None:
                problems.append(f"{tex.name}: no draft for {planned}")
                return m.group(0)
            if f not in cache:
                cache[f] = S.declarations(f)
            lines, decls = cache[f]
            used.setdefault(f, set()).add(name)
            if name not in decls:
                problems.append(f"{tex.name}: no `{name}` in {S.rel(f)}")
                return (f"{head}\\begin{{leancodemissing}}{{0}}\n-- MISSING in draft\n"
                        f"\\end{{leancodemissing}}")
            kind, i = decls[name]
            uses_sorry = S.has_sorry(lines, i) or (sorry_names is not None and name in sorry_names)
            env = ("leancodeplanned" if uses_sorry else
                   "leancodeapproved" if S.is_approved(lines, i) else "leancodedraft")
            return f"{head}\\begin{{{env}}}\n{S.extract(lines, kind, i)}\n\\end{{{env}}}"

        new = BLOCK.sub(repl, src)
        if new != src:
            stale.append(tex.name)
            if not check:
                tex.write_text(new)
                print("filled", tex.name)

    # Every draft declaration should appear in the note (as a draft block or a \leanref).
    for tex in texs:
        for n, _ in re.findall(r"\\leanref\{([^}]*)\}\{([^}]*)\}", tex.read_text()):
            for f in used:
                used[f].add(n.strip())
    if "--tex" not in sys.argv:
        for f, (lines, decls) in cache.items():
            for name in decls:
                if name not in used.get(f, set()):
                    problems.append(f"not in note: {S.rel(f)} `{name}`")
        for f in sorted(DRAFT_DIR.glob("*.lean")):
            if f not in cache:
                problems.append(f"no block uses {S.rel(f)}")

    for p in problems:
        print("PROBLEM", p)
    if check and stale:
        print("OUT OF DATE:", ", ".join(stale))
    ok = not problems and not (check and stale)
    print("OK" if ok else f"{len(problems)} problem(s)" + (", out of date" if check and stale else ""))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
