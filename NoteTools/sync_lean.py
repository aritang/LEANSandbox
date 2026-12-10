#!/usr/bin/env python3
"""Keep the Lean code blocks in a note in sync with the Lean source.

Every formalized entry in a note file (e.g. CommHyp/CommHypNote/*.tex) is followed by

    \\leanref{<declaration name>}{<path of the .lean file, from the repo root>}
    \\begin{leancode}
    ...
    \\end{leancode}

This script rewrites the text between \\begin{leancode} and \\end{leancode} with the
declaration copied from the Lean file:
  * def / abbrev / structure / instance: the full declaration, plus any `notation`
    declared right after it;
  * theorem / lemma: the statement only (everything before `:=`), the proof is omitted;
  * the special name `variables`: every top-level `variable` line of the file.
The file may also be a Mathlib file (`.lake/packages/mathlib/Mathlib/...`); then the block
quotes Mathlib's own declaration, and unquoted Mathlib declarations are not reported.
Docstrings are not copied (the note's prose plays that role).

Flags: a reference to a declaration (or file) that does not exist becomes a red
`leancodemissing` block; a declaration whose own text contains `sorry` (or `admit`) becomes an
orange `leancodesorry` block. Both are listed in generated/flags.tex, after the file map.
Approval: a declaration the user has reviewed and approved carries the comment
`-- APPROVED (user, YYYY-MM-DD)` on the line above its docstring; its block becomes a green
`leancodeapproved` block. Red and orange take precedence over green.

It then reports Lean declarations that the note does not mention, for every Lean file that a
note file mirrors (the second argument of its \\filemap). Low-level declarations that are
deliberately left out of the note are listed in the note's CONTENTS.md under "Not in the
note"; names starting with `_` and `private` declarations are skipped automatically.

One tool serves several notes. A note is a folder with main.tex, CONTENTS.md and generated/
(CommHyp/CommHypNote/ by default; QueueCompetition/QueueCompetitionNote/ for the queue
competition note).

Usage (from anywhere):  python3 NoteTools/sync_lean.py [--note DIR] [--check]
  --note DIR  the note folder (absolute, or relative to the repository root);
              default: CommHyp/CommHypNote/.
  --check     do not write; exit 1 if any block is out of date or any name is missing.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent  # repository root (this file is NoteTools/)
NOTE = ROOT / "CommHyp" / "CommHypNote"  # the note folder; main() may change it (--note DIR)


def rel(path):
    """A path relative to the repository root, as a string (for messages)."""
    return str(pathlib.Path(path).resolve().relative_to(ROOT))

DECL_KW = ("def", "abbrev", "structure", "inductive", "class", "instance", "theorem", "lemma", "notation")
DECL_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                     r"(def|abbrev|structure|inductive|class|instance|theorem|lemma|notation)\b\s*(\S*)")
STOP_RE = re.compile(r"^(/--|/-!|@\[|private |protected |noncomputable def|-- *APPROVED\b|"
                     r"def |abbrev |structure |inductive |class |instance|theorem |lemma |notation|"
                     r"end\b|namespace |section\b|variable |open |omit |"
                     r"attribute |grind_pattern |initialize_simps_projections |set_option |"
                     r"theorem |@\[deprecated|alias |example )")
# A block: \leanref{name}{file}, then \begin{leancode}, \begin{leancodemissing}{n} or
# \begin{leancodesorry}{n} (n = flag number), the code, and the matching \end.
BLOCK_RE = re.compile(r"(\\leanref\{([^}]*)\}\{([^}]*)\}\s*\n)"
                      r"\\begin\{leancode(?:missing|sorry|approved)?\}(?:\{[^}]*\})?\n"
                      r"(.*?)\\end\{leancode(?:missing|sorry|approved)?\}", re.S)
# The user's approval mark: a comment line right above the declaration's docstring.
APPROVED_RE = re.compile(r"^\s*--\s*APPROVED\b")
SORRY_RE = re.compile(r"\b(sorry|admit)\b")


def namespaces(lines):
    """For each line index, the namespace prefix in force (e.g. 'FinDist.')."""
    stack, out = [], []
    for line in lines:
        m = re.match(r"^namespace\s+(\S+)", line)
        if m:
            stack.append(m.group(1))
        elif re.match(r"^end\s+(\S+)", line) and stack and line.split()[1] == stack[-1]:
            stack.pop()
        out.append("".join(s + "." for s in stack))
    return out


def declarations(path):
    """Map full declaration name -> (kind, start line index) for a Lean file."""
    lines = path.read_text().splitlines()
    ns = namespaces(lines)
    decls = {}
    for i, line in enumerate(lines):
        m = DECL_RE.match(line)
        if not m:
            continue
        kind, name = m.group(1), re.sub(r"\.\{[^}]*\}$", "", m.group(2))  # PMF.{u} -> PMF
        if kind in ("notation", "instance") or not name:
            continue
        if line.startswith("private"):
            continue
        decls[ns[i] + name] = (kind, i)
    return lines, decls


def raw_end(lines, i):
    """Index just after the declaration starting at line i (the next top-level item)."""
    j = i + 1
    while j < len(lines) and not STOP_RE.match(lines[j]):
        j += 1
    return j


def has_sorry(lines, i):
    """Whether the declaration starting at line i contains `sorry` or `admit` in its own text
    (comments and docstrings ignored). Fast, but does not see a `sorry` inside a lemma that
    the proof uses."""
    text = "\n".join(lines[i:raw_end(lines, i)])
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)  # block comments and docstrings
    text = re.sub(r"--[^\n]*", "", text)             # line comments
    return bool(SORRY_RE.search(text))


def is_approved(lines, i):
    """Whether the declaration starting at line i carries the approval mark
    `-- APPROVED (user, YYYY-MM-DD)` on the line above its docstring (or above the declaration
    itself if it has no docstring); attribute lines such as `@[simp]` are skipped."""
    j = i - 1
    while j >= 0 and lines[j].startswith("@["):
        j -= 1
    if j >= 0 and lines[j].rstrip().endswith("-/"):
        while j >= 0 and not lines[j].lstrip().startswith("/-"):
            j -= 1
        j -= 1
    return j >= 0 and bool(APPROVED_RE.match(lines[j]))


def extract(lines, kind, i):
    """The text of the declaration starting at line i."""
    # Collect the declaration up to the next top-level item.
    j = raw_end(lines, i)
    body = lines[i:j]
    while body and not body[-1].strip():
        body.pop()
    if kind in ("theorem", "lemma"):
        text = "\n".join(body)
        k = text.find(":=")
        return text[:k].rstrip()
    # Definitions: elide tactic proofs of side conditions (`... by` + deeper-indented lines
    # becomes `... by ⋯`), and drop full-line comments inside them.
    body = elide_proofs(body)
    # Append notations declared right after (skipping their approval marks and docstrings).
    while j < len(lines):
        k = j
        while k < len(lines) and not lines[k].strip():
            k += 1
        if k < len(lines) and APPROVED_RE.match(lines[k]):
            k += 1
        if k < len(lines) and lines[k].startswith("/--"):
            while k < len(lines) and "-/" not in lines[k]:
                k += 1
            k += 1
        if k < len(lines) and lines[k].startswith("notation"):
            body += ["", lines[k]]
            j = k + 1
        else:
            break
    return "\n".join(body)


def indent(line):
    return len(line) - len(line.lstrip())


def elide_proofs(body):
    """Replace `... by` followed by more-indented lines with `... by ⋯`. Brackets that the
    hidden lines close (e.g. the `)` of `(by ...)`) are kept: `(by ⋯)`."""
    out, skip_deeper_than, hidden = [], None, []

    def close():
        text = "\n".join(hidden)
        out[-1] += "".join(c for c, o in ((")", "("), ("]", "["), ("}", "{"))
                           for _ in range(max(0, text.count(c) - text.count(o))))

    for line in body:
        if skip_deeper_than is not None:
            if not line.strip() or indent(line) > skip_deeper_than:
                hidden.append(re.sub(r"--.*$", "", line))
                continue
            close()
            skip_deeper_than, hidden = None, []
        if re.search(r"\bby\s*$", line):
            out.append(line.rstrip() + " ⋯")
            skip_deeper_than = indent(line)
        else:
            out.append(line)
    if skip_deeper_than is not None:
        close()
    return out


def variables(lines):
    return "\n".join(l for l in lines if l.startswith("variable "))


ENTRY_RE = re.compile(r"\\begin\{(definition|assumption|theorem|proposition|lemma|corollary|claim|remark|example)\}")
FILEMAP_RE = re.compile(r"\\filemap\{([^}]*)\}\{([^}]*)\}")
SECTION_RE = re.compile(r"\\(?:section|colhead)\{(.*)\}")  # \colhead: right-column file


def tex_escape(s):
    return s.replace("\\", "\\textbackslash{}").replace("_", "\\_").replace("&", "\\&")


def resolves(name, file):
    """Whether \\leanref{name}{file} points to an existing declaration without `sorry`."""
    path = ROOT / file
    if not path.exists():
        return False
    lines, decls = declarations(path)
    return name in decls and not has_sorry(lines, decls[name][1])


def formalized_entries(src):
    """How many entries (definition, theorem, ...) of a note file have at least one Lean
    reference that resolves to a declaration without `sorry`. Several references in one entry
    count once; references that are missing or contain `sorry` do not count."""
    starts = [m.start() for m in ENTRY_RE.finditer(src)] + [len(src)]
    count = 0
    for a, b in zip(starts, starts[1:]):
        refs = re.findall(r"\\leanref\{([^}]*)\}\{([^}]*)\}", src[a:b])
        if any(n.strip() != "variables" and resolves(n.strip(), f.strip()) for n, f in refs):
            count += 1
    return count


def filemap_tex():
    """The file map (generated/filemap.tex): the tree of Lean files covered by the note, in the
    order main.tex inputs them, each with its note section and how many entries are formalized."""
    rows = []  # (lean path, label, section title, formalized, total, lean exists)
    main = (NOTE / "main.tex").read_text()
    names = []  # \input{a}, \singlecolumn{a}, \sidebyside{a}{b}, in order (finite first)
    for m in re.finditer(r"^\\(?:input\{([^}]*)\}|singlecolumn\{([^}]*)\}|"
                         r"sidebyside\{([^}]*)\}\{([^}]*)\})", main, re.M):
        names += [n for n in m.groups() if n]
    for name in names:
        tex = (NOTE / (name + ".tex")).resolve()
        if (pathlib.PurePosixPath(name).name == "preamble" or name.startswith("generated/")
                or not tex.exists() or NOTE.resolve() not in tex.parents):
            continue  # the shared preamble, generated files, or files of another note
        src = tex.read_text()
        fm, sec = FILEMAP_RE.search(src), SECTION_RE.search(src)
        if not fm:
            continue
        lean = fm.group(2)
        formal = formalized_entries(src)
        rows.append((lean, fm.group(1), sec.group(1) if sec else name, formal,
                     len(ENTRY_RE.findall(src)), (ROOT / lean).exists()))

    # Group by Lean library, then by folder below it, in order of first appearance; a library's
    # root files come first. The library folder is the first folder on the path with a root file
    # of the same name beside it (CommHyp/CommHypLean/ next to CommHyp/CommHypLean.lean);
    # without one, the first folder of the path.
    def split_library(path):
        parts = pathlib.PurePosixPath(path).parts
        for k in range(1, len(parts)):
            if (ROOT / pathlib.PurePosixPath(*parts[:k])).with_suffix(".lean").is_file():
                return "/".join(parts[:k]), parts[k:]
        return (parts[0], parts[1:]) if len(parts) > 1 else ("", parts)

    libraries = {}  # library -> (root files, folders)
    for r in rows:
        lib, inner = split_library(r[0])
        root, folders = libraries.setdefault(lib, ([], {}))
        if len(inner) == 1:
            root.append((inner[0], r))
        else:
            folders.setdefault("/".join(inner[:-1]), []).append((inner[-1], r))

    def cell(prefix, label):
        return "\\texttt{" + prefix.replace(" ", "~") + tex_escape(label) + "}"

    def row(prefix, name, r):
        lean, label, title, formal, total, exists = r
        text = cell(prefix, name)
        if not exists:
            text = "\\textcolor{gray}{" + text + " (planned)}"
        return f"{text} & \\S\\ref{{file:{label}}}~{title} & {formal} of {total} \\\\"

    lines = []
    for lib, (root, folders) in libraries.items():
        if lib:
            lines.append(cell("", lib + "/") + " & & \\\\")
        # Top-level nodes: each root file, then each folder (with its files).
        nodes = [(name, r, None) for name, r in root] + \
            [(f + "/", None, kids) for f, kids in folders.items()]
        for k, (name, r, kids) in enumerate(nodes):
            last = k == len(nodes) - 1
            branch, cont = ("└── ", "    ") if last else ("├── ", "│   ")
            if kids is None:
                lines.append(row(branch, name, r))
            else:
                lines.append(cell(branch, name) + " & & \\\\")
                for j, (kname, kr) in enumerate(kids):
                    lines.append(row(cont + ("└── " if j == len(kids) - 1 else "├── "), kname, kr))

    return "\n".join([
        "% GENERATED by NoteTools/sync_lean.py from main.tex and the Lean files. Do not edit.",
        "\\section*{File map}",
        "\\addcontentsline{toc}{part}{File map}",
        "The Lean files covered by this note, in the order of the note. Each row gives the note",
        "section that mirrors the file and how many of its entries are formalized. Files marked",
        "(planned) do not exist yet. All files, written and planned: "
        "\\path{" + rel(NOTE / "CONTENTS.md") + "}.",
        "",
        "\\medskip\\noindent",
        "\\begin{tabular}{@{}l>{\\raggedright\\arraybackslash}p{0.45\\linewidth}r@{}}",
        "\\textsf{Lean file} & \\textsf{Note section} & \\textsf{Formalized} \\\\ \\hline",
        *lines,
        "\\end{tabular}",
        "",
    ])


def flags_tex(flags):
    """generated/flags.tex: every red flag (missing declaration) and orange flag (`sorry`)."""
    out = ["% GENERATED by NoteTools/sync_lean.py. Do not edit.",
           "\\subsection*{Flags}",
           "\\addcontentsline{toc}{part}{Flags}"]
    if not flags:
        out.append("No flags: every Lean reference resolves, and no quoted declaration contains "
                   "\\texttt{sorry}.")
        return "\n".join(out) + "\n"
    out.append("\\begin{itemize}[leftmargin=1.5em, label={}]")
    for n, (kind, name, file, where) in enumerate(flags, 1):
        sec = f"\\S\\ref{{file:{where}}}, " if where else ""
        what = ("\\twemoji{triangular flag}~missing Lean declaration" if kind == "missing"
                else "\\twemoji{warning}~proof contains \\texttt{sorry}")
        out.append(f"  \\item {what}: \\texttt{{{tex_escape(name)}}} "
                   f"in \\texttt{{{tex_escape(file)}}} ({sec}p.~\\pageref{{flag:{n}}}).")
    out.append("\\end{itemize}")
    return "\n".join(out) + "\n"


def main():
    global NOTE
    check = "--check" in sys.argv
    if "--note" in sys.argv:
        k = sys.argv.index("--note")
        if k + 1 >= len(sys.argv):
            sys.exit("--note needs a folder")
        arg = pathlib.Path(sys.argv[k + 1])
        NOTE = (arg if arg.is_absolute() else ROOT / arg).resolve()
    if not (NOTE / "main.tex").exists():
        sys.exit(f"no main.tex in {NOTE}")
    # The file map.
    fm_path = NOTE / "generated" / "filemap.tex"
    fm_new = filemap_tex()
    fm_stale = not fm_path.exists() or fm_path.read_text() != fm_new
    if fm_stale and not check:
        fm_path.parent.mkdir(exist_ok=True)
        fm_path.write_text(fm_new)
    problems, sorries = [], []
    flags = []  # (kind, name, file, note label): kind "missing" (red) or "sorry" (orange)
    stale = [rel(fm_path)] if fm_stale else []
    mentioned = {}  # lean file -> set of names
    mirrors = set()  # Lean files that a note file of this note mirrors (\filemap)
    cache = {}
    for tex in sorted(NOTE.rglob("*.tex")):
        if "transcript" in tex.parts or "generated" in tex.parts or "out" in tex.parts:
            continue
        src = tex.read_text()

        fm = FILEMAP_RE.search(src)
        where = fm.group(1) if fm else None  # label file:<where> of the note section
        if fm:
            mirrors.add(fm.group(2).strip())

        def block(head, env, code, kind=None, name="", file=""):
            if kind is None:
                return f"{head}\\begin{{{env}}}\n{code}\n\\end{{{env}}}"
            flags.append((kind, name, file, where))
            n = len(flags)
            return f"{head}\\begin{{{env}}}{{{n}}}\n{code}\n\\end{{{env}}}"

        def repl(m):
            head, name, file = m.group(1), m.group(2).strip(), m.group(3).strip()
            path = ROOT / file
            if not path.exists():
                msg = f"file not found: {file}"
                problems.append(f"{tex.relative_to(ROOT)}: {msg}")
                return block(head, "leancodemissing", f"-- MISSING: {msg}", "missing", name, file)
            if file not in cache:
                cache[file] = declarations(path)
            lines, decls = cache[file]
            mentioned.setdefault(file, set()).add(name)
            if name == "variables":
                # Approved if a mark sits right above the first `variable` line.
                first = next((k for k, l in enumerate(lines) if l.startswith("variable ")), None)
                ok = first is not None and first > 0 and APPROVED_RE.match(lines[first - 1])
                return block(head, "leancodeapproved" if ok else "leancode", variables(lines))
            if name not in decls:
                msg = f"no declaration `{name}` in {file}"
                problems.append(f"{tex.relative_to(ROOT)}: {msg}")
                return block(head, "leancodemissing", f"-- MISSING: {msg}", "missing", name, file)
            code = extract(lines, *decls[name])
            if has_sorry(lines, decls[name][1]):
                sorries.append(f"{tex.relative_to(ROOT)}: `{name}` in {file} contains sorry")
                return block(head, "leancodesorry", code, "sorry", name, file)
            if is_approved(lines, decls[name][1]):
                return block(head, "leancodeapproved", code)
            return block(head, "leancode", code)

        new = BLOCK_RE.sub(repl, src)
        if new != src:
            stale.append(str(tex.relative_to(ROOT)))
            if not check:
                tex.write_text(new)

    # The flags list (generated/flags.tex), shown after the file map.
    fl_path = NOTE / "generated" / "flags.tex"
    fl_new = flags_tex(flags)
    if not fl_path.exists() or fl_path.read_text() != fl_new:
        stale.append(rel(fl_path))
        if not check:
            fl_path.parent.mkdir(exist_ok=True)
            fl_path.write_text(fl_new)

    # Declarations of the mirrored Lean files that the note does not mention.
    contents = (NOTE / "CONTENTS.md").read_text() if (NOTE / "CONTENTS.md").exists() else ""
    omitted = set(re.findall(r"`([^`\s]+)`", contents.split("## Not in the note", 1)[-1])) \
        if "## Not in the note" in contents else set()
    missing = []
    for file, (lines, decls) in sorted(cache.items()):
        if file not in mirrors:
            continue  # e.g. Mathlib, or another note's file: only a few declarations are quoted.
        for name in decls:
            short = name.split(".")[-1]
            if short.startswith("_") or name in mentioned[file] or name in omitted:
                continue
            missing.append(f"{file}: `{name}`")

    for p in problems:
        print("ERROR  RED FLAG  " + p)
    for p in sorries:
        print("WARNING  ORANGE FLAG  " + p)
    for s in stale:
        print(("STALE  " if check else "synced ") + s)
    for m in missing:
        print("NOT IN NOTE  " + m)
    if not (problems or stale or missing):
        print("OK: every Lean block matches its source, and every declaration is accounted for.")
    sys.exit(1 if problems or (check and (stale or missing)) else 0)


if __name__ == "__main__":
    main()
