#!/usr/bin/env python3
"""Keep the Lean code blocks in the lecture note in sync with the Lean source.

Every formalized entry in a LectureNote/*.tex file is followed by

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
Docstrings are not copied (the note's prose plays that role).

It then reports Lean declarations that the note does not mention. Low-level
declarations that are deliberately left out of the note are listed in
LectureNote/CONTENTS.md under "Not in the note"; names starting with `_` and
`private` declarations are skipped automatically.

Usage (from anywhere):  python3 LectureNote/tools/sync_lean.py [--check]
  --check  do not write; exit 1 if any block is out of date or any name is missing.
"""
import pathlib
import re
import sys

NOTE = pathlib.Path(__file__).resolve().parent.parent  # LectureNote/
ROOT = NOTE.parent  # repository root

DECL_KW = ("def", "abbrev", "structure", "instance", "theorem", "lemma", "notation")
DECL_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                     r"(def|abbrev|structure|instance|theorem|lemma|notation)\b\s*(\S*)")
STOP_RE = re.compile(r"^(/--|/-!|@\[|private |protected |noncomputable def|"
                     r"def |abbrev |structure |instance|theorem |lemma |notation|"
                     r"end\b|namespace |section\b|variable |open |omit )")
BLOCK_RE = re.compile(r"(\\leanref\{([^}]*)\}\{([^}]*)\}\s*\n\\begin\{leancode\}\n)(.*?)(\\end\{leancode\})",
                      re.S)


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
        kind, name = m.group(1), m.group(2)
        if kind in ("notation", "instance") or not name:
            continue
        if line.startswith("private"):
            continue
        decls[ns[i] + name] = (kind, i)
    return lines, decls


def extract(lines, kind, i):
    """The text of the declaration starting at line i."""
    # Collect the declaration up to the next top-level item.
    j = i + 1
    while j < len(lines) and not STOP_RE.match(lines[j]):
        j += 1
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
    # Append notations declared right after (skipping their docstrings).
    while j < len(lines):
        k = j
        while k < len(lines) and not lines[k].strip():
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
    """Replace `... by` followed by more-indented lines with `... by ⋯`."""
    out, skip_deeper_than = [], None
    for line in body:
        if skip_deeper_than is not None:
            if not line.strip() or indent(line) > skip_deeper_than:
                continue
            skip_deeper_than = None
        if re.search(r"\bby\s*$", line):
            out.append(line.rstrip() + " ⋯")
            skip_deeper_than = indent(line)
        else:
            out.append(line)
    return out


def variables(lines):
    return "\n".join(l for l in lines if l.startswith("variable "))


ENTRY_RE = re.compile(r"\\begin\{(definition|theorem|proposition|lemma|corollary|claim|remark|example)\}")
FILEMAP_RE = re.compile(r"\\filemap\{([^}]*)\}\{([^}]*)\}")
SECTION_RE = re.compile(r"\\section\{(.*)\}")


def tex_escape(s):
    return s.replace("\\", "\\textbackslash{}").replace("_", "\\_").replace("&", "\\&")


def filemap_tex():
    """The file map (generated/filemap.tex): the tree of Lean files covered by the note, in the
    order main.tex inputs them, each with its note section and how many entries are formalized."""
    rows = []  # (lean path, label, section title, formalized, total, lean exists)
    for name in re.findall(r"^\\input\{([^}]*)\}", (NOTE / "main.tex").read_text(), re.M):
        tex = NOTE / (name + ".tex")
        if name == "preamble" or name.startswith("generated/") or not tex.exists():
            continue
        src = tex.read_text()
        fm, sec = FILEMAP_RE.search(src), SECTION_RE.search(src)
        if not fm:
            continue
        lean = fm.group(2)
        formal = len([n for n in re.findall(r"\\leanref\{([^}]*)\}", src) if n.strip() != "variables"])
        rows.append((lean, fm.group(1), sec.group(1) if sec else name, formal,
                     len(ENTRY_RE.findall(src)), (ROOT / lean).exists()))

    # Group by folder below CommHyp/, in order of first appearance; root files come first.
    root, folders = [], {}
    for r in rows:
        rel = pathlib.PurePosixPath(r[0]).relative_to("CommHyp")
        if len(rel.parts) == 1:
            root.append((rel.name, r))
        else:
            folders.setdefault("/".join(rel.parts[:-1]), []).append((rel.name, r))
    # Top-level nodes: each root file, then each folder (with its files).
    nodes = [(name, r, None) for name, r in root] + [(f + "/", None, kids) for f, kids in folders.items()]

    def cell(prefix, label):
        return "\\texttt{" + prefix.replace(" ", "~") + tex_escape(label) + "}"

    def row(prefix, name, r):
        lean, label, title, formal, total, exists = r
        text = cell(prefix, name)
        if not exists:
            text = "\\textcolor{gray}{" + text + " (planned)}"
        return f"{text} & \\S\\ref{{file:{label}}}~{title} & {formal} of {total} \\\\"

    lines = []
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
        "% GENERATED by LectureNote/tools/sync_lean.py from main.tex and the Lean files. Do not edit.",
        "\\section*{File map}",
        "\\addcontentsline{toc}{part}{File map}",
        "The Lean files covered by this note, in the order of the note. Each row gives the note",
        "section that mirrors the file and how many of its entries are formalized. Files marked",
        "(planned) do not exist yet. All files, written and planned: \\texttt{LectureNote/CONTENTS.md}.",
        "",
        "\\medskip\\noindent",
        "\\begin{tabular}{@{}l>{\\raggedright\\arraybackslash}p{0.45\\linewidth}r@{}}",
        "\\textsf{Lean file} & \\textsf{Note section} & \\textsf{Formalized} \\\\ \\hline",
        "\\texttt{CommHyp/} & & \\\\",
        *lines,
        "\\end{tabular}",
        "",
    ])


def main():
    check = "--check" in sys.argv
    # The file map.
    fm_path = NOTE / "generated" / "filemap.tex"
    fm_new = filemap_tex()
    fm_stale = not fm_path.exists() or fm_path.read_text() != fm_new
    if fm_stale and not check:
        fm_path.parent.mkdir(exist_ok=True)
        fm_path.write_text(fm_new)
    problems = []
    stale = ["LectureNote/generated/filemap.tex"] if fm_stale else []
    mentioned = {}  # lean file -> set of names
    cache = {}
    for tex in sorted(NOTE.rglob("*.tex")):
        if "transcript" in tex.parts or "generated" in tex.parts:
            continue
        src = tex.read_text()

        def repl(m):
            name, file = m.group(2).strip(), m.group(3).strip()
            path = ROOT / file
            if not path.exists():
                problems.append(f"{tex.relative_to(ROOT)}: file not found: {file}")
                return m.group(0)
            if file not in cache:
                cache[file] = declarations(path)
            lines, decls = cache[file]
            mentioned.setdefault(file, set()).add(name)
            if name == "variables":
                code = variables(lines)
            elif name in decls:
                code = extract(lines, *decls[name])
            else:
                problems.append(f"{tex.relative_to(ROOT)}: no declaration `{name}` in {file}")
                return m.group(0)
            return m.group(1) + code + "\n" + m.group(5)

        new = BLOCK_RE.sub(repl, src)
        if new != src:
            stale.append(str(tex.relative_to(ROOT)))
            if not check:
                tex.write_text(new)

    # Declarations of the referenced Lean files that the note does not mention.
    contents = (NOTE / "CONTENTS.md").read_text() if (NOTE / "CONTENTS.md").exists() else ""
    omitted = set(re.findall(r"`([^`\s]+)`", contents.split("## Not in the note", 1)[-1])) \
        if "## Not in the note" in contents else set()
    missing = []
    for file, (lines, decls) in sorted(cache.items()):
        for name in decls:
            short = name.split(".")[-1]
            if short.startswith("_") or name in mentioned[file] or name in omitted:
                continue
            missing.append(f"{file}: `{name}`")

    for p in problems:
        print("ERROR  " + p)
    for s in stale:
        print(("STALE  " if check else "synced ") + s)
    for m in missing:
        print("NOT IN NOTE  " + m)
    if not (problems or stale or missing):
        print("OK: every Lean block matches its source, and every declaration is accounted for.")
    sys.exit(1 if problems or (check and (stale or missing)) else 0)


if __name__ == "__main__":
    main()
