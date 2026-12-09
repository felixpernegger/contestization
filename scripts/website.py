#!/usr/bin/env python3
"""Build the contest's website from ladders.toml, the target files and records/.

    scripts/website.py               # write _site/
    scripts/website.py --out DIR     # write DIR/

The page is static: index.html plus the files in site/. Nothing is fetched at view time.
"""

from __future__ import annotations

import argparse
import html
import re
import shutil
import sys
from pathlib import Path

from contest import PERMITTED_AXIOMS, ROOT, ladder_records, load_ladders
from leaderboard import decimal, exact

REPO = "https://github.com/felixpernegger/contestization"
TAO = "https://teorth.github.io/optimizationproblems/"

e = html.escape

LEAN_TOKEN = re.compile(
    r"(?P<doc>/--.*?-/)|(?P<block>/-.*?-/)|(?P<line>--[^\n]*)"
    r"|(?P<str>\"(?:\\.|[^\"\\])*\")|(?P<word>[A-Za-z_][A-Za-z_0-9'.]*)",
    re.S)
LEAN_KEYWORDS = {
    "def", "theorem", "lemma", "namespace", "end", "open", "noncomputable", "public", "import",
    "module", "section", "by", "fun", "where", "let", "structure", "abbrev", "variable",
    "instance", "if", "then", "else", "match", "with", "Prop", "Type", "sorry",
}


def highlight(src: str) -> str:
    """A light Lean highlighter: comments, docstrings, strings, keywords."""
    out, pos = [], 0
    for m in LEAN_TOKEN.finditer(src):
        out.append(e(src[pos:m.start()]))
        kind, text = m.lastgroup, m.group()
        if kind in ("doc", "block", "line"):
            out.append(f'<span class="c">{e(text)}</span>')
        elif kind == "str":
            out.append(f'<span class="s">{e(text)}</span>')
        elif text in LEAN_KEYWORDS:
            out.append(f'<span class="k">{e(text)}</span>')
        else:
            out.append(e(text))
        pos = m.end()
    out.append(e(src[pos:]))
    return "".join(out)


def blob(path: str) -> str:
    return f"{REPO}/blob/main/{path}"


def proof_link(repo: str, rev: str) -> str:
    short = e(rev[:7])
    if repo.startswith("https://github.com/"):
        url = f"{repo.removesuffix('.git')}/tree/{rev}"
        return f'<a href="{e(url)}"><code>{short}</code></a>'
    return f"<code>{short}</code>"


def ladder_html(key: str, lad: dict) -> str:
    lower = lad["direction"] == "lower"
    sign = "≥" if lower else "≤"
    recs = ladder_records(ROOT, key)
    target = (ROOT / lad["file"]).read_text().rstrip("\n")
    challenge = (f"{target}\n\nnamespace Submission\n\n"
                 f"-- `q` is your record's exact bound, for example `(3258840745 / 1000000000 : ℚ)`.\n"
                 f"theorem bound : {lad['predicate']} q := by\n  sorry\n\nend Submission")

    if recs:
        num, meta, q = recs[-1]
        current = f"""
        <div class="current">
          <div class="label">Current record</div>
          <div class="bound">C {sign} <span class="num">{e(decimal(q, lad['direction']))}</span></div>
          <div class="by"><a href="{e(blob(f'records/{key}/R{num:03}.toml'))}">R{num:03}</a>
            by {e(meta['author'])}</div>
        </div>"""
    else:
        current = f"""
        <div class="current empty">
          <div class="label">Current record</div>
          <div class="bound">C {sign} <span class="num">?</span></div>
          <div class="by">Open: the first proof sets the record.</div>
        </div>"""

    history = ""
    if recs:
        rows = []
        for num, meta, q in reversed(recs):
            rows.append(
                f"<tr><td><a href=\"{e(blob(f'records/{key}/R{num:03}.toml'))}\">R{num:03}</a></td>"
                f"<td class=\"num\">{e(decimal(q, lad['direction']))}</td>"
                f"<td><code>{e(exact(q))}</code></td>"
                f"<td>{e(meta['author'])}</td>"
                f"<td>{e(meta.get('description', ''))}</td>"
                f"<td>{proof_link(meta['repo'], meta['rev'])}</td></tr>")
        history = f"""
        <details>
          <summary>All records ({len(recs)})</summary>
          <div class="table-wrap"><table>
            <thead><tr><th>Record</th><th>C {sign}</th><th>Exact</th><th>Author</th>
              <th>Description</th><th>Proof</th></tr></thead>
            <tbody>{''.join(rows)}</tbody>
          </table></div>
        </details>"""

    return f"""
      <article class="ladder {lad['direction']}" id="{e(key)}">
        <div class="ladder-head">
          <div class="meta">
            <div class="tags"><span class="tag const">{e(lad['constant'])}</span>
              <span class="tag dir">{e(lad['direction'])} bounds</span>
              <code class="key">{e(key)}</code></div>
            <h3>{e(lad['title'])}</h3>
            <p class="proves">Records prove <code>{e(lad['predicate'])} q</code>,
              that is <span class="math">C {sign} q</span>.</p>
            <p class="known"><span class="label">Literature when the ladder opened</span>
              {e(lad['known'])}</p>
            <p class="links"><a href="{e(blob(lad['file']))}">Statement on GitHub</a>
              · <a href="{e(lad['tao'])}">Tao's table, {e(lad['constant'])}</a></p>
          </div>{current}
        </div>
        <details>
          <summary>The challenge a record must prove</summary>
          <pre class="lean"><code>{highlight(challenge)}</code></pre>
        </details>{history}
      </article>"""


def render() -> str:
    ladders = load_ladders()
    n_records = sum(len(ladder_records(ROOT, k)) for k in ladders)
    toolchain = (ROOT / "lean-toolchain").read_text().strip().split(":")[-1]
    axioms = ", ".join(f"<code>{a}</code>" for a in PERMITTED_AXIOMS)
    ladder_list = "".join(ladder_html(k, lad) for k, lad in ladders.items())
    index_rows = "".join(
        f'<li><a href="#{e(k)}"><span class="tag const">{e(lad["constant"])}</span> '
        f'{e(lad["title"])} <span class="dirmark">{e(lad["direction"])}</span></a></li>'
        for k, lad in ladders.items())

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>contestization: verified records for open optimization constants</title>
  <meta name="description" content="A contest for Lean-verified bounds on open constants from Tao's optimization-constants table.">
  <link rel="icon" href="favicon.svg" type="image/svg+xml">
  <link rel="stylesheet" href="style.css">
</head>
<body>
  <header class="site">
    <div class="wrap bar">
      <a class="wordmark" href="#top">contestization</a>
      <nav>
        <a href="#ladders">Ladders</a>
        <a href="#rules">Rules</a>
        <a href="#judging">Judging</a>
        <a href="#submit">Submit</a>
        <a href="{REPO}">GitHub</a>
      </nav>
    </div>
  </header>

  <main id="top">
    <section class="hero wrap">
      <p class="eyebrow">A contest in Lean 4</p>
      <h1>Formally verified records for open optimization constants</h1>
      <p class="lead"><a href="{TAO}">Tao's optimization-constants table</a> collects constants
        whose exact values are unknown, with the best bounds anyone has proved. Here every bound
        is a Lean proof, checked by one standard, and every new record has to beat the one before
        it.</p>
      <dl class="facts">
        <div><dt>Ladders</dt><dd>{len(ladders)}</dd></div>
        <div><dt>Records</dt><dd>{n_records}</dd></div>
        <div><dt>Lean &amp; Mathlib</dt><dd>{e(toolchain)}</dd></div>
        <div><dt>Checked by</dt><dd>lake comparator</dd></div>
      </dl>
      <ul class="ladder-index">{index_rows}</ul>
    </section>

    <section class="wrap" id="ladders">
      <h2>Ladders</h2>
      <p class="section-lead">A ladder is one side of one constant. A record on a lower ladder
        proves <span class="math">C ≥ q</span>, on an upper ladder
        <span class="math">C ≤ q</span>, for an exact rational <span class="math">q</span>.
        Each ladder is on the side where the constant has been moving. The literature values are
        context, not a threshold: the first record only has to be a proof.</p>
      {ladder_list}
    </section>

    <section class="wrap" id="rules">
      <h2>Rules</h2>
      <ol class="rules">
        <li><strong>A record</strong> is a file <code>records/&lt;ladder&gt;/R&lt;NNN&gt;.toml</code>
          naming an exact rational bound and a Lean proof in your own git repository, pinned by
          commit.</li>
        <li><strong>It must prove</strong> <code>theorem Submission.bound : Lower q</code> (or
          <code>Upper q</code>) with the target's definitions exactly as in its file, and
          <span class="math">q</span> must strictly beat the previous record.</li>
        <li><strong>Proofs may be classical.</strong> Only the axioms {axioms} are allowed. No
          <code>sorry</code>, <code>native_decide</code> or new axioms, and no dependencies beyond
          Mathlib.</li>
        <li><strong>Credit.</strong> If a record formalizes someone else's construction or
          argument, its description says so.</li>
      </ol>
      <p class="note">Every proof uses exactly Lean and Mathlib {e(toolchain)}. The version is
        bumped only between records, and old proofs need not keep compiling.</p>
    </section>

    <section class="wrap" id="judging">
      <h2>How a submission is judged</h2>
      <ol class="steps">
        <li><span class="step-n">1</span><h3>Format</h3>
          <p>The pull request must add exactly one file: the next record of an existing
            ladder.</p></li>
        <li><span class="step-n">2</span><h3>Judge</h3>
          <p><a href="{blob('scripts/judge.py')}"><code>judge.py</code></a> checks the bound
            beats the record, clones your proof at the pinned commit and writes the challenge:
            the target file verbatim, then the theorem with <code>sorry</code>.
            <code>lake comparator</code> builds your code in a sandbox, checks the statement and
            every definition it uses against the challenge, replays the proof in the kernel and
            checks the axioms.</p></li>
        <li><span class="step-n">3</span><h3>Verdict</h3>
          <p>An accepted record is merged automatically and the leaderboard updates. A rejected
            one is closed with the reason. A proof too big for GitHub's runners is judged by a
            maintainer with the same script.</p></li>
      </ol>
    </section>

    <section class="wrap" id="submit">
      <h2>Submitting a record</h2>
      <div class="submit-grid">
        <div>
          <h3>1. Start a proof repository</h3>
          <p>From a checkout of the contest repository:</p>
          <pre><code>python3 scripts/challenge.py init ../my-proof 9a-lower 3258840745/1000000000 --name MyProof</code></pre>
          <p>This creates a Lake project pinned to the contest's Lean and Mathlib, with
            <code>Challenge.lean</code> (do not edit) and <code>Solution.lean</code>, where you
            replace the <code>sorry</code> with your proof.</p>
          <h3>2. Check it yourself</h3>
          <pre><code>lake exe cache get
lake comparator --config comparator.json</code></pre>
          <p>This is the check the judge runs. Commit, push, and note the full commit hash.</p>
        </div>
        <div>
          <h3>3. Open a pull request</h3>
          <p>Fork the repository and add the next record file, for example
            <code>records/9a-lower/R001.toml</code>:</p>
          <pre><code>author = "Your Name"
repo = "https://github.com/you/my-proof"
rev = "&lt;full 40-character commit&gt;"
module = "Solution"
bound = "3258840745/1000000000"
description = "Construction of [Ga26], n = 15"</code></pre>
          <p>The pull request must change only this file. The full guide is in
            <a href="{blob('CONTRIBUTING.md')}">CONTRIBUTING.md</a>.</p>
        </div>
      </div>
    </section>

    <section class="wrap" id="about">
      <h2>About</h2>
      <p>The contest is an append-only ladder of records per constant, in the style of
        <a href="https://github.com/kim-em/name-the-biggest-number">name-the-biggest-number</a>.
        The idea goes back to Michael Stoll's
        <a href="https://leanprover.zulipchat.com/#narrow/channel/113488-general/topic/New.20results.20by.20Alp.C3.B6ge.20and.20anonymous.20author">suggestion
        on the Lean Zulip</a> of a contest to bring down explicit constants. Proof repositories use
        the layout of the <a href="https://palomar-registry.org">Palomar registry</a>, so the same
        proof can be registered there too.</p>
      <p>Three target files reuse definitions from
        <a href="https://github.com/google-deepmind/formal-conjectures">formal-conjectures</a>
        verbatim (Apache-2.0, Copyright The Formal Conjectures Authors), so existing proofs carry
        over. The contest does not depend on it.</p>
    </section>
  </main>

  <footer class="site">
    <div class="wrap">
      <p>Generated from <a href="{REPO}">the contest repository</a>; the standings there,
        in <a href="{blob('RECORDS.md')}">RECORDS.md</a>, are authoritative. Descriptions are
        written by submitters and are not checked. Apache-2.0.</p>
    </div>
  </footer>
</body>
</html>
"""


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--out", type=Path, default=ROOT / "_site")
    args = p.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    for f in (ROOT / "site").iterdir():
        if f.is_file():
            shutil.copy(f, args.out / f.name)
    (args.out / "index.html").write_text(render())
    return 0


if __name__ == "__main__":
    sys.exit(main())
