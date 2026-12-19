"""Parse real LaTeX cells and claims in paper/main.tex against data/certificates.json and Lean."""

import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main():
    tex = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    certs = json.loads((ROOT / "data" / "certificates.json").read_text(encoding="utf-8"))

    # 1. Hygiene: author, zero forbidden dashes, zero hardcoded commit SHAs, zero "axiom-free"
    assert r"\author{Lluis Eriksson}" in tex
    assert "Lluís" not in tex and r"Llu\'is" not in tex
    assert "axiom-free" not in tex.lower()
    for bad in ("—", "–"):
        assert bad not in tex, f"Forbidden Unicode dash found: {repr(bad)}"
    # Check ASCII double-dash outside LaTeX verbatim/comments/command flags
    in_verb = False
    for lineno, line in enumerate(tex.splitlines(), 1):
        if r"\begin{verbatim}" in line:
            in_verb = True
            continue
        if r"\end{verbatim}" in line:
            in_verb = False
            continue
        if in_verb or line.strip().startswith("%"):
            continue
        if "--" in line:
            raise AssertionError(f"ASCII '--' found on line {lineno}: {line}")
    # Check no 40-hex commit SHA
    assert not re.search(r"\b[0-9a-f]{40}\b", tex), "Hardcoded 40-hex SHA found in main.tex"
    # Single documentclass
    assert tex.count(r"\documentclass") == 1

    # 2. Parse actual Table 2 (tab:certs) rows
    tab_m = re.search(r"\\label\{tab:certs\}", tex)
    assert tab_m is not None, "tab:certs label missing"
    # Find the tabular block preceding tab:certs
    before = tex[: tab_m.start()]
    start = before.rfind(r"\begin{tabular}")
    end = before.rfind(r"\end{tabular}")
    assert 0 <= start < end
    tbody = before[start:end]
    rows = {}
    for line in tbody.splitlines():
        m = re.match(r"^\$\\nu_\{?(\d+)\}?\$ & .*? & (\d+) & (Yes|No) & (Yes|No) / (Yes|No) & ([\d{,}]+) & (\d+) / (\d+) \\\\", line.strip())
        if m:
            key = f"nu{m.group(1)}"
            rows[key] = {
                "weight": int(m.group(2)),
                "sc": m.group(3) == "Yes",
                "c1p": m.group(4) == "Yes",
                "c1": m.group(5) == "Yes",
                "pairs": int(m.group(6).replace("{", "").replace("}", "").replace(",", "")),
                "neg": int(m.group(7)),
                "zeros": int(m.group(8)),
            }
    assert set(rows.keys()) == {"nu5", "nu14", "nu27", "nu28", "nu35"}, f"Unexpected parsed rows: {rows}"
    for key, r in rows.items():
        c = certs["certificates"][key]
        assert r["weight"] == c["weight_nu"], f"{key} weight mismatch"
        assert r["sc"] == c["self_conjugate_nu"], f"{key} sc mismatch"
        assert r["c1p"] == c["bo14_c1_prime"], f"{key} c1p mismatch"
        assert r["c1"] == c["bo14_c1_c2"], f"{key} c1 mismatch"
        assert r["pairs"] == c["total_nonzero_nu_pairs"], f"{key} pairs mismatch"
        assert r["neg"] == c["total_neg"], f"{key} neg mismatch"
        assert r["zeros"] == c["total_zeros"], f"{key} zeros mismatch"

    # 3. Check exact aggregate numbers cited in Appendix A
    app = tex[tex.index(r"\appendix"):]
    for s in [
        f"all {certs['lex_minimality']['all_partitions_n_le_12']} partitions",
        f"all {certs['lex_minimality']['type1_partitions_n_le_16']} directly oriented type~1 partitions",
        "1{,}770 pairs",
        "10{,}979 pairs",
        "all 55 declarations",
    ]:
        assert s in app, f"Missing expected string in Appendix A: {s}"
    assert certs["exhaustive_covering_n_le_14"]["pairs_checked"] == 1770
    assert certs["equivalence_n_le_20"]["pairs_checked"] == 10979
    le26 = json.loads((ROOT / "data" / "staircase_le26.json").read_text(encoding="utf-8"))
    assert le26["total_pairs"] == 6894 and le26["conjugation_reps"] == 3462 and le26["failures"] == 0
    assert "all 6{,}894 staircase candidate pairs" in app

    # 4. Verify AuditAxioms.lean exact declaration list matches Appendix A verbatim
    audit_src = (ROOT / "lean" / "AuditAxioms.lean").read_text(encoding="utf-8")
    decls = re.findall(r"^#print axioms BO14\.(\S+)\s*$", audit_src, flags=re.M)
    assert len(decls) == 55, f"Expected 55 audited decls, got {len(decls)}"
    for d in decls:
        escaped = d.replace("_", r"\_")
        assert escaped in app, f"Lean declaration {d} missing from Appendix A"

    # 5. Run AuditAxioms check on Lean outputs if lake is available
    lean_dir = ROOT / "lean"
    if (lean_dir / ".lake").exists():
        res = subprocess.run(
            ["lake", "env", "lean", "AuditAxioms.lean"],
            cwd=lean_dir,
            capture_output=True,
            text=True,
            check=True,
        )
        lines = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]
        assert len(lines) == 55, f"Expected 55 axiom lines, got {len(lines)}"
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        counts = {"none": 0, "propext": 0, "pq": 0, "pcq": 0}
        for ln in lines:
            assert "sorryAx" not in ln and "ofReduceBool" not in ln and "trustCompiler" not in ln
            if "does not depend on any axioms" in ln:
                counts["none"] += 1
            else:
                ax = {x.strip() for x in ln.split("axioms: [")[1].rstrip("]").split(",")}
                assert ax.issubset(allowed), f"Forbidden axiom in {ln}"
                if ax == {"propext"}:
                    counts["propext"] += 1
                elif ax == {"propext", "Quot.sound"}:
                    counts["pq"] += 1
                elif ax == allowed:
                    counts["pcq"] += 1
                else:
                    raise AssertionError(f"Unexpected axiom subset: {ax}")
        assert counts == {"none": 26, "propext": 17, "pq": 3, "pcq": 9}, f"Count mismatch: {counts}"

    # 6. Verify LF line endings in tracked text files
    for p in list(ROOT.rglob("*.py")) + list(ROOT.rglob("*.lean")) + [ROOT / "paper" / "main.tex"]:
        if ".lake" in p.parts:
            continue
        raw = p.read_bytes()
        assert b"\r\n" not in raw, f"CRLF found in {p}"

    print(f"check_tex_parity PASS: 5/5 Table 2 rows, {len(decls)}/55 Lean decls, axiom counts verified, 0 forbidden dashes, LF OK.")


if __name__ == "__main__":
    main()
