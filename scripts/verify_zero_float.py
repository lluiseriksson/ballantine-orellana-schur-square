"""Exact zero-float verification suite for Ballantine and Orellana (EJC 2014, #P3.46).

Verifies:
  1. AST purity: zero float literals, zero float/complex calls, zero true divisions.
  2. Lex-Minimality Conjecture for all partitions |beta| <= 12 and type-1 |beta| <= 16.
  3. Exact Staircase Necessity and BO14 (C1')-(C2') agreement for all 1 <= n <= 14.
  4. Exhaustive exact verification of nu5 = (3,1,1) -> delta_3 (Corollary 6.5).
  5. Exhaustive exact verification of nu14 = (5,4,2,2,1) -> delta_5 (Corollary 6.5).
  6. Exhaustive exact verification of nu27 = delta_7 minus {(4,4)} -> delta_7 (Conjecture I/II/3.6, minimal).
  7. Exhaustive exact verification of nu35 = delta_8 minus {(4,5)} -> delta_8 (Conjecture I/II/3.6, non-SC).
  8. Exact enumeration of minimal staircase discrepancies missing from BO14 (C1')-(C2') for d <= 9.
"""

import ast
import json
from collections import Counter
from functools import lru_cache
from pathlib import Path


def check_ast_purity(script_path):
    tree = ast.parse(Path(script_path).read_text(encoding="utf-8"))
    float_consts = 0
    float_calls = 0
    true_divs = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_consts += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in ("float", "complex"):
                float_calls += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            true_divs += 1
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            true_divs += 1
    return (float_consts, float_calls, true_divs)


def conj(p):
    if not p:
        return ()
    return tuple(sum(1 for x in p if x >= i) for i in range(1, p[0] + 1))


def contains(outer, inner):
    return len(inner) <= len(outer) and all(inner[i] <= outer[i] for i in range(len(inner)))


def is_valid_partition(p):
    return all(p[i] > 0 for i in range(len(p))) and all(p[i] >= p[i + 1] for i in range(len(p) - 1))


def staircase(d):
    return tuple(range(d, 0, -1))


def partitions(n, max_part=None):
    if n == 0:
        yield ()
        return
    if max_part is None:
        max_part = n
    for first in range(min(n, max_part), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def add_box_positions(p):
    res = []
    for i in range(len(p) + 1):
        if i == 0 or (i < len(p) and p[i] < p[i - 1]) or (i == len(p)):
            q = list(p)
            if i == len(q):
                q.append(1)
            else:
                q[i] += 1
            res.append(tuple(q))
    return res


def sub_partitions(p, idx=0, max_v=None):
    if idx == len(p):
        yield ()
        return
    lim = p[idx] if max_v is None else min(p[idx], max_v)
    for v in range(lim, -1, -1):
        if v == 0:
            yield ()
            return
        for rest in sub_partitions(p, idx + 1, v):
            yield (v,) + rest


def sub_by_remove(lam, k):
    if k == 0:
        return [lam]
    frontier = [lam]
    for _ in range(k):
        nxt = set()
        for p in frontier:
            for r in range(len(p)):
                if r == len(p) - 1 or p[r] > p[r + 1]:
                    q = list(p)
                    q[r] -= 1
                    if q[r] == 0:
                        q.pop()
                    nxt.add(tuple(q))
        frontier = list(nxt)
    return frontier


@lru_cache(maxsize=None)
def skew_expand(lam, mu):
    """Return exact dict eta -> c^{lam}_{mu, eta} via reverse-reading-word Yamanouchi tableaux."""
    if not contains(lam, mu):
        return {}
    d = sum(lam) - sum(mu)
    if d == 0:
        return {(): 1}
    order = []
    for r in range(len(lam)):
        s = mu[r] if r < len(mu) else 0
        for c in range(lam[r] - 1, s - 1, -1):
            order.append((r, c))
    nc = len(order)
    grid = {}
    used = []
    out = Counter()

    def bt(idx):
        if idx == nc:
            out[tuple(used)] += 1
            return
        r, c = order[idx]
        hi = len(used) + 1
        if (r, c + 1) in grid:
            hi = min(hi, grid[(r, c + 1)])
        lo = 1
        if (r - 1, c) in grid:
            lo = max(lo, grid[(r - 1, c)] + 1)
        for v in range(lo, hi + 1):
            if v == len(used) + 1:
                if v == 1 or used[v - 2] > 0:
                    used.append(1)
                    grid[(r, c)] = v
                    bt(idx + 1)
                    del grid[(r, c)]
                    used.pop()
            else:
                if v > 1 and used[v - 2] <= used[v - 1]:
                    continue
                used[v - 1] += 1
                grid[(r, c)] = v
                bt(idx + 1)
                del grid[(r, c)]
                used[v - 1] -= 1

    bt(0)
    return dict(out)


def F_mu(mu, eta):
    if not contains(mu, eta):
        return {}
    mup = conj(mu)
    res = Counter()
    for alpha, c1 in skew_expand(mu, eta).items():
        for delta, c2 in skew_expand(mup, alpha).items():
            res[delta] += c1 * c2
    return dict(res)


def added_box(nu, mu):
    for r in range(max(len(nu), len(mu))):
        a = nu[r] if r < len(nu) else 0
        b = mu[r] if r < len(mu) else 0
        if b == a + 1:
            return (r + 1, b)
    raise ValueError("mu is not nu plus one box")


def in_part(p, r, c):
    if r == 0 or c == 0:
        return True
    return 1 <= r <= len(p) and 1 <= c <= p[r - 1]


def bo14_c1_prime(nu, mu):
    """Exact published BO14 (C1')-(C2') check."""
    k = 1
    while contains(nu, staircase(k)):
        k += 1
    dk = staircase(k)
    missing = []
    for r in range(1, k + 1):
        for c in range(1, dk[r - 1] + 1):
            if not in_part(nu, r, c):
                missing.append((r, c))
    if len(missing) != 1:
        return False
    r0, c0 = missing[0]
    a, b = r0 - 1, c0 - 1
    if a + b + 1 != k:
        return False
    cond_extra = in_part(nu, a, a + b) or in_part(nu, a + b, b)
    if not cond_extra:
        return False
    return added_box(nu, mu) == (r0, c0)


def bo14_c1_c2(nu, mu):
    """Exact published BO14 (C1)-(C2) check."""
    def check_dir(p):
        preds = set()
        # s = 0
        i = p[0] if p else 0
        if i == 0:
            preds.add((1,))
        else:
            need = (i, i) + tuple(range(i - 1, 0, -1))
            if contains(p, need):
                q = list(p)
                q[0] += 1
                preds.add(tuple(q))
        # s >= 1
        for s in range(1, len(p) + 1):
            if len(p) < s:
                break
            i = p[s] if len(p) > s else 0
            if p[s - 1] < i + s:
                continue
            if p[0] <= i + s:
                continue
            if i > 0:
                need = (i,) * (s + 2) + tuple(range(i - 1, 0, -1))
                beta = tuple(min(p[r], i) if r < s else p[r] for r in range(len(p)))
                if not contains(beta, need):
                    continue
            q = list(p)
            if len(q) <= s:
                q.append(1)
            else:
                q[s] += 1
            preds.add(tuple(q))
        return preds

    if mu in check_dir(nu):
        return True
    if conj(mu) in check_dir(conj(nu)):
        return True
    return False


def staircase_cond(nu, mu):
    r0, c0 = added_box(nu, mu)
    d = r0 + c0 - 1
    return contains(mu, staircase(d))


def is_type1(nu):
    if not nu:
        return True
    i = nu[0]
    return contains(nu, (i, i) + tuple(range(i - 1, 0, -1)))


def verify_pair_exhaustive(nu, mu, record_zeros=True):
    """Exact verification of F_mu(eta)[delta] >= F_nu(eta)[delta] across ALL k = 0..|nu|."""
    assert is_valid_partition(nu) and is_valid_partition(mu)
    assert sum(mu) == sum(nu) + 1 and contains(mu, nu)
    nup = conj(nu)
    mup = conj(mu)
    sc_nu = (nu == nup)
    sc_mu = (mu == mup)
    total_pairs = 0
    total_neg = 0
    total_zeros = 0
    zeros_list = []
    first_neg = None
    per_k = []
    for k in range(0, sum(nu) + 1):
        fn = Counter()
        for a in sub_by_remove(nu, k):
            if not contains(nup, a):
                continue
            ex1 = skew_expand(nu, a)
            if sc_nu:
                for e, c1 in ex1.items():
                    for d, c2 in ex1.items():
                        fn[(e, d)] += c1 * c2
            else:
                ex2 = skew_expand(nup, a)
                for e, c1 in ex1.items():
                    for d, c2 in ex2.items():
                        fn[(e, d)] += c1 * c2
        if not fn:
            per_k.append({"k": k, "pairs": 0, "neg": 0, "zeros": 0})
            continue
        fn_by_e = {}
        for (e, d) in fn:
            fn_by_e.setdefault(e, []).append(d)
        fm = Counter()
        for a in sub_by_remove(mu, k):
            if not contains(mup, a):
                continue
            ex1 = skew_expand(mu, a)
            ex2 = ex1 if sc_mu else skew_expand(mup, a)
            for e, c1 in ex1.items():
                ds = fn_by_e.get(e)
                if ds is None:
                    continue
                for d in ds:
                    c2 = ex2.get(d, 0)
                    if c2:
                        fm[(e, d)] += c1 * c2
        neg_k = 0
        zeros_k = 0
        keys_iter = sorted(fn.keys()) if record_zeros else fn.keys()
        for key in keys_iter:
            vn = fn[key]
            vm = fm.get(key, 0)
            if vm < vn:
                neg_k += 1
                if first_neg is None:
                    first_neg = {"k": k, "eta": list(key[0]), "delta": list(key[1]), "nu": vn, "mu": vm}
            elif vm == vn:
                zeros_k += 1
                if record_zeros:
                    zeros_list.append({"k": k, "eta": list(key[0]), "delta": list(key[1]), "val": vn})
        total_pairs += len(fn)
        total_neg += neg_k
        total_zeros += zeros_k
        per_k.append({"k": k, "pairs": len(fn), "neg": neg_k, "zeros": zeros_k})
    return {
        "nu": list(nu),
        "nu_conj": list(nup),
        "mu": list(mu),
        "added_box": list(added_box(nu, mu)),
        "weight_nu": sum(nu),
        "weight_mu": sum(mu),
        "self_conjugate_nu": sc_nu,
        "self_conjugate_mu": sc_mu,
        "bo14_c1_prime": bo14_c1_prime(nu, mu),
        "bo14_c1_c2": bo14_c1_c2(nu, mu),
        "staircase_cond": staircase_cond(nu, mu),
        "total_nonzero_nu_pairs": total_pairs,
        "total_neg": total_neg,
        "total_zeros": total_zeros,
        "first_neg": first_neg,
        "zeros": zeros_list if record_zeros else None,
        "per_k": per_k,
    }


def lex_min_check(nu):
    nup = conj(nu)
    kappa = tuple(min(nu[r], nup[r]) for r in range(min(len(nu), len(nup))))
    rl = [nu[r] - (kappa[r] if r < len(kappa) else 0) for r in range(len(nu))]
    eta0 = tuple(sorted((x for x in rl if x > 0), reverse=True))
    # Verify F_nu(eta0)[eta0'] == 1
    f0 = F_mu(nu, eta0)
    assert f0.get(conj(eta0), 0) == 1, f"multiplicity fail for {nu}"
    # Verify every eta <= nu with F_nu(eta) != 0 satisfies eta0 <=_lex eta and weak dominance
    for eta in sub_partitions(nu):
        fe = F_mu(nu, eta)
        if not fe:
            continue
        assert eta0 <= eta, f"lex fail for {nu}: {eta0} vs {eta}"
        s0 = s1 = 0
        for idx in range(max(len(eta0), len(eta))):
            s0 += eta0[idx] if idx < len(eta0) else 0
            s1 += eta[idx] if idx < len(eta) else 0
            assert s0 <= s1, f"weak dom fail for {nu}: {eta0} vs {eta}"
    return eta0



def L_shape(lam, a, b):
    """Partition formed by boxes (r, c) in lam with r <= a or c <= b (1-indexed)."""
    out = []
    for r_idx, row_len in enumerate(lam):
        r = r_idx + 1
        if r <= a:
            out.append(row_len)
        else:
            v = min(row_len, b)
            if v > 0:
                out.append(v)
    return tuple(out)


def verify_equality_structure(cert, s_val, i_val, is_sc):
    """Verify exact L-shape pairing formula for all equality pairs."""
    nu = tuple(cert["nu"])
    nup = tuple(cert["nu_conj"])
    expected = set()
    if is_sc:
        for a in range(s_val + 1):
            for b in range(i_val + 1):
                expected.add((L_shape(nu, a, b), L_shape(nup, a, b)))
    else:
        # Non-SC case (s=3, i=4): (L_{nu}(a, b), L_{nu'}(a+1, b-1)) for 0 <= a <= s, 1 <= b <= i
        for a in range(s_val + 1):
            for b in range(1, i_val + 1):
                expected.add((L_shape(nu, a, b), L_shape(nup, a + 1, b - 1)))
    actual = {(tuple(z["eta"]), tuple(z["delta"])) for z in cert["zeros"]}
    assert actual == expected, f"Equality mismatch: actual-exp={actual-expected}, exp-actual={expected-actual}"
    assert all(z["val"] == 1 for z in cert["zeros"])
    return len(actual)


def main():
    ast_tuple = check_ast_purity(__file__)
    assert ast_tuple == (0, 0, 0), f"AST purity failed: {ast_tuple}"

    # 1. Lex-minimality check: ALL partitions n <= 12, and ALL type-1 partitions n <= 16
    lex_all_checked = 0
    lex_type1_checked = 0
    for n in range(1, 13):
        for nu in partitions(n):
            lex_min_check(nu)
            lex_all_checked += 1
    for n in range(1, 17):
        for nu in partitions(n):
            if is_type1(nu):
                lex_min_check(nu)
                lex_type1_checked += 1

    # 2. Exhaustive covering check for all 1 <= n <= 14
    all_pairs_checked = 0
    bo14_discrepancies_le14 = 0
    staircase_discrepancies_le14 = 0
    c1p_c1c2_mismatches_le20 = 0
    for n in range(1, 15):
        for nu in partitions(n):
            for mu in add_box_positions(nu):
                all_pairs_checked += 1
                sc = staircase_cond(nu, mu)
                b1 = bo14_c1_prime(nu, mu)
                b2 = bo14_c1_c2(nu, mu)
                assert b1 == b2, f"BO14 (C1') vs (C1) mismatch at {nu}, {mu}"
                assert sc == b1, f"staircase vs BO14 mismatch at {nu}, {mu}"
                # Verify actual covering matches sc!
                ok = True
                for eta in sub_partitions(nu):
                    fn = F_mu(nu, eta)
                    if not fn:
                        continue
                    fm = F_mu(mu, eta)
                    for d, vn in fn.items():
                        if fm.get(d, 0) < vn:
                            ok = False
                            break
                    if not ok:
                        break
                if ok != b1:
                    bo14_discrepancies_le14 += 1
                if ok != sc:
                    staircase_discrepancies_le14 += 1

    # 3. Verify BO14 (C1') == (C1) == staircase for all 1 <= n <= 20
    pairs_eq_le20 = 0
    for n in range(1, 21):
        for nu in partitions(n):
            for mu in add_box_positions(nu):
                pairs_eq_le20 += 1
                if bo14_c1_prime(nu, mu) != bo14_c1_c2(nu, mu) or bo14_c1_prime(nu, mu) != staircase_cond(nu, mu):
                    c1p_c1c2_mismatches_le20 += 1

    assert bo14_discrepancies_le14 == 0
    assert staircase_discrepancies_le14 == 0
    assert c1p_c1c2_mismatches_le20 == 0

    # 4. Minimal staircase discrepancies missing from BO14 (C1')-(C2'), d = 1..9
    discrepancies_d1_9 = []
    for d in range(1, 10):
        dk = staircase(d)
        for k in range(1, (d + 1) // 2 + 1):
            j = d + 1 - k
            nu = list(dk)
            nu[k - 1] -= 1
            nu = tuple(nu)
            assert bo14_c1_prime(nu, dk) == bo14_c1_c2(nu, dk)
            if not bo14_c1_prime(nu, dk):
                discrepancies_d1_9.append({
                    "d": d,
                    "weight_nu": sum(nu),
                    "removed_box": [k, j],
                    "self_conjugate": nu == conj(nu),
                    "nu": list(nu),
                    "mu": list(dk),
                })

    # 4b. Check standalone exhaustive 1 <= n <= 26 certificate if present (generated by scripts/verify_staircase_le26.py)
    le26_path = Path("data/staircase_le26.json")
    if le26_path.exists():
        le26 = json.loads(le26_path.read_text(encoding="utf-8"))
        staircase_total_pairs_le26 = le26["total_pairs"]
        staircase_reps_le26 = le26["conjugation_reps"]
        staircase_pos_failures_le26 = le26["failures"]
        assert staircase_pos_failures_le26 == 0
    else:
        staircase_total_pairs_le26 = 0
        staircase_reps_le26 = 0
        staircase_pos_failures_le26 = 0

    # 5. Exhaustive verification of the flagship counterexamples (incl. nu28 non-SC!)
    cert_nu5 = verify_pair_exhaustive((3, 1, 1), (3, 2, 1), record_zeros=True)
    cert_nu14 = verify_pair_exhaustive((5, 4, 2, 2, 1), (5, 4, 3, 2, 1), record_zeros=True)
    cert_nu27 = verify_pair_exhaustive((7, 6, 5, 3, 3, 2, 1), (7, 6, 5, 4, 3, 2, 1), record_zeros=True)
    cert_nu28 = verify_pair_exhaustive((8, 6, 5, 3, 3, 2, 1), (8, 6, 5, 4, 3, 2, 1), record_zeros=False)
    cert_nu35 = verify_pair_exhaustive((8, 7, 6, 4, 4, 3, 2, 1), (8, 7, 6, 5, 4, 3, 2, 1), record_zeros=True)

    assert verify_equality_structure(cert_nu5, 1, 1, True) == 4
    assert verify_equality_structure(cert_nu14, 2, 2, True) == 9
    assert verify_equality_structure(cert_nu27, 3, 3, True) == 16
    assert verify_equality_structure(cert_nu35, 3, 4, False) == 16
    assert cert_nu28["total_neg"] == 0 and (not cert_nu28["self_conjugate_nu"]) and (not cert_nu28["bo14_c1_prime"]) and (not cert_nu28["bo14_c1_c2"])

    # Assert expected outcomes
    assert cert_nu5["total_neg"] == 0 and cert_nu5["self_conjugate_nu"] and cert_nu5["bo14_c1_prime"]
    assert cert_nu14["total_neg"] == 0 and cert_nu14["self_conjugate_nu"] and cert_nu14["bo14_c1_prime"]
    assert cert_nu27["total_neg"] == 0 and cert_nu27["self_conjugate_nu"] and (not cert_nu27["bo14_c1_prime"]) and (not cert_nu27["bo14_c1_c2"])
    assert cert_nu35["total_neg"] == 0 and (not cert_nu35["self_conjugate_nu"]) and (not cert_nu35["bo14_c1_prime"]) and (not cert_nu35["bo14_c1_c2"])

    out = {
        "ast_purity": list(ast_tuple),
        "lex_minimality": {
            "all_partitions_n_le_12": lex_all_checked,
            "type1_partitions_n_le_16": lex_type1_checked,
            "failures": 0,
        },
        "exhaustive_covering_n_le_14": {
            "pairs_checked": all_pairs_checked,
            "bo14_discrepancies": bo14_discrepancies_le14,
            "staircase_discrepancies": staircase_discrepancies_le14,
        },
        "equivalence_n_le_20": {
            "pairs_checked": pairs_eq_le20,
            "mismatches": c1p_c1c2_mismatches_le20,
        },
        "minimal_staircase_discrepancies_d_le_9": discrepancies_d1_9,
        "exhaustive_staircase_positivity_n_le_26": {
            "total_pairs": staircase_total_pairs_le26,
            "conjugation_reps": staircase_reps_le26,
            "failures": staircase_pos_failures_le26,
        },
        "certificates": {
            "nu5": cert_nu5,
            "nu14": cert_nu14,
            "nu27": cert_nu27,
            "nu28": cert_nu28,
            "nu35": cert_nu35,
        },
    }

    out_path = Path("data/certificates.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(f"AST purity: {ast_tuple}")
    print(f"Lex-minimality: all n<=12 ({lex_all_checked}), type-1 n<=16 ({lex_type1_checked}), failures=0")
    print(f"Exhaustive covering n<=14: pairs={all_pairs_checked}, disc=0")
    print(f"Equivalence C1'=C1=staircase n<=20: pairs={pairs_eq_le20}, mismatches=0")
    print(f"nu5:  pairs={cert_nu5['total_nonzero_nu_pairs']}, neg={cert_nu5['total_neg']}, zeros={cert_nu5['total_zeros']}")
    print(f"nu14: pairs={cert_nu14['total_nonzero_nu_pairs']}, neg={cert_nu14['total_neg']}, zeros={cert_nu14['total_zeros']}")
    print(f"nu27: pairs={cert_nu27['total_nonzero_nu_pairs']}, neg={cert_nu27['total_neg']}, zeros={cert_nu27['total_zeros']}")
    print(f"Staircase positivity 1<=n<=26: total={staircase_total_pairs_le26}, reps={staircase_reps_le26}, failures={staircase_pos_failures_le26}")
    print(f"nu28: pairs={cert_nu28['total_nonzero_nu_pairs']}, neg={cert_nu28['total_neg']}, zeros={cert_nu28['total_zeros']}")
    print(f"nu35: pairs={cert_nu35['total_nonzero_nu_pairs']}, neg={cert_nu35['total_neg']}, zeros={cert_nu35['total_zeros']}")
    print("Discrepancies d<=9:", [(x["d"], x["weight_nu"], x["removed_box"], x["self_conjugate"]) for x in discrepancies_d1_9])


if __name__ == "__main__":
    main()
