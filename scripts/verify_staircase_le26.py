"""Exhaustive exact integer positivity check of all 6,894 staircase candidate pairs 1 <= n <= 26."""

import json
import sys
import time
from collections import Counter
from multiprocessing import Pool
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_zero_float as vzf


def check_one_pair(args):
    nu, mu = args
    n = sum(nu)
    nup = vzf.conj(nu)
    mup = vzf.conj(mu)
    sc_nu = (nu == nup)
    sc_mu = (mu == mup)
    for k in range(0, n + 1):
        fn = Counter()
        for a in vzf.sub_by_remove(nu, k):
            if not vzf.contains(nup, a):
                continue
            ex1 = vzf.skew_expand(nu, a)
            ex2 = ex1 if sc_nu else vzf.skew_expand(nup, a)
            for e, c1 in ex1.items():
                for d, c2 in ex2.items():
                    fn[(e, d)] += c1 * c2
        if not fn:
            continue
        fn_by_e = {}
        for (e, d) in fn:
            fn_by_e.setdefault(e, []).append(d)
        fm = Counter()
        for a in vzf.sub_by_remove(mu, k):
            if not vzf.contains(mup, a):
                continue
            ex1 = vzf.skew_expand(mu, a)
            ex2 = ex1 if sc_mu else vzf.skew_expand(mup, a)
            for e, c1 in ex1.items():
                ds = fn_by_e.get(e)
                if ds is None:
                    continue
                for d in ds:
                    c2 = ex2.get(d, 0)
                    if c2:
                        fm[(e, d)] += c1 * c2
        for key, vn in fn.items():
            if fm.get(key, 0) < vn:
                return (nu, mu, k, key, vn, fm.get(key, 0))
    return None


def main():
    t0 = time.time()
    total_pairs = 0
    reps = []
    for n in range(1, 27):
        for nu in vzf.partitions(n):
            for mu in vzf.add_box_positions(nu):
                if not vzf.staircase_cond(nu, mu):
                    continue
                total_pairs += 1
                nup, mup = vzf.conj(nu), vzf.conj(mu)
                if (nup, mup) >= (nu, mu):
                    reps.append((nu, mu))
    print(f"Checking {total_pairs} total staircase pairs ({len(reps)} conjugation reps) for 1 <= n <= 26...", flush=True)
    failures = []
    with Pool(processes=8) as pool:
        for idx, res in enumerate(pool.imap_unordered(check_one_pair, reps, chunksize=8), 1):
            if res is not None:
                failures.append(res)
                print("FAILURE:", res, flush=True)
            if idx % 500 == 0 or idx == len(reps):
                print(f"  progress: {idx}/{len(reps)} ({time.time() - t0:.1f}s), failures={len(failures)}", flush=True)
    assert len(failures) == 0, f"Failures found: {failures}"
    out = {
        "range": [1, 26],
        "total_pairs": total_pairs,
        "conjugation_reps": len(reps),
        "failures": 0,
    }
    Path("data/staircase_le26.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"DONE: total={total_pairs}, reps={len(reps)}, failures=0 in {time.time() - t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
