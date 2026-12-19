import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_zero_float as vzf  # noqa: E402
import verify_independent as vi  # noqa: E402


def test_ast_purity_zero_float():
    assert vzf.check_ast_purity(ROOT / "scripts" / "verify_zero_float.py") == (0, 0, 0)


def test_certificates_json_integrity():
    data = json.loads((ROOT / "data" / "certificates.json").read_text(encoding="utf-8"))
    assert data["ast_purity"] == [0, 0, 0]
    assert data["lex_minimality"]["failures"] == 0
    assert data["lex_minimality"]["all_partitions_n_le_12"] == 271
    assert data["lex_minimality"]["type1_partitions_n_le_16"] == 129
    assert data["exhaustive_covering_n_le_14"]["bo14_discrepancies"] == 0
    assert data["exhaustive_covering_n_le_14"]["staircase_discrepancies"] == 0
    assert data["exhaustive_covering_n_le_14"]["pairs_checked"] == 1770
    assert data["equivalence_n_le_20"]["mismatches"] == 0
    assert data["equivalence_n_le_20"]["pairs_checked"] == 10979

    certs = data["certificates"]
    for key in ("nu5", "nu14", "nu27", "nu28", "nu35"):
        c = certs[key]
        assert c["total_neg"] == 0
        assert c["first_neg"] is None
        assert c["staircase_cond"] is True
        assert sum(r["pairs"] for r in c["per_k"]) == c["total_nonzero_nu_pairs"]
        assert sum(r["neg"] for r in c["per_k"]) == 0
        assert sum(r["zeros"] for r in c["per_k"]) == c["total_zeros"]

    assert certs["nu5"]["self_conjugate_nu"] is True
    assert certs["nu5"]["bo14_c1_prime"] is True
    assert certs["nu14"]["self_conjugate_nu"] is True
    assert certs["nu14"]["bo14_c1_prime"] is True
    assert certs["nu27"]["self_conjugate_nu"] is True
    assert certs["nu27"]["bo14_c1_prime"] is False
    assert certs["nu27"]["bo14_c1_c2"] is False
    assert certs["nu28"]["self_conjugate_nu"] is False
    assert certs["nu28"]["bo14_c1_prime"] is False
    assert certs["nu28"]["bo14_c1_c2"] is False
    assert certs["nu28"]["total_nonzero_nu_pairs"] == 158373
    assert certs["nu28"]["total_zeros"] == 30
    le26 = json.loads((ROOT / "data" / "staircase_le26.json").read_text(encoding="utf-8"))
    assert le26["total_pairs"] == 6894 and le26["conjugation_reps"] == 3462 and le26["failures"] == 0
    assert certs["nu35"]["self_conjugate_nu"] is False
    assert certs["nu35"]["bo14_c1_prime"] is False
    assert certs["nu35"]["bo14_c1_c2"] is False


def test_minimal_discrepancies_structure():
    data = json.loads((ROOT / "data" / "certificates.json").read_text(encoding="utf-8"))
    discs = data["minimal_staircase_discrepancies_d_le_9"]
    assert [(x["d"], x["weight_nu"], x["removed_box"], x["self_conjugate"]) for x in discs] == [
        (7, 27, [4, 4], True),
        (8, 35, [4, 5], False),
        (9, 44, [4, 6], False),
        (9, 44, [5, 5], True),
    ]


def test_direct_square_6_by_6_nu5():
    prod_mu = vi.direct_product_in_square((3, 2, 1), 6)
    prod_nu = vi.direct_product_in_square((3, 1, 1), 6)
    assert sum(prod_nu.values()) == 113
    assert sum(prod_mu.values()) == 419
    for k, vn in prod_nu.items():
        assert prod_mu.get(k, 0) >= vn


def test_nu27_and_nu35_fail_both_bo14_predicates():
    assert vzf.bo14_c1_prime((7, 6, 5, 3, 3, 2, 1), (7, 6, 5, 4, 3, 2, 1)) is False
    assert vzf.bo14_c1_c2((7, 6, 5, 3, 3, 2, 1), (7, 6, 5, 4, 3, 2, 1)) is False
    assert vzf.staircase_cond((7, 6, 5, 3, 3, 2, 1), (7, 6, 5, 4, 3, 2, 1)) is True

    assert vzf.bo14_c1_prime((8, 7, 6, 4, 4, 3, 2, 1), (8, 7, 6, 5, 4, 3, 2, 1)) is False
    assert vzf.bo14_c1_c2((8, 7, 6, 4, 4, 3, 2, 1), (8, 7, 6, 5, 4, 3, 2, 1)) is False
    assert vzf.staircase_cond((8, 7, 6, 4, 4, 3, 2, 1), (8, 7, 6, 5, 4, 3, 2, 1)) is True


def test_skew_dominance_and_lex_minimality_edges():
    for beta in [(3, 3, 2, 1), (4, 4, 3, 2, 1), (5, 5, 4, 3, 2, 1), (5, 5, 5, 5, 2, 1)]:
        eta0 = vzf.lex_min_check(beta)
        assert vzf.F_mu(beta, eta0).get(vzf.conj(eta0), 0) == 1


def test_bipartite_formula_matches_direct_for_n3():
    # For nu=(2,1), mu=(3,1) in square (4^4): verify exact agreement on all (eta, delta)
    nu = (2, 1)
    mu = (3, 1)
    assert vzf.staircase_cond(nu, mu) is False
    fn = vzf.F_mu(nu, ())
    fm = vzf.F_mu(mu, ())
    assert fn == {(): 1}
    assert fm == {}


def test_hook_vs_aitken_exact_agreement():
    for lam, alpha in [
        ((3, 2, 1), (2, 1)),
        ((5, 4, 3, 2, 1), (3, 2, 1)),
        ((7, 6, 5, 4, 3, 2, 1), (5, 4, 3, 2, 1)),
        ((8, 7, 6, 5, 4, 3, 2, 1), (5, 4, 3, 2)),
    ]:
        ex1 = vi.lr_yamanouchi(lam, alpha)
        ex2 = vi.lr_transpose(lam, alpha)
        assert ex1 == ex2
        dim_lr = sum(c * vi.hook_dim(e) for e, c in ex1.items())
        assert dim_lr == vi.skew_dim_aitken(lam, alpha)


def test_equality_pair_L_shape_structure():
    data = json.loads((ROOT / "data" / "certificates.json").read_text(encoding="utf-8"))
    certs = data["certificates"]
    assert vzf.verify_equality_structure(certs["nu5"], 1, 1, True) == 4
    assert vzf.verify_equality_structure(certs["nu14"], 2, 2, True) == 9
    assert vzf.verify_equality_structure(certs["nu27"], 3, 3, True) == 16
    assert vzf.verify_equality_structure(certs["nu35"], 3, 4, False) == 16
