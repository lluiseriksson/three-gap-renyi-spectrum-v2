#!/usr/bin/env python3
"""Adversarial pytest verification suite for ARR-2026-4X7V0HX1P584ERK0 v2."""
from __future__ import annotations

import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.joinpath("scripts")))
import verify_three_gap_renyi_v2 as v  # noqa: E402


def test_suite1_self_ast_zero_float_hygiene():
    res = v.run_self_ast_audit(ROOT.joinpath("scripts", "verify_three_gap_renyi_v2.py"))
    assert res["floats"] == 0
    assert res["bad_imports"] == 0
    assert res["bad_calls"] == 0
    assert res["true_divs"] == 0
    assert res["nodes"] >= 5000


def test_suite2_closed_form_Eq_max_vs_direct_and_limits():
    for q in [Fraction(1, 4), Fraction(1, 2), Fraction(3, 2), Fraction(2, 1),
              Fraction(5, 1), Fraction(10, 1), Fraction(25, 1)]:
        xs, vf = v.Eq_max_closed_ival(v.S2, v.S2, 0, q)
        assert xs.lo > v.ZERO and xs.hi < v.ONE
        vd = v.Eq_ripple_ival(v.S2, v.S2, 0, xs, q)
        assert vf.lo <= vd.hi and vd.lo <= vf.hi
        # Perturbations around x* must be strictly smaller
        dx = Fraction(1, 50)
        if xs.lo - dx > v.ZERO:
            vl = v.Eq_ripple_ival(v.S2, v.S2, 0, v.Ival(xs.lo - dx), q)
            assert vl.hi < vf.lo
        if xs.hi + dx < v.ONE:
            vr = v.Eq_ripple_ival(v.S2, v.S2, 0, v.Ival(xs.hi + dx), q)
            assert vr.hi < vf.lo


def test_suite3_phase_transition_qstar_and_monotone_ordering():
    # Below q*: golden > silver; above q*: silver > golden
    for q in ["0+", Fraction(1, 2), Fraction(1, 1), Fraction(2, 1), Fraction(10, 1), Fraction(12569529, 1000000)]:
        assert v.E_last_ival(v.S1, v.S1, q).lo > v.E_last_ival(v.S2, v.S2, q).hi
    for q in [Fraction(12569530, 1000000), Fraction(15, 1), Fraction(30, 1), Fraction(100, 1)]:
        assert v.E_last_ival(v.S2, v.S2, q).lo > v.E_last_ival(v.S1, v.S1, q).hi


def test_suite4_homoclinic_and_metallic_identities():
    # Golden (m=1) == Fourth-metallic (m=4) exact D_lo coincidence
    d1 = (v.Ival(v.ONE) + v.S1).div(v.Ival(v.ONE) + v.S1 * v.S1)
    d4 = (v.Ival(v.ONE) + v.S4).div(v.Ival(v.ONE) + v.S4 * v.S4)
    assert d1.lo <= d4.hi and d4.lo <= d1.hi
    # Homoclinic V_last(S3) == V_last(S0) == (8/9) V_lo(s2)
    bh = v.Ival(v.ONE) - v.S2
    v_s3 = (bh * v.S2 * v.S2 * v.S2).div((v.Ival(v.ONE) + v.S2 * bh) * (v.Ival(v.ONE) + v.S2 * bh))
    v_s2 = (v.S2 * bh * v.S2 * v.S2).div((v.Ival(v.ONE) + v.S2 * v.S2) * (v.Ival(v.ONE) + v.S2 * v.S2))
    v_scaled = v.Ival(Fraction(8, 9)) * v_s2
    assert v_s3.lo <= v_scaled.hi and v_scaled.lo <= v_s3.hi


def test_suite5_karamata_majorization_adversarial_spot_checks():
    # Contraction in a on i=0 (a < 1/2) and i=1 (a < 1/3) across q = 0+, 1/2, 1, 2, 5
    for q in ["0+", Fraction(1, 2), Fraction(1, 1), Fraction(2, 1), Fraction(5, 1)]:
        for i, a1, a2 in [(0, Fraction(1, 5), Fraction(2, 5)), (1, Fraction(1, 6), Fraction(2, 7))]:
            for b in [Fraction(1, 4), Fraction(2, 3)]:
                for x in [Fraction(1, 3), Fraction(3, 5)]:
                    e1 = v.Eq_ripple_ival(v.Ival(a1), v.Ival(b), i, v.Ival(x), q)
                    e2 = v.Eq_ripple_ival(v.Ival(a2), v.Ival(b), i, v.Ival(x), q)
                    assert e1.lo > e2.hi


def test_suite6_end_to_end_report_and_axioms_audit():
    rep_path = ROOT.joinpath("data", "verification_report.json")
    assert rep_path.exists(), "Run verify_three_gap_renyi_v2.py first"
    data = json.loads(rep_path.read_text(encoding="utf-8"))
    assert data["paper_id"] == "ARR-2026-4X7V0HX1P584ERK0"
    assert data["version"] == "v2"
    assert data["ast_audit"]["floats"] == 0
    assert data["ast_audit"]["true_divs"] == 0
    assert data["modules"]["total_assertions"] >= 2800
    assert data["modules"]["M5_all_q_limsup"]["xq_interior_endpoint_checks"] >= 100
    assert data["modules"]["M6_third_level_and_metallic"]["homoclinic_junction_and_tail_certified"] is True
    audit_path = ROOT.joinpath("data", "lean_axioms_audit.txt")
    assert audit_path.exists()
    txt = audit_path.read_text(encoding="utf-8")
    assert "sorryAx" not in txt
    assert "Lean.ofReduceBool" not in txt
    assert txt.count("ThreeGap.thm") == 20
