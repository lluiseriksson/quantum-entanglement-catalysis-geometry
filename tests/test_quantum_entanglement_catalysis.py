"""Pytest suite for Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry (zero-float)."""

import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "scripts"))

from verify_quantum_entanglement_catalysis import (
    audit_zero_float_ast,
    verify_theorem_2_1_universal_k_ck_floor_and_sharpness,
    verify_theorem_3_1_qutrit_envelope_and_renyi_ceiling,
    verify_theorem_4_1_polytope_and_bidirectional_separation,
    verify_theorem_5_1_correlated_catalysis_floors,
    verify_theorem_6_1_multicopy_ceiling_and_hierarchy,
)


def test_theorem_2_1_universal_k_ck_floor_and_sharpness() -> None:
    res = verify_theorem_2_1_universal_k_ck_floor_and_sharpness()
    assert "sharp_all_k_2_to_6" in res


def test_theorem_3_1_qutrit_envelope_and_renyi_ceiling() -> None:
    res = verify_theorem_3_1_qutrit_envelope_and_renyi_ceiling()
    assert "qutrit_qubit_envelope" in res


def test_theorem_4_1_polytope_and_bidirectional_separation() -> None:
    res = verify_theorem_4_1_polytope_and_bidirectional_separation()
    assert "fixed_qubit_diverging_nmin" in res


def test_theorem_5_1_correlated_catalysis_floors() -> None:
    res = verify_theorem_5_1_correlated_catalysis_floors()
    assert "quantum_2x_bell_gap" in res


def test_theorem_6_1_multicopy_ceiling_and_hierarchy() -> None:
    res = verify_theorem_6_1_multicopy_ceiling_and_hierarchy()
    assert "qubit_beats_2copy_all_P0" in res


def test_zero_float_ast_clean() -> None:
    assert audit_zero_float_ast() == "ZERO_FLOAT_AST_CLEAN"
