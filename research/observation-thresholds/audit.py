"""Verify the explicit Lean audit results on the named research theorems."""
import re
import sys
from pathlib import Path

TARGETS = {
    "ObservationComparison": {"joint_nonneg", "joint_flip", "row_sum", "quadrant",
                              "joint_cost", "squared_cost", "risk_optimum",
                              "experiment_laws", "risk_formula", "stochastic",
                              "simulation_error", "binary_simulation",
                              "phase_parseval", "amplitude_bound",
                              "phase_transcript_bound", "phase_guess",
                              "tag_sign", "tag_distribution", "signed_moments",
                              "vanish_through", "first_higher", "cancel_choice",
                              "label_bias", "blind_assignments",
                              "power_linearization", "power_residual",
                              "certified_root", "matched_unmatched"},
    "ObservationLift": {"conv_ip", "conv_rep", "adj_rep", "lift_control",
                        "trace_control", "diag_calculus", "regular_norm",
                        "coefficient_bound", "second_moment", "average_norm",
                        "hidden_assignment", "internal_nonempty", "canonical_cross",
                        "count_lifts", "support_count", "column_count", "column_norm"},
    "ObservationMatching": {"selection_count", "relabel_selection", "equal_hits",
                            "total_hits", "inclusion", "energy_formula", "ratio_le_pow",
                            "hidden_matching"},
    "ObservationSpin": {"beta_step", "beta_factorial", "beta_normalized",
                        "tilted_derivative", "preparation_entry", "measurement_mass",
                        "preparation_matches"},
    "ObservationAlignment": {"row_conj", "mass_bistochastic", "transport", "hs_right",
                             "hs_intertwine", "local_transport", "rotated_diagonal",
                             "calibration", "permutation_lower", "quadratic_score",
                             "one_angle", "step_error", "oriented_chain"},
    "ObservationParity": {"parity_unit", "parity_one_or_neg", "sum_mass",
                          "difference_mass", "blind_iff", "relative_bias",
                          "route_weight", "route_direction", "cost_split",
                          "least_cut", "capped_least", "capacity_difference"},
    "ObservationRank": {"rank_trace_bound", "balanced_rank"},
    "ObservationSequence": {"disturbance", "branches_apply", "sum_identity",
                            "sum_commutators", "reread_error", "switch_bound",
                            "ordered_union", "history_measurement", "grouped_measurement",
                            "simultaneous_history", "abs_tensor", "tensor_parity",
                            "binary_optimum", "half_state", "best_joint_parity"},
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit(module, text):
    required = {f"Extensions.{module}.{x}" for x in TARGETS[module]}
    seen = set()
    for name, items in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
        axioms = set(x.strip() for x in items.split(",") if x.strip())
        if not axioms <= ALLOWED or name in seen:
            raise ValueError(f"{name} has unexpected dependencies or was duplicated")
        seen.add(name)
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        if name in seen:
            raise ValueError(f"Duplicated result for {name}")
        seen.add(name)
    if required != seen:
        raise ValueError(f"Unexpected or missing audit result {required ^ seen}")
    return sorted(seen)


if __name__ == "__main__":
    print("Axiom audit passed for", *audit(sys.argv[1], Path(sys.argv[2]).read_text(encoding="utf-8")))
