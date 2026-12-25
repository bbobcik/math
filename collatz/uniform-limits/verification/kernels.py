"""Replay selected theorem proofs in three additional kernel checkers.

Use the Linux tools distributed with the pinned Lean release. This is
an extra check on exported proof terms. The full in-kernel replay and
the broader check by module origin in verify.sh remain separate tests.

Run with Python 3 from any directory after cache.sh or verify.sh.
The only temporary files are in the package's ignored Lake build tree.
"""

import json
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

PACKAGE = Path(__file__).resolve().parents[2] / "marked"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Keep the interface theorems as explicit targets even if they are
# currently dependencies of another target. A change to a later proof
# must not silently remove an earlier result from the exported set.
TARGETS = (
    "Collatz.Marked.marked_estimate",
    "Collatz.Marked.total_mass",
    *("Collatz.Profile." + name for name in """
    blocks one_step grid_bound
    uniform_profile root_one trit_modulus profile_equation
    class_limit diagonal extremal_limit separated continuous_profiles
    attained class_measure class_integral normalized_density
    power_visit hits_pos visits_add first_fraction first_ratio bin_bijection bin_forward
    first_bin first_mean cycle_correction correction_gap correction_modulus
    mean_eq uniform_shift sum_law local_law sharp_law sharp_witness
    doubling_pair first_equation sharp_pairs
    path_table late_agreement moments real_moments infinite_coupling
    basis_start basis_step first_coefficients coefficient_limit
    continuous_coefficient higher_law variance_law relative_law conditional_table
    """.split()),
)


def inspect_export(path):
    """Check that the requested theorems actually have proof records.

    Lean export 3.1 interleaves declarations with an index of names,
    levels and expressions. Only the name table, theorem nodes and
    axiom records matter for this check. The kernel tools below read
    all the expressions, including the proof of every dependency.
    """
    names = {0: ""}
    found, axioms = set(), set()
    theorems = 0
    with path.open("rb") as stream:
        metadata = json.loads(next(stream))["meta"]
        if metadata["format"]["version"] != "3.1.0":
            raise ValueError(f"Unexpected Lean export format in {metadata}")
        for line in stream:
            node = json.loads(line)
            if "in" in node:
                part = node["str"] if "str" in node else node["num"]
                prefix = names[part["pre"]]
                component = part["str"] if "str" in part else str(part["i"])
                names[node["in"]] = f"{prefix}.{component}" if prefix else component
            elif "thm" in node:
                proof = node["thm"]
                name = names[proof["name"]]
                if not all(isinstance(proof.get(key), int) for key in ("type", "value")):
                    raise ValueError(f"Missing theorem type or proof for {name}")
                if name in TARGETS:
                    found.add(name)
                theorems += 1
            elif "axiom" in node:
                axioms.add(names[node["axiom"]["name"]])
    if not TARGETS or len(found) != len(TARGETS):
        raise ValueError(f"Missing or duplicate targets. Missing {set(TARGETS)-found}")
    if axioms != AXIOMS:
        raise ValueError(f"Unexpected axiom set {axioms}")
    print(f"Found all {len(found)} targets and {theorems:,} theorem records in total.",
          f"Axioms: {', '.join(sorted(axioms))}", flush=True)


def lake(*args, **kwargs):
    """Run in the package that pins Lean, even from a sibling directory."""
    run(["lake", *args], cwd=PACKAGE, check=True, **kwargs)


def main():
    """Only reuse an up-to-date build. All tools get the same export."""
    lake("build", "Profile")
    with TemporaryDirectory(prefix="proofs-", dir=PACKAGE / ".lake/build") as folder:
        path = Path(folder) / "profile.ndjson"
        with path.open("wb") as stream:
            lake("env", "leanexport", "Profile", "--", *TARGETS, stdout=stream)
        inspect_export(path)

        # Nanoda uses a JSON configuration. Require failure on any
        # transitive axiom outside the three checked in Check.lean.
        config = Path(folder) / "nanoda.json"
        config.write_text(json.dumps({
            "export_file_path": str(path),
            "num_threads": 4,
            "permitted_axioms": sorted(AXIOMS),
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_declars": [],
            "pp_to_stdout": True,
            "print_success_message": True,
        }), encoding="utf-8")
        lake("env", "nanoda_bin", str(config))
        for tool in ("con-leche", "con-ron"):
            lake("env", tool, "--verified", "--jobs=4", "--progress=10000", str(path))
    print("All three proof checkers accepted the selected export.")


if __name__ == "__main__":
    main()
