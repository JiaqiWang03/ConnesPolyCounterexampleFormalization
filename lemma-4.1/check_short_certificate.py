"""Replay the exact checks for Lemma 4.1 and save verification.json alongside this script.

Usage: python3 lemma-4.1/check_short_certificate.py
"""
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    directory = Path(__file__).resolve().parent
    root = directory / "Programs"
    fingerprints = {
        "K_positive_certificate.json": "82f3074464fc4d9bb9c15f85253dbebd3f61760f509457b92c29b50f96cc3954",
        "K_compressed_certificate.json": "db3412cff07156ad2ba015c7848099a7b1d87adddb53e16cd0b8120921b33e43",
        "K_15_expanding_relations_proofs.json": "4bb9d5296ce9f0e3bebc236e4c2637cb923b3d4bfea5dd86c62409ebb2cd1f30",
    }
    for name, digest in fingerprints.items():
        if hashlib.sha256((root / "data" / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Unexpected certificate data: {name}")
    with TemporaryDirectory() as tmp:
        compress = Path(tmp) / "compression.json"
        relations = Path(tmp) / "relations.json"
        for args in [
            ["compress_k_certificate.py", "verify", "--report", str(compress)],
            ["verify_k_relations.py", "--output", str(relations)],
        ]:
            subprocess.run([sys.executable, "-B", *args], cwd=root, check=True)
        c = json.loads(compress.read_text())
        r = json.loads(relations.read_text())
    budget = Fraction(c["Ccert"]) / 2
    if not (c["verified"] and r["verified"] and c["equal_in_free_group_algebra"]
            and c["compressed_squares"] == 3263 and r["residual_comparisons"] == 6764
            and r["maximum_steps"] <= 13 and r["permitted_relations"] == 15
            and budget == Fraction(238056328850089, 288000000000000)):
        raise ValueError("The packet does not establish the revised numerical ledger.")
    report = {
        "lemma": "4.1",
        "nonrepresentative_coefficient_budget": str(budget),
        "compression": c,
        "relations": r,
    }
    (directory / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"lem:Kshort: 3263 squares; maximum {r['maximum_steps']} steps; budget {budget}")


if __name__ == "__main__":
    main()
