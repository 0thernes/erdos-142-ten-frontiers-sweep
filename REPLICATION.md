# Independent Replication Protocol (`REPLICATION.md`)

## Prerequisites
- **Lean 4:** `elan` with toolchain `leanprover/lean4:v4.36.0` (pinned in `lean-toolchain`; zero Mathlib downloads required).
- **Python:** Python 3.9+ (standard library only; zero external `pip` packages).

## End-to-End Clean-Room Verification Commands

```bash
# 1. Run independent zero-float, zero-ast.Div oracle + 12 adversarial negative controls + live sorry-tamper test
python3 scripts/verify_ten_frontiers.py --tamper-test

# 2. Build all Lean 4.36.0 libraries (autoImplicit=false, warningAsError=true)
lake build TenFrontiers VerifyAxioms Challenge Solution

# 3. Verify all crown theorem axioms strictly within [propext, Classical.choice, Quot.sound]
lake env lean VerifyAxioms.lean

# 4. Run independent Lean kernel checker on both the main library and Palomar Solution
lake env leanchecker --fresh TenFrontiers
lake env leanchecker --fresh Solution

# 5. Verify cryptographic SHA-256 manifest
sha256sum -c CHECKSUMS.sha256
```

All commands must exit with code `0`. Expected total build time on a 4-core CPU is ~4 minutes (parallelizing the two Paley prime modules `PaleyPrimes269to353F07` and `PaleyPrimes373to433F07`).
