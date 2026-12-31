# Comparing the invariant spanning tree proofs

The parent commit contains a frozen verification kit in S, including a baseline from an earlier run. This directory records a new build of that commit. It contains no new manuscript. The historical paper in the repository root is a different version. Check the SHA-256 values in result.json against the specific nine-page manuscript and its TeX source before using this evidence.

Run the commands in S/README.md with the pinned Lean toolchain and local dependencies, using a new output directory. Run these checks from V with NEW_OUTPUT set to its absolute path.

    sha256sum --strict --quiet -c SHA256SUMS
    python3 -IB compare.py ../S "$NEW_OUTPUT" > "$NEW_OUTPUT.comparison"
    cmp comparison.json "$NEW_OUTPUT.comparison"
    python3 -IB trace.py ../S "$NEW_OUTPUT" > "$NEW_OUTPUT.entries"
    cmp entries.json "$NEW_OUTPUT.entries"

The last two output files belong beside the output directory. Keep the output directory private. The verifier requires exactly the files listed in the build manifest and the manifest itself. It compares 70 object files and 98 command logs with the frozen reference. For the verbose Lake build, it checks the recorded digest against the actual log and checks the target list separately. Timing and path fields can vary. The comparison is intended for the pinned environment and prebuilt libraries. Other environments have not been tested.

AdamDomain.main adds positivity to the earlier explicit bound. Join.integrated proves the two inequalities as P30.Explicit using the extended proof modules. The statements appear in src/tests/AdamDomain.lean, src/tests/Join.lean and src/proof/Target.lean under S. Join.coefficient and Join.product check separate steps. Their presence in the index does not make them dependencies of Join.integrated. The index traces only project declarations recorded in the run.

The formal check establishes statements in Lean. Comparing their assumptions with the manuscript requires reading both texts. Neither this record nor the presence of a historical licence grants rights to new material.
