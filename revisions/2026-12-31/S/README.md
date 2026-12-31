# The logarithmic excess in the maximum number of invariant spanning trees

Internal verification kit for the nine-page manuscript identified in verified.json. The manuscript, third-party libraries and private logs are separate. The code checks the formal statements. A human reviewer must still compare them with the manuscript.

## Local prerequisites

The tested host ran Linux on aarch64. Use Python 3.11 or later, Git, GNU sha256sum and the Lean 4.33.1 bin directory whose lean, leanchecker and lake executables match src/tools.json. PACKAGES must contain nine local Git worktrees at the revisions listed in src/baseline/lake-manifest.json with clean tracked files. Eight must already have trusted compiled libraries under .lake/build/lib/lean. Cli is checked for its revision only among library inputs. The build uses local libraries and does not fetch or recompile them. Other platforms and independent library builds remain untested.

## Replay

From the extracted directory, supply absolute paths for LEAN_BIN, PACKAGES and NEW_OUTPUT. Choose a fresh private output directory outside the kit and inputs with an existing parent. Verify the archive digest separately against the handoff before executing code.

    sha256sum --strict --quiet -c SHA256SUMS
    python3 -IB replay.py "$LEAN_BIN" "$PACKAGES" "$NEW_OUTPUT"
    (cd "$NEW_OUTPUT" && sha256sum --strict --quiet -c V.sha256)

Use replay.py as the entry point. It creates eight local Lake files in the new tree and invokes the unchanged src/build.py. The older run.sh mentioned in that file belonged to the original build environment. Direct Lake invocation on the extracted files lacks the local paths.

Lake builds 49 proof roots. A separate step compiles 18 supporting modules and three tests. All 70 objects undergo kernel replay. Five negative examples must each give a type mismatch. The index checks 1,334 constants against the allowed axioms propext, Classical.choice and Quot.sound. Explicit reports cover 615 distinct names.

## Evidence and scope

INPUTS.sha256 describes src. The archive field in run.json records the digest of INPUTS.sha256. The ZIP digest is recorded separately. input.json binds this input, the runner and the staged manifest S.sha256, which includes local paths. V.sha256 lists the build evidence. Keep the generated directory private because it records local paths and host details. verified.json records object and comparable log digests from the local test. Lake's verbose default log varies with location and timing.

module-history.tsv distinguishes 33 modules carried forward from commit d5ecae3c1bdb9de1196908a6b25906a419f5f20b of AlexZander-666/invariant-spanning-tree-correction from 34 additions. src/LICENSE preserves the historical code licence. dependencies.json records third-party notices at pinned revisions. This internal kit makes no new licence grant for the additions or the manuscript. Bowen Zuo provided the ideas, decisions and methods. AI assisted with implementation and verification scripts.
