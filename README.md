# A positive logarithmic correction for the maximum number of invariant spanning trees

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology.
Xiaojuan Luo is the corresponding author. Bowen Zuo provided the ideas, decisions and methods. AI assisted with writing code and related tasks.

[Paper](paper/p30.pdf) · [LaTeX](paper/p30.tex) · [Lean statements](lean/InvariantTrees.lean) · [Definitions](lean/Target.lean) · [Edge-set interpretation](lean/TargetSemantics.lean)

For a connected simple graph with nontrivial automorphism group, count the spanning trees whose edge sets are preserved individually by every automorphism. Let M(n) be the maximum count at order n. For every integer N at least 512 we prove
```
exp(-2)/(8 log N) ≤ M(N+2)/N^(N-1) - exp(-2) ≤ 14/log N.
```
All logarithms in the bound are natural. The leading term and the reduction to transpositions are prior work. The paper identifies the earlier sources. The positive lower bound and the upper bound use the same terminal interval. We make no claim of optimal constants.

## Proof map

* P30.Semantics.maximum_spec uses the full group and setwise edge invariance on labelled spanning trees. Target proves nonemptiness and attainment. InvariantTrees gives P30.explicit_bound and P30.logarithmic_correction.
* Twins, Leaves and Transport identify the invariant trees when just one pair can move. P30.count_pair counts a common neighbour once per tree of the induced graph.
* CauchyGram, SignedIncidence, IncidenceMinors, MinorConnected and MatrixTree give the principal cofactor identity. Spectrum, Complement and ComplementBridge convert it to the product with multiplicities. The Lean proof bounds eigenvalues by a maximum coordinate and evaluates the relevant minors by expansion.
* Orbit and Cayley bound actions moving more vertices. Colour extends colour-preserving permutations, PlaneRep and ComponentBound recover and count actual components using Encoding. Cut and Upper control the resulting error.
* Blocks, Spine and Forest construct the rigid forest. Spine identifies the internal path and its orientation directly. Build adds two universal vertices and uses Pair to certify the full group. Lower controls the logarithmic loss. Assembly and InvariantTrees discharge the graph inputs of Bridge.
* The paper and formal proof use the same bounds. Some intermediate proofs differ as indicated above. The optional finite checks play no role in the Lean proof.

## Reproduction

Use a fresh copy with Git, Python 3.8 or later, elan, and the Lean version pinned in lean/lean-toolchain. From the repository root run

```sh
(cd lean && lake exe cache get)
python3 -IB verify.py
python3 -IB checks/controls.py
python3 -IB checks/upper_check.py
python3 -IB checks/forest_check.py
```

The verifier expects a fresh project build directory, the locked dependency checkouts with compiled caches, and prints every audited type, axiom closure and module replay. It compares the entire type and axiom transcript against audit.expected for the pinned toolchain, then imports InvariantTrees in a separate Lean process to check both assignments in contract.lean. A formatting difference in the transcript will also fail this conservative comparison. Do not enable Python optimization. The first two checks use assertions. To build the paper run pdfLaTeX twice on p30.tex in paper/.

The Apache License 2.0 applies to original code. The paper is distributed separately by its authors. Third-party dependencies retain their own licences.
