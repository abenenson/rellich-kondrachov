# Rellich–Kondrachov Overview

This project formalizes a compact Sobolev embedding theorem: on a compact Riemannian
manifold, the natural inclusion from `H¹` to `L²` is a compact operator.

## Organization

The development is organized in focused layers:

1. measure and `Lp` restriction/change-of-measure lemmas,
2. Euclidean `H¹` and translation-estimate API,
3. Fréchet–Kolmogorov and Euclidean compactness,
4. chart-local Sobolev transport and localization,
5. Riemannian volume specialization and the global compact embedding theorem.

This staged organization separates reusable library pieces from the final manifold theorem.

## Euclidean measurable spaces

The fixed-support Euclidean compactness theorem uses the caller's measurable
space and its `BorelSpace` instance. This allows a caller to use the
`L²(volume)` space already defined by Mathlib's native Euclidean instances.
The checked examples cover both the native plane and a locally chosen Borel
structure. A caller with no measurable-space assumption can select the
canonical structure locally through the named instances, as in the second
example. [Example source](../RellichKondrachovExamples/EuclideanBorel.lean)

The public polygon Dirichlet development by raphael-user, with Codex
assistance, provides a downstream instance of this interoperability need.
[TheoremForces source release](https://theoremforces.org/ledger/TF-POLYGON-DIRICHLET-FULL-20260907?version=1)

## Verification

The repository is pinned to Lean and Mathlib in `lean-toolchain` and `lake-manifest.json`.
CI builds the complete library with warnings treated as errors, then builds its API
documentation with the matching `doc-gen4` release. Each successful run uploads the
`api-docs` artifact, including pull requests and manual runs.

To build the API documentation locally after `lake build`, run
`bash scripts/build-docs.sh`. The output is in `public-docs/docs`.

Publishing is optional: after configuring GitHub Pages to use GitHub Actions, set
the repository variable `PUBLISH_DOCS` to `true` to deploy documentation on pushes
to `main`.
