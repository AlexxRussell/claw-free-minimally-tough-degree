# The Sharp Minimum Degree of Minimally Tough Claw-Free Graphs

**Author:** Alexander J. D. Russell ([ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460))
**Date:** 30 December 2026
**GitHub Release:** [v1.0.0](https://github.com/AlexxRussell/claw-free-minimally-tough-degree/releases/tag/v1.0.0)
**Zenodo DOI:** [`10.5281/zenodo.25809221`](https://doi.org/10.5281/zenodo.25809221)

## Summary

Exact determination of the sharp minimum-degree range for finite, simple, noncomplete, claw-free, minimally `t`-tough graphs with `t >= 2`: `2t <= delta(G) <= ceil(3t) - 2`, improving the bound `ceil((10t - 5)/3)` of Ma, Hu, and Yang (2025) and matching the matching-linked double-clique family `G_k = K_{k+p} cup K_{k+p} + M_k` (`p = ceil(k/2) - 1`, `k = 2t >= 4`) of Hasanvand (2025) for every half-integer `t >= 2`. In particular, every claw-free minimally `2`-tough graph has minimum degree exactly `4`. Verified in pure-`Std` stock Lean v4.37.1 (`module` mode), `leanchecker -v --fresh`, `nanoda_bin`, and exact Python arithmetic.

## Repository Layout

- `paper/claw-free-minimally-tough-degree.tex` and `paper/claw-free-minimally-tough-degree.pdf`: archival manuscript (30 December 2026).
- `CITATION.cff`, `ZENODO_METADATA.json`, `SHA256SUMS`, `LICENSE`: citation metadata and digests.
- `lean/`: pure-`Std` stock Lean 4.37.1 (`module` mode) formalization (`5,452` lines across six files), `build.sh`, `crosscheck.sh`, `axioms.txt`, and `receipt.json`.
- `verify/`: deterministic exact-arithmetic Python verifier (`check.py`) and recorded output (`report.json`).

## Acknowledgements and Use of Automated Tools

Automated reasoning tools and large language models were used to assist with proof search, computational verification, manuscript preparation, and formalization. All mathematical definitions, arguments, and statements remain the sole responsibility of the author. Every theorem reported as formally verified was independently checked by the unmodified stock Lean 4.37.1 kernel, `leanchecker -v --fresh`, and `nanoda_bin` using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Licensing

The manuscript and explanatory prose are licensed under CC-BY-4.0. Original verification code and companion data are licensed under the MIT License (see `LICENSE`).
