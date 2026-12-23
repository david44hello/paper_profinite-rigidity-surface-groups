# Finite Quotients Determine Every Closed Surface Group

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/AOMUP.XZNPA  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25453246  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25323543  
**Hexagon:** https://hexagonmath.org/2612.04105  

## Summary

We prove that a finitely generated residually finite group with the same finite quotients as the fundamental group of a closed surface is isomorphic to that surface group. We also prove the analogous statement using only finite solvable quotients, assuming residual finite solvability. This resolves both parts of Jaikin-Zapirain's conjecture on the finite and solvable genera of surface groups. The main structural result uses a single prime. Every finitely generated residually p group with the pro-p completion of a closed orientable surface group of genus at least two is finitely presented, has integral cohomological dimension two and has vanishing second L²-Betti number. Cyclic covers detect an extra independent relation, and a bound of one on the obstruction to lifting crossed homomorphisms rules out a nonfree factor in the kernel of a virtual character. This removes the dimension and Betti number assumptions from the rigidity theorem of Jaikin-Zapirain and Morales.

## Repository Contents

- `paper/profinite_rigidity_surface_groups_v3.pdf` — Frozen `v3` manuscript PDF (10 pages).
- `paper/profinite_rigidity_surface_groups_v3.tex` — Public LaTeX source for `v3`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v2`](https://github.com/david44hello/paper_profinite-rigidity-surface-groups/tree/v2/lean), Apache License 2.0).
- Earlier releases: tags [`v1`](https://github.com/david44hello/paper_profinite-rigidity-surface-groups/tree/v1), [`v2`](https://github.com/david44hello/paper_profinite-rigidity-surface-groups/tree/v2).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_profinite-rigidity-surface-groups/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 24 of 29 checked statements are proved unconditionally (Theorem A for the sphere, projective plane, torus, and Klein bottle, finite-p-quotient transfer in Section 8, the p-chain properties, torsion-free surface-cover abelianizations, and single-prime local indicability from the orientable surface group in Section 2, the arithmetic orbit-count and Betti-number identities of displays 4 and 10 in Sections 3 and 7 from their displayed premises, the module-dimension, order, span, relator-range, codimension-one, kernel, and crossed-homomorphism steps of Lemmas 6.1 and 6.2 in Section 6, and finite-index ascent of finite presentation in Section 7), and 5 (local indicability from display 2 in Section 2, finite presentation from an HNN model and finite-index ascent of cohomological dimension two in Section 7, and Theorem A for negative Euler characteristic and for all closed surfaces in Section 8) are proved from cited rigidity theorems from Jaikin-Zapirain, 2023, Theorem 1.1 and Jaikin-Zapirain and Morales, 2025, Theorem C together with unformalized conclusions of this paper (Theorem B, display 2 in Section 2, the HNN model of display 8 and finite cohomological dimension in Section 7, and the nonorientable double-cover step of Sections 7 and 8), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Full Theorem A for negative Euler characteristic, Theorem B, Lemmas 3.1, 4.1, 5.1, 6.1, and 6.2, L²-Betti numbers, Linnell division rings, Novikov inversion, and Bass–Serre theory are not formalized as stated.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && lake build && lake env lean PrintAxioms.lean)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 15:30:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981322** (`2026-12-23 15:39:55 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
