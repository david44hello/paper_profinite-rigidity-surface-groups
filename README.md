# Finite Quotients Determine Every Closed Surface Group

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 18, 2026)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25388305](https://doi.org/10.5281/zenodo.25388305) · [Zenodo (`v1`): 10.5281/zenodo.25323544](https://doi.org/10.5281/zenodo.25323544) · [latest version: 10.5281/zenodo.25323543](https://doi.org/10.5281/zenodo.25323543)  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_profinite-rigidity-surface-groups/tree/v2/lean

This repository contains the frozen manuscript (`v2`, with `v1` preserved alongside), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Finite Quotients Determine Every Closed Surface Group*.

## Summary

We prove that a finitely generated residually finite group with the same finite quotients as the fundamental group of a closed surface is isomorphic to that surface group. We also prove the analogous statement using only finite solvable quotients, assuming residual finite solvability. This resolves both parts of Jaikin-Zapirain's conjecture on the finite and solvable genera of surface groups.

The main structural result uses a single prime. Every finitely generated residually p group with the pro-p completion of a closed orientable surface group of genus at least two is finitely presented, has integral cohomological dimension two and has vanishing second L²-Betti number. Cyclic covers detect an extra independent relation, and a bound of one on the obstruction to lifting crossed homomorphisms rules out a nonfree factor in the kernel of a virtual character. This removes the dimension and Betti number assumptions from the rigidity theorem of Jaikin-Zapirain and Morales. To the extent permitted by Mathlib, the main results are verified in Lean.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/profinite_rigidity_surface_groups_v2.pdf` | Frozen `v2` manuscript PDF (10 pages) |
| `paper/profinite_rigidity_surface_groups_v2.tex` | Public LaTeX source for `v2` |
| `paper/profinite_rigidity_surface_groups_v1.pdf` | Frozen `v1` manuscript PDF (9 pages, preserved) |
| `paper/profinite_rigidity_surface_groups.tex` | Public LaTeX source for `v1` (preserved) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`SurfaceProfinite`, `24` unconditional `PROVED` + `5` conditional `PROVED GIVEN` = `29` mapped declarations across `14` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`24` unconditional `PROVED` + `5` conditional `PROVED GIVEN` = `29` mapped declarations, `0` custom axioms; Theorem B itself and the nonorientable step of Section 8 kept in paper):** We verify Theorem A in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) for the sphere, projective plane, torus, and Klein bottle under its stated hypotheses, checked with `lake comparator` using `nanoda 0.4.32`. For surfaces of negative Euler characteristic, the Lean proof takes Jaikin-Zapirain (Theorem 1.1), Jaikin-Zapirain and Morales (Theorem C), the conclusions in (1) of Theorem B, and the nonorientable step of Section 8 as explicit hypotheses; the last two inputs and Theorem B itself remain outside the formalization. We also verify selected algebraic and finite-index steps from Sections 2, 3, 6, and 7. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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
