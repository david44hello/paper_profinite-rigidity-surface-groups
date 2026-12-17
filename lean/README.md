# Profinite and prosolvable rigidity of closed surface groups — Lean 4

This folder proves in Lean 4 Theorem A of the paper — a finitely generated residually finite group with the
same finite quotients as the fundamental group of a closed surface is isomorphic to it, and likewise for
residually finite solvable groups and finite solvable quotients — for every closed surface. The cases of the
sphere, the projective plane, the torus and the Klein bottle are proved outright. The surfaces of negative
Euler characteristic are proved given two published results (Jaikin-Zapirain, Theorem 1.1; Jaikin-Zapirain
and Morales, Theorem C) and two steps of the paper itself, Theorem B (equation (1)) and the passage through
the orientable double cover for nonorientable surfaces (§8 with §7), which enter as explicit hypotheses.

Also proved are several steps of the paper's proof of Theorem B: the properties of the chain
`G_{i+1} = G_i^p [G_i, G_i]`, including the passage of finite `p`-group quotients to its terms, the
torsion-freeness of the abelianizations of finite-index subgroups of the orientable surface group, and the local
indicability and torsion-freeness of a finitely generated residually `p` group with the same finite `p`-group
quotients as an orientable surface group (§2); the count (4)
(§3); the algebra of the module `𝔽_p[u]/((u - 1)^{p^e})` and the crossed homomorphisms of the orientable
surface group with values in it, behind Lemmas 6.1 and 6.2 (§6); and the passage of finite presentation from a
normal subgroup of finite index, the finite presentation of a group with a normal subgroup of finite index
that is an HNN extension of a finitely presented group along a finitely generated subgroup, the passage of
integral cohomological dimension two from a subgroup of finite index to a group already known to have finite
integral cohomological dimension, and the count (10) (§7).

Only Lean's three standard axioms are used. Statements with explicit premises prove implications and do not
establish those premises. Theorem B itself rests on the Linnell division ring, Kielak's Novikov inversion,
Bass–Serre theory and Lück's approximation theorem, and L²-Betti numbers are not in Lean's library; it is not
formalized here.

What each result says, and what it takes as given: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean with `elan`, then run in this folder:

```bash
lake build && lake env lean PrintAxioms.lean
```

Each line printed by the last command reads `... depends on axioms: [propext, Classical.choice, Quot.sound]`
or lists a subset of these three axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
