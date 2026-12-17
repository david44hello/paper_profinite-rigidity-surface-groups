# What to read

This folder proves in Lean 4 Theorem A of the paper *Profinite and prosolvable rigidity of closed surface
groups*, given two published results and two steps of the paper itself (Theorem B, equation (1), and the
nonorientable step of §8 with §7), together with several steps of the paper's proof of Theorem B, under the
hypotheses stated with each result. Each result is listed with its place in the
paper in [CLAIM_MAP.tsv](CLAIM_MAP.tsv). The statements are in `SurfaceProfinite/Paper/Statements.lean`; the
definitions they use are in `SurfaceProfinite/Defs.lean`: the closed surface groups by their standard
presentations, having the same finite (finite solvable, finite `p`-group) quotients, residual finite
solvability and residual `p`-finiteness (residual finiteness is Lean's `Group.ResiduallyFinite`), integral
cohomological dimension two (through Lean's group cohomology), the chain `G_{i+1} = G_i^p [G_i, G_i]`, local
indicability, the module `M_e = 𝔽_p[u]/((u - 1)^{p^e})`, the relator equation of §6 and crossed
homomorphisms with values in `M_e`.

## What is taken as given

Theorem A (`theoremA`, and `theoremA_negEuler` for negative Euler characteristic) takes four propositions as
explicit hypotheses. They are defined in `Defs.lean` and are used nowhere else.

- `JZTheorem11`: A. Jaikin-Zapirain, *The finite and solvable genus of finitely generated free and surface
  groups*, Research in the Mathematical Sciences 10 (2023), article 44, Theorem 1.1 (p. 3): a finitely
  generated group with the same finite quotients as a surface group of negative Euler characteristic and
  residually finite, or with the same finite solvable quotients and residually finite solvable, is residually
  `p` for every prime `p`.
- `JMTheoremC`: A. Jaikin-Zapirain and I. Morales, *Prosolvable rigidity of surface groups*, Selecta
  Mathematica 31 (2025), article 86, Theorem C (p. 2), at surfaces of negative Euler characteristic: such a
  finitely generated group with integral cohomological dimension two and vanishing second L²-Betti number is
  isomorphic to the surface group.
- `PaperTheoremB`: Theorem B of the paper, equation (1), with the pro-`p` completion hypothesis written as
  "the same finite `p`-group quotients" (equivalent for finitely generated groups). Not formalized here.
- `PaperNonorientableStep`: the third paragraph of §8 with §7 (the orientable double cover). Not formalized
  here.

L²-Betti numbers are not defined in Lean's library. The statements that use the second L²-Betti number take a
real-valued parameter `b₂L2` that is used only through `b₂L2 G = 0`, and they hold for every such parameter.

## What is proved

Every declaration in `Paper/Statements.lean` is proved. Only Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) are used. Statements with explicit premises prove implications and do not
establish those premises.

- **Theorem A (§8).** For every closed surface: the sphere and the projective plane by residual separation;
  the torus by commutativity and the finite quotients of finitely generated abelian groups; the Klein bottle;
  and negative Euler characteristic from the four propositions above. Same finite quotients, or same finite
  solvable quotients, give the same finite `p`-group quotients. For the Klein bottle the proof takes a
  different route from the paper's: large cyclic quotients give a map onto `ℤ`, finite solvable images show
  that its kernel is abelian and inverted by a lift of the generator, and finite quotients identify the kernel
  with `ℤ`. It uses no completion and no torsion-freeness.
- **The chain of §2.** The subgroups `G_{i+1} = G_i^p [G_i, G_i]` are characteristic and, for finitely
  generated `G`, of `p`-power index; for residually `p` groups they intersect trivially. For finitely generated
  groups with the same finite `p`-group quotients, the corresponding terms of the chain again have the same
  finite `p`-group quotients. If `G` is finitely generated and residually `p` and the
  abelianization of every `G_i` has no `p`-torsion (which the paper derives from equation (2)), then `G` is
  locally indicable and torsion-free. This premise is also removed: every subgroup of finite index of the
  orientable surface group has torsion-free abelianization, and a finitely generated residually `p` group with
  the same finite `p`-group quotients as an orientable surface group is locally indicable and torsion-free.
  These proofs do not follow the paper's route through Betti numbers of covers: characters of a subgroup of
  finite index lift along surjections of abelian coefficient groups (computed on the surface presentation),
  and the absence of `p`-torsion passes to the other group through the finite `p`-group quotients of the terms
  of the chain.
- **§3, equation (4).** The count of the kernel dimension over the orbits.
- **§6, Lemmas 6.1 and 6.2.** `M_e` has dimension `p^e` and `u` has order `p^e`; for a unit `w`, the span of
  the `u^{jk} w` has dimension the order of `u^k`, which is unbounded in `e` for fixed `k > 0`. If some
  generator exponent is prime to `p`, the relator equation of the orientable surface presentation has image
  exactly `(u - 1)M_e`, of codimension one. For the orientable surface group acting on `M_e` through powers of
  `u`, the crossed homomorphisms are linearly isomorphic to the solutions of the relator equation (the proof
  restricts to the generators and uses the affine group `M_e ⋊ M_eˣ`); if some generator exponent is prime to
  `p`, they form a space of dimension `(a - 1) dim M_e + 1` with `a = 2h`.
- **§7.** Finite presentation passes from a normal subgroup of finite index to the group (the proof also
  covers subgroups that are not normal); an HNN extension of a finitely presented group along a finitely
  generated subgroup is finitely presented, so a group with such a normal subgroup of finite index is
  finitely presented. Integral cohomological dimension two passes from a subgroup of finite index to a group
  already known to have finite integral cohomological dimension (Shapiro's lemma, coinduction as a left adjoint of restriction at
  finite index, and the long exact sequence). Equation (10): `b₁ = 2 + n(r - 2)` and the Euler characteristic
  `n(2 - r)` give `b₂ = 1`.

## What is not formalized

Theorem B itself and Lemmas 3.1, 4.1 and 5.1 rest on the Linnell division ring of a residually finite
rationally solvable group ([JZ, §4.2]), Kielak's Novikov inversion ([K, Theorem 5.2]), Bass–Serre theory and
Lück's approximation theorem ([L, Theorem 0.1], [JM, Theorem 2.9]); L²-Betti numbers are not in Lean's
library. Not formalized are also the Betti number formula of equation (2) and the passage between a subgroup
and the surface group through pro-`p` completions, the group-theoretic frame of Lemmas 6.1 and 6.2 and the Kurosh argument, the
construction of the finite classifying complex and the finite free resolution of §7 (which supply the
premises of the §7 results above), and the case `J_e` of Lemma 6.1.

## How the release was checked

See `README.md` for the commands. The comparison of the statements with the proofs uses `lake comparator`
with the configuration in `../comparator/`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
