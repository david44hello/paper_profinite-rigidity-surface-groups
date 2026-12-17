-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceProfinite.Defs
public import SurfaceProfinite.Proofs.Basic
public import SurfaceProfinite.Proofs.LowGenus
public import SurfaceProfinite.Proofs.CdAscent
public import SurfaceProfinite.Proofs.FinPres
public import SurfaceProfinite.Proofs.CrossedHom
public import SurfaceProfinite.Proofs.HnnPresentation
public import SurfaceProfinite.Proofs.ModuleMe
public import SurfaceProfinite.Proofs.Chain
public import SurfaceProfinite.Proofs.ChainTransfer
public import SurfaceProfinite.Proofs.ChainSurface
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Algebra.Group.Torsion

/-!
# Paper statements for "Profinite and prosolvable rigidity of closed surface groups"

One declaration per formalized claim, named by the section of the paper.
Cited results and in-paper inputs that are not formalized enter only as explicit hypotheses,
defined in `SurfaceProfinite.Defs` (`JZTheorem11`, `JMTheoremC`, `PaperTheoremB`,
`PaperNonorientableStep`).
-/

@[expose] public section

namespace SurfaceProfinite

/-! ## §8: Theorem A -/

/-- Theorem A, sphere case (§8, fourth paragraph): the trivial group is determined by residual
separation. -/
theorem theoremA_sphere (G : Type) [Group G] (hG : Group.FG G)
    (h : (Group.ResiduallyFinite G ∧ SameFiniteQuotients G (OrientableSurfaceGroup 0)) ∨
      (ResiduallyFiniteSolvable G ∧ SameFiniteSolvableQuotients G (OrientableSurfaceGroup 0))) :
    Nonempty (G ≃* OrientableSurfaceGroup 0) :=
  theoremA_sphere_proved G hG h

/-- Theorem A, projective plane case (§8, fourth paragraph): the group of order two is
determined by residual separation. -/
theorem theoremA_projectivePlane (G : Type) [Group G] (hG : Group.FG G)
    (h : (Group.ResiduallyFinite G ∧ SameFiniteQuotients G (NonorientableSurfaceGroup 1)) ∨
      (ResiduallyFiniteSolvable G ∧
        SameFiniteSolvableQuotients G (NonorientableSurfaceGroup 1))) :
    Nonempty (G ≃* NonorientableSurfaceGroup 1) :=
  theoremA_projectivePlane_proved G hG h

/-- Theorem A, torus case (§8, fourth paragraph): by abelianization and residual separation. -/
theorem theoremA_torus (G : Type) [Group G] (hG : Group.FG G)
    (h : (Group.ResiduallyFinite G ∧ SameFiniteQuotients G (OrientableSurfaceGroup 1)) ∨
      (ResiduallyFiniteSolvable G ∧ SameFiniteSolvableQuotients G (OrientableSurfaceGroup 1))) :
    Nonempty (G ≃* OrientableSurfaceGroup 1) :=
  theoremA_torus_proved G hG h

/-- Theorem A, Klein bottle case (§8, fourth to sixth paragraphs). -/
theorem theoremA_klein (G : Type) [Group G] (hG : Group.FG G)
    (h : (Group.ResiduallyFinite G ∧ SameFiniteQuotients G (NonorientableSurfaceGroup 2)) ∨
      (ResiduallyFiniteSolvable G ∧
        SameFiniteSolvableQuotients G (NonorientableSurfaceGroup 2))) :
    Nonempty (G ≃* NonorientableSurfaceGroup 2) :=
  theoremA_klein_proved G hG h

/-- §8, second paragraph: same finite quotients give the same finite `p`-group quotients
(finite `p`-groups are among the finite groups); this is the quotient form of the hypothesis of
Theorem B. -/
theorem sec8_samePQuotients_of_sameFiniteQuotients (p : ℕ) (G H : Type) [Group G] [Group H]
    (h : SameFiniteQuotients G H) : SameFinitePQuotients p G H :=
  sec8_samePQuotients_of_sameFiniteQuotients_proved p G H h

/-- §8, second paragraph, solvable setting: finite `p`-groups are solvable, so the same finite
solvable quotients give the same finite `p`-group quotients. -/
theorem sec8_samePQuotients_of_sameFiniteSolvableQuotients (p : ℕ) (hp : p.Prime)
    (G H : Type) [Group G] [Group H] (h : SameFiniteSolvableQuotients G H) :
    SameFinitePQuotients p G H :=
  sec8_samePQuotients_of_sameFiniteSolvableQuotients_proved p hp G H h

/-- Theorem A for closed surfaces of negative Euler characteristic (§8, second and third
paragraphs), given [JZ, Theorem 1.1], [JM, Theorem C], and this paper's Theorem B and §8/§7
nonorientable step (not formalized here). -/
theorem theoremA_negEuler (b₂L2 : ∀ (G : Type) [Group G], ℝ)
    (hJZ : JZTheorem11) (hJM : JMTheoremC b₂L2)
    (hB : PaperTheoremB b₂L2) (hBn : PaperNonorientableStep b₂L2)
    (S : Type) [Group S] (hS : IsNegEulerSurfaceGroup S)
    (G : Type) [Group G] (hG : Group.FG G)
    (h : (Group.ResiduallyFinite G ∧ SameFiniteQuotients G S) ∨
      (ResiduallyFiniteSolvable G ∧ SameFiniteSolvableQuotients G S)) :
    Nonempty (G ≃* S) :=
  theoremA_negEuler_proved b₂L2 hJZ hJM hB hBn S hS G hG h

/-- **Theorem A.** Let `S` be the fundamental group of a closed connected surface and let `G` be
finitely generated. If `G` is residually finite with the same finite quotients as `S`, or
residually finite solvable with the same finite solvable quotients as `S`, then `G ≅ S`.
Given [JZ, Theorem 1.1], [JM, Theorem C], and this paper's Theorem B and §8/§7 nonorientable
step (not formalized here). -/
theorem theoremA (b₂L2 : ∀ (G : Type) [Group G], ℝ)
    (hJZ : JZTheorem11) (hJM : JMTheoremC b₂L2)
    (hB : PaperTheoremB b₂L2) (hBn : PaperNonorientableStep b₂L2)
    (S : Type) [Group S] (hS : IsClosedSurfaceGroup S)
    (G : Type) [Group G] (hG : Group.FG G)
    (h : (Group.ResiduallyFinite G ∧ SameFiniteQuotients G S) ∨
      (ResiduallyFiniteSolvable G ∧ SameFiniteSolvableQuotients G S)) :
    Nonempty (G ≃* S) :=
  theoremA_of_cases
    (fun S _ hS G _ hG h => theoremA_negEuler b₂L2 hJZ hJM hB hBn S hS G hG h)
    theoremA_sphere theoremA_torus theoremA_projectivePlane theoremA_klein S hS G hG h

/-! ## §2: the chain `G_{i+1} = G_i^p [G_i, G_i]` -/

/-- §2, third paragraph: the subgroups of the chain are characteristic. -/
theorem sec2_pChain_characteristic (p : ℕ) (G : Type) [Group G] (i : ℕ) :
    (pChain p G i).Characteristic :=
  sec2_pChain_characteristic_proved p G i

/-- §2, third paragraph: for finitely generated `G` the subgroups of the chain have finite
`p`-power index. -/
theorem sec2_pChain_index (p : ℕ) (hp : p.Prime) (G : Type) [Group G] (hG : Group.FG G)
    (i : ℕ) : ∃ k : ℕ, (pChain p G i).index = p ^ k :=
  sec2_pChain_index_proved p hp G hG i

/-- §2, third paragraph: for residually `p` groups the intersection of the chain is trivial. -/
theorem sec2_pChain_iInf (p : ℕ) (hp : p.Prime) (G : Type) [Group G]
    (hres : ResiduallyP p G) : ⨅ i, pChain p G i = ⊥ :=
  sec2_pChain_iInf_proved p hp G hres

/-- §2, second paragraph: for finitely generated groups with the same finite `p`-group quotients,
the corresponding terms of the chain again have the same finite `p`-group quotients. -/
theorem sec2_pChain_sameFinitePQuotients (p : ℕ) (hp : p.Prime) (G H : Type) [Group G] [Group H]
    [Group.FG G] [Group.FG H] (h : SameFinitePQuotients p G H) (i : ℕ) :
    SameFinitePQuotients p (pChain p G i) (pChain p H i) :=
  sec2_pChain_sameFinitePQuotients_proved p hp G H h i

/-- §2, third paragraph: if `G` is finitely generated and residually `p`, and the abelianization
of every `G_i` has no `p`-torsion (as equation (2) gives), then `G` is locally indicable and
torsion-free (the proof passes through the inclusion of the kernel of the free abelianization of
`G_i` in `G_{i+1}`). The
premise on the abelianizations is supplied in the paper by equation (2), which is not formalized
here. -/
theorem sec2_locallyIndicable (p : ℕ) (hp : p.Prime) (G : Type) [Group G] (hG : Group.FG G)
    (hres : ResiduallyP p G)
    (hab : ∀ (i : ℕ) (x : Abelianization (pChain p G i)), x ^ p = 1 → x = 1) :
    IsLocallyIndicable G ∧ IsMulTorsionFree G :=
  sec2_locallyIndicable_proved p hp G hG hres hab

/-- §2, second paragraph, the surface side of equation (2): every subgroup of finite index of the
orientable surface group has torsion-free abelianization. -/
theorem sec2_surfaceCover_torsionFree (g : ℕ) (U : Subgroup (OrientableSurfaceGroup g))
    [U.FiniteIndex] : IsMulTorsionFree (Abelianization U) :=
  sec2_surfaceCover_torsionFree_proved g U

/-- §2, third paragraph, at a single prime with no further premise: a finitely generated residually
`p` group with the same finite `p`-group quotients as the orientable surface group of genus `g` is
locally indicable and torsion-free. -/
theorem sec2_locallyIndicable_of_surface (p : ℕ) (hp : p.Prime) (g : ℕ) (G : Type) [Group G]
    [Group.FG G] (hres : ResiduallyP p G)
    (h : SameFinitePQuotients p G (OrientableSurfaceGroup g)) :
    IsLocallyIndicable G ∧ IsMulTorsionFree G :=
  sec2_locallyIndicable_of_surface_proved p hp g G hres h

/-! ## §6: the module `M_e` and Lemmas 6.1 and 6.2 (algebraic cores) -/

/-- §6 (proof of Lemma 6.2): `M_e` has dimension `p^e` over `𝔽_p`. -/
theorem sec6_finrank_Me (p e : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (Me p e) = p ^ e :=
  sec6_finrank_Me_proved p e

/-- §6, Lemma 6.2: `u` has order `p^e` in `M_e` (the cyclic group of order `p^e`). -/
theorem sec62_orderOf_u (p e : ℕ) [Fact p.Prime] : orderOf (uMe p e) = p ^ e :=
  sec62_orderOf_u_proved p e

/-- Lemma 6.2, proof: for a unit `w` of `M_e` and `k`, the span of `u^{jk}·w` (`j ∈ ℕ`) has
dimension the order of `u^k` (since `1, u, …, u^{p^e - 1}` is a basis). -/
theorem sec62_span_finrank (p e : ℕ) [Fact p.Prime] (k : ℕ) (w : Me p e) (hw : IsUnit w) :
    Module.finrank (ZMod p)
        (Submodule.span (ZMod p) (Set.range fun j : ℕ => uMe p e ^ (j * k) * w)) =
      orderOf (uMe p e ^ k) :=
  sec62_span_finrank_proved p e k w hw

/-- Lemma 6.2, proof: for fixed `k ≠ 0`, the order of `u^k` in `M_e` is unbounded as `e`
increases. -/
theorem sec62_unbounded (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0 < k) (B : ℕ) :
    ∃ e : ℕ, B < orderOf (uMe p e ^ k) :=
  sec62_unbounded_proved p k hk B

/-- Lemma 6.1, proof: if some generator exponent is prime to `p`, the image of the relator
equation on arbitrary assigned generator values is exactly `(u - 1)M_e`. -/
theorem sec61_relator_range (p e h : ℕ) [Fact p.Prime] (m n : Fin h → ℕ)
    (hcop : ∃ i : Fin h, ¬ p ∣ m i ∨ ¬ p ∣ n i) :
    LinearMap.range (relatorMap p e h m n) =
      LinearMap.range (LinearMap.mulLeft (ZMod p) (uMe p e - 1)) :=
  sec61_relator_range_proved p e h m n hcop

/-- Lemma 6.1, proof: `(u - 1)M_e` has codimension one in `M_e`. -/
theorem sec61_codim_one (p e : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (LinearMap.range (LinearMap.mulLeft (ZMod p) (uMe p e - 1))) =
      p ^ e - 1 :=
  sec61_codim_one_proved p e

/-- Lemma 6.1, proof: on the `a = 2h` generators of the surface presentation, the assignments
satisfying the relator equation form a space of dimension `(a - 1)·dim M_e + 1`. -/
theorem sec61_kernel_finrank (p e h : ℕ) [Fact p.Prime] (m n : Fin h → ℕ)
    (hcop : ∃ i : Fin h, ¬ p ∣ m i ∨ ¬ p ∣ n i) :
    Module.finrank (ZMod p) (LinearMap.ker (relatorMap p e h m n)) =
      (2 * h - 1) * p ^ e + 1 :=
  sec61_kernel_finrank_proved p e h m n hcop

/-- Lemma 6.1, proof (orientable surface group): for the action of the surface group on `M_e`
through `ρ`, with `a_i` acting by `u^{m i}` and `b_i` by `u^{n i}`, the crossed homomorphisms are
linearly isomorphic to the solutions of the relator equation (in the proof, by restriction to the
generators). -/
theorem sec61_crossedHoms_equiv_ker (p e h : ℕ) (m n : Fin h → ℕ)
    (ρ : OrientableSurfaceGroup h →* (Me p e)ˣ)
    (hm : ∀ i, (ρ (PresentedGroup.of (Sum.inl i)) : Me p e) = uMe p e ^ m i)
    (hn : ∀ i, (ρ (PresentedGroup.of (Sum.inr i)) : Me p e) = uMe p e ^ n i) :
    Nonempty (crossedHoms p e ρ ≃ₗ[ZMod p] LinearMap.ker (relatorMap p e h m n)) :=
  crossedHoms_equiv_ker p e h m n ρ hm hn

/-- Lemma 6.1, proof (displayed formula, for the orientable surface group with `a = 2h`
generators): if some generator exponent is prime to `p`, the crossed homomorphisms with values in
`M_e` form a space of dimension `(a - 1)·dim M_e + 1`. -/
theorem sec61_crossedHoms_finrank (p e h : ℕ) [Fact p.Prime] (m n : Fin h → ℕ)
    (ρ : OrientableSurfaceGroup h →* (Me p e)ˣ)
    (hm : ∀ i, (ρ (PresentedGroup.of (Sum.inl i)) : Me p e) = uMe p e ^ m i)
    (hn : ∀ i, (ρ (PresentedGroup.of (Sum.inr i)) : Me p e) = uMe p e ^ n i)
    (hcop : ∃ i : Fin h, ¬ p ∣ m i ∨ ¬ p ∣ n i) :
    Module.finrank (ZMod p) (crossedHoms p e ρ) = (2 * h - 1) * p ^ e + 1 :=
  (Classical.choice (sec61_crossedHoms_equiv_ker p e h m n ρ hm hn)).finrank_eq.trans
    (sec61_kernel_finrank p e h m n hcop)

/-! ## §7: finite presentation and cohomological dimension pass to a finite-index overgroup -/

/-- §7, fourth paragraph: finite presentation ascends from a normal subgroup of finite index. -/
theorem sec7_finitelyPresented_of_finiteIndex (Γ : Type) [Group Γ] (N : Subgroup Γ) [N.Normal]
    [N.FiniteIndex] [Group.IsFinitelyPresented N] : Group.IsFinitelyPresented Γ :=
  sec7_finitelyPresented_of_finiteIndex_proved Γ N

/-- §7, third and fourth paragraphs: if a normal subgroup of finite index is an HNN extension of
a finitely presented group along a finitely generated subgroup (as the model (8) of §7 gives, with
a free group of finite rank), then the group is finitely presented. The model itself (§§5–7) is
not formalized here. -/
theorem sec7_finitelyPresented_of_HNN (Γ : Type) [Group Γ] (H : Subgroup Γ) [H.Normal]
    [H.FiniteIndex] (V : Type) [Group V] [Group.IsFinitelyPresented V] (A B : Subgroup V)
    [Group.FG A] (φ : A ≃* B) (eH : H ≃* HNNExtension V A B φ) :
    Group.IsFinitelyPresented Γ := by
  have : Group.IsFinitelyPresented (HNNExtension V A B φ) :=
    sec7_finitelyPresented_HNN_proved V A B φ
  have : Group.IsFinitelyPresented H := Group.IsFinitelyPresented.equiv eH.symm
  exact sec7_finitelyPresented_of_finiteIndex Γ H

/-- §7, sixth paragraph: if `Δ` has finite index in `Γ`, `Δ` has integral cohomological dimension
two and `Γ` has finite integral cohomological dimension, then `Γ` has integral cohomological
dimension two (Shapiro's lemma, induction equals coinduction at finite index, and the long exact
sequence in the top degree). The finiteness premise is supplied in the paper by §7, fifth
paragraph, which is not formalized here. -/
theorem sec7_hasCdTwo_of_finiteIndex (Γ : Type) [Group Γ] (Δ : Subgroup Γ) [Δ.FiniteIndex]
    (hfin : ∃ N : ℕ, ∀ (A : Rep ℤ Γ) (m : ℕ), N < m → Subsingleton (groupCohomology A m))
    (hΔ : HasCdTwo Δ) : HasCdTwo Γ :=
  sec7_hasCdTwo_of_finiteIndex_proved Γ Δ hfin hΔ

/-! ## §3 and §7: Euler characteristic counts -/

/-- §3, equation (4): summing, over the orbits (sizes `j o`, first Betti numbers of stabilizers
`b₁ o = 2 + d·j o·(r - 2)` by (2)), the coboundary dimension `j o - 1` and `b₁ o`, plus
`(d - 1)|E|`, gives `d(r - 1)|E| + #orbits`. -/
theorem sec3_eq4 {ι : Type} (orbits : Finset ι) (d r : ℤ) (j b₁ : ι → ℤ)
    (hb : ∀ o ∈ orbits, b₁ o = 2 + d * j o * (r - 2)) :
    (d - 1) * (∑ o ∈ orbits, j o) + ∑ o ∈ orbits, ((j o - 1) + b₁ o) =
      d * (r - 1) * (∑ o ∈ orbits, j o) + orbits.card :=
  sec3_eq4_proved orbits d r j b₁ hb

/-- §7, equation (10): if `b₁ = 2 + n(r - 2)` (equation (2)) and the Euler characteristic
`1 - b₁ + b₂` of a finite two-dimensional classifying complex is `n(2 - r)` (equation (9)),
then `b₂ = 1`. -/
theorem sec7_eq10 (n r b₁ b₂ : ℤ) (h2 : b₁ = 2 + n * (r - 2))
    (h9 : n * (2 - r) = 1 - b₁ + b₂) : b₂ = 1 :=
  sec7_eq10_proved n r b₁ b₂ h2 h9

end SurfaceProfinite
