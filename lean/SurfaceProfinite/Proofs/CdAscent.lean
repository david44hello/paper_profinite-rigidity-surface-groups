-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceProfinite.Defs
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence

/-!
# Ascent of integral cohomological dimension at finite index

At finite index coinduction is also left adjoint to restriction. Its counit
is epic since restriction is faithful. Shapiro's lemma kills the cohomology
of the middle term, so the connecting map embeds the desired cohomology
into that of the kernel one degree higher. Descending from a finite upper
bound gives vanishing in every degree above two.
-/

public section
namespace SurfaceProfinite

open CategoryTheory CategoryTheory.Limits

private theorem descend_degree {Γ : Type} [Group Γ] (Δ : Subgroup Γ) [Δ.FiniteIndex]
    (n : ℕ) (hΔ : ∀ B : Rep ℤ Δ, Subsingleton (groupCohomology B n))
    (hs : ∀ A : Rep ℤ Γ, Subsingleton (groupCohomology A (n + 1)))
    (A : Rep ℤ Γ) : Subsingleton (groupCohomology A n) := by
  classical
  let B : Rep ℤ Δ := Rep.res Δ.subtype A
  let ε := (Rep.coindResAdjunction.{0} ℤ Δ).counit.app A
  have hseq : (ShortComplex.mk _ _ (kernel.condition ε)).ShortExact :=
    { exact := ShortComplex.exact_kernel ε }
  have hmid : IsZero (groupCohomology (Rep.coind Δ.subtype B) n) :=
    (ModuleCat.isZero_iff_subsingleton.mpr (hΔ B)).of_iso (groupCohomology.coindIso B n)
  have hδ := groupCohomology.mono_δ_of_isZero hseq n hmid
  exact ModuleCat.isZero_iff_subsingleton.mp
    (IsZero.of_mono (groupCohomology.δ hseq n (n + 1) rfl)
      (ModuleCat.isZero_iff_subsingleton.mpr (hs (kernel ε))))

/-- A finite upper bound on the cohomological dimension of the ambient group
suffices to transfer dimension two from a finite-index subgroup. -/
theorem sec7_hasCdTwo_of_finiteIndex_proved (Γ : Type) [Group Γ] (Δ : Subgroup Γ) [Δ.FiniteIndex]
    (hfin : ∃ N : ℕ, ∀ (A : Rep ℤ Γ) (m : ℕ), N < m → Subsingleton (groupCohomology A m))
    (hΔ : HasCdTwo Δ) : HasCdTwo Γ := by
  obtain ⟨N, hN⟩ := hfin
  constructor
  · intro A n hn
    have hv : ∀ B : Rep ℤ Γ, Subsingleton (groupCohomology B n) := by
      apply Nat.decreasingInduction'
        (P := fun m => ∀ B : Rep ℤ Γ, Subsingleton (groupCohomology B m))
        (n := n + N)
      · intro m _ hm
        exact descend_degree Δ m (fun B => hΔ.1 B m (hn.trans_le hm))
      · exact Nat.le_add_right n N
      · exact fun B => hN B _ (by omega)
    exact hv A
  · obtain ⟨B, hB⟩ := hΔ.2
    exact ⟨Rep.coind Δ.subtype B,
      (groupCohomology.coindIso B 2).toLinearEquiv.symm.injective.nontrivial⟩

end SurfaceProfinite
