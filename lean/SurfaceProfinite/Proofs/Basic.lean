-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceProfinite.Defs
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Basic proofs: transport along isomorphisms, `p`-quotients, Euler characteristic counts,
and the assembly of Theorem A from its cases.
-/

@[expose] public section

namespace SurfaceProfinite

/-! ## Transport of quotient data along an isomorphism -/

theorem isQuotient_congr {S T : Type} [Group S] [Group T] (e : S ≃* T) (Q : Type) [Group Q] :
    IsQuotient S Q ↔ IsQuotient T Q := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.comp e.symm.toMonoidHom, hf.comp e.symm.surjective⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.comp e.toMonoidHom, hf.comp e.surjective⟩

theorem sameFiniteQuotients_congr {G S T : Type} [Group G] [Group S] [Group T] (e : S ≃* T)
    (h : SameFiniteQuotients G S) : SameFiniteQuotients G T := fun Q _ _ =>
  (h Q).trans (isQuotient_congr e Q)

theorem sameFiniteSolvableQuotients_congr {G S T : Type} [Group G] [Group S] [Group T]
    (e : S ≃* T) (h : SameFiniteSolvableQuotients G S) : SameFiniteSolvableQuotients G T :=
  fun Q _ _ _ => (h Q).trans (isQuotient_congr e Q)

/-- The hypothesis of Theorem A, transported along `S ≃* T`. -/
theorem hypA_congr {G S T : Type} [Group G] [Group S] [Group T] (e : S ≃* T)
    (h : (Group.ResiduallyFinite G ∧ SameFiniteQuotients G S) ∨
      (ResiduallyFiniteSolvable G ∧ SameFiniteSolvableQuotients G S)) :
    (Group.ResiduallyFinite G ∧ SameFiniteQuotients G T) ∨
      (ResiduallyFiniteSolvable G ∧ SameFiniteSolvableQuotients G T) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, sameFiniteQuotients_congr e h2⟩
  · exact Or.inr ⟨h1, sameFiniteSolvableQuotients_congr e h2⟩

/-! ## §8: finite `p`-group quotients -/

theorem sec8_samePQuotients_of_sameFiniteQuotients_proved (p : ℕ) (G H : Type) [Group G]
    [Group H] (h : SameFiniteQuotients G H) : SameFinitePQuotients p G H :=
  fun Q _ _ _ => h Q

theorem sec8_samePQuotients_of_sameFiniteSolvableQuotients_proved (p : ℕ) (hp : p.Prime)
    (G H : Type) [Group G] [Group H] (h : SameFiniteSolvableQuotients G H) :
    SameFinitePQuotients p G H := by
  intro Q _ _ hQ
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent Q := hQ.isNilpotent
  exact h Q

/-- The hypothesis of Theorem A gives the same finite `p`-group quotients. -/
theorem samePQuotients_of_hypA (p : ℕ) (hp : p.Prime) {G S : Type} [Group G] [Group S]
    (h : (Group.ResiduallyFinite G ∧ SameFiniteQuotients G S) ∨
      (ResiduallyFiniteSolvable G ∧ SameFiniteSolvableQuotients G S)) :
    SameFinitePQuotients p G S := by
  rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact sec8_samePQuotients_of_sameFiniteQuotients_proved p G S h2
  · exact sec8_samePQuotients_of_sameFiniteSolvableQuotients_proved p hp G S h2

/-! ## §3 and §7: counts -/

theorem sec3_eq4_proved {ι : Type} (orbits : Finset ι) (d r : ℤ) (j b₁ : ι → ℤ)
    (hb : ∀ o ∈ orbits, b₁ o = 2 + d * j o * (r - 2)) :
    (d - 1) * (∑ o ∈ orbits, j o) + ∑ o ∈ orbits, ((j o - 1) + b₁ o) =
      d * (r - 1) * (∑ o ∈ orbits, j o) + orbits.card := by
  have hsum : ∑ o ∈ orbits, ((j o - 1) + b₁ o) =
      ∑ o ∈ orbits, (j o * (1 + d * (r - 2)) + 1) :=
    Finset.sum_congr rfl fun o ho => by rw [hb o ho]; ring
  rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

theorem sec7_eq10_proved (n r b₁ b₂ : ℤ) (h2 : b₁ = 2 + n * (r - 2))
    (h9 : n * (2 - r) = 1 - b₁ + b₂) : b₂ = 1 := by
  linear_combination h2 - h9

/-! ## §8: Theorem A for negative Euler characteristic, and the assembly -/

theorem theoremA_negEuler_proved (b₂L2 : ∀ (G : Type) [Group G], ℝ)
    (hJZ : JZTheorem11) (hJM : JMTheoremC b₂L2)
    (hB : PaperTheoremB b₂L2) (hBn : PaperNonorientableStep b₂L2)
    (S : Type) [Group S] (hS : IsNegEulerSurfaceGroup S)
    (G : Type) [Group G] (hG : Group.FG G)
    (h : (Group.ResiduallyFinite G ∧ SameFiniteQuotients G S) ∨
      (ResiduallyFiniteSolvable G ∧ SameFiniteSolvableQuotients G S)) :
    Nonempty (G ≃* S) := by
  have hres : ∀ p : ℕ, p.Prime → ResiduallyP p G := hJZ S hS G hG h
  rcases hS with ⟨g, hg, ⟨e⟩⟩ | ⟨k, hk, ⟨e⟩⟩
  · have hpq : SameFinitePQuotients 2 G (OrientableSurfaceGroup g) :=
      samePQuotients_of_hypA 2 Nat.prime_two (hypA_congr e h)
    obtain ⟨hcd, hb2⟩ := hB 2 Nat.prime_two g hg G hG (hres 2 Nat.prime_two) hpq
    exact hJM S (Or.inl ⟨g, hg, ⟨e⟩⟩) G hG hcd hb2 h
  · obtain ⟨hcd, hb2⟩ := hBn k hk G hG (hypA_congr e h) hres
    exact hJM S (Or.inr ⟨k, hk, ⟨e⟩⟩) G hG hcd hb2 h

/-- Theorem A from its five cases (sphere, projective plane, torus, Klein bottle, negative
Euler characteristic), by the classification of the closed surface groups in
`IsClosedSurfaceGroup`. -/
theorem theoremA_of_cases
    (hNeg : ∀ (S : Type) [Group S], IsNegEulerSurfaceGroup S → ∀ (G : Type) [Group G],
      Group.FG G → ((Group.ResiduallyFinite G ∧ SameFiniteQuotients G S) ∨
        (ResiduallyFiniteSolvable G ∧ SameFiniteSolvableQuotients G S)) → Nonempty (G ≃* S))
    (hSph : ∀ (G : Type) [Group G], Group.FG G →
      ((Group.ResiduallyFinite G ∧ SameFiniteQuotients G (OrientableSurfaceGroup 0)) ∨
        (ResiduallyFiniteSolvable G ∧ SameFiniteSolvableQuotients G (OrientableSurfaceGroup 0))) →
      Nonempty (G ≃* OrientableSurfaceGroup 0))
    (hTor : ∀ (G : Type) [Group G], Group.FG G →
      ((Group.ResiduallyFinite G ∧ SameFiniteQuotients G (OrientableSurfaceGroup 1)) ∨
        (ResiduallyFiniteSolvable G ∧ SameFiniteSolvableQuotients G (OrientableSurfaceGroup 1))) →
      Nonempty (G ≃* OrientableSurfaceGroup 1))
    (hRP : ∀ (G : Type) [Group G], Group.FG G →
      ((Group.ResiduallyFinite G ∧ SameFiniteQuotients G (NonorientableSurfaceGroup 1)) ∨
        (ResiduallyFiniteSolvable G ∧
          SameFiniteSolvableQuotients G (NonorientableSurfaceGroup 1))) →
      Nonempty (G ≃* NonorientableSurfaceGroup 1))
    (hKl : ∀ (G : Type) [Group G], Group.FG G →
      ((Group.ResiduallyFinite G ∧ SameFiniteQuotients G (NonorientableSurfaceGroup 2)) ∨
        (ResiduallyFiniteSolvable G ∧
          SameFiniteSolvableQuotients G (NonorientableSurfaceGroup 2))) →
      Nonempty (G ≃* NonorientableSurfaceGroup 2))
    (S : Type) [Group S] (hS : IsClosedSurfaceGroup S)
    (G : Type) [Group G] (hG : Group.FG G)
    (h : (Group.ResiduallyFinite G ∧ SameFiniteQuotients G S) ∨
      (ResiduallyFiniteSolvable G ∧ SameFiniteSolvableQuotients G S)) :
    Nonempty (G ≃* S) := by
  rcases hS with ⟨g, ⟨e⟩⟩ | ⟨k, hk, ⟨e⟩⟩
  · rcases Nat.lt_or_ge g 2 with hg | hg
    · interval_cases g
      · obtain ⟨f⟩ := hSph G hG (hypA_congr e h)
        exact ⟨f.trans e.symm⟩
      · obtain ⟨f⟩ := hTor G hG (hypA_congr e h)
        exact ⟨f.trans e.symm⟩
    · exact hNeg S (Or.inl ⟨g, hg, ⟨e⟩⟩) G hG h
  · rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · interval_cases k
      · obtain ⟨f⟩ := hRP G hG (hypA_congr e h)
        exact ⟨f.trans e.symm⟩
      · obtain ⟨f⟩ := hKl G hG (hypA_congr e h)
        exact ⟨f.trans e.symm⟩
    · exact hNeg S (Or.inr ⟨k, hk3, ⟨e⟩⟩) G hG h

end SurfaceProfinite
