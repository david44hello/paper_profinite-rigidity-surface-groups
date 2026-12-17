-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceProfinite.Defs
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Crossed homomorphisms of the orientable surface group with values in `M_e`

Let `ρ : π₁(Σ_h) →* (M_e)ˣ` send `a_i ↦ u^{m i}` and `b_i ↦ u^{n i}`. Restriction to the generators,
`δ ↦ ((δ a_i)_i, (δ b_i)_i)`, is a linear isomorphism from the crossed homomorphisms
`π₁(Σ_h) → M_e` onto the kernel of `relatorMap p e h m n` (§6, proof of Lemma 6.1).

Proof. A crossed homomorphism `δ` for the action through `ρ` is the same thing as a homomorphism
`g ↦ (δ g, ρ g)` into the affine group `Aff R = Multiplicative R ⋊ Rˣ`. Homomorphisms out of the
presented group are determined by the images of the generators, and exist exactly when the
relator is sent to `1`. A commutator in `Aff R` is the translation by `(1 - y)·α + (x - 1)·β`, so
the relator is sent to the translation by `relatorMap` of the generator values.
-/

@[expose] public section

namespace SurfaceProfinite

/-! ## The affine group `Multiplicative R ⋊ Rˣ` -/

section Affine

variable (R : Type) [CommRing R]

/-- The units of `R` act on (the multiplicative copy of) `R` by multiplication. -/
def unitsMulAut : Rˣ →* MulAut (Multiplicative R) where
  toFun u :=
    { toFun := fun x => Multiplicative.ofAdd ((u : R) * x.toAdd)
      invFun := fun x => Multiplicative.ofAdd (((u⁻¹ : Rˣ) : R) * x.toAdd)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_mul' := fun x y => by simp [mul_add] }
  map_one' := MulEquiv.ext fun x => by simp
  map_mul' := fun u w => MulEquiv.ext fun x => by simp [mul_assoc]

/-- The affine group `R ⋊ Rˣ`, written multiplicatively: `(α, u) * (β, w) = (α + u β, u w)`. -/
abbrev Aff : Type := Multiplicative R ⋊[unitsMulAut R] Rˣ

variable {R}

@[simp]
theorem unitsMulAut_apply (u : Rˣ) (x : Multiplicative R) :
    unitsMulAut R u x = Multiplicative.ofAdd ((u : R) * x.toAdd) := rfl

@[simp]
theorem unitsMulAut_symm_apply (u : Rˣ) (x : Multiplicative R) :
    (unitsMulAut R u).symm x = Multiplicative.ofAdd (((u⁻¹ : Rˣ) : R) * x.toAdd) := rfl

theorem aff_mul_left (x y : Aff R) :
    (x * y).left.toAdd = x.left.toAdd + (x.right : R) * y.left.toAdd := by
  simp

theorem aff_inv_left (x : Aff R) :
    (x⁻¹).left.toAdd = -(((x.right⁻¹ : Rˣ) : R) * x.left.toAdd) := by
  simp

/-- A commutator in `Aff R` is the translation by `(1 - y)·α + (x - 1)·β`. -/
theorem aff_commutator (x y : Aff R) :
    x * y * x⁻¹ * y⁻¹ = SemidirectProduct.inl (Multiplicative.ofAdd
      ((1 - (y.right : R)) * x.left.toAdd + ((x.right : R) - 1) * y.left.toAdd)) := by
  have hx : (x.right : R) * ((x.right⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
  have hy : (y.right : R) * ((y.right⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    simp only [aff_mul_left, aff_inv_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_right, SemidirectProduct.left_inl, Units.val_mul]
    simp only [toAdd_ofAdd]
    linear_combination (-((y.right : R) * x.left.toAdd) -
      y.left.toAdd * (y.right : R) * ((y.right⁻¹ : Rˣ) : R)) * hx - y.left.toAdd * hy
  · simp [mul_comm x.right y.right]

theorem aff_inl_ofAdd_eq_one {x : R} :
    (SemidirectProduct.inl (Multiplicative.ofAdd x) : Aff R) = 1 ↔ x = 0 := by
  constructor
  · intro hx
    have := congrArg (fun z : Aff R => z.left.toAdd) hx
    simpa using this
  · rintro rfl
    simp

theorem aff_list_prod_inl {ι : Type} (l : List ι) (c : ι → R) :
    (l.map fun i => (SemidirectProduct.inl (Multiplicative.ofAdd (c i)) : Aff R)).prod =
      SemidirectProduct.inl (Multiplicative.ofAdd (l.map c).sum) := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih, ofAdd_add]

end Affine

/-! ## Crossed homomorphisms as homomorphisms into the affine group -/

section Crossed

variable {R : Type} [CommRing R] {G : Type} [Group G]

/-- The crossed-homomorphism identity for the action of `G` on `R` through `ρ`. -/
def IsCrossed (ρ : G →* Rˣ) (δ : G → R) : Prop :=
  ∀ g h : G, δ (g * h) = δ g + (ρ g : R) * δ h

theorem IsCrossed.map_one {ρ : G →* Rˣ} {δ : G → R} (hδ : IsCrossed ρ δ) : δ 1 = 0 := by
  have := hδ 1 1
  simpa using this

/-- The homomorphism `g ↦ (δ g, ρ g)` into the affine group. -/
def IsCrossed.toAff {ρ : G →* Rˣ} {δ : G → R} (hδ : IsCrossed ρ δ) : G →* Aff R where
  toFun g := ⟨Multiplicative.ofAdd (δ g), ρ g⟩
  map_one' := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      simp [hδ.map_one]
    · simp
  map_mul' g h := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      rw [aff_mul_left]
      simp [hδ g h]
    · simp

@[simp]
theorem IsCrossed.toAff_left {ρ : G →* Rˣ} {δ : G → R} (hδ : IsCrossed ρ δ) (g : G) :
    (hδ.toAff g).left = Multiplicative.ofAdd (δ g) := rfl

@[simp]
theorem IsCrossed.toAff_right {ρ : G →* Rˣ} {δ : G → R} (hδ : IsCrossed ρ δ) (g : G) :
    (hδ.toAff g).right = ρ g := rfl

/-- The translation part of a homomorphism into `Aff R` lying over `ρ` is a crossed
homomorphism. -/
theorem isCrossed_of_aff (ρ : G →* Rˣ) (σ : G →* Aff R) (hσ : ∀ g, (σ g).right = ρ g) :
    IsCrossed ρ (fun g => (σ g).left.toAdd) := by
  intro g h
  simp only [map_mul, aff_mul_left, hσ]

end Crossed

/-! ## The orientable surface relator in the affine group -/

/-- The image of the orientable relator under a homomorphism to `Aff R`. -/
theorem aff_relator {R : Type} [CommRing R] {h : ℕ}
    (τ : FreeGroup (Fin h ⊕ Fin h) →* Aff R) :
    τ (orientableRelator h) = SemidirectProduct.inl (Multiplicative.ofAdd (∑ i : Fin h,
      ((1 - ((τ (FreeGroup.of (Sum.inr i))).right : R)) *
          (τ (FreeGroup.of (Sum.inl i))).left.toAdd +
        (((τ (FreeGroup.of (Sum.inl i))).right : R) - 1) *
          (τ (FreeGroup.of (Sum.inr i))).left.toAdd))) := by
  rw [orientableRelator, map_list_prod, List.map_map, Fin.sum_univ_def, ← aff_list_prod_inl]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, map_mul, map_inv]
  exact aff_commutator _ _

theorem relatorMap_apply (p e h : ℕ) (m n : Fin h → ℕ) (x y : Fin h → Me p e) :
    relatorMap p e h m n (x, y) =
      ∑ i, ((1 - uMe p e ^ n i) * x i + (uMe p e ^ m i - 1) * y i) := by
  simp [relatorMap]

/-- The image of the orientable relator under a homomorphism to `Aff (M_e)` sending each
generator `x` to `(v x, ρ x)`, with `ρ a_i = u^{m i}`, `ρ b_i = u^{n i}`. -/
theorem aff_relator_surface (p e h : ℕ) (m n : Fin h → ℕ)
    (ρ : OrientableSurfaceGroup h →* (Me p e)ˣ)
    (hm : ∀ i, (ρ (PresentedGroup.of (Sum.inl i)) : Me p e) = uMe p e ^ m i)
    (hn : ∀ i, (ρ (PresentedGroup.of (Sum.inr i)) : Me p e) = uMe p e ^ n i)
    (τ : FreeGroup (Fin h ⊕ Fin h) →* Aff (Me p e)) (v : Fin h ⊕ Fin h → Me p e)
    (hτ : ∀ x, τ (FreeGroup.of x) = ⟨Multiplicative.ofAdd (v x), ρ (PresentedGroup.of x)⟩) :
    τ (orientableRelator h) = SemidirectProduct.inl (Multiplicative.ofAdd
      (relatorMap p e h m n (fun i => v (Sum.inl i), fun i => v (Sum.inr i)))) := by
  rw [aff_relator, relatorMap_apply]
  simp only [hτ, hm, hn, toAdd_ofAdd]

/-! ## Restriction to the generators -/

section Restrict

variable (p e h : ℕ) (ρ : OrientableSurfaceGroup h →* (Me p e)ˣ)

/-- Restriction of a crossed homomorphism to the generators `a_i = of (inl i)`,
`b_i = of (inr i)`. -/
def restrictGens :
    crossedHoms p e ρ →ₗ[ZMod p] (Fin h → Me p e) × (Fin h → Me p e) where
  toFun δ := (fun i => δ.1 (PresentedGroup.of (Sum.inl i)),
    fun i => δ.1 (PresentedGroup.of (Sum.inr i)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem restrictGens_apply (δ : crossedHoms p e ρ) :
    restrictGens p e h ρ δ = (fun i => δ.1 (PresentedGroup.of (Sum.inl i)),
      fun i => δ.1 (PresentedGroup.of (Sum.inr i))) := rfl

variable {p e h ρ}

theorem isCrossed_of_mem (δ : crossedHoms p e ρ) : IsCrossed ρ δ.1 := δ.2

theorem mem_crossedHoms_of_isCrossed {δ : OrientableSurfaceGroup h → Me p e}
    (hδ : IsCrossed ρ δ) : δ ∈ crossedHoms p e ρ := hδ

theorem restrictGens_injective : Function.Injective (restrictGens p e h ρ) := by
  intro δ δ' hδδ'
  have hl := congrArg Prod.fst hδδ'
  have hr := congrArg Prod.snd hδδ'
  simp only [restrictGens_apply] at hl hr
  have hσ : (isCrossed_of_mem δ).toAff = (isCrossed_of_mem δ').toAff := by
    apply PresentedGroup.ext
    intro x
    apply SemidirectProduct.ext
    · rcases x with i | i
      · simp only [IsCrossed.toAff_left]
        exact congrArg Multiplicative.ofAdd (congrFun hl i)
      · simp only [IsCrossed.toAff_left]
        exact congrArg Multiplicative.ofAdd (congrFun hr i)
    · simp
  apply Subtype.ext
  funext g
  have := congrArg (fun z : Aff (Me p e) => z.left.toAdd) (DFunLike.congr_fun hσ g)
  simpa using this

variable (m n : Fin h → ℕ)
  (hm : ∀ i, (ρ (PresentedGroup.of (Sum.inl i)) : Me p e) = uMe p e ^ m i)
  (hn : ∀ i, (ρ (PresentedGroup.of (Sum.inr i)) : Me p e) = uMe p e ^ n i)
include hm hn

theorem restrictGens_mem_ker (δ : crossedHoms p e ρ) :
    restrictGens p e h ρ δ ∈ LinearMap.ker (relatorMap p e h m n) := by
  have hδ := isCrossed_of_mem δ
  have h1 := aff_relator_surface p e h m n ρ hm hn
    (hδ.toAff.comp (PresentedGroup.mk _)) (fun x => δ.1 (PresentedGroup.of x)) (fun _ => rfl)
  rw [MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_singleton _), map_one,
    eq_comm, aff_inl_ofAdd_eq_one] at h1
  rw [LinearMap.mem_ker, restrictGens_apply]
  exact h1

theorem restrictGens_surjective_ker (w : (Fin h → Me p e) × (Fin h → Me p e))
    (hw : w ∈ LinearMap.ker (relatorMap p e h m n)) :
    ∃ δ : crossedHoms p e ρ, restrictGens p e h ρ δ = w := by
  let v : Fin h ⊕ Fin h → Me p e := Sum.elim w.1 w.2
  let f : Fin h ⊕ Fin h → Aff (Me p e) := fun x =>
    ⟨Multiplicative.ofAdd (v x), ρ (PresentedGroup.of x)⟩
  have hrel : ∀ r ∈ ({orientableRelator h} : Set (FreeGroup (Fin h ⊕ Fin h))),
      FreeGroup.lift f r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    rw [aff_relator_surface p e h m n ρ hm hn (FreeGroup.lift f) v
      (fun _ => FreeGroup.lift_apply_of), aff_inl_ofAdd_eq_one]
    rw [LinearMap.mem_ker] at hw
    simpa [v] using hw
  let σ : OrientableSurfaceGroup h →* Aff (Me p e) := PresentedGroup.toGroup hrel
  have hσ : (SemidirectProduct.rightHom).comp σ = ρ :=
    PresentedGroup.ext fun x => by simp [σ, f]
  have hσg : ∀ g, (σ g).right = ρ g := fun g => DFunLike.congr_fun hσ g
  refine ⟨⟨fun g => (σ g).left.toAdd, mem_crossedHoms_of_isCrossed (isCrossed_of_aff ρ σ hσg)⟩,
    ?_⟩
  rw [restrictGens_apply]
  ext i
  · simp [σ, f, v]
  · simp [σ, f, v]

end Restrict

/-- Crossed homomorphisms of the orientable surface group with values in `M_e` (action through
`ρ`, `ρ a_i = u^{m i}`, `ρ b_i = u^{n i}`) are, by restriction to the generators, linearly
isomorphic to the kernel of the relator map. -/
theorem crossedHoms_equiv_ker (p e h : ℕ) (m n : Fin h → ℕ)
    (ρ : OrientableSurfaceGroup h →* (Me p e)ˣ)
    (hm : ∀ i, (ρ (PresentedGroup.of (Sum.inl i)) : Me p e) = uMe p e ^ m i)
    (hn : ∀ i, (ρ (PresentedGroup.of (Sum.inr i)) : Me p e) = uMe p e ^ n i) :
    Nonempty (crossedHoms p e ρ ≃ₗ[ZMod p] LinearMap.ker (relatorMap p e h m n)) := by
  let toKer : crossedHoms p e ρ →ₗ[ZMod p] LinearMap.ker (relatorMap p e h m n) :=
    LinearMap.codRestrict _ (restrictGens p e h ρ) (restrictGens_mem_ker m n hm hn)
  have hinj : Function.Injective toKer := fun δ δ' hδδ' =>
    restrictGens_injective (congrArg Subtype.val hδδ')
  have hsurj : Function.Surjective toKer := by
    rintro ⟨w, hw⟩
    obtain ⟨δ, hδ⟩ := restrictGens_surjective_ker m n hm hn w hw
    exact ⟨δ, Subtype.ext hδ⟩
  exact ⟨LinearEquiv.ofBijective toKer ⟨hinj, hsurj⟩⟩

end SurfaceProfinite
