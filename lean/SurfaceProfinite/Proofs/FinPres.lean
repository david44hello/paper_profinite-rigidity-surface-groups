-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceProfinite.Defs
public import Mathlib.GroupTheory.FinitelyPresentedGroup

/-!
# Finite presentation ascends through finite index

Choose a finite generating set of the ambient group and a free group on it.
Schreier's lemma makes the preimage of the subgroup finitely generated.
The kernel there is finitely normally generated because the subgroup is
finitely presented. The same relators normally generate the ambient kernel.
-/

public section
namespace SurfaceProfinite

open Subgroup

/-- Lift the generators of a finite presentation through an epimorphism.
The lifted relators, together with one comparison word for each generator of
the source, normally generate the kernel. -/
private theorem kernel_of_presentation {A B : Type} [Group A] [Group B]
    [Group.FG A] [Group.IsFinitelyPresented B] (f : A →* B) (hf : Function.Surjective f) :
    f.ker.IsFinitelyNormallyGenerated := by
  obtain ⟨n, π, hπ, R, hR, hrel⟩ := Group.IsFinitelyPresented.out (G := B)
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG A)
  choose v hv using fun i : Fin n => hf (π (FreeGroup.of i))
  let g := FreeGroup.lift v
  have hfg : f.comp g = π :=
    FreeGroup.ext_hom _ _ fun i => by rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, hv]
  have hg (w) : f (g w) = π w := DFunLike.congr_fun hfg w
  choose w hw using fun a : A => hπ (f a)
  let D (a : A) := a / g (w a)
  let T := (g '' R) ∪ (D '' S)
  refine ⟨T, (hR.image g).union (hSfin.image D), le_antisymm ?_ ?_⟩
  · apply normalClosure_le_normal
    rintro _ (⟨r, hr, rfl⟩ | ⟨a, _, rfl⟩)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, hg]
      exact MonoidHom.mem_ker.mp (hrel ▸ (subset_normalClosure hr) : r ∈ π.ker)
    · exact MonoidHom.mem_ker.mpr (by rw [show D a = a / g (w a) from rfl, map_div, hg, hw,
        div_eq_mul_inv, mul_inv_cancel])
  · let q := QuotientGroup.mk' (normalClosure T)
    have hker : π.ker ≤ (q.comp g).ker := by
      rw [← hrel]
      refine normalClosure_le_normal (fun r hr => MonoidHom.mem_ker.mpr ?_)
      exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Or.inl ⟨r, hr, rfl⟩))
    let ψ := π.liftOfSurjective hπ ⟨q.comp g, hker⟩
    have hψ (z) : ψ (π z) = q (g z) :=
      MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨q.comp g, hker⟩ z
    have he : q = ψ.comp f := by
      apply MonoidHom.eq_of_eqOn_dense hS
      intro a ha
      rw [MonoidHom.comp_apply, ← hw a, hψ]
      exact QuotientGroup.eq_iff_div_mem.mpr (subset_normalClosure (Or.inr ⟨a, ha, rfl⟩))
    intro a ha
    apply (QuotientGroup.eq_one_iff _).mp
    change q a = 1
    rw [he, MonoidHom.comp_apply, MonoidHom.mem_ker.mp ha, map_one]

private theorem generators_of_finiteIndex {Γ : Type} [Group Γ] (N : Subgroup Γ)
    [N.FiniteIndex] [Group.FG N] : Group.FG Γ := by
  classical
  obtain ⟨S, hS, hfin⟩ := N.fg_iff.mp ((Group.fg_iff_subgroup_fg N).mp inferInstance)
  let r : Γ ⧸ N → Γ := Quotient.out
  let T := S ∪ Set.range r
  refine Group.fg_iff.mpr ⟨T, (eq_top_iff' _).mpr ?_, hfin.union (Set.finite_range r)⟩
  intro x
  let z : Γ ⧸ N := x
  have hN : N ≤ closure T := hS.ge.trans (closure_mono Set.subset_union_left)
  have hx : (r z)⁻¹ * x ∈ N := QuotientGroup.eq.mp (QuotientGroup.out_eq' z)
  have hr : r z ∈ closure T := subset_closure (Or.inr ⟨z, rfl⟩)
  simpa using (closure T).mul_mem hr (hN hx)

/-- The argument works even when the subgroup is not normal. -/
theorem finitePresentation_ascent (Γ : Type) [Group Γ] (N : Subgroup Γ)
    [N.FiniteIndex] [Group.IsFinitelyPresented N] : Group.IsFinitelyPresented Γ := by
  obtain ⟨n, π, hπ, _⟩ := Group.IsFinitelyPresented.out (G := N)
  have : Group.FG N := Group.fg_of_surjective hπ
  have : Group.FG Γ := generators_of_finiteIndex N
  obtain ⟨ι, _, f, hf⟩ :=
    Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp (inferInstance : Group.FG Γ)
  apply Group.IsFinitelyPresented.of_surjective f hf
  let H := N.comap f
  let g := f.subgroupComap N
  have hs : Function.Surjective g := f.subgroupComap_surjective N hf
  obtain ⟨R, hR, hk⟩ := kernel_of_presentation g hs
  refine ⟨H.subtype '' R, hR.image _, le_antisymm ?_ ?_⟩
  · apply normalClosure_le_normal
    rintro _ ⟨r, hr, rfl⟩
    have h : r ∈ g.ker := hk ▸ subset_normalClosure hr
    exact MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp h))
  · intro a ha
    have h : f a = 1 := MonoidHom.mem_ker.mp ha
    let b : H := ⟨a, show f a ∈ N by rw [h]; exact N.one_mem⟩
    have hb : b ∈ g.ker := MonoidHom.mem_ker.mpr (Subtype.ext h)
    rw [← hk] at hb
    exact comap_normalClosure_image_ge R H.subtype hb

/-- The normal finite-index ascent used for the finite model and double cover. -/
theorem sec7_finitelyPresented_of_finiteIndex_proved (Γ : Type) [Group Γ] (N : Subgroup Γ) [N.Normal]
    [N.FiniteIndex] [Group.IsFinitelyPresented N] : Group.IsFinitelyPresented Γ :=
  finitePresentation_ascent Γ N

end SurfaceProfinite
