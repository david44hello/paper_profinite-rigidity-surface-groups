-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceProfinite.Defs
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.HNNExtension

/-!
# Finite presentation of the one-loop model

In the free product of the vertex group with an infinite cyclic group, take
one conjugacy relation for each generator of the edge group. After quotienting,
the two maps out of the edge group agree on its generators and hence everywhere.
-/

public section
namespace SurfaceProfinite

open Monoid Monoid.Coprod Multiplicative Subgroup

/-- A finitely presented vertex group and a finitely generated edge group
suffice for the HNN extension to be finitely presented. -/
theorem sec7_finitelyPresented_HNN_proved (V : Type) [Group V]
    [Group.IsFinitelyPresented V] (A B : Subgroup V) [Group.FG A] (φ : A ≃* B) :
    Group.IsFinitelyPresented (HNNExtension V A B φ) := by
  let P := V ∗ Multiplicative ℤ
  let t : P := inr (ofAdd (1 : ℤ))
  let j : V →* P := inl
  let u : A →* P := (MulAut.conj t).toMonoidHom.comp (j.comp A.subtype)
  let v : A →* P := (j.comp B.subtype).comp φ.toMonoidHom
  let rel (a : A) := u a / v a
  let π : P →* HNNExtension V A B φ := (HNNExtension.con V A B φ).mk'
  apply Group.IsFinitelyPresented.of_surjective π Con.mk'_surjective
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG A)
  refine ⟨rel '' S, hfin.image _, le_antisymm ?_ ?_⟩
  · apply normalClosure_le_normal
    rintro _ ⟨a, _, rfl⟩
    apply MonoidHom.mem_ker.mpr
    unfold rel
    rw [map_div, div_eq_one]
    change π (t * j a * t⁻¹) = π (j (φ a))
    rw [map_mul, map_mul, map_inv]
    exact (HNNExtension.equiv_eq_conj (φ := φ) a).symm
  · let N := normalClosure (rel '' S)
    let q := QuotientGroup.mk' N
    have heq : q.comp u = q.comp v := by
      apply MonoidHom.eq_of_eqOn_dense hS
      intro a ha
      exact QuotientGroup.eq_iff_div_mem.mpr (subset_normalClosure ⟨a, ha, rfl⟩)
    have hc : HNNExtension.con V A B φ ≤ Con.ker q := by
      apply Con.conGen_le.mpr
      rintro _ _ ⟨a, rfl, rfl⟩
      have h : q (t * j a * t⁻¹) = q (j (φ a)) := DFunLike.congr_fun heq a
      rw [map_mul, map_inv] at h
      exact (Con.ker_rel q).mpr ((mul_inv_eq_iff_eq_mul.mp h).trans (map_mul q _ _).symm)
    intro w hw
    have hw' : π w = π 1 := (MonoidHom.mem_ker.mp hw).trans (map_one π).symm
    have hq : q w = q 1 := (Con.ker_rel q).mp (hc ((Con.eq _).mp hw'))
    exact (QuotientGroup.eq_one_iff _).mp (hq.trans (map_one q))

end SurfaceProfinite
