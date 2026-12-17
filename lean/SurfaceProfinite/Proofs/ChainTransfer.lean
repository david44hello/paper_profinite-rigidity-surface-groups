-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceProfinite.Proofs.Chain
import Mathlib.GroupTheory.Nilpotent

/-!
# Matching finite p-group quotients at all levels of the chain

The chain commutes with taking images under surjections. On restarting at
level i, the j-th term is the old (i+j)-th term. Every finite p-group
quotient of that level therefore factors through its image in an ambient
finite p-group quotient. Transfer needs no isomorphism of completions.
-/

public section
namespace SurfaceProfinite
open Subgroup
open scoped commutatorElement

private theorem step_map (p : ℕ) {G Q : Type} [Group G] [Group Q] (f : G →* Q)
    {i j : ℕ} (h : (pChain p G i).map f = pChain p Q j) :
    (pChain p G (i + 1)).map f = pChain p Q (j + 1) := by
  rw [pChain, MonoidHom.map_closure, pChain]
  congr 1
  apply Set.ext
  intro a
  constructor
  · rintro ⟨_, (⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, rfl⟩), rfl⟩
    · exact Or.inl ⟨f x, h ▸ (mem_map.mpr ⟨x, hx, rfl⟩ : f x ∈ (pChain p G i).map f),
        (map_pow f _ _).symm⟩
    · exact Or.inr ⟨f x, h ▸ (mem_map.mpr ⟨x, hx, rfl⟩ : f x ∈ (pChain p G i).map f),
        f y, h ▸ (mem_map.mpr ⟨y, hy, rfl⟩ : f y ∈ (pChain p G i).map f),
        (map_commutatorElement f x y).symm⟩
  · rw [← h]
    rintro (⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, rfl⟩)
    · obtain ⟨g, hg, rfl⟩ := mem_map.mp hx
      exact ⟨g ^ p, Or.inl ⟨g, hg, rfl⟩, map_pow f _ _⟩
    · obtain ⟨g, hg, rfl⟩ := mem_map.mp hx
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hy
      exact ⟨⁅g, w⁆, Or.inr ⟨g, hg, w, hw, rfl⟩, map_commutatorElement f _ _⟩

theorem pChain_map_surjective (p : ℕ) {G Q : Type} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) (i : ℕ) :
    (pChain p G i).map f = pChain p Q i := by
  induction i with
  | zero => rw [pChain, pChain, Subgroup.map_top, MonoidHom.range_eq_top.mpr hf]
  | succ i ih => exact step_map p f ih

theorem pChain_restart (p : ℕ) (G : Type) [Group G] (i j : ℕ) :
    (pChain p (pChain p G i) j).map (pChain p G i).subtype = pChain p G (i + j) := by
  induction j with
  | zero => rw [pChain, Subgroup.map_top, range_subtype, Nat.add_zero]
  | succ j ih => exact step_map p _ ih

private theorem transfer_one_way (p : ℕ) (hp : p.Prime) {G H : Type}
    [Group G] [Group H] [Group.FG G] (h : SameFinitePQuotients p G H) (i : ℕ)
    {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup p Q)
    (f : pChain p G i →* Q) (hf : Function.Surjective f) : IsQuotient (pChain p H i) Q := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, hj⟩ := pChain_terminates hQ
  let N := pChain p G (i + j)
  have : N.Characteristic := sec2_pChain_characteristic_proved _ _ _
  obtain ⟨k, hk⟩ := sec2_pChain_index_proved p hp G inferInstance (i+j)
  have : N.FiniteIndex := ⟨hk.trans_ne (pow_ne_zero _ hp.ne_zero)⟩
  let q := QuotientGroup.mk' N
  have hpN : IsPGroup p (G ⧸ N) := IsPGroup.of_card hk
  obtain ⟨θ, hθ⟩ := (h _ hpN).mp ⟨q, QuotientGroup.mk'_surjective N⟩
  let r := q.comp (pChain p G i).subtype
  have hr : r.rangeRestrict.ker ≤ f.ker := by
    intro c hc
    have hc' : c.val ∈ N :=
      (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val (MonoidHom.mem_ker.mp hc))
    unfold N at hc'
    rw [← pChain_restart] at hc'
    obtain ⟨b, hb, hbc⟩ := mem_map.mp hc'
    have he : b = c := Subtype.ext hbc
    have hfb : f b ∈ pChain p Q j := pChain_functorial p f j hb
    rw [he, hj] at hfb
    exact hfb
  let ψ := r.rangeRestrict.liftOfSurjective r.rangeRestrict_surjective ⟨f, hr⟩
  have hψ : Function.Surjective ψ := by
    intro x
    obtain ⟨b, rfl⟩ := hf x
    exact ⟨r.rangeRestrict b, MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨f, hr⟩ b⟩
  have hrange : r.range = pChain p (G ⧸ N) i := by
    rw [show r = q.comp (pChain p G i).subtype from rfl, MonoidHom.range_comp, range_subtype]
    exact pChain_map_surjective p q (QuotientGroup.mk'_surjective _) i
  let u := θ.comp (pChain p H i).subtype
  have hu : u.range = r.range := by
    rw [show u = θ.comp (pChain p H i).subtype from rfl, MonoidHom.range_comp, range_subtype,
      hrange, pChain_map_surjective p θ hθ]
  let v := MulEquiv.subgroupCongr hu
  exact ⟨ψ.comp (v.toMonoidHom.comp u.rangeRestrict),
    hψ.comp (v.surjective.comp u.rangeRestrict_surjective)⟩

theorem sec2_pChain_sameFinitePQuotients_proved (p : ℕ) (hp : p.Prime)
    (G H : Type) [Group G] [Group H] [Group.FG G] [Group.FG H]
    (h : SameFinitePQuotients p G H) (i : ℕ) :
    SameFinitePQuotients p (pChain p G i) (pChain p H i) := by
  intro Q _ _ hQ
  constructor
  · rintro ⟨f, hf⟩
    exact transfer_one_way p hp h i hQ f hf
  · rintro ⟨f, hf⟩
    exact transfer_one_way p hp (fun R _ _ hR => (h R hR).symm) i hQ f hf

end SurfaceProfinite
