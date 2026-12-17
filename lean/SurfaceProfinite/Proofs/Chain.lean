-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceProfinite.Defs
public import Mathlib.GroupTheory.FiniteAbelian.Basic
import SurfaceProfinite.Proofs.LowGenus
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# The iterated power and commutator chain

Every homomorphism preserves levels of the chain. Each successive quotient
is an elementary abelian group and, for a finitely generated ambient group,
is finite. The chain terminates in every finite p-group, so residual
separation detects every nonidentity element at a finite stage.
-/

public section
namespace SurfaceProfinite
open Subgroup
open scoped commutatorElement

private theorem chain_power {p : ℕ} {G : Type} [Group G] {i : ℕ}
    {x : G} (hx : x ∈ pChain p G i) : x ^ p ∈ pChain p G (i + 1) := by
  rw [pChain]
  exact subset_closure (Or.inl ⟨x, hx, rfl⟩)

private theorem chain_comm {p : ℕ} {G : Type} [Group G] {i : ℕ}
    {x y : G} (hx : x ∈ pChain p G i) (hy : y ∈ pChain p G i) :
    ⁅x, y⁆ ∈ pChain p G (i + 1) := by
  rw [pChain]
  exact subset_closure (Or.inr ⟨x, hx, y, hy, rfl⟩)

private theorem chain_le (p : ℕ) (G : Type) [Group G] (i : ℕ) :
    pChain p G (i + 1) ≤ pChain p G i := by
  rw [pChain]
  refine (closure_le _).mpr ?_
  rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, rfl⟩)
  · exact pow_mem hx _
  · exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)

theorem pChain_functorial (p : ℕ) {G Q : Type} [Group G] [Group Q] (f : G →* Q) (i : ℕ) :
    pChain p G i ≤ (pChain p Q i).comap f := by
  induction i with
  | zero => simp [pChain]
  | succ i ih =>
    rw [pChain]
    refine (closure_le _).mpr ?_
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, rfl⟩)
    · change f (x ^ p) ∈ pChain p Q (i + 1)
      rw [map_pow]
      exact chain_power (ih hx)
    · change f ⁅x, y⁆ ∈ pChain p Q (i + 1)
      rw [map_commutatorElement]
      exact chain_comm (ih hx) (ih hy)

theorem sec2_pChain_characteristic_proved (p : ℕ) (G : Type) [Group G] (i : ℕ) :
    (pChain p G i).Characteristic :=
  characteristic_iff_le_comap.mpr fun φ => pChain_functorial p φ.toMonoidHom i

private theorem step_index (p : ℕ) (hp : p.Prime) (G : Type) [Group G] (i : ℕ)
    [Group.FG (pChain p G i)] :
    ∃ k : ℕ, ((pChain p G (i + 1)).subgroupOf (pChain p G i)).index = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  have := sec2_pChain_characteristic_proved p G (i + 1)
  let H := pChain p G i
  let K := (pChain p G (i + 1)).subgroupOf H
  have hpow (a : H ⧸ K) : a ^ p = 1 := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K a
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (chain_power x.property)
  have hc (a b : H ⧸ K) : a * b = b * a := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K b
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (chain_comm x.property y.property)
  let : CommGroup (H ⧸ K) := { (inferInstance : Group (H ⧸ K)) with mul_comm := hc }
  have : Finite (H ⧸ K) := CommGroup.finite_of_fg_isMulTorsion _
    (fun a => isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos, hpow a⟩)
  have hP : IsPGroup p (H ⧸ K) := fun a => ⟨1, by rw [pow_one, hpow]⟩
  exact IsPGroup.iff_card.mp hP

theorem sec2_pChain_index_proved (p : ℕ) (hp : p.Prime) (G : Type) [Group G] (hG : Group.FG G)
    (i : ℕ) : ∃ k : ℕ, (pChain p G i).index = p ^ k := by
  induction i with
  | zero => exact ⟨0, by simp [pChain]⟩
  | succ i ih =>
    obtain ⟨k, hk⟩ := ih
    have : (pChain p G i).FiniteIndex := ⟨by rw [hk]; exact pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨l, hl⟩ := step_index p hp G i
    refine ⟨l + k, ?_⟩
    rw [← map_subgroupOf_eq_of_le (chain_le p G i), index_map_subtype, hl, hk, pow_add]

/-- A maximal subgroup of a nontrivial finite p-group has index p and
contains all p-th powers and all commutators. -/
private theorem chain_lt {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [Finite Q]
    (hpQ : IsPGroup p Q) (i : ℕ) (hi : pChain p Q i ≠ ⊥) :
    pChain p Q (i + 1) < pChain p Q i := by
  let H := pChain p Q i
  have : Nontrivial H := (nontrivial_iff_ne_bot H).mpr hi
  have hpH := hpQ.to_subgroup H
  have : Group.IsNilpotent H := hpH.isNilpotent
  obtain ⟨M, hm, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup H)).resolve_left bot_ne_top
  have : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hm
  have hcard : Nat.card (H ⧸ M) = p := hpH.isCoatom_iff_index_eq_prime.mp hm
  have : IsCyclic (H ⧸ M) := isCyclic_of_prime_card hcard
  let : CommGroup (H ⧸ M) := IsCyclic.commGroup
  let q := QuotientGroup.mk' M
  have hs : pChain p Q (i + 1) ≤ M.map H.subtype := by
    rw [pChain]
    refine (closure_le _).mpr ?_
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, rfl⟩)
    · let a : H := ⟨x, hx⟩
      refine ⟨a ^ p, (QuotientGroup.eq_one_iff _).mp ?_, rfl⟩
      change q (a ^ p) = 1
      rw [map_pow, ← hcard]
      exact pow_card_eq_one'
    · let a : H := ⟨x, hx⟩
      let b : H := ⟨y, hy⟩
      refine ⟨⁅a, b⁆, (QuotientGroup.eq_one_iff _).mp ?_, rfl⟩
      change q ⁅a, b⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  refine lt_of_le_of_ne (chain_le p Q i) fun he => hm.1 ?_
  apply map_subtype_inj.mp
  rw [Subgroup.map_top, Subgroup.range_subtype]
  exact le_antisymm (map_subtype_le _) (he.ge.trans hs)

theorem pChain_terminates {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [Finite Q]
    (hpQ : IsPGroup p Q) : ∃ i, pChain p Q i = ⊥ := by
  classical
  have h : ∃ n : ℕ, ∃ i, Nat.card (pChain p Q i) = n := ⟨_, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec h
  refine ⟨i, by_contra fun hne => ?_⟩
  have hlt := card_lt_of_lt (chain_lt hpQ i hne)
  rw [hi] at hlt
  exact Nat.find_min h hlt ⟨i + 1, rfl⟩

theorem sec2_pChain_iInf_proved (p : ℕ) (hp : p.Prime) (G : Type) [Group G]
    (hres : ResiduallyP p G) : ⨅ i, pChain p G i = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  apply (eq_bot_iff_forall _).mpr
  intro x hx
  by_contra hne
  obtain ⟨Q, _, _, hQ, f, hf⟩ := hres x hne
  obtain ⟨i, hi⟩ := pChain_terminates hQ
  have hm : f x ∈ pChain p Q i := pChain_functorial p f i (mem_iInf.mp hx i)
  rw [hi] at hm
  exact hf hm

/-- If an element maps to a finite-order class in the abelianization of
the current stage, then its class is a p-th power. Indeed, taking p-th
powers is injective on the finite cyclic group generated by that class.
Thus the element belongs to the next stage. -/
theorem pChain_torsion_step {p : ℕ} {G : Type} [Group G] {i : ℕ}
    (hab : ∀ x : Abelianization (pChain p G i), x ^ p = 1 → x = 1)
    (a : pChain p G i) (ha : IsOfFinOrder (Abelianization.of a)) :
    a.val ∈ pChain p G (i + 1) := by
  let H := pChain p G i
  let x : Abelianization H := Abelianization.of a
  have : Finite (zpowers x) :=
    Nat.finite_of_card_ne_zero ((Nat.card_zpowers x).trans_ne ha.orderOf_pos.ne')
  have hinj : Function.Injective (fun y : zpowers x => y ^ p) := by
    intro u v huv
    have h : u.val ^ p = v.val ^ p := congrArg Subtype.val huv
    apply Subtype.ext
    apply div_eq_one.mp
    exact hab _ (by rw [div_pow, h, div_self'])
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hinj ⟨x, mem_zpowers x⟩
  have hsurj : Function.Surjective (Abelianization.of : H →* _) :=
    QuotientGroup.mk'_surjective (_root_.commutator H)
  obtain ⟨b, hb⟩ := hsurj y.val
  have he : (Abelianization.of b) ^ p = Abelianization.of a := by
    rw [hb]
    exact congrArg Subtype.val hy
  have hcomm : _root_.commutator H ≤ (pChain p G (i + 1)).subgroupOf H :=
    commutator_le.mpr fun u _ v _ => chain_comm u.property v.property
  have hk : a * (b ^ p)⁻¹ ∈ _root_.commutator H := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, map_pow, he, mul_inv_cancel]
  exact ((pChain p G (i + 1)).mul_mem_cancel_right (inv_mem (chain_power b.property))).mp
    (hcomm hk)

/-- A nontrivial subgroup meets a last stage of a separating chain in the
sense that the whole subgroup lies in that stage but not its successor. -/
private theorem last_stage {p : ℕ} {G : Type} [Group G] (H : Subgroup G) (hne : H ≠ ⊥)
    (hsep : ⨅ i, pChain p G i = ⊥) : ∃ i, H ≤ pChain p G i ∧ ¬ H ≤ pChain p G (i + 1) := by
  classical
  have hex : ∃ i, ¬ H ≤ pChain p G i := by
    by_contra! h
    exact hne (le_bot_iff.mp (hsep ▸ (le_iInf h : H ≤ ⨅ i, pChain p G i)))
  have hmin := Nat.find_spec hex
  have hprev : ∀ m < Nat.find hex, H ≤ pChain p G m := fun m hm => not_not.mp (Nat.find_min hex hm)
  cases he : Nat.find hex with
  | zero => rw [he, pChain] at hmin; exact (hmin le_top).elim
  | succ i =>
    rw [he] at hmin hprev
    exact ⟨i, hprev i (Nat.lt_succ_self i), hmin⟩

theorem torsionFree_of_locallyIndicable {G : Type} [Group G] (hl : IsLocallyIndicable G) :
    IsMulTorsionFree G := by
  apply IsMulTorsionFree.of_not_isOfFinOrder
  intro a ha hfin
  have hfg : (zpowers a).FG :=
    (zpowers a).fg_iff.mpr ⟨{a}, (zpowers_eq_closure a).symm, Set.finite_singleton _⟩
  obtain ⟨f, hf⟩ := hl (zpowers a) (mt zpowers_eq_bot.mp ha) hfg
  have : Finite (zpowers a) :=
    Nat.finite_of_card_ne_zero ((Nat.card_zpowers a).trans_ne hfin.orderOf_pos.ne')
  exact (Finite.of_surjective f hf).false

/-- Separation and the absence of p-torsion in the abelianizations suffice.
Finite generation is only used on the subgroup mapping onto the integers. -/
theorem sec2_locallyIndicable_proved (p : ℕ) (hp : p.Prime) (G : Type) [Group G] (_hG : Group.FG G)
    (hres : ResiduallyP p G)
    (hab : ∀ (i : ℕ) (x : Abelianization (pChain p G i)), x ^ p = 1 → x = 1) :
    IsLocallyIndicable G ∧ IsMulTorsionFree G := by
  suffices hl : IsLocallyIndicable G from ⟨hl, torsionFree_of_locallyIndicable hl⟩
  intro H hne hfg
  obtain ⟨i, hi, hnext⟩ := last_stage H hne (sec2_pChain_iInf_proved p hp G hres)
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hfg
  have hs : Function.Surjective (Abelianization.of : H →* _) :=
    QuotientGroup.mk'_surjective (_root_.commutator H)
  have : Group.FG (Abelianization H) := Group.fg_of_surjective hs
  have : Infinite (Abelianization H) := by
    refine ⟨fun hf => hnext ?_⟩
    intro x hx
    let f := Abelianization.of.comp (Subgroup.inclusion hi)
    have hfin := isOfFinOrder_of_finite (Abelianization.of (⟨x, hx⟩ : H))
    exact pChain_torsion_step (hab i) ⟨x, hi hx⟩ ((Abelianization.lift f).isOfFinOrder hfin)
  obtain ⟨f, hf⟩ := AbelianRank.integer_quotient (Abelianization H)
  exact ⟨f.comp Abelianization.of, hf.comp hs⟩

end SurfaceProfinite
