-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceProfinite.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Polynomial.Div
-- Private (proof-only) on purpose: a public import would put `ZMod.instField` into the statement
-- types (and into every importer), breaking exact equality with `Paper/Statements.lean` and
-- `comparator/Challenge.lean`, whose instance path is `ZMod.commRing`.
import Mathlib.Algebra.Field.ZMod

/-!
# The module `M_e = 𝔽_p[u]/((u - 1)^{p^e})` of §6: proofs

* `sec6_finrank_Me_proved`: `dim M_e = p^e`.
* `sec62_orderOf_u_proved`: `u` has order `p^e`.
* `sec62_span_finrank_proved`: the span of `u^{jk} w` (`w` a unit) has dimension `ord(u^k)`.
* `sec62_unbounded_proved`: for `k > 0`, `ord(u^k)` is unbounded in `e`.
* `sec61_relator_range_proved`: the relator map has image `(u - 1) M_e` when some exponent is prime
  to `p`.
* `sec61_codim_one_proved`: `(u - 1) M_e` has dimension `p^e - 1`.
* `sec61_kernel_finrank_proved`: the relator map has kernel of dimension `(2h - 1) p^e + 1`.
-/

@[expose] public section

namespace SurfaceProfinite

open Polynomial

namespace ModuleMeAux

variable (p e : ℕ) [Fact p.Prime]

/-- The defining polynomial `(X - 1)^(p^e)` is monic. -/
theorem me_poly_monic : ((X - 1 : (ZMod p)[X]) ^ (p ^ e)).Monic := by
  simpa using (monic_X_sub_C (1 : ZMod p)).pow (p ^ e)

/-- The defining polynomial `(X - 1)^(p^e)` has degree `p^e`. -/
theorem me_poly_natDegree : ((X - 1 : (ZMod p)[X]) ^ (p ^ e)).natDegree = p ^ e := by
  have h := (monic_X_sub_C (1 : ZMod p)).natDegree_pow (p ^ e)
  rw [natDegree_X_sub_C, map_one, mul_one] at h
  exact h

theorem me_poly_ne_zero : ((X - 1 : (ZMod p)[X]) ^ (p ^ e)) ≠ 0 :=
  (me_poly_monic p e).ne_zero

private theorem me_pb_dim : (AdjoinRoot.powerBasis (me_poly_ne_zero p e)).dim = p ^ e := by
  rw [AdjoinRoot.powerBasis_dim, me_poly_natDegree]

theorem me_finite : Module.Finite (ZMod p) (Me p e) :=
  (AdjoinRoot.powerBasis (me_poly_ne_zero p e)).finite

theorem me_finrank_eq : Module.finrank (ZMod p) (Me p e) = p ^ e := by
  rw [(AdjoinRoot.powerBasis (me_poly_ne_zero p e)).finrank, me_pb_dim]

/-- The powers `u^i`, `i < p^e`, are linearly independent. -/
theorem me_linearIndependent_pow :
    LinearIndependent (ZMod p) (fun i : Fin (p ^ e) => uMe p e ^ (i : ℕ)) := by
  have hli := (AdjoinRoot.powerBasis (me_poly_ne_zero p e)).basis.linearIndependent.comp
    (Fin.cast (me_pb_dim p e).symm)
    (Fin.cast_injective _)
  convert hli using 1
  funext i
  simp [PowerBasis.coe_basis]

theorem me_pow_injOn {s t : ℕ} (hs : s < p ^ e) (ht : t < p ^ e)
    (h : uMe p e ^ s = uMe p e ^ t) : s = t := by
  have := (me_linearIndependent_pow p e).injective (a₁ := ⟨s, hs⟩) (a₂ := ⟨t, ht⟩) h
  simpa using this

/-- `(u - 1)^(p^e) = 0`. -/
theorem me_sub_one_pow : (uMe p e - 1) ^ (p ^ e) = 0 := by
  have := AdjoinRoot.eval₂_root ((X - 1 : (ZMod p)[X]) ^ (p ^ e))
  rw [eval₂_pow, eval₂_sub, eval₂_X, eval₂_one] at this
  exact this

theorem me_isNilpotent_sub_one : IsNilpotent (uMe p e - 1) := ⟨p ^ e, me_sub_one_pow p e⟩

/-- `u^(p^e) = 1` (characteristic `p`). -/
theorem me_pow_card : uMe p e ^ (p ^ e) = 1 := by
  have h1 : (X - 1 : (ZMod p)[X]) ^ (p ^ e) = X ^ (p ^ e) - 1 := by
    rw [sub_pow_char_pow, one_pow]
  have h2 : AdjoinRoot.mk ((X - 1 : (ZMod p)[X]) ^ (p ^ e)) (X ^ (p ^ e) - 1) = 0 := by
    rw [← h1]
    exact AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h2
  exact h2

theorem me_pow_pos : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e

end ModuleMeAux

open ModuleMeAux

theorem sec6_finrank_Me_proved (p e : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (Me p e) = p ^ e :=
  me_finrank_eq p e

theorem sec62_orderOf_u_proved (p e : ℕ) [Fact p.Prime] : orderOf (uMe p e) = p ^ e := by
  rw [orderOf_eq_iff (me_pow_pos p e)]
  refine ⟨me_pow_card p e, fun m hm hm0 h => ?_⟩
  have : m = 0 := me_pow_injOn p e hm (me_pow_pos p e) (by rw [pow_zero]; exact h)
  omega

namespace ModuleMeAux

variable (p e : ℕ) [Fact p.Prime]

theorem me_pow_mod (s : ℕ) : uMe p e ^ (s % p ^ e) = uMe p e ^ s := by
  have := pow_mod_orderOf (uMe p e) s
  rwa [sec62_orderOf_u_proved] at this

end ModuleMeAux

theorem sec62_span_finrank_proved (p e : ℕ) [Fact p.Prime] (k : ℕ) (w : Me p e) (hw : IsUnit w) :
    Module.finrank (ZMod p)
        (Submodule.span (ZMod p) (Set.range fun j : ℕ => uMe p e ^ (j * k) * w)) =
      orderOf (uMe p e ^ k) := by
  have hpe := me_pow_pos p e
  have hfin : IsOfFinOrder (uMe p e ^ k) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ e, hpe, ?_⟩
    rw [← pow_mul, mul_comm, pow_mul, me_pow_card, one_pow]
  have hopos : 0 < orderOf (uMe p e ^ k) := hfin.orderOf_pos
  have hrange : (Set.range fun j : ℕ => uMe p e ^ (j * k) * w) =
      Set.range fun j : Fin (orderOf (uMe p e ^ k)) => uMe p e ^ ((j : ℕ) * k) * w := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨⟨j % orderOf (uMe p e ^ k), Nat.mod_lt _ hopos⟩, ?_⟩
      show uMe p e ^ ((j % orderOf (uMe p e ^ k)) * k) * w = uMe p e ^ (j * k) * w
      rw [pow_mul', pow_mul', pow_mod_orderOf]
    · rintro ⟨j, rfl⟩
      exact ⟨j, rfl⟩
  rw [hrange, finrank_span_eq_card, Fintype.card_fin]
  have hg_inj : Function.Injective (fun j : Fin (orderOf (uMe p e ^ k)) =>
      (⟨((j : ℕ) * k) % (p ^ e), Nat.mod_lt _ hpe⟩ : Fin (p ^ e))) := by
    intro a b hab
    simp only [Fin.mk.injEq] at hab
    have h1 : (uMe p e ^ k) ^ (a : ℕ) = (uMe p e ^ k) ^ (b : ℕ) := by
      rw [← pow_mul', ← pow_mul', ← me_pow_mod p e ((a : ℕ) * k), ← me_pow_mod p e ((b : ℕ) * k), hab]
    exact Fin.ext (pow_injOn_Iio_orderOf a.isLt b.isLt h1)
  have hli : LinearIndependent (ZMod p)
      (fun j : Fin (orderOf (uMe p e ^ k)) => uMe p e ^ ((j : ℕ) * k)) := by
    have := (me_linearIndependent_pow p e).comp _ hg_inj
    convert this using 1
    funext j
    simp only [Function.comp_apply]
    rw [me_pow_mod]
  have hker : LinearMap.ker (LinearMap.mulRight (ZMod p) w) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b hab
    rw [LinearMap.mulRight_apply, LinearMap.mulRight_apply] at hab
    exact hw.mul_left_injective hab
  convert hli.map' _ hker using 1
  funext j
  rw [Function.comp_apply, LinearMap.mulRight_apply]

theorem sec62_unbounded_proved (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0 < k) (B : ℕ) :
    ∃ e : ℕ, B < orderOf (uMe p e ^ k) := by
  have hp := (Fact.out : p.Prime)
  refine ⟨(B + 1) * k, ?_⟩
  rw [orderOf_pow' (x := uMe p ((B + 1) * k)) hk.ne', sec62_orderOf_u_proved]
  have hg : Nat.gcd (p ^ ((B + 1) * k)) k ≤ k := Nat.le_of_dvd hk (Nat.gcd_dvd_right _ _)
  have hgpos : 0 < Nat.gcd (p ^ ((B + 1) * k)) k := Nat.gcd_pos_of_pos_right _ hk
  have hlt : (B + 1) * k < p ^ ((B + 1) * k) := Nat.lt_pow_self hp.one_lt
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hgpos]
  calc (B + 1) * Nat.gcd (p ^ ((B + 1) * k)) k ≤ (B + 1) * k := Nat.mul_le_mul_left _ hg
    _ ≤ p ^ ((B + 1) * k) := hlt.le

namespace ModuleMeAux

theorem me_relatorMap_apply (p e h : ℕ) (m n : Fin h → ℕ)
    (v : (Fin h → Me p e) × (Fin h → Me p e)) :
    relatorMap p e h m n v =
      ∑ i : Fin h, ((1 - uMe p e ^ n i) * v.1 i + (uMe p e ^ m i - 1) * v.2 i) := by
  simp [relatorMap]

variable (p e : ℕ) [Fact p.Prime]

/-- If `p ∤ j` then `1 + u + ⋯ + u^(j-1)` is a unit of `M_e`. -/
theorem me_isUnit_geom_sum (j : ℕ) (hj : ¬ p ∣ j) :
    IsUnit (∑ l ∈ Finset.range j, uMe p e ^ l) := by
  have hdvd : (uMe p e - 1) ∣ (∑ l ∈ Finset.range j, uMe p e ^ l) - (j : Me p e) := by
    have := Polynomial.sub_dvd_eval_sub (uMe p e) 1
      (∑ l ∈ Finset.range j, (X : (Me p e)[X]) ^ l)
    simpa [Polynomial.eval_finsetSum] using this
  obtain ⟨q, hq⟩ := hdvd
  have hnil : IsNilpotent ((∑ l ∈ Finset.range j, uMe p e ^ l) - (j : Me p e)) := by
    rw [hq]
    exact (Commute.all _ _).isNilpotent_mul_right (me_isNilpotent_sub_one p e)
  have hunit : IsUnit (j : Me p e) := by
    have h0 : (j : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    have := (Ne.isUnit h0).map (algebraMap (ZMod p) (Me p e))
    simpa using this
  have := hnil.isUnit_add_left_of_commute hunit (Commute.all _ _)
  simpa using this

omit [Fact p.Prime] in
theorem me_relator_range_le (h : ℕ) (m n : Fin h → ℕ) :
    LinearMap.range (relatorMap p e h m n) ≤
      LinearMap.range (LinearMap.mulLeft (ZMod p) (uMe p e - 1)) := by
  rintro _ ⟨v, rfl⟩
  refine ⟨∑ i : Fin h, (-(∑ l ∈ Finset.range (n i), uMe p e ^ l) * v.1 i +
      (∑ l ∈ Finset.range (m i), uMe p e ^ l) * v.2 i), ?_⟩
  rw [LinearMap.mulLeft_apply, me_relatorMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn := mul_geom_sum (uMe p e) (n i)
  have hm := mul_geom_sum (uMe p e) (m i)
  linear_combination (-(v.1 i)) * hn + (v.2 i) * hm

theorem me_relator_range_ge (h : ℕ) (m n : Fin h → ℕ)
    (hcop : ∃ i : Fin h, ¬ p ∣ m i ∨ ¬ p ∣ n i) :
    LinearMap.range (LinearMap.mulLeft (ZMod p) (uMe p e - 1)) ≤
      LinearMap.range (relatorMap p e h m n) := by
  classical
  rintro _ ⟨z, rfl⟩
  obtain ⟨i0, hi0⟩ := hcop
  rcases hi0 with hm0 | hn0
  · obtain ⟨c, hc⟩ := (me_isUnit_geom_sum p e (m i0) hm0).exists_right_inv
    refine ⟨(0, Pi.single i0 (c * z)), ?_⟩
    rw [me_relatorMap_apply, LinearMap.mulLeft_apply]
    simp [Pi.single_apply]
    have hm := mul_geom_sum (uMe p e) (m i0)
    linear_combination (-(c * z)) * hm + ((uMe p e - 1) * z) * hc
  · obtain ⟨c, hc⟩ := (me_isUnit_geom_sum p e (n i0) hn0).exists_right_inv
    refine ⟨(Pi.single i0 (-(c * z)), 0), ?_⟩
    rw [me_relatorMap_apply, LinearMap.mulLeft_apply]
    simp [Pi.single_apply]
    have hn := mul_geom_sum (uMe p e) (n i0)
    linear_combination (-(c * z)) * hn + ((uMe p e - 1) * z) * hc

/-- The augmentation `M_e → 𝔽_p`, `u ↦ 1`. -/
noncomputable def me_aug : Me p e →ₐ[ZMod p] ZMod p :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId (ZMod p) (ZMod p)) 1
    (by simp [zero_pow (pow_ne_zero e (Fact.out : p.Prime).ne_zero)])

theorem me_range_mulLeft_eq_ker_aug :
    LinearMap.range (LinearMap.mulLeft (ZMod p) (uMe p e - 1)) =
      LinearMap.ker (me_aug p e).toLinearMap := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    simp [me_aug]
  · intro hx
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    have hroot : g.IsRoot 1 := by simpa [me_aug] using hx
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    refine ⟨AdjoinRoot.mk _ q, ?_⟩
    rw [hq, LinearMap.mulLeft_apply, map_mul]
    simp [AdjoinRoot.mk_X]

end ModuleMeAux

theorem sec61_relator_range_proved (p e h : ℕ) [Fact p.Prime] (m n : Fin h → ℕ)
    (hcop : ∃ i : Fin h, ¬ p ∣ m i ∨ ¬ p ∣ n i) :
    LinearMap.range (relatorMap p e h m n) =
      LinearMap.range (LinearMap.mulLeft (ZMod p) (uMe p e - 1)) :=
  le_antisymm (me_relator_range_le p e h m n) (me_relator_range_ge p e h m n hcop)

theorem sec61_codim_one_proved (p e : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (LinearMap.range (LinearMap.mulLeft (ZMod p) (uMe p e - 1))) =
      p ^ e - 1 := by
  have := ModuleMeAux.me_finite p e
  rw [me_range_mulLeft_eq_ker_aug]
  have hsurj : Function.Surjective (me_aug p e).toLinearMap := fun c =>
    ⟨algebraMap (ZMod p) (Me p e) c, by
      rw [AlgHom.toLinearMap_apply, AlgHom.commutes]
      rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (me_aug p e).toLinearMap
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, me_finrank_eq] at hrn
  omega

theorem sec61_kernel_finrank_proved (p e h : ℕ) [Fact p.Prime] (m n : Fin h → ℕ)
    (hcop : ∃ i : Fin h, ¬ p ∣ m i ∨ ¬ p ∣ n i) :
    Module.finrank (ZMod p) (LinearMap.ker (relatorMap p e h m n)) =
      (2 * h - 1) * p ^ e + 1 := by
  have := ModuleMeAux.me_finite p e
  have hrn := LinearMap.finrank_range_add_finrank_ker (relatorMap p e h m n)
  rw [sec61_relator_range_proved p e h m n hcop, sec61_codim_one_proved, Module.finrank_prod,
    Module.finrank_pi_fintype] at hrn
  simp only [me_finrank_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hrn
  obtain ⟨i0, -⟩ := hcop
  have hh : 0 < h := i0.pos
  have hpe := me_pow_pos p e
  generalize Module.finrank (ZMod p) (LinearMap.ker (relatorMap p e h m n)) = K at hrn ⊢
  generalize p ^ e = P at hrn hpe ⊢
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, P = N + 1 := ⟨P - 1, by omega⟩
  have h2 : 2 * (h' + 1) - 1 = 2 * h' + 1 := by omega
  rw [h2]
  simp only [Nat.add_sub_cancel] at hrn
  nlinarith

end SurfaceProfinite
