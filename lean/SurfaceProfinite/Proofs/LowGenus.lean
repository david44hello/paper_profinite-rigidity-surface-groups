-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceProfinite.Defs
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Recognition of the four surface groups of nonnegative Euler characteristic

The finite targets are recovered by a joint quotient. The torus is identified
by the size of its largest quotient of each bounded exponent. For the Klein
bottle we use cyclic and dihedral quotients to obtain an infinite height kernel,
then joint quotients to identify that kernel and the conjugation action on it.
The arguments work for finite solvable quotients as well as all finite quotients.
-/

public section

/-!
Finite abelian quotients of a lattice. Reduction modulo a sufficiently large
multiple of the torsion order reads both the rank and that order from a single
maximal quotient size.
-/

namespace SurfaceProfinite.AbelianRank

open Multiplicative

variable {I : Type} {T : Type} [CommGroup T]

private def reduce (I T : Type) [CommGroup T] (n : ℕ) :
    (I → Multiplicative ℤ) × T →* (I → Multiplicative (ZMod n)) × T :=
  MonoidHom.mk' (fun x => (fun i => ofAdd ((toAdd (x.1 i) : ℤ) : ZMod n), x.2))
    fun x y => by
      apply Prod.ext
      · funext i
        change ofAdd (((toAdd (x.1 i) + toAdd (y.1 i) : ℤ) : ZMod n)) = _
        rw [Int.cast_add]
        rfl
      · rfl

private theorem reduce_onto (n : ℕ) : Function.Surjective (reduce I T n) := by
  rintro ⟨v, t⟩
  choose w hw using fun i => ZMod.intCast_surjective (toAdd (v i))
  refine ⟨(fun i => ofAdd (w i), t), Prod.ext ?_ rfl⟩
  funext i
  exact congrArg ofAdd (hw i)

private theorem reduce_kernel {n : ℕ} (x : (I → Multiplicative ℤ) × T)
    (hx : reduce I T n x = 1) : ∃ y : (I → Multiplicative ℤ) × T, y ^ n = x := by
  have hdiv : ∀ i, (n : ℤ) ∣ toAdd (x.1 i) := fun i =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (congrArg (fun z => toAdd (z.1 i)) hx)
  choose w hw using hdiv
  refine ⟨(fun i => ofAdd (w i), 1), Prod.ext ?_ ?_⟩
  · funext i
    change ofAdd (w i) ^ n = x.1 i
    rw [← ofAdd_nsmul, nsmul_eq_mul, ← hw]
    rfl
  · change (1 : T) ^ n = _
    rw [one_pow]
    exact (congrArg Prod.snd hx).symm

private theorem reduced_exponent {n : ℕ} (hn : Nat.card T ∣ n)
    (x : (I → Multiplicative (ZMod n)) × T) : x ^ n = 1 := by
  apply Prod.ext
  · funext i
    change ofAdd (toAdd (x.1 i)) ^ n = ofAdd (0 : ZMod n)
    rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · change x.2 ^ n = 1
    obtain ⟨k, rfl⟩ := hn
    rw [pow_mul, pow_card_eq_one', one_pow]

private theorem reduced_size (I T : Type) [CommGroup T] [Finite I] (n : ℕ) :
    Nat.card ((I → Multiplicative (ZMod n)) × T) = n ^ Nat.card I * Nat.card T := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_congr (toAdd : Multiplicative (ZMod n) ≃ _),
    Nat.card_zmod]

theorem quotient_bound [Finite I] [Finite T] {n : ℕ} [NeZero n]
    {Q : Type} [Group Q] (f : (I → Multiplicative ℤ) × T →* Q)
    (hf : Function.Surjective f) (hQ : ∀ q : Q, q ^ n = 1) :
    Nat.card Q ≤ n ^ Nat.card I * Nat.card T := by
  have hk : (reduce I T n).ker ≤ f.ker := by
    intro x hx
    obtain ⟨y, rfl⟩ := reduce_kernel x (MonoidHom.mem_ker.mp hx)
    exact MonoidHom.mem_ker.mpr (by rw [map_pow, hQ])
  rw [← reduced_size]
  let g := (reduce I T n).liftOfSurjective (reduce_onto n) ⟨f, hk⟩
  apply Nat.card_le_card_of_surjective g
  intro q
  obtain ⟨x, rfl⟩ := hf q
  exact ⟨reduce I T n x, MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨f, hk⟩ x⟩

private theorem size_le {J S : Type} [CommGroup S]
    [Finite I] [Finite J] [Finite T] [Finite S]
    (h : ∀ (Q : Type) [CommGroup Q] [Finite Q],
      (∃ f : (I → Multiplicative ℤ) × T →* Q, Function.Surjective f) →
      ∃ f : (J → Multiplicative ℤ) × S →* Q, Function.Surjective f)
    {n : ℕ} [NeZero n] (hn : Nat.card T ∣ n) :
    n ^ Nat.card I * Nat.card T ≤ n ^ Nat.card J * Nat.card S := by
  obtain ⟨f, hf⟩ := h _ ⟨reduce I T n, reduce_onto n⟩
  rw [← reduced_size I T]
  exact quotient_bound f hf (reduced_exponent hn)

private theorem rank_le {n r s a b : ℕ} (ha : 0 < a) (hb : b < n)
    (hle : n ^ r * a ≤ n ^ s * b) : r ≤ s := by
  by_contra! h
  have hn : 0 < n := Nat.zero_lt_of_lt hb
  exact (lt_irrefl (n ^ s * b)) <| calc
    n ^ s * b < n ^ s * n := Nat.mul_lt_mul_of_pos_left hb (pow_pos hn _)
    _ = n ^ (s + 1) := (pow_succ _ _).symm
    _ ≤ n ^ r := Nat.pow_le_pow_right hn h
    _ ≤ n ^ r * a := Nat.le_mul_of_pos_right _ ha
    _ ≤ _ := hle

/-- An exponent larger than either torsion order and divisible by both
distinguishes unequal free ranks. Equality of ranks then allows cancellation. -/
theorem invariants {J S : Type} [CommGroup S] [Finite I] [Finite J] [Finite T] [Finite S]
    (h : ∀ (Q : Type) [CommGroup Q] [Finite Q],
      (∃ f : (I → Multiplicative ℤ) × T →* Q, Function.Surjective f) ↔
      (∃ f : (J → Multiplicative ℤ) × S →* Q, Function.Surjective f)) :
    Nat.card I = Nat.card J ∧ Nat.card T = Nat.card S := by
  let n := Nat.card T * Nat.card S * 2
  have ht : 0 < Nat.card T := Nat.card_pos
  have hs : 0 < Nat.card S := Nat.card_pos
  have htn : Nat.card T < n := by
    have := Nat.le_mul_of_pos_right (Nat.card T) hs
    unfold n
    omega
  have hsn : Nat.card S < n := by
    have := Nat.le_mul_of_pos_left (Nat.card S) ht
    unfold n
    omega
  have hn : 0 < n := ht.trans htn
  let : NeZero n := ⟨hn.ne'⟩
  have hf : n ^ Nat.card I * Nat.card T ≤ n ^ Nat.card J * Nat.card S :=
    size_le (fun Q _ _ => (h Q).mp) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hg : n ^ Nat.card J * Nat.card S ≤ n ^ Nat.card I * Nat.card T :=
    size_le (fun Q _ _ => (h Q).mpr) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hr := le_antisymm (rank_le ht hsn hf) (rank_le hs htn hg)
  have he := le_antisymm hf hg
  rw [hr] at he
  exact ⟨hr, Nat.eq_of_mul_eq_mul_left (pow_pos hn _) he⟩

theorem decompose (G : Type*) [CommGroup G] [Group.FG G] :
    ∃ (I T : Type) (_ : Fintype I) (_ : CommGroup T) (_ : Finite T),
      Nonempty (G ≃* (I → Multiplicative ℤ) × T) := by
  obtain ⟨ι, j, fι, fj, p, hp, e, he⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  exact ⟨j, (i : ι) → Multiplicative (ZMod (p i ^ e i)), fj, inferInstance,
    inferInstance, he⟩

theorem lattice {G : Type*} [CommGroup G] [Group.FG G] (J : Type) [Fintype J]
    (h : ∀ (Q : Type) [CommGroup Q] [Finite Q],
      (∃ f : G →* Q, Function.Surjective f) ↔
      (∃ f : (J → Multiplicative ℤ) →* Q, Function.Surjective f)) :
    Nonempty (G ≃* (J → Multiplicative ℤ)) := by
  obtain ⟨I, T, fI, cT, ft, ⟨e⟩⟩ := decompose G
  let u : (J → Multiplicative ℤ) × Unit ≃* (J → Multiplicative ℤ) := MulEquiv.prodUnique
  have hinv := invariants (I := I) (T := T) (J := J) (S := Unit) (by
    intro Q _ _
    constructor
    · rintro ⟨f, hf⟩
      obtain ⟨g, hg⟩ := (h Q).mp ⟨f.comp e.toMonoidHom, hf.comp e.surjective⟩
      exact ⟨g.comp u.toMonoidHom, hg.comp u.surjective⟩
    · rintro ⟨f, hf⟩
      obtain ⟨g, hg⟩ := (h Q).mpr ⟨f.comp u.symm.toMonoidHom, hf.comp u.symm.surjective⟩
      exact ⟨g.comp e.symm.toMonoidHom, hg.comp e.symm.surjective⟩)
  have : Subsingleton T := (Nat.card_eq_one_iff_unique.mp (by simpa using hinv.2)).1
  let : Unique T := uniqueOfSubsingleton 1
  let eij : I ≃ J := Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hinv.1)
  exact ⟨e.trans (MulEquiv.prodUnique.trans
    (MulEquiv.arrowCongr eij (MulEquiv.refl (Multiplicative ℤ))))⟩

def pairEquiv : (Fin 2 → Multiplicative ℤ) ≃* (Multiplicative ℤ × Multiplicative ℤ) where
  toEquiv := finTwoArrowEquiv _
  map_mul' _ _ := rfl

/-- An infinite finitely generated abelian group maps onto an infinite cyclic group. -/
theorem integer_quotient (G : Type*) [CommGroup G] [Group.FG G] [Infinite G] :
    ∃ f : G →* Multiplicative ℤ, Function.Surjective f := by
  obtain ⟨I, T, fI, cT, ft, ⟨e⟩⟩ := decompose G
  cases isEmpty_or_nonempty I with
  | inl hempty =>
    have : Finite (I → Multiplicative ℤ) := Finite.of_injective (fun _ => ())
      (fun x y _ => funext fun i => isEmptyElim i)
    exact (Finite.of_equiv _ e.symm.toEquiv).false.elim
  | inr hne =>
    obtain ⟨i⟩ := hne
    exact ⟨((Pi.evalMonoidHom (fun _ : I => Multiplicative ℤ) i).comp
        (MonoidHom.fst _ T)).comp e.toMonoidHom, fun z =>
        ⟨e.symm (fun _ => z, 1), by
          change (e (e.symm (fun _ => z, 1))).1 i = z
          rw [e.apply_symm_apply]⟩⟩

/-- Every infinite finitely generated abelian group with all finite quotients
cyclic is infinite cyclic. -/
theorem cyclic_kernel (G : Type*) [CommGroup G] [Group.FG G] [Infinite G]
    (hc : ∀ (Q : Type) [CommGroup Q] [Finite Q] (f : G →* Q),
      Function.Surjective f → IsCyclic Q) :
    Nonempty (G ≃* Multiplicative ℤ) := by
  obtain ⟨π, hπ⟩ := integer_quotient G
  let u := MulEquiv.funUnique Unit (Multiplicative ℤ)
  suffices Nonempty (G ≃* (Unit → Multiplicative ℤ)) from ⟨this.some.trans u⟩
  apply lattice
  intro Q _ _
  constructor
  · rintro ⟨f, hf⟩
    have := hc Q f hf
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
    have hs : Function.Surjective (zpowersHom Q g) := by
      intro q
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg q)
      exact ⟨ofAdd k, hk⟩
    exact ⟨(zpowersHom Q g).comp u.toMonoidHom, hs.comp u.surjective⟩
  · rintro ⟨f, hf⟩
    exact ⟨(f.comp u.symm.toMonoidHom).comp π, (hf.comp u.symm.surjective).comp hπ⟩

end SurfaceProfinite.AbelianRank

/-! Residual separation and the orientable surface of genus one. -/

namespace SurfaceProfinite.LowGenus

open Multiplicative
open scoped commutatorElement

variable {G S : Type} [Group G] [Group S]

/-- When the target is solvable, every finite quotient of it is solvable.
Thus residual separation in either setting can use the same family. -/
theorem solvable_data [Group.IsSolvable S]
    (h : (Group.ResiduallyFinite G ∧ SameFiniteQuotients G S) ∨
      (ResiduallyFiniteSolvable G ∧ SameFiniteSolvableQuotients G S)) :
    ResiduallyFiniteSolvable G ∧ SameFiniteSolvableQuotients G S := by
  rcases h with ⟨hr, hq⟩ | hs
  · refine ⟨?_, fun Q _ _ _ => hq Q⟩
    intro x hx
    obtain ⟨N, hn⟩ := Group.exists_finiteIndexNormalSubgroup_notMem x hx
    let q := QuotientGroup.mk' N.toSubgroup
    obtain ⟨f, hf⟩ := (hq _).mp ⟨q, QuotientGroup.mk'_surjective _⟩
    exact ⟨_, _, inferInstance, Group.isSolvable_of_surjective hf, q, fun he =>
      hn ((QuotientGroup.eq_one_iff _).mp he)⟩
  · exact hs

theorem separated {a b : G} (hr : ResiduallyFiniteSolvable G)
    (h : ∀ (Q : Type) [Group Q] [Finite Q] [Group.IsSolvable Q] (f : G →* Q),
      f a = f b) : a = b := by
  by_contra hne
  obtain ⟨Q, _, _, _, f, hf⟩ := hr (a * b⁻¹) (mt mul_inv_eq_one.mp hne)
  exact hf (by rw [map_mul, map_inv, h Q f, mul_inv_cancel])

private abbrev torA : OrientableSurfaceGroup 1 := PresentedGroup.of (Sum.inl 0)
private abbrev torB : OrientableSurfaceGroup 1 := PresentedGroup.of (Sum.inr 0)

private theorem tor_comm : Commute torA torB := by
  have h := PresentedGroup.one_of_mem (Set.mem_singleton (orientableRelator 1))
  have he : orientableRelator 1 =
      ⁅FreeGroup.of (Sum.inl 0 : Fin 1 ⊕ Fin 1), FreeGroup.of (Sum.inr 0 : Fin 1 ⊕ Fin 1)⁆ := by
    change _ * 1 = _
    rw [mul_one]
    rfl
  apply commutatorElement_eq_one_iff_commute.mp
  rw [he, map_commutatorElement] at h
  exact h

private def fromPair : (Multiplicative ℤ × Multiplicative ℤ) →* OrientableSurfaceGroup 1 :=
  MonoidHom.mk' (fun p => torA ^ toAdd p.1 * torB ^ toAdd p.2) fun x y => by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add]
    rw [mul_assoc, ← mul_assoc (torA ^ toAdd y.1), (tor_comm.zpow_zpow (toAdd y.1) (toAdd x.2)).eq]
    simp [mul_assoc]

theorem torus_equiv : Nonempty
    (OrientableSurfaceGroup 1 ≃* (Multiplicative ℤ × Multiplicative ℤ)) := by
  let v : Fin 1 ⊕ Fin 1 → Multiplicative ℤ × Multiplicative ℤ :=
    Sum.elim (fun _ => (ofAdd 1, 1)) (fun _ => (1, ofAdd 1))
  have hv : ∀ r ∈ ({orientableRelator 1} : Set (FreeGroup (Fin 1 ⊕ Fin 1))),
      FreeGroup.lift v r = 1 := by
    rintro r (rfl : r = _)
    change FreeGroup.lift v (⁅FreeGroup.of (Sum.inl 0 : Fin 1 ⊕ Fin 1),
      FreeGroup.of (Sum.inr 0 : Fin 1 ⊕ Fin 1)⁆ * 1) = 1
    rw [mul_one, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  let f : OrientableSurfaceGroup 1 →* _ := PresentedGroup.toGroup hv
  have ha : f torA = (ofAdd 1, 1) := PresentedGroup.toGroup.of hv
  have hb : f torB = (1, ofAdd 1) := PresentedGroup.toGroup.of hv
  have hleft : fromPair.comp f = MonoidHom.id _ := by
    apply PresentedGroup.ext
    rintro (i | i)
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change fromPair (f torA) = torA
      rw [ha]
      change torA ^ (1 : ℤ) * torB ^ (0 : ℤ) = _
      simp
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change fromPair (f torB) = torB
      rw [hb]
      change torA ^ (0 : ℤ) * torB ^ (1 : ℤ) = _
      simp
  have hl : Function.LeftInverse fromPair f := fun g => DFunLike.congr_fun hleft g
  refine ⟨MulEquiv.ofBijective f ⟨hl.injective, ?_⟩⟩
  rintro ⟨i, j⟩
  refine ⟨torA ^ toAdd i * torB ^ toAdd j, ?_⟩
  rw [map_mul, map_zpow, map_zpow, ha, hb]
  apply Prod.ext <;> apply toAdd.injective <;>
    simp [toAdd_zpow]

end SurfaceProfinite.LowGenus

namespace SurfaceProfinite
open LowGenus

theorem theoremA_torus_proved (G : Type) [Group G] (hG : Group.FG G)
    (h : (Group.ResiduallyFinite G ∧ SameFiniteQuotients G (OrientableSurfaceGroup 1)) ∨
      (ResiduallyFiniteSolvable G ∧ SameFiniteSolvableQuotients G (OrientableSurfaceGroup 1))) :
    Nonempty (G ≃* OrientableSurfaceGroup 1) := by
  obtain ⟨e⟩ := torus_equiv
  have : Group.IsSolvable (OrientableSurfaceGroup 1) :=
    Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  obtain ⟨hr, hq⟩ := solvable_data h
  have hc : ∀ a b : G, a * b = b * a := by
    intro a b
    apply separated hr
    intro Q _ _ _ f
    obtain ⟨g, hg⟩ := (hq _).mp ⟨f.rangeRestrict, f.rangeRestrict_surjective⟩
    obtain ⟨x, hx⟩ := hg (f.rangeRestrict a)
    obtain ⟨y, hy⟩ := hg (f.rangeRestrict b)
    have he := e.injective (show e (x * y) = e (y * x) by rw [map_mul, map_mul, mul_comm])
    have hw := congrArg g he
    rw [map_mul, map_mul, hx, hy] at hw
    rw [map_mul, map_mul]
    exact congrArg Subtype.val hw
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := hc }
  let v := e.trans AbelianRank.pairEquiv.symm
  obtain ⟨u⟩ := AbelianRank.lattice (G := G) (Fin 2) (by
    intro Q _ _
    change IsQuotient G Q ↔ _
    rw [hq Q]
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨f.comp v.symm.toMonoidHom, hf.comp v.symm.surjective⟩
    · rintro ⟨f, hf⟩
      exact ⟨f.comp v.toMonoidHom, hf.comp v.surjective⟩)
  exact ⟨u.trans v.symm⟩

end SurfaceProfinite

/-! Residual recognition for finite solvable targets, applied to the two
finite closed surface groups. -/

namespace SurfaceProfinite

private theorem finite_rigidity {G S : Type} [Group G] [Group S] [Finite S]
    [Group.IsSolvable S] (h : (Group.ResiduallyFinite G ∧ SameFiniteQuotients G S) ∨
      (ResiduallyFiniteSolvable G ∧ SameFiniteSolvableQuotients G S)) :
    Nonempty (G ≃* S) := by
  obtain ⟨hr, hq⟩ := LowGenus.solvable_data h
  obtain ⟨f, hf⟩ := (hq S).mpr ⟨MonoidHom.id _, Function.surjective_id⟩
  refine ⟨MulEquiv.ofBijective f ⟨?_, hf⟩⟩
  intro a b hab
  apply LowGenus.separated hr
  intro Q _ _ _ g
  let w := f.prod g
  let u : w.range → S := fun z => z.val.1
  have hu : Function.Surjective u := by
    intro s
    obtain ⟨c, rfl⟩ := hf s
    exact ⟨w.rangeRestrict c, rfl⟩
  obtain ⟨v, hv⟩ := (hq _).mp ⟨w.rangeRestrict, w.rangeRestrict_surjective⟩
  have hi := (hu.bijective_of_nat_card_le (Nat.card_le_card_of_surjective v hv)).injective
  have he : w.rangeRestrict a = w.rangeRestrict b := hi hab
  exact congrArg (fun z => z.val.2) he

theorem theoremA_sphere_proved (G : Type) [Group G] (_hG : Group.FG G)
    (h : (Group.ResiduallyFinite G ∧ SameFiniteQuotients G (OrientableSurfaceGroup 0)) ∨
      (ResiduallyFiniteSolvable G ∧ SameFiniteSolvableQuotients G (OrientableSurfaceGroup 0))) :
    Nonempty (G ≃* OrientableSurfaceGroup 0) := by
  have he : ∀ x : OrientableSurfaceGroup 0, x = 1 := by
    apply PresentedGroup.generated_by _ ⊥
    rintro (i | i) <;> exact Fin.elim0 i
  have : Subsingleton (OrientableSurfaceGroup 0) := ⟨fun a b => (he a).trans (he b).symm⟩
  exact finite_rigidity h

theorem theoremA_projectivePlane_proved (G : Type) [Group G] (_hG : Group.FG G)
    (h : (Group.ResiduallyFinite G ∧ SameFiniteQuotients G (NonorientableSurfaceGroup 1)) ∨
      (ResiduallyFiniteSolvable G ∧
        SameFiniteSolvableQuotients G (NonorientableSurfaceGroup 1))) :
    Nonempty (G ≃* NonorientableSurfaceGroup 1) := by
  let a : NonorientableSurfaceGroup 1 := PresentedGroup.of 0
  have ha : a ^ 2 = 1 := by
    have hr := PresentedGroup.one_of_mem (Set.mem_singleton (nonorientableRelator 1))
    have he : nonorientableRelator 1 = FreeGroup.of (0 : Fin 1) ^ 2 := by
      change _ * 1 = _
      rw [mul_one]
      rfl
    rw [he, map_pow] at hr
    exact hr
  have hg : ∀ x, x ∈ Subgroup.zpowers a := by
    apply PresentedGroup.generated_by
    intro i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    exact Subgroup.mem_zpowers a
  have : IsCyclic (NonorientableSurfaceGroup 1) := ⟨a, hg⟩
  have : Finite (NonorientableSurfaceGroup 1) := by
    rcases finite_or_infinite (NonorientableSurfaceGroup 1) with hfin | hinf
    · exact hfin
    · have hpos := (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, ha⟩).orderOf_pos
      exact (hpos.ne' (Infinite.orderOf_eq_zero_of_forall_mem_zpowers hg)).elim
  have : Group.IsSolvable (NonorientableSurfaceGroup 1) :=
    Group.isSolvable_of_comm (isMulCommutative_iff.mp IsCyclic.isMulCommutative)
  exact finite_rigidity h

end SurfaceProfinite

/-!
The Klein group in the two-crosscap presentation. We use the first crosscap
as stable letter, and the product of the two crosscaps as the inverted letter.
Cyclic and dihedral quotients detect, respectively, a height map and an
infinite kernel for every such map.
-/

namespace SurfaceProfinite.Klein
open Multiplicative

abbrev K := NonorientableSurfaceGroup 2
abbrev x : K := PresentedGroup.of 0
abbrev y : K := x * PresentedGroup.of 1

variable {G : Type} [Group G]

private theorem crosscap :
    x ^ 2 * (PresentedGroup.of 1 : K) ^ 2 = 1 := by
  have h := PresentedGroup.one_of_mem (Set.mem_singleton (nonorientableRelator 2))
  have he : nonorientableRelator 2 =
      FreeGroup.of (0 : Fin 2) ^ 2 * FreeGroup.of (1 : Fin 2) ^ 2 := by
    change _ * (_ * 1) = _
    rw [mul_one]
    rfl
  rw [he, map_mul, map_pow, map_pow] at h
  exact h

theorem inversion : x * y * x⁻¹ = y⁻¹ := by
  have h : x ^ 2 = ((PresentedGroup.of 1 : K) ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left crosscap
  unfold y
  rw [← mul_assoc, ← sq, h]
  group

theorem hom_of_pair (t u : G) (hinv : t * u * t⁻¹ = u⁻¹) :
    ∃ f : K →* G, f x = t ∧ f y = u := by
  let v : Fin 2 → G := ![t, t⁻¹ * u]
  have hv : ∀ r ∈ ({nonorientableRelator 2} : Set (FreeGroup (Fin 2))),
      FreeGroup.lift v r = 1 := by
    rintro r (rfl : r = _)
    change FreeGroup.lift v (FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ 2 * 1)) = 1
    rw [mul_one, map_mul, map_pow, map_pow, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    change t ^ 2 * (t⁻¹ * u) ^ 2 = 1
    calc
      _ = t * u * t⁻¹ * u := by simp only [sq, mul_assoc, mul_inv_cancel_left]
      _ = 1 := by rw [hinv, inv_mul_cancel]
  let f : K →* G := PresentedGroup.toGroup hv
  have h₀ : f x = t := PresentedGroup.toGroup.of hv
  have h₁ : f (PresentedGroup.of 1) = t⁻¹ * u := PresentedGroup.toGroup.of hv
  exact ⟨f, h₀, by unfold y; rw [map_mul, h₀, h₁, mul_inv_cancel_left]⟩

theorem even_commute {t u : G} (hinv : t * u * t⁻¹ = u⁻¹) {b : ℤ} (hb : Even b) :
    Commute (t ^ b) u := by
  have h₂ : Commute (t ^ (2 : ℤ)) u := by
    apply mul_inv_eq_iff_eq_mul.mp
    calc
      _ = t * (t * u * t⁻¹) * t⁻¹ := by
        rw [zpow_ofNat, sq, mul_inv_rev]
        simp only [mul_assoc]
      _ = u := by
        rw [hinv]
        simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hinv
  obtain ⟨j, hj⟩ := hb.two_dvd
  rw [hj, zpow_mul]
  exact h₂.zpow_left j

theorem odd_invert {t u : G} (hinv : t * u * t⁻¹ = u⁻¹) {b : ℤ} (hb : Odd b) :
    t ^ b * u * (t ^ b)⁻¹ = u⁻¹ := by
  obtain ⟨j, rfl⟩ := hb
  have hc := even_commute hinv (even_iff_two_dvd.mpr (dvd_mul_right 2 j))
  rw [zpow_add, zpow_one, mul_inv_rev, mul_assoc (t ^ _) t, mul_assoc,
    ← mul_assoc (t * u), hinv, ← mul_assoc, hc.inv_right.eq, mul_inv_cancel_right]

private theorem swap (b a : ℤ) : ∃ c : ℤ, x ^ b * y ^ a = y ^ c * x ^ b := by
  rcases Int.even_or_odd b with hb | hb
  · exact ⟨a, ((even_commute inversion hb).zpow_right a).eq⟩
  · refine ⟨-a, mul_inv_eq_iff_eq_mul.mp ?_⟩
    rw [← conj_zpow, odd_invert inversion hb, inv_zpow, zpow_neg]

theorem normal_form (w : K) : ∃ i j : ℤ, w = y ^ i * x ^ j := by
  have hw : w ∈ Subgroup.closure (Set.range (PresentedGroup.of : Fin 2 → K)) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hw using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact ⟨0, 1, by rw [zpow_zero, zpow_one, one_mul]⟩
    · obtain ⟨c, hc⟩ := swap (-1) 1
      exact ⟨c, -1, by rw [← hc, zpow_one, zpow_neg, zpow_one]; exact
        (inv_mul_cancel_left x (PresentedGroup.of 1 : K)).symm⟩
  | one => exact ⟨0, 0, by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨i, j, rfl⟩ := ha
    obtain ⟨k, l, rfl⟩ := hb
    obtain ⟨c, hc⟩ := swap j k
    refine ⟨i + c, j + l, ?_⟩
    rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (x ^ j), hc]
    simp only [mul_assoc]
  | inv a _ ha =>
    obtain ⟨i, j, rfl⟩ := ha
    obtain ⟨c, hc⟩ := swap (-j) (-i)
    exact ⟨c, -j, by rw [mul_inv_rev, ← zpow_neg, ← zpow_neg, hc]⟩

theorem height : ∃ π : K →* Multiplicative ℤ, π x = ofAdd 1 ∧ π y = 1 :=
  hom_of_pair (ofAdd 1) 1 (by group)

theorem solvable : Group.IsSolvable K := by
  obtain ⟨π, hx, hy⟩ := height
  apply Group.isSolvable_of_ker_le_range (zpowersHom K y) π
  intro w hw
  obtain ⟨i, j, rfl⟩ := normal_form w
  have hh := MonoidHom.mem_ker.mp hw
  rw [map_mul, map_zpow, map_zpow, hy, hx, one_zpow, one_mul] at hh
  have hj : j = 0 := by simpa [toAdd_zpow] using congrArg toAdd hh
  rw [hj, zpow_zero, mul_one]
  exact ⟨ofAdd i, rfl⟩

@[expose] def modHom (n : ℕ) : Multiplicative ℤ →* Multiplicative (ZMod n) :=
  (Int.castAddHom (ZMod n)).toMultiplicative

theorem height_onto {π : G →* Multiplicative ℤ} {t : G} (ht : π t = ofAdd 1) :
    Function.Surjective π := by
  intro z
  refine ⟨t ^ toAdd z, ?_⟩
  rw [map_zpow, ht, ← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_one]
  rfl

theorem height_exists [Group.FG G] (hq : SameFiniteSolvableQuotients G K) :
    ∃ π : G →* Multiplicative ℤ, Function.Surjective π := by
  have ho : Function.Surjective (Abelianization.of : G →* _) :=
    QuotientGroup.mk'_surjective (commutator G)
  have : Group.FG (Abelianization G) := Group.fg_of_surjective ho
  have : Infinite (Abelianization G) := by
    refine ⟨fun hf => ?_⟩
    let n := Nat.card (Abelianization G) + 1
    let : NeZero n := ⟨Nat.succ_ne_zero _⟩
    obtain ⟨π, hx, _⟩ := height
    have hm : Function.Surjective (modHom n) := by
      intro q
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective (toAdd q)
      exact ⟨ofAdd a, congrArg ofAdd ha⟩
    obtain ⟨f, h⟩ := (hq _).mpr ⟨(modHom n).comp π, hm.comp (height_onto hx)⟩
    have hl : Function.Surjective (Abelianization.lift f) := fun q =>
      let ⟨g, hg⟩ := h q
      ⟨Abelianization.of g, hg⟩
    have hle := Nat.card_le_card_of_surjective _ hl
    rw [Nat.card_congr (toAdd : Multiplicative (ZMod n) ≃ _), Nat.card_zmod] at hle
    exact (Nat.not_succ_le_self _) hle
  obtain ⟨π, hπ⟩ := AbelianRank.integer_quotient (Abelianization G)
  exact ⟨π.comp Abelianization.of, hπ.comp ho⟩

open DihedralGroup in
theorem kernel_infinite (hq : SameFiniteSolvableQuotients G K)
    (π : G →* Multiplicative ℤ) : Infinite π.ker := by
  refine ⟨fun hf => ?_⟩
  -- A commutator would have order dividing d, but in the chosen dihedral
  -- quotient its d-th power is rotation through 2d modulo 2d + 1.
  let d := Nat.card π.ker
  have hd : 0 < d := Nat.card_pos
  let n := 2 * d + 1
  let : NeZero n := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨f, hx, hy⟩ := hom_of_pair (sr (0 : ZMod n)) (r 1) (by simp)
  have : Group.IsSolvable K := solvable
  have : Group.IsSolvable f.range := Group.isSolvable_of_surjective f.rangeRestrict_surjective
  obtain ⟨φ, hφ⟩ := (hq _).mpr ⟨f.rangeRestrict, f.rangeRestrict_surjective⟩
  obtain ⟨a, ha⟩ := hφ (f.rangeRestrict x)
  obtain ⟨b, hb⟩ := hφ (f.rangeRestrict y)
  let c := b * a * b⁻¹ * a⁻¹
  have hc : c ∈ π.ker := by
    simp only [c, MonoidHom.mem_ker, map_mul, map_inv]
    rw [mul_comm (π b), mul_inv_cancel_right, mul_inv_cancel]
  have hpow : c ^ d = 1 := congrArg π.ker.subtype (pow_card_eq_one' (x := (⟨c, hc⟩ : π.ker)))
  have h := congrArg (f.range.subtype.comp φ) hpow
  rw [map_pow, map_one, MonoidHom.comp_apply] at h
  unfold c at h
  rw [map_mul φ, map_mul φ, map_mul φ, map_inv φ, map_inv φ, ha, hb] at h
  change (f y * f x * (f y)⁻¹ * (f x)⁻¹) ^ d = 1 at h
  rw [hx, hy, r_mul_sr, inv_r, sr_mul_r, inv_sr, sr_mul_sr, r_pow, one_def, r.injEq] at h
  have hzero : ((2 * d : ℕ) : ZMod n) = 0 := by
    rw [← h]
    push_cast
    ring
  exact (Nat.not_succ_le_self _) (Nat.le_of_dvd (by omega : 0 < 2 * d)
    ((ZMod.natCast_eq_zero_iff _ _).mp hzero))

end SurfaceProfinite.Klein

/-!
A joint finite quotient keeps track of height and of an arbitrary given
finite image. Doubling the height kills the inverted generator. The preimage
of a height-one element therefore has odd stable-letter exponent, and every element
of height zero maps to a power of the inverted generator in the given image.
-/

namespace SurfaceProfinite.Klein
open Multiplicative

private theorem index_dvd {d : ℕ} {j : ℤ}
    (hj : (2 : ZMod (4 * d)) * j = 0) : (d : ℤ) ∣ j := by
  have h : ((2 * j : ℤ) : ZMod (4 * d)) = 0 := by simpa using hj
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  refine ⟨2 * m, mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) ?_⟩
  rw [hm, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem odd_height {d : ℕ} {j : ℤ} {z : ZMod (4 * d)}
    (hj : 2 * j * z = 2) : Odd j := by
  apply Int.not_even_iff_odd.mp
  rintro ⟨k, rfl⟩
  let f := ZMod.castHom (dvd_mul_right 4 d) (ZMod 4)
  have h := congrArg f hj
  rw [map_mul, map_mul, map_ofNat, map_intCast, Int.cast_add,
    ← two_mul, ← mul_assoc, show (2 : ZMod 4) * 2 = 0 by decide,
    zero_mul, zero_mul] at h
  exact (by decide : (0 : ZMod 4) ≠ 2) h

/-- The horizontal generator contributes nothing after doubling, irrespective
of the chosen map from the Klein group onto the joint quotient. -/
private theorem twice_height {n : ℕ} (χ : K →* Multiplicative (ZMod n)) (i j : ℤ) :
    2 * toAdd (χ (y ^ i * x ^ j)) = 2 * j * toAdd (χ x) := by
  have hy : 2 * toAdd (χ y) = 0 := by
    have h := congrArg χ inversion
    rw [map_mul, map_mul, map_inv, map_inv, mul_comm (χ x), mul_inv_cancel_right] at h
    have h' := congrArg toAdd h
    rw [toAdd_inv] at h'
    rw [two_mul, ← sub_neg_eq_add, ← h', sub_self]
  rw [map_mul, map_zpow, map_zpow, toAdd_mul, toAdd_zpow, toAdd_zpow,
    zsmul_eq_mul, zsmul_eq_mul, mul_add, mul_left_comm _ (i : ZMod n), hy,
    mul_zero, zero_add, mul_assoc]

variable {G Q : Type} [Group G] [Group Q]

private theorem transfer {n : ℕ} [NeZero n] [Finite Q] [Group.IsSolvable Q]
    (hq : SameFiniteSolvableQuotients G K) (π : G →* Multiplicative ℤ) (q : G →* Q) :
    ∃ (f : K →* Q) (χ : K →* Multiplicative (ZMod n)),
      ∀ g : G, ∃ w : K, f w = q g ∧ toAdd (χ w) = ((toAdd (π g) : ℤ) : ZMod n) := by
  let φ := q.prod ((modHom n).comp π)
  obtain ⟨ψ, hψ⟩ := (hq _).mp ⟨φ.rangeRestrict, φ.rangeRestrict_surjective⟩
  let ψ' := φ.range.subtype.comp ψ
  refine ⟨(MonoidHom.fst _ _).comp ψ', (MonoidHom.snd _ _).comp ψ', ?_⟩
  intro g
  obtain ⟨w, hw⟩ := hψ (φ.rangeRestrict g)
  have he : ψ' w = φ g := congrArg Subtype.val hw
  exact ⟨w, congrArg Prod.fst he, congrArg (fun z => toAdd z.2) he⟩

/-- For every finite solvable image, the height kernel lands inside a single
cyclic group and a height-one lift acts on that cyclic group by inversion. -/
theorem kernel_images [Finite Q] [Group.IsSolvable Q]
    (hq : SameFiniteSolvableQuotients G K) (π : G →* Multiplicative ℤ)
    {t : G} (ht : π t = ofAdd 1) (q : G →* Q) :
    ∃ u : Q, (∀ c : π.ker, q c ∈ Subgroup.zpowers u) ∧
      (∀ c : π.ker, q t * q c * (q t)⁻¹ = (q c)⁻¹) := by
  -- Modulo 4d the doubled height of a kernel element forces its stable
  -- exponent to be divisible by d, while the height-one lift has odd exponent.
  let d := Nat.card Q
  have hd : 0 < d := Nat.card_pos
  have : NeZero (4 * d) := ⟨by omega⟩
  obtain ⟨f, χ, h⟩ := transfer (n := 4 * d) hq π q
  obtain ⟨w, hw, hw'⟩ := h t
  obtain ⟨a, b, rfl⟩ := normal_form w
  have hb := (twice_height χ a b).symm
  rw [hw', ht] at hb
  change 2 * b * toAdd (χ x) = 2 * ((1 : ℤ) : ZMod (4 * d)) at hb
  rw [Int.cast_one, mul_one] at hb
  have hcyc (c : π.ker) : q c ∈ Subgroup.zpowers (f y) := by
    obtain ⟨z, hz, hz'⟩ := h c
    obtain ⟨i, j, rfl⟩ := normal_form z
    have hj := (twice_height χ i j).symm
    rw [hz', MonoidHom.mem_ker.mp c.property, toAdd_one, Int.cast_zero, mul_zero] at hj
    have hzero : (2 : ZMod (4 * d)) * j = 0 := by
      calc
        _ = 2 * (b : ZMod (4 * d)) * toAdd (χ x) * j := by rw [hb]
        _ = 2 * j * toAdd (χ x) * b := by ring
        _ = 0 := by rw [hj, zero_mul]
    obtain ⟨m, hm⟩ := index_dvd hzero
    rw [map_mul, map_zpow, map_zpow, hm, zpow_mul, zpow_natCast, pow_card_eq_one',
      one_zpow, mul_one] at hz
    exact Subgroup.mem_zpowers_iff.mpr ⟨i, hz⟩
  refine ⟨f y, hcyc, fun c => ?_⟩
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hcyc c)
  have hinv := congrArg f inversion
  rw [map_mul, map_mul, map_inv, map_inv] at hinv
  have hv := odd_invert hinv (odd_height hb)
  rw [map_mul, map_zpow, map_zpow] at hw
  rw [← hi, ← hw, mul_inv_rev, mul_assoc _ _ (f y ^ i), mul_assoc,
    ← mul_assoc (f x ^ b * _), ← conj_zpow, hv, inv_zpow,
    ← mul_assoc, ((Commute.refl (f y)).zpow_zpow a i).inv_right.eq, mul_inv_cancel_right]

end SurfaceProfinite.Klein

/-! The height kernel is a retract of the even-height subgroup. Every
finite quotient of this retract is seen inside a finite quotient of the
original group, by taking a normal core. -/

namespace SurfaceProfinite.Klein

open Multiplicative

variable {G : Type} [Group G]

theorem retract_even (π : G →* Multiplicative ℤ) {t : G} (ht : π t = ofAdd 1)
    (hinv : ∀ c : π.ker, t * c.val * t⁻¹ = c.val⁻¹) :
    ∃ (H : Subgroup G) (_ : H.FiniteIndex) (r : H →* π.ker),
      ∀ c : π.ker, ∃ h : H, h.val = c.val ∧ r h = c := by
  let H := ((modHom 2).comp π).ker
  let v (g : G) := toAdd (π g)
  have hv (g : G) : π (t ^ v g) = π g := by
    rw [map_zpow, ht, ← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_one]
    rfl
  let p : G → π.ker := fun g => ⟨g * (t ^ v g)⁻¹, MonoidHom.mem_ker.mpr (by
    rw [map_mul, map_inv, hv, mul_inv_cancel])⟩
  have hmul (a b : H) : p (a.val * b.val) = p a.val * p b.val := by
    have he : Even (v a) := by
      rw [even_iff_two_dvd]
      have hzero := congrArg toAdd (MonoidHom.mem_ker.mp a.property)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hzero
    have hc := (even_commute (hinv (p b)) he).inv_left
    have hab : v (a.val * b.val) = v a + v b := by unfold v; rw [map_mul, toAdd_mul]
    apply Subtype.ext
    change a.val * b.val * (t ^ v (a.val * b.val))⁻¹ =
      a.val * (t ^ v a)⁻¹ * (p b).val
    rw [hab, zpow_add, mul_inv_rev, mul_assoc a.val _ (p b).val, hc.eq]
    simp only [p, mul_assoc]
  let r : H →* π.ker := MonoidHom.mk' (fun h => p h) hmul
  refine ⟨H, Subgroup.finiteIndex_ker _, r, fun c => ?_⟩
  have hz := MonoidHom.mem_ker.mp c.property
  have hc : c.val ∈ H := MonoidHom.mem_ker.mpr (by rw [MonoidHom.comp_apply, hz, map_one])
  refine ⟨⟨c, hc⟩, rfl, Subtype.ext ?_⟩
  change c.val * (t ^ v c)⁻¹ = c.val
  simp [v, hz]

theorem cyclic_of_detected [Group.IsSolvable G] (C H : Subgroup G) [H.FiniteIndex]
    (r : H →* C) (hr : ∀ c : C, ∃ h : H, h.val = c.val ∧ r h = c)
    (hcyc : ∀ (Q : Type) [Group Q] [Finite Q] [Group.IsSolvable Q] (q : G →* Q),
      ∃ u : Q, ∀ c : C, q c ∈ Subgroup.zpowers u)
    (Q : Type) [Group Q] [Finite Q] (f : C →* Q) (hf : Function.Surjective f) :
    IsCyclic Q := by
  let L := (f.comp r).ker
  let N := L.map H.subtype
  have : N.FiniteIndex := by
    have hl : L.FiniteIndex := Subgroup.finiteIndex_ker _
    refine ⟨?_⟩
    rw [show N = L.map H.subtype from rfl, Subgroup.index_map_subtype]
    exact mul_ne_zero hl.index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := H))
  let q := QuotientGroup.mk' N.normalCore
  let g := q.comp C.subtype
  obtain ⟨u, hu⟩ := hcyc _ q
  have hg : g.range ≤ Subgroup.zpowers u := by
    rintro _ ⟨c, rfl⟩
    exact hu c
  have : IsCyclic g.range := Subgroup.isCyclic_of_le hg
  have hker : g.rangeRestrict.ker ≤ f.ker := by
    intro c hc
    have he : q c.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hc)
    have hn := N.normalCore_le ((QuotientGroup.eq_one_iff _).mp he)
    obtain ⟨w, hw, hwc⟩ := Subgroup.mem_map.mp hn
    obtain ⟨z, hz, hrz⟩ := hr c
    have hwz : w = z := H.subtype_injective (hwc.trans hz.symm)
    rw [hwz] at hw
    exact MonoidHom.mem_ker.mpr (by rw [← hrz]; exact MonoidHom.mem_ker.mp hw)
  let φ := g.rangeRestrict.liftOfSurjective g.rangeRestrict_surjective ⟨f, hker⟩
  apply isCyclic_of_surjective φ
  intro x
  obtain ⟨c, rfl⟩ := hf x
  exact ⟨g.rangeRestrict c, MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨f, hker⟩ c⟩

end SurfaceProfinite.Klein

/-!
Recognition by joint finite quotients. The height kernel is infinite cyclic,
and a height-one element acts on it by inversion. This proves the Klein
case directly without passing to a completion.
-/

namespace SurfaceProfinite.Klein

open Multiplicative

variable {G : Type} [Group G]

private theorem recognize (π : G →* Multiplicative ℤ) {t : G} (ht : π t = ofAdd 1)
    (hinv : ∀ c : π.ker, t * c.val * t⁻¹ = c.val⁻¹) (e : π.ker ≃* Multiplicative ℤ) :
    Nonempty (G ≃* K) := by
  let u := e.symm (ofAdd 1)
  have hu (i : ℤ) : e (u ^ i) = ofAdd i := by
    rw [map_zpow, show e u = ofAdd 1 from e.apply_symm_apply _, ← ofAdd_zsmul,
      zsmul_eq_mul, Int.cast_id, mul_one]
  obtain ⟨f, hx, hy⟩ := hom_of_pair t u.val (hinv u)
  have hnorm (i j : ℤ) : f (y ^ i * x ^ j) = (u ^ i).val * t ^ j := by
    rw [map_mul, map_zpow, map_zpow, hy, hx]
    rfl
  have hheight (j : ℤ) : π (t ^ j) = ofAdd j := by
    rw [map_zpow, ht, ← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_one]
  have hk (w : K) (hw : f w = 1) : w = 1 := by
    obtain ⟨i, j, rfl⟩ := normal_form w
    rw [hnorm] at hw
    have he := congrArg π hw
    rw [map_mul, MonoidHom.mem_ker.mp (u ^ i).property, one_mul, hheight, map_one] at he
    have hj : j = 0 := congrArg toAdd he
    rw [hj, zpow_zero, mul_one] at hw
    have hz : u ^ i = 1 := Subtype.ext hw
    have hi := hu i
    rw [hz, map_one] at hi
    have hi' : i = 0 := congrArg toAdd hi.symm
    simp [hj, hi']
  have hi : Function.Injective f := fun a b h => mul_inv_eq_one.mp
    (hk _ (by rw [map_mul, map_inv, h, mul_inv_cancel]))
  have hs : Function.Surjective f := by
    intro g
    let j := toAdd (π g)
    have he : π (t ^ j) = π g := hheight j
    let c : π.ker := ⟨g * (t ^ j)⁻¹, MonoidHom.mem_ker.mpr
      (by rw [map_mul, map_inv, he, mul_inv_cancel])⟩
    let i := toAdd (e c)
    have hu' : u ^ i = c := e.injective (hu i)
    exact ⟨y ^ i * x ^ j, by rw [hnorm, hu']; exact inv_mul_cancel_right g _⟩
  exact ⟨(MulEquiv.ofBijective f ⟨hi, hs⟩).symm⟩

theorem rigidity [Group.FG G] (hr : ResiduallyFiniteSolvable G)
    (hq : SameFiniteSolvableQuotients G K) : Nonempty (G ≃* K) := by
  obtain ⟨π, hπ⟩ := height_exists hq
  obtain ⟨t, ht⟩ := hπ (ofAdd 1)
  have hinv (c : π.ker) : t * c.val * t⁻¹ = c.val⁻¹ := by
    apply LowGenus.separated hr
    intro Q _ _ _ f
    rw [map_mul, map_mul, map_inv, map_inv]
    exact (kernel_images hq π ht f).choose_spec.2 c
  have hc (a b : π.ker) : a * b = b * a := by
    have h := hinv (a * b)
    change t * (a.val * b.val) * t⁻¹ = (a.val * b.val)⁻¹ at h
    rw [show t * (a.val * b.val) * t⁻¹ =
      t * a.val * t⁻¹ * (t * b.val * t⁻¹) by simp [mul_assoc], hinv a, hinv b,
      ← mul_inv_rev] at h
    exact Subtype.ext (inv_injective h).symm
  let : CommGroup π.ker := { (inferInstance : Group π.ker) with mul_comm := hc }
  have : Group.IsSolvable G := Group.isSolvable_of_ker_le_range π.ker.subtype π
    (by rw [Subgroup.range_subtype])
  obtain ⟨H, hH, r, hret⟩ := retract_even π ht hinv
  have hr' : Function.Surjective r := fun c =>
    let ⟨w, _, hw⟩ := hret c
    ⟨w, hw⟩
  have : Group.FG π.ker := Group.fg_of_surjective hr'
  have : Infinite π.ker := kernel_infinite hq π
  obtain ⟨e⟩ := AbelianRank.cyclic_kernel π.ker (by
    intro Q _ _ f hf
    apply cyclic_of_detected π.ker H r hret _ Q f hf
    intro P _ _ _ q
    obtain ⟨v, hv, _⟩ := kernel_images hq π ht q
    exact ⟨v, hv⟩)
  exact recognize π ht hinv e

end SurfaceProfinite.Klein

namespace SurfaceProfinite

theorem theoremA_klein_proved (G : Type) [Group G] (hG : Group.FG G)
    (h : (Group.ResiduallyFinite G ∧ SameFiniteQuotients G (NonorientableSurfaceGroup 2)) ∨
      (ResiduallyFiniteSolvable G ∧
        SameFiniteSolvableQuotients G (NonorientableSurfaceGroup 2))) :
    Nonempty (G ≃* NonorientableSurfaceGroup 2) := by
  have : Group.IsSolvable (NonorientableSurfaceGroup 2) := Klein.solvable
  obtain ⟨hr, hq⟩ := LowGenus.solvable_data h
  exact Klein.rigidity hr hq

end SurfaceProfinite
