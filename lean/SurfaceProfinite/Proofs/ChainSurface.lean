-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceProfinite.Defs
public import SurfaceProfinite.Proofs.ChainTransfer
import SurfaceProfinite.Proofs.LowGenus
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Abel

/-!
# Lifting characters on an orientable surface cover

Write the surface group with one commutator per handle. For an action on a
finite set, evaluate the relator on generator assignments in the permutation
module. Its image is exactly the functions of sum zero, over *any* abelian
coefficient group, when the action is transitive.

Applied with coefficients in the kernel of a free presentation of an abelian
group, this corrects a preliminary lift of a character one edge at a time.
The abelianization of every finite-index subgroup consequently embeds in
a free abelian group. We then transfer the absence of p-torsion using
finite abelian quotients at all powers of p.
-/

@[expose] public section
noncomputable section
namespace SurfaceProfinite.SurfaceLift

open Multiplicative
open scoped commutatorElement

variable {g : ℕ} {X A B : Type} [AddCommGroup A] [AddCommGroup B]
abbrev Letter (g : ℕ) := Fin g ⊕ Fin g
abbrev Word (g : ℕ) := FreeGroup (Letter g)
abbrev Surface (g : ℕ) := OrientableSurfaceGroup g
abbrev proj (g : ℕ) : Word g →* Surface g := PresentedGroup.mk {orientableRelator g}
abbrev gen (s : Letter g) : Surface g := proj g (FreeGroup.of s)

section Action
variable {G : Type} [Group G] [MulAction G X]

def shift (t : G) (m : X → A) : X → A := fun x => m (t⁻¹ • x)

omit [AddCommGroup A] in
@[simp] theorem shift_one (m : X → A) : shift (1 : G) m = m := by
  funext x
  simp [shift]

omit [AddCommGroup A] in
theorem shift_mul (a b : G) (m : X → A) : shift (a * b) m = shift a (shift b m) := by
  funext x
  simp [shift, mul_smul]

@[simp] theorem shift_zero (a : G) : shift a (0 : X → A) = 0 := rfl
theorem shift_neg (a : G) (v : X → A) : shift a (-v) = -shift a v := rfl
theorem shift_sub (a : G) (v w : X → A) : shift a (v - w) = shift a v - shift a w := rfl

def permAt (X A : Type) [MulAction G X] [AddCommGroup A] (t : G) :
    MulAut (Multiplicative (X → A)) where
  toFun m := ofAdd (shift t (toAdd m))
  invFun m := ofAdd (shift t⁻¹ (toAdd m))
  left_inv m := by
    change ofAdd (shift t⁻¹ (shift t (toAdd m))) = m
    rw [← shift_mul, inv_mul_cancel, shift_one]
    rfl
  right_inv m := by
    change ofAdd (shift t (shift t⁻¹ (toAdd m))) = m
    rw [← shift_mul, mul_inv_cancel, shift_one]
    rfl
  map_mul' _ _ := rfl

def permAction (G X A : Type) [Group G] [MulAction G X] [AddCommGroup A] :
    G →* MulAut (Multiplicative (X → A)) :=
  MonoidHom.mk' (permAt X A) fun a b =>
    MulEquiv.ext fun m => congrArg ofAdd (shift_mul a b (toAdd m))

end Action

variable [MulAction (Surface g) X]

abbrev Extension (g : ℕ) (X A : Type) [MulAction (Surface g) X] [AddCommGroup A] :=
  SemidirectProduct (Multiplicative (X → A)) (Surface g) (permAction (Surface g) X A)

def labelled (T : Letter g → X → A) (s : Letter g) : Extension g X A :=
  ⟨ofAdd (T s), gen s⟩

def evalWord (T : Letter g → X → A) : Word g →* Extension g X A :=
  FreeGroup.lift (labelled T)

/-- The label accumulated on a word, with the initial coset as argument. -/
def diff (T : Letter g → X → A) (w : Word g) : X → A := toAdd (evalWord T w).left

theorem eval_right (T : Letter g → X → A) (w : Word g) : (evalWord T w).right = proj g w := by
  have h : SemidirectProduct.rightHom.comp (evalWord T) = proj g :=
    FreeGroup.ext_hom _ _ fun s => by
      rw [MonoidHom.comp_apply, evalWord, FreeGroup.lift_apply_of]
      rfl
  exact DFunLike.congr_fun h w

@[simp] theorem diff_one (T : Letter g → X → A) : diff T 1 = 0 := by
  rw [diff, map_one]; rfl

@[simp] theorem diff_of (T : Letter g → X → A) (s : Letter g) : diff T (FreeGroup.of s) = T s := by
  rw [diff, evalWord, FreeGroup.lift_apply_of]; rfl

theorem diff_mul (T : Letter g → X → A) (w v : Word g) :
    diff T (w * v) = diff T w + shift (proj g w) (diff T v) := by
  unfold diff
  rw [map_mul, SemidirectProduct.mul_left, eval_right]
  rfl

theorem diff_inv (T : Letter g → X → A) (w : Word g) :
    diff T w⁻¹ = -shift (proj g w)⁻¹ (diff T w) := by
  unfold diff
  rw [map_inv, SemidirectProduct.inv_left, eval_right]
  rfl

theorem diff_add (T U : Letter g → X → A) (w : Word g) :
    diff (T + U) w = diff T w + diff U w := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of s => simp
  | inv_of s ih =>
    funext x
    simp only [diff_inv, ih, shift, Pi.add_apply, Pi.neg_apply]
    abel
  | mul u v hu hv =>
    funext x
    simp only [diff_mul, hu, hv, shift, Pi.add_apply]
    abel

theorem diff_sub (T U : Letter g → X → A) (w : Word g) :
    diff (T - U) w = diff T w - diff U w := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of s => simp
  | inv_of s ih => rw [diff_inv, ih, shift_sub, diff_inv, diff_inv]; abel
  | mul u v hu hv => rw [diff_mul, hu, hv, shift_sub, diff_mul, diff_mul]; abel

theorem diff_natural (f : A →+ B) (T : Letter g → X → A) (w : Word g) (x : X) :
    f (diff T w x) = diff (fun s y => f (T s y)) w x := by
  induction w using FreeGroup.induction_on generalizing x with
  | one => simp
  | of s => simp
  | inv_of s ih => simp only [diff_inv, Pi.neg_apply, shift, map_neg, ih]
  | mul u v hu hv => simp only [diff_mul, Pi.add_apply, shift, map_add, hu, hv]

theorem diff_agree (T : Letter g → X → A) (F : Surface g → X → A)
    (hF : ∀ a b, F (a * b) = F a + shift a (F b))
    (hT : ∀ s, T s = F (gen s)) (w : Word g) : diff T w = F (proj g w) := by
  have h1 : F 1 = 0 := by simpa using (hF 1 1).symm
  have hinv (s : Surface g) : F s⁻¹ = -shift s⁻¹ (F s) :=
    eq_neg_of_add_eq_zero_left (by rw [← hF, inv_mul_cancel, h1])
  induction w using FreeGroup.induction_on with
  | one => rw [diff_one, map_one, h1]
  | of s => exact (diff_of _ _).trans (hT s)
  | inv_of s ih => rw [diff_inv, map_inv, hinv, ih]
  | mul a b ha hb => rw [diff_mul, map_mul, hF, ha, hb]

/-! ## The image of the relator equation -/

def relImage (g : ℕ) (X A : Type) [MulAction (Surface g) X] [AddCommGroup A] :
    AddSubgroup (X → A) where
  carrier := {m | ∃ T : Letter g → X → A, diff T (orientableRelator g) = m}
  zero_mem' := by
    let T : Letter g → X → A := 0
    exact ⟨T - T, by rw [diff_sub, sub_self]⟩
  add_mem' := by
    rintro _ _ ⟨T, rfl⟩ ⟨U, rfl⟩
    exact ⟨T + U, diff_add T U _⟩
  neg_mem' := by
    rintro _ ⟨T, rfl⟩
    exact ⟨T - T - T, by rw [diff_sub, diff_sub]; abel⟩

/-- Elements acting trivially after dividing by the relator image.
The definition does not require that the image be invariant. -/
def invariantSubgroup (g : ℕ) (X A : Type) [MulAction (Surface g) X] [AddCommGroup A] :
    Subgroup (Surface g) where
  carrier := {a | ∀ m : X → A, shift a m - m ∈ relImage g X A}
  one_mem' := fun m => by rw [shift_one, sub_self]; exact AddSubgroup.zero_mem _
  mul_mem' := by
    intro a b ha hb m
    rw [shift_mul]
    have h := (relImage g X A).add_mem (ha (shift b m)) (hb m)
    rwa [sub_add_sub_cancel] at h
  inv_mem' := by
    intro a ha m
    have h := (relImage g X A).neg_mem (ha (shift a⁻¹ m))
    rwa [← shift_mul, mul_inv_cancel, shift_one, neg_sub] at h

abbrev leftG (i : Fin g) := gen (Sum.inl i)
abbrev rightG (i : Fin g) := gen (Sum.inr i)
def handle (i : Fin g) : Word g :=
  ⁅FreeGroup.of (Sum.inl i : Letter g), FreeGroup.of (Sum.inr i : Letter g)⁆
def wordList (l : List (Fin g)) : Word g := (l.map handle).prod

theorem diff_handle (T : Letter g → X → A) (i : Fin g) :
    diff T (handle i) = T (.inl i) + shift (leftG i) (T (.inr i)) -
      shift (leftG i * rightG i * (leftG i)⁻¹) (T (.inl i)) -
      shift ⁅leftG i, rightG i⁆ (T (.inr i)) := by
  unfold handle
  simp only [commutatorElement_def, diff_mul, diff_inv, diff_of, map_mul, map_inv, shift_neg,
    ← shift_mul, sub_eq_add_neg]

def spike (i : Fin g) (a b : X → A) : Letter g → X → A :=
  Sum.elim (Pi.single i a) (Pi.single i b)

theorem diff_spike_other {i j : Fin g} (hne : j ≠ i) (a b : X → A) :
    diff (spike i a b) (handle j) = 0 := by
  simp [diff_handle, spike, hne]

theorem diff_spike_absent {i : Fin g} (a b : X → A) {l : List (Fin g)} (hi : i ∉ l) :
    diff (spike i a b) (wordList l) = 0 := by
  induction l with
  | nil => exact diff_one _
  | cons j l ih =>
    have hij : j ≠ i := fun h => hi (by simp [h])
    have hil : i ∉ l := fun h => hi (List.mem_cons_of_mem j h)
    change diff _ (handle j * wordList l) = _
    rw [diff_mul, diff_spike_other hij, ih hil, shift_zero, add_zero]

/-- The two columns from a handle give invariance under aba⁻¹ and
[a,b]a⁻¹. These two elements generate both a and b. -/
theorem invariantSubgroup_pair (i : Fin g)
    (h : ∀ a b : X → A, diff (spike i a b) (handle i) ∈ relImage g X A) :
    leftG i ∈ invariantSubgroup g X A ∧ rightG i ∈ invariantSubgroup g X A := by
  let x := leftG i
  let y := rightG i
  let D := invariantSubgroup g X A
  have hd : x * y * x⁻¹ ∈ D := by
    intro m
    have hm := (relImage g X A).neg_mem (h m 0)
    simpa only [diff_handle, spike, Sum.elim_inl, Sum.elim_inr, Pi.single_eq_same,
      shift_zero, add_zero, sub_zero, neg_sub] using hm
  have he : ⁅x, y⁆ * x⁻¹ ∈ D := by
    intro m
    have hm := (relImage g X A).neg_mem (h 0 (shift x⁻¹ m))
    simp only [diff_handle, spike, Sum.elim_inl, Sum.elim_inr, Pi.single_eq_same,
      shift_zero, zero_add, sub_zero, neg_sub] at hm
    change shift ⁅x,y⁆ (shift x⁻¹ m) - shift x (shift x⁻¹ m) ∈ relImage g X A at hm
    rwa [← shift_mul, ← shift_mul, mul_inv_cancel, shift_one] at hm
  have hxy := D.mul_mem (D.inv_mem he) hd
  rw [show (⁅x, y⁆ * x⁻¹)⁻¹ * (x * y * x⁻¹) = x * y by
    rw [commutatorElement_def]; group] at hxy
  have hx := D.mul_mem (D.inv_mem hd) hxy
  rw [show (x * y * x⁻¹)⁻¹ * (x * y) = x by group] at hx
  exact ⟨hx, by simpa using D.mul_mem (D.inv_mem hx) hxy⟩

/-- Peel off the first handle. Its two generators already act trivially
modulo the image, so the prefix on every remaining column can be removed. -/
theorem invariantSubgroup_list (l : List (Fin g)) (hl : l.Nodup)
    (h : ∀ i ∈ l, ∀ a b : X → A, diff (spike i a b) (wordList l) ∈ relImage g X A) :
    ∀ i ∈ l, leftG i ∈ invariantSubgroup g X A ∧ rightG i ∈ invariantSubgroup g X A := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.mp hl
    have head : leftG i ∈ invariantSubgroup g X A ∧ rightG i ∈ invariantSubgroup g X A := by
      apply invariantSubgroup_pair
      intro a b
      have hh := h i (List.mem_cons_self ..) a b
      change diff _ (handle i * wordList l) ∈ _ at hh
      rwa [diff_mul, diff_spike_absent a b hi, shift_zero, add_zero] at hh
    have hc : proj g (handle i) ∈ invariantSubgroup g X A := by
      rw [handle, map_commutatorElement, commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem head.1 head.2) (inv_mem head.1)) (inv_mem head.2)
    have ht (j) (hj : j ∈ l) (a b : X → A) :
        diff (spike j a b) (wordList l) ∈ relImage g X A := by
      have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
      have hh := h j (List.mem_cons_of_mem _ hj) a b
      change diff _ (handle i * wordList l) ∈ _ at hh
      rw [diff_mul, diff_spike_other hne, zero_add] at hh
      have hd : shift (proj g (handle i)) (diff (spike j a b) (wordList l)) -
          diff (spike j a b) (wordList l) ∈ relImage g X A := hc _
      simpa only [sub_sub_cancel] using (relImage g X A).sub_mem hh hd
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact head
    · exact ih hl' ht j hj'

theorem shift_diff_mem (u : Surface g) (m : X → A) : shift u m - m ∈ relImage g X A := by
  have h : ∀ i ∈ List.finRange g, ∀ a b : X → A,
      diff (spike i a b) (wordList (List.finRange g)) ∈ relImage g X A :=
    fun i _ a b => ⟨spike i a b, rfl⟩
  have hgen := invariantSubgroup_list _ (List.nodup_finRange g) h
  have hu : u ∈ invariantSubgroup g X A := by
    apply PresentedGroup.generated_by
    rintro (i | i)
    · exact (hgen i (List.mem_finRange i)).1
    · exact (hgen i (List.mem_finRange i)).2
  exact hu m

/-! ## Solving a zero-sum relator equation -/

theorem relImage_of_sum_zero [Fintype X] [MulAction.IsPretransitive (Surface g) X]
    (base : X) (v : X → A) (hv : ∑ x, v x = 0) : v ∈ relImage g X A := by
  classical
  have h (x : X) : (Pi.single x (v x) - Pi.single base (v x) : X → A) ∈ relImage g X A := by
    obtain ⟨u, hu⟩ := MulAction.exists_smul_eq (Surface g) base x
    have he : shift u (Pi.single base (v x) : X → A) = Pi.single x (v x) := by
      funext y
      simp only [shift, Pi.single_apply, inv_smul_eq_iff, hu]
    rw [← he]
    exact shift_diff_mem u _
  have hsum := (relImage g X A).sum_mem (t := Finset.univ) (fun x _ => h x)
  have he : (∑ x, (Pi.single x (v x) - Pi.single base (v x) : X → A)) = v := by
    funext y
    rw [Finset.sum_sub_distrib, Pi.sub_apply, Finset.sum_apply, Fintype.sum_pi_single,
      Finset.sum_apply]
    by_cases hy : y = base
    · simp [hy, hv]
    · simp [hy]
  exact he ▸ hsum

theorem sum_relator [Fintype X] (T : Letter g → X → A) :
    ∑ x, diff T (orientableRelator g) x = 0 := by
  let d : Word g →* Multiplicative A := MonoidHom.mk' (fun w => ofAdd (∑ x, diff T w x))
    (fun a b => by
      apply toAdd.injective
      change ∑ x, diff T (a * b) x = (∑ x, diff T a x) + (∑ x, diff T b x)
      simp only [diff_mul, Pi.add_apply, Finset.sum_add_distrib]
      exact congrArg (_ + ·) (Equiv.sum_comp (MulAction.toPerm (proj g a)⁻¹) (diff T b)))
  have h (l : List (Fin g)) : d (wordList l) = 1 := by
    induction l with
    | nil => exact map_one _
    | cons i l ih =>
      change d (handle i * wordList l) = 1
      rw [map_mul, ih, mul_one, handle, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm, mul_comm]
  exact congrArg toAdd (h (List.finRange g))

/-- First lift all generator labels separately, then correct the relator
defect using labels in the kernel of the coefficient homomorphism. -/
theorem corrected_labels [Fintype X] [MulAction.IsPretransitive (Surface g) X]
    (base : X) (f : A →+ B) (hf : Function.Surjective f)
    (T : Letter g → X → B) (hT : diff T (orientableRelator g) = 0) :
    ∃ U : Letter g → X → A, diff U (orientableRelator g) = 0 ∧
      ∀ s y, f (U s y) = T s y := by
  choose L hL using fun s y => hf (T s y)
  let r := orientableRelator g
  have hker (x : X) : diff L r x ∈ f.ker := by
    rw [AddMonoidHom.mem_ker, diff_natural, show (fun s y => f (L s y)) = T
      from funext fun s => funext (hL s), hT]
    rfl
  let v : X → f.ker := fun x => ⟨_, hker x⟩
  have hsum : ∑ x, v x = 0 := by
    apply f.ker.subtype_injective
    rw [map_sum, map_zero]
    exact sum_relator L
  obtain ⟨W, hW⟩ := relImage_of_sum_zero (g := g) base v hsum
  let D : Letter g → X → A := fun s y => (W s y).val
  refine ⟨L - D, ?_, ?_⟩
  · have he : diff D r = diff L r := by
      funext y
      exact (diff_natural f.ker.subtype W r y).symm.trans
        (congrArg (fun z : X → f.ker => (z y).val) hW)
    rw [diff_sub, he, sub_self]
  · intro s y
    change f (L s y - (W s y).val) = _
    rw [map_sub, hL, AddMonoidHom.mem_ker.mp (W s y).property, sub_zero]

/-! ## Descending the labels to the group -/

theorem descend (T : Letter g → X → A) (hT : diff T (orientableRelator g) = 0) :
    ∃ F : Surface g → X → A, (∀ a b, F (a * b) = F a + shift a (F b)) ∧
      ∀ s, F (gen s) = T s := by
  have h : ∀ w ∈ ({orientableRelator g} : Set (Word g)), FreeGroup.lift (labelled T) w = 1 := by
    rintro w (rfl : w = _)
    apply SemidirectProduct.ext
    · exact congrArg ofAdd hT
    · exact (eval_right T _).trans (PresentedGroup.one_of_mem (Set.mem_singleton _))
  let σ : Surface g →* Extension g X A := PresentedGroup.toGroup h
  have hπ : SemidirectProduct.rightHom.comp σ = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro s
    rw [MonoidHom.comp_apply, show σ (PresentedGroup.of s) = labelled T s
      from PresentedGroup.toGroup.of h]
    rfl
  refine ⟨fun a => toAdd (σ a).left, ?_, ?_⟩
  · intro a b
    dsimp only
    rw [map_mul, SemidirectProduct.mul_left,
      show (σ a).right = a from DFunLike.congr_fun hπ a]
    rfl
  · intro s
    dsimp only
    rw [show σ (gen s) = labelled T s from PresentedGroup.toGroup.of h]
    rfl

theorem lift_cocycle [Fintype X] [MulAction.IsPretransitive (Surface g) X]
    (base : X) (f : A →+ B) (hf : Function.Surjective f)
    (F : Surface g → X → B) (hF : ∀ a b, F (a * b) = F a + shift a (F b)) :
    ∃ E : Surface g → X → A, (∀ a b, E (a * b) = E a + shift a (E b)) ∧
      ∀ a x, f (E a x) = F a x := by
  let T : Letter g → X → B := fun s => F (gen s)
  have hT : diff T (orientableRelator g) = 0 := by
    have hπ : proj g (orientableRelator g) = 1 :=
      PresentedGroup.one_of_mem (Set.mem_singleton _)
    rw [diff_agree T F hF (fun _ => rfl), hπ]
    simpa using (hF 1 1).symm
  obtain ⟨U, hU, hUT⟩ := corrected_labels base f hf T hT
  obtain ⟨E, hE, hgen⟩ := descend U hU
  refine ⟨E, hE, ?_⟩
  intro a x
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ a
  change f (E (proj g w) x) = F (proj g w) x
  rw [← diff_agree U E hE (fun s => (hgen s).symm), diff_natural,
    show (fun s y => f (U s y)) = T from funext fun s => funext (hUT s),
    diff_agree T F hF (fun _ => rfl)]

/-! ## The coset transport and the base point -/

section Cosets
variable {G : Type} [Group G] (H : Subgroup G)

def baseCoset : G ⧸ H := QuotientGroup.mk (1 : G)

theorem fixes_base (h : H) : (h.val)⁻¹ • baseCoset H = baseCoset H := by
  rw [baseCoset, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  simpa using (QuotientGroup.mk_mul_of_mem 1 (H.inv_mem h.property))

def transport (a : G) (x : G ⧸ H) : H :=
  ⟨x.out⁻¹ * (a * (a⁻¹ • x).out), by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul,
      MulAction.Quotient.mk_smul_out, smul_inv_smul]⟩

theorem transport_mul (a b : G) (x : G ⧸ H) :
    transport H (a * b) x = transport H a x * transport H b (a⁻¹ • x) := by
  apply Subtype.ext
  simp only [transport, Subgroup.coe_mul, mul_inv_rev, mul_smul, mul_assoc,
    mul_inv_cancel_left]

theorem transport_base (φ : H →* Multiplicative B) (h : H) :
    φ (transport H h (baseCoset H)) = φ h := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul H 1
  have hb : (baseCoset H).out = u.val := hu.trans (one_mul _)
  have he : transport H h (baseCoset H) = u⁻¹ * (h * u) := by
    apply Subtype.ext
    simp only [transport, fixes_base, hb, Subgroup.coe_inv, Subgroup.coe_mul]
  rw [he, map_mul, map_mul, map_inv, mul_comm (φ h), inv_mul_cancel_left]

end Cosets

/-- Apply coset transport to turn the character into a crossed homomorphism,
lift the latter and evaluate at the coset fixed by the subgroup. -/
theorem lift_character (H : Subgroup (Surface g)) [H.FiniteIndex]
    (f : A →+ B) (hf : Function.Surjective f) (φ : H →* Multiplicative B) :
    ∃ ψ : H →* Multiplicative A, ∀ h, f (toAdd (ψ h)) = toAdd (φ h) := by
  let := H.fintypeQuotientOfFiniteIndex
  let F : Surface g → (Surface g ⧸ H) → B := fun a x => toAdd (φ (transport H a x))
  have hF (a b) : F (a * b) = F a + shift a (F b) := by
    funext x
    simp only [F, shift, Pi.add_apply, transport_mul, map_mul, toAdd_mul]
  obtain ⟨E, hE, hEF⟩ := lift_cocycle (baseCoset H) f hf F hF
  let ψ : H →* Multiplicative A :=
    MonoidHom.mk' (fun h : H => ofAdd (E h (baseCoset H))) (fun a b => by
      rw [Subgroup.coe_mul, hE, Pi.add_apply, shift, fixes_base]
      rfl)
  exact ⟨ψ, fun h => (hEF h (baseCoset H)).trans (congrArg toAdd (transport_base H φ h))⟩

/-- The abelianization of any finite-index subgroup of the orientable
surface presentation has no torsion. -/
theorem cover_torsionFree (H : Subgroup (Surface g)) [H.FiniteIndex] :
    IsMulTorsionFree (Abelianization H) := by
  let B := Additive (Abelianization H)
  let f : (B →₀ ℤ) →+ B := Finsupp.liftAddHom (zmultiplesHom B)
  have hf : Function.Surjective f := fun b => ⟨Finsupp.single b 1, by
    rw [show f = Finsupp.liftAddHom (zmultiplesHom B) from rfl,
      Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]⟩
  let φ := (MulEquiv.multiplicativeAdditive (Abelianization H)).symm.toMonoidHom.comp
    Abelianization.of
  obtain ⟨ψ, hψ⟩ := lift_character H f hf φ
  let j := Abelianization.lift ψ
  have hinj : Function.Injective j := by
    have hleft : Function.LeftInverse (fun v => Additive.toMul (f (toAdd v))) j := by
      intro x
      obtain ⟨h, rfl⟩ := (show Function.Surjective (Abelianization.of : H →* _) from
        QuotientGroup.mk'_surjective (_root_.commutator H)) x
      exact congrArg Additive.toMul (hψ h)
    exact hleft.injective
  exact ⟨fun n hn a b hc h => hinj (eq_of_pow_eq_pow_of_commute hn (hc.map j)
    (by rw [← map_pow, ← map_pow, h]))⟩

end SurfaceProfinite.SurfaceLift
end

/-!
# Transferring absence of p-torsion in the abelianization

Matching finite p-group quotients identifies the largest abelian quotients
of exponent dividing each p-power. If one abelianization has no p-torsion,
then in its reduction modulo p^(n+1) every element killed by p is a p^n-th
power. This property passes through an isomorphism of that one quotient.
Finite generation bounds the possible orders of torsion and finishes the
argument without making any compatible choices of isomorphisms.
-/

namespace SurfaceProfinite
open Subgroup

private abbrev powers (A : Type) [CommGroup A] (p n : ℕ) :=
  (powMonoidHom (α := A) (p ^ n)).range

private theorem power_exponent {A : Type} [CommGroup A] (p n : ℕ) (x : A ⧸ powers A p n) :
    x ^ (p ^ n) = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (powers A p n) x
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩

private theorem ab_map {G H : Type} [Group G] [Group H] [Group.FG H]
    (p : ℕ) (hp : p.Prime) (h : SameFinitePQuotients p G H) (n : ℕ) :
    IsQuotient (Abelianization G ⧸ powers (Abelianization G) p n)
      (Abelianization H ⧸ powers (Abelianization H) p n) := by
  let A := Abelianization G
  let B := Abelianization H
  let K := powers B p n
  have ho : Function.Surjective (Abelianization.of : H →* B) :=
    QuotientGroup.mk'_surjective (_root_.commutator H)
  have : Group.FG B := Group.fg_of_surjective ho
  have : K.FiniteIndex := finiteIndex_range_powMonoidHom_of_fg B (pow_ne_zero _ hp.ne_zero)
  have hP : IsPGroup p (B ⧸ K) := fun x => ⟨n, power_exponent p n x⟩
  obtain ⟨f, hf⟩ := (h _ hP).mpr ⟨(QuotientGroup.mk' K).comp Abelianization.of,
    (QuotientGroup.mk'_surjective K).comp ho⟩
  let g := Abelianization.lift f
  have hker : powers A p n ≤ g.ker := by
    rintro _ ⟨a, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow]
    exact power_exponent p n _
  refine ⟨QuotientGroup.lift _ g hker, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := hf z
  exact ⟨QuotientGroup.mk (Abelianization.of a), rfl⟩

theorem abelianPowerIso (p : ℕ) (hp : p.Prime) (G H : Type) [Group G] [Group H]
    [Group.FG G] [Group.FG H] (h : SameFinitePQuotients p G H) (n : ℕ) :
    Nonempty ((Abelianization G ⧸ (powMonoidHom (α := Abelianization G) (p ^ n)).range) ≃*
      (Abelianization H ⧸ (powMonoidHom (α := Abelianization H) (p ^ n)).range)) := by
  have hG : Group.FG (Abelianization G) := Group.fg_of_surjective
    (f := Abelianization.of) (QuotientGroup.mk'_surjective (_root_.commutator G))
  have hH : Group.FG (Abelianization H) := Group.fg_of_surjective
    (f := Abelianization.of) (QuotientGroup.mk'_surjective (_root_.commutator H))
  have := finiteIndex_range_powMonoidHom_of_fg (Abelianization G) (pow_ne_zero n hp.ne_zero)
  have := finiteIndex_range_powMonoidHom_of_fg (Abelianization H) (pow_ne_zero n hp.ne_zero)
  obtain ⟨f, hf⟩ := ab_map p hp h n
  obtain ⟨g, hg⟩ := ab_map (G := H) (H := G) p hp (fun Q _ _ hQ => (h Q hQ).symm) n
  exact ⟨MulEquiv.ofBijective f (hf.bijective_of_nat_card_le
    (Nat.card_le_card_of_surjective g hg))⟩

private theorem torsion_root {A B : Type} [CommGroup A] [CommGroup B]
    {p : ℕ} (hb : ∀ b : B, b ^ p = 1 → b = 1) (n : ℕ)
    (e : (A ⧸ powers A p (n + 1)) ≃* (B ⧸ powers B p (n + 1)))
    {a : A} (ha : a ^ p = 1) : ∃ z : A, z ^ (p ^ n) = a := by
  let q := QuotientGroup.mk' (powers A p (n + 1))
  let r := QuotientGroup.mk' (powers B p (n + 1))
  obtain ⟨b, hbe⟩ := QuotientGroup.mk'_surjective (powers B p (n + 1)) (e (q a))
  have hbp : b ^ p ∈ powers B p (n + 1) := by
    apply (QuotientGroup.eq_one_iff _).mp
    change r (b ^ p) = 1
    rw [map_pow, show r b = _ from hbe, ← map_pow, ← map_pow, ha, map_one, map_one]
  obtain ⟨y, hy⟩ := hbp
  rw [powMonoidHom_apply, pow_succ, pow_mul] at hy
  have hy' : y ^ (p ^ n) = b := div_eq_one.mp (hb _ (by rw [div_pow, hy, div_self']))
  obtain ⟨z, hz⟩ := QuotientGroup.mk'_surjective (powers A p (n + 1)) (e.symm (r y))
  have he : q (z ^ (p ^ n)) = q a := by
    apply e.injective
    rw [map_pow, show q z = _ from hz, map_pow, e.apply_symm_apply, ← map_pow, hy']
    exact hbe
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_iff_div_mem.mp he :
    z ^ (p ^ n) / a ∈ powers A p (n + 1))
  rw [powMonoidHom_apply, pow_succ', pow_mul] at hw
  exact ⟨z / w ^ p, by rw [div_pow, hw, div_div_cancel]⟩

private theorem no_arbitrarily_deep_torsion (p : ℕ) (hp : p.Prime)
    {A : Type} [CommGroup A] [Group.FG A] (a : A) (ha : a ^ p = 1)
    (hdeep : ∀ n : ℕ, ∃ z : A, z ^ (p ^ n) = a) : a = 1 := by
  obtain ⟨I, T, fI, cT, ft, ⟨e⟩⟩ := AbelianRank.decompose A
  apply e.injective
  rw [map_one]
  apply Prod.ext
  · apply (pow_eq_one_iff_left hp.ne_zero).mp
    exact congrArg Prod.fst (show e a ^ p = 1 by rw [← map_pow, ha, map_one])
  · let n := Nat.card T
    obtain ⟨z, hz⟩ := hdeep n
    let t := (e z).2
    have htp : t ^ (p ^ (n + 1)) = 1 := by
      rw [pow_succ, pow_mul]
      exact congrArg Prod.snd (show (e z ^ (p ^ n)) ^ p = 1 by
        rw [← map_pow, hz, ← map_pow, ha, map_one])
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one htp)
    have hkn : k ≤ n := by
      by_contra! hlt
      have hle := Nat.le_of_dvd (Nat.card_pos (α := T)) (orderOf_dvd_natCard t)
      rw [he] at hle
      exact (Nat.lt_pow_self hp.one_lt).not_ge ((Nat.pow_le_pow_right hp.pos hlt.le).trans hle)
    rw [← hz, map_pow]
    change t ^ (p ^ n) = 1
    rw [← orderOf_dvd_iff_pow_eq_one, he]
    exact Nat.pow_dvd_pow p hkn

theorem noPTorsion_transfer (p : ℕ) (hp : p.Prime) (G H : Type) [Group G] [Group H]
    [Group.FG G] [Group.FG H] (h : SameFinitePQuotients p G H)
    (hh : ∀ y : Abelianization H, y ^ p = 1 → y = 1) :
    ∀ x : Abelianization G, x ^ p = 1 → x = 1 := by
  have : Group.FG (Abelianization G) := Group.fg_of_surjective
    (f := Abelianization.of) (QuotientGroup.mk'_surjective (_root_.commutator G))
  intro x hx
  apply no_arbitrarily_deep_torsion p hp x hx
  intro n
  obtain ⟨e⟩ := abelianPowerIso p hp G H h (n + 1)
  exact torsion_root hh n e hx

/-- The torsion condition in the local-indicability argument need only
be checked on the reference group's chain. -/
theorem sec2_locallyIndicable_of_sameFinitePQuotients_proved (p : ℕ) (hp : p.Prime)
    (G H : Type) [Group G] [Group H] [Group.FG G] [Group.FG H]
    (hres : ResiduallyP p G) (h : SameFinitePQuotients p G H)
    (hab : ∀ (i : ℕ) (y : Abelianization (pChain p H i)), y ^ p = 1 → y = 1) :
    IsLocallyIndicable G ∧ IsMulTorsionFree G := by
  apply sec2_locallyIndicable_proved p hp G inferInstance hres
  intro i
  obtain ⟨k, hk⟩ := sec2_pChain_index_proved p hp G inferInstance i
  obtain ⟨l, hl⟩ := sec2_pChain_index_proved p hp H inferInstance i
  have : (pChain p G i).FiniteIndex := ⟨hk.trans_ne (pow_ne_zero _ hp.ne_zero)⟩
  have : (pChain p H i).FiniteIndex := ⟨hl.trans_ne (pow_ne_zero _ hp.ne_zero)⟩
  exact noPTorsion_transfer p hp _ _ (sec2_pChain_sameFinitePQuotients_proved p hp G H h i)
    (hab i)

end SurfaceProfinite

namespace SurfaceProfinite

/-- For any finite-index subgroup of the group of a closed orientable
surface, its abelianization has no torsion. -/
theorem sec2_surfaceCover_torsionFree_proved (g : ℕ)
    (U : Subgroup (OrientableSurfaceGroup g)) [U.FiniteIndex] :
    IsMulTorsionFree (Abelianization U) :=
  SurfaceLift.cover_torsionFree U

/-- Local indicability and torsion-freeness from a single prime. -/
theorem sec2_locallyIndicable_of_surface_proved (p : ℕ) (hp : p.Prime) (g : ℕ)
    (G : Type) [Group G] [Group.FG G] (hres : ResiduallyP p G)
    (h : SameFinitePQuotients p G (OrientableSurfaceGroup g)) :
    IsLocallyIndicable G ∧ IsMulTorsionFree G := by
  have : Group.FG (OrientableSurfaceGroup g) :=
    Group.fg_of_surjective (f := SurfaceLift.proj g) (PresentedGroup.mk_surjective _)
  apply sec2_locallyIndicable_of_sameFinitePQuotients_proved p hp G
    (OrientableSurfaceGroup g) hres h
  intro i y hy
  obtain ⟨k, hk⟩ := sec2_pChain_index_proved p hp (OrientableSurfaceGroup g) inferInstance i
  have : (pChain p (OrientableSurfaceGroup g) i).FiniteIndex :=
    ⟨hk.trans_ne (pow_ne_zero _ hp.ne_zero)⟩
  have := sec2_surfaceCover_torsionFree_proved g (pChain p (OrientableSurfaceGroup g) i)
  exact (pow_eq_one_iff_left hp.ne_zero).mp hy

end SurfaceProfinite
