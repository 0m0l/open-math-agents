import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

-- Shorter proof: ported from the twin step Erdos1160.erdos_1160.variants.sum.R3.H2.R2.H3 (identical hypothesis statement).
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Setoid.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Abel
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Higman-type Lower Bound for Groups of Order 2^m

Proves `OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3`:
eventually `2 ^ (2 * m ^ 3) ≤ Erdos1160.g (2 ^ m) ^ 27 * 2 ^ (13 * m ^ 2)`.

Adapted directly from the class-two central extension counting proof already formalized in
`proofs/Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H1.lean` (counting bilinear extensions
over `ZMod 2` with fixed diagonal squares, then clearing denominators across the three
residue classes mod 3).
-/


namespace Erdos1160.PresentationCount

open CategoryTheory

theorem card_le_of_relative_codes {A C : Type*} [Finite A] [Finite C] [Nonempty A] {n : ℕ}
    (X : A → FiniteGrp.{0}) (hN : ∀ a, Nat.card (X a) = n)
    (code : ∀ a b : A, (X a ≃* X b) → C)
    (sep : ∀ a b r r' (e : X a ≃* X r) (f : X b ≃* X r'), r = r' → code a r e = code b r' f → a = b) :
    Nat.card A ≤ Erdos1160.g n * Nat.card C := by
  have := (OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.classes_finite n).to_subtype
  let q (a : A) : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = n} :=
    ⟨_, X a, hN a, rfl⟩
  simpa [Erdos1160.g] using Nat.card_le_card_of_injective (fun a => (q a, code a _ ((inducedFunctor FiniteGrp.toGrp).mapIso
    (Classical.choice (Quotient.exact (congrArg Subtype.val (Function.invFun_eq (f := q) ⟨a, rfl⟩).symm)))).groupIsoToMulEquiv))
    fun a b h => sep a b _ _ _ _ (congrArg (Function.invFun q) (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2

end Erdos1160.PresentationCount

namespace Erdos1160Growth

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

theorem double_zero {k : ℕ} (v : Fin k → ZMod 2) : v + v = 0 := by
  funext j
  exact (show ∀ x : ZMod 2, x + x = 0 by decide) (v j)

/-- The central extension built from an arbitrary biadditive map, as pairs (base, fiber). -/
def BilinearExtension (_ : V →+ V →+ W) := V × W

namespace BilinearExtension

variable {B : V →+ V →+ W}

instance : Mul (BilinearExtension B) :=
  ⟨fun x y => (x.1 + y.1, x.2 + y.2 + B x.1 y.1)⟩

instance : One (BilinearExtension B) := ⟨(0, 0)⟩

instance : Inv (BilinearExtension B) :=
  ⟨fun x => (-x.1, -x.2 + B x.1 x.1)⟩

@[simp] theorem mul_base (x y : BilinearExtension B) :
    (x * y).1 = x.1 + y.1 := rfl
@[simp] theorem mul_fiber (x y : BilinearExtension B) :
    (x * y).2 = x.2 + y.2 + B x.1 y.1 := rfl
@[simp] theorem inv_base (x : BilinearExtension B) : (x⁻¹).1 = -x.1 := rfl
@[simp] theorem inv_fiber (x : BilinearExtension B) :
    (x⁻¹).2 = -x.2 + B x.1 x.1 := rfl
@[simp] theorem one_base : (1 : BilinearExtension B).1 = 0 := rfl
@[simp] theorem one_fiber : (1 : BilinearExtension B).2 = 0 := rfl

instance : Group (BilinearExtension B) where
  mul_assoc x y z := by
    apply Prod.ext <;> simp [map_add] <;> abel
  one_mul x := by
    apply Prod.ext <;> simp
  mul_one x := by
    apply Prod.ext <;> simp
  inv_mul_cancel x := by
    apply Prod.ext <;> simp

open scoped commutatorElement

theorem commutator_formula (x y : BilinearExtension B) :
    ⁅x, y⁆ = (0, B x.1 y.1 - B y.1 x.1) := by
  rw [commutatorElement_def]
  apply Prod.ext <;> simp [map_add, map_neg]
  abel

theorem lift_square_eq_of_base_eq {V : Type*} [AddCommGroup V] {s : ℕ}
    {B : V →+ V →+ (Fin s → ZMod 2)} {a b : BilinearExtension B} (h : a.1 = b.1) :
    a * a = b * b := by
  apply Prod.ext
  · simp only [mul_base, h]
  · simp only [mul_fiber, double_zero, zero_add, h]

theorem lift_commutator_eq_of_base_eq {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    {B : V →+ V →+ W} {a b c d : BilinearExtension B}
    (hac : a.1 = c.1) (hbd : b.1 = d.1) :
    ⁅a, b⁆ = ⁅c, d⁆ := by
  rw [commutator_formula, commutator_formula, hac, hbd]

end BilinearExtension

end Erdos1160Growth

open scoped BigOperators commutatorElement

namespace Erdos1160Growth.SharpFamily

abbrev V (d : ℕ) := Fin d → ZMod 2
abbrev Slot (d s : ℕ) := (Σ i : Fin d, Fin i.val) ⊕ Fin (d - s)
abbrev Param (d s : ℕ) := Slot d s → V s

variable {d s : ℕ}

def basis {k : ℕ} (i : Fin k) : V k := Pi.single i 1

def entry (t : Param d s) (i j : Fin d) : V s :=
  if h : j < i then t (.inl ⟨i, ⟨j.val, h⟩⟩)
  else if i = j then
    if hl : i.val < s then basis ⟨i.val, hl⟩
    else t (.inr ⟨i.val - s, by have := i.isLt; omega⟩)
  else 0

theorem entry_fixed {t : Param d s} (i : Fin s) (hs : s ≤ d) :
    entry t (Fin.castLE hs i) (Fin.castLE hs i) = basis i := by
  simp [entry, i.isLt]

theorem entry_upper {t : Param d s} {i j : Fin d} (h : i < j) : entry t i j = 0 := by
  simp [entry, not_lt_of_ge (le_of_lt h), ne_of_lt h]

theorem entry_injective {t u : Param d s} (h : ∀ i j, entry t i j = entry u i j) : t = u := by
  funext k
  rcases k with ⟨i, j⟩ | k
  · let j' : Fin d := ⟨j.val, j.isLt.trans i.isLt⟩
    have hj : j' < i := j.isLt
    simpa [entry, hj, j'] using h i j'
  · have hk : s + k.val < d := by have := k.isLt; omega
    let i : Fin d := ⟨s + k.val, hk⟩
    have hi : ¬ i.val < s := by simp [i]
    simpa [entry, hi, i] using h i i

def form (t : Param d s) : V d →+ V d →+ V s :=
  .mk' (fun a => .mk' (fun b k => ∑ i, ∑ j, a i * b j * entry t i j k) fun b c => by
    funext k; simp [mul_add, add_mul, Finset.sum_add_distrib]) fun a b => by
    ext c k; simp [add_mul, Finset.sum_add_distrib]

abbrev G (t : Param d s) := BilinearExtension (form t)

def gen (t : Param d s) (i : Fin d) : G t := (basis i, 0)
def Z (t : Param d s) (z : V s) : G t := (0, z)

lemma eval_basis (t : Param d s) (i j : Fin d) :
    form t (basis i) (basis j) = entry t i j := by
  funext k
  change (∑ a, ∑ b, basis i a * basis j b * entry t a b k) = _
  simp [basis, Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq']

theorem gen_sq (t : Param d s) (i : Fin d) : gen t i * gen t i = Z t (entry t i i) := by
  apply Prod.ext
  · exact double_zero (basis i)
  · change 0 + 0 + form t (basis i) (basis i) = entry t i i
    rw [zero_add, zero_add, eval_basis]

theorem gen_comm (t : Param d s) (i j : Fin d) (h : j < i) :
    ⁅gen t i, gen t j⁆ = Z t (entry t i j) := by
  rw [BilinearExtension.commutator_formula]
  apply Prod.ext
  · rfl
  · change form t (basis i) (basis j) - form t (basis j) (basis i) = _
    rw [eval_basis, eval_basis, entry_upper h, sub_zero]
    rfl

theorem Z_add (t : Param d s) (u v : V s) : Z t (u + v) = Z t u * Z t v :=
  Prod.ext (add_zero 0).symm (by show u + v = u + v + form t 0 0; simp)

/-- Two homomorphisms from different presentations that agree on all coordinate fibers
agree on every element of the common central vector space. -/
theorem map_Z_agree {R : Type*} [Group R] {t u : Param d s}
    (e : G t →* R) (f : G u →* R)
    (h : ∀ i : Fin s, e (Z t (basis i)) = f (Z u (basis i))) (w : V s) :
    e (Z t w) = f (Z u w) := by
  have hz : e (Z t 0) = f (Z u 0) := e.map_one.trans f.map_one.symm
  induction w using Pi.single_induction with
  | zero => exact hz
  | add a b ha hb => rw [Z_add, Z_add, map_mul, map_mul, ha, hb]
  | single i x =>
    have bit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases bit x with rfl | rfl
    · simpa only [Pi.single_zero] using hz
    · exact h i

/-- Projecting the images of the d generators into the elementary abelian quotient
gives a complete code for presentations mapping isomorphically into one fixed target. -/
theorem recover_of_equal_base (hs : s ≤ d) (t u r : Param d s)
    (e : G t ≃* G r) (f : G u ≃* G r)
    (h : ∀ i : Fin d, (e (gen t i)).1 = (f (gen u i)).1) : t = u := by
  have hsquare (i : Fin d) : e (Z t (entry t i i)) = f (Z u (entry u i i)) := by
    rw [← gen_sq, ← gen_sq, map_mul, map_mul]
    exact BilinearExtension.lift_square_eq_of_base_eq (h i)
  have hfix (i : Fin s) : e (Z t (basis i)) = f (Z u (basis i)) := by
    simpa only [entry_fixed i hs] using hsquare (Fin.castLE hs i)
  have recover {v w : V s} (hv : e (Z t v) = f (Z u w)) : v = w :=
    congrArg Prod.snd (f.injective ((map_Z_agree e.toMonoidHom f.toMonoidHom hfix v).symm.trans hv))
  apply entry_injective
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [entry_upper hij, entry_upper hij]
  · exact recover (hsquare i)
  · apply recover
    rw [← gen_comm t i j hji, ← gen_comm u i j hji, map_commutatorElement, map_commutatorElement]
    exact BilinearExtension.lift_commutator_eq_of_base_eq (h i) (h j)

private instance {d s : ℕ} (t : Param d s) : Finite (G t) := inferInstanceAs (Finite (V d × V s))

private def bundled {d s : ℕ} (t : Param d s) : FiniteGrp.{0} := FiniteGrp.of (G t)

private theorem bundled_order {d s : ℕ} (t : Param d s) : Nat.card (bundled t) = 2 ^ (d + s) :=
  (Nat.card_prod (V d) (V s)).trans (by simp [pow_add])

theorem slot_card : Nat.card (Slot d s) = d * (d - 1) / 2 + (d - s) := by
  simp [Slot, (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d).trans (Finset.sum_range_id d)]

/-- Lower bound from the explicit family with s diagonal squares fixed to a
fiber basis, raised to the 27th power against an exponent inequality. -/
theorem converted_bound {d s : ℕ} (hs : s ≤ d)
    (h : 2 * (d + s) ^ 3 + d * d * 27 ≤ s * (d * (d - 1) / 2 + (d - s)) * 27 + 13 * (d + s) ^ 2) :
    2 ^ (2 * (d + s) ^ 3) ≤ Erdos1160.g (2 ^ (d + s)) ^ 27 * 2 ^ (13 * (d + s) ^ 2) := by
  have h1 := Nat.pow_le_pow_left (Erdos1160.PresentationCount.card_le_of_relative_codes bundled
    bundled_order (fun a r (e : bundled a ≃* bundled r) i => (e (gen a i) : G r).1)
    fun a b r _ e f h h' => by subst h; exact recover_of_equal_base hs a b r e f (congrFun h')) 27
  simp only [slot_card, Nat.card_fun, Nat.card_zmod, Nat.card_fin, mul_pow, ← pow_mul] at h1
  have h2 := Nat.pow_le_pow_right two_pos h
  rw [pow_add, pow_add] at h2
  exact Nat.le_of_mul_le_mul_right (h2.trans ((Nat.mul_le_mul_right _ h1).trans_eq (mul_right_comm ..)))
    (by positivity)

end Erdos1160Growth.SharpFamily

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  refine Filter.eventually_atTop.2 ⟨10, fun m hm => ?_⟩
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 3 ∧ m = 2 * j + r + 1 + (j + r) :=
    ⟨(m - 1 - 2 * ((2 * m + 1) % 3)) / 3, (2 * m + 1) % 3, by omega, by omega⟩
  apply Erdos1160Growth.SharpFamily.converted_bound (by omega)
  have hT := Nat.div_mul_cancel (Nat.even_mul_pred_self (2 * j + r + 1)).two_dvd
  rw [Nat.add_sub_cancel] at hT ⊢
  generalize (2 * j + r + 1) * (2 * j + r) / 2 = T at hT ⊢
  rw [show 2 * j + r + 1 - (j + r) = j + 1 by omega]
  interval_cases r <;> nlinarith [hT]
