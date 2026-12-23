import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H2_R1
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Setoid.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Proof of `Erdos1160.erdos_1160.R1.H2.R1.H3.R2.H2.R1.H3`

Proves `g (2 ^ a * p) ≤ g (2 ^ m)` for every `a ≥ 2` and every prime `p ≥ 9` with `p > 2 ^ a`,
across all `m` with `2^(m-1) < 2^a * p < 2^m`.

Uses the exact Sylow–Schur–Zassenhaus bound `g (2^a * p) ≤ g (2^a) * 2^a` via
`|Hom(S, C)| ≤ |S ⧸ commutator S|`:
* `a = 2`: `g (4 * p) ≤ 2 * 4 = 8 ≤ g (2^6)` (8 explicit abelian groups of order 64).
* `a = 3`: classifying the 5 groups of order 8 (3 abelian, 2 non-abelian with abelianization
  of size `≤ 4`) gives `g (8 * p) ≤ 3 * 8 + 2 * 4 = 32 = 2^5 ≤ g (2^7)`.
* `a = 4`: `g 16 ≤ g 8 * 2^12 ≤ 5 * 2^12`, so `g (16 * p) ≤ 5 * 2^16 ≤ 2^19 ≤ g (2^9)`.
* `a = 5, 6, 7`: `sharp_parameter_lower` at `(7, 4), (8, 5), (9, 6)`.
* `a ≥ 8`: `higman_lower_all` with `m ≥ 2 * a + 1`.

The class-two bilinear-extension lower bound in `Erdos1160Growth.SharpFamily` is reused verbatim
from `proofs/Erdos1160.erdos_1160.variants.sum.R3.H2.R2.H3.lean` (adapted from
`proofs/Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H1.lean`).
-/

namespace Erdos1160.PresentationCount

open CategoryTheory

theorem card_le_of_relative_codes {A C : Type*} [Finite A] [Finite C] {n : ℕ}
    (X : A → FiniteGrp.{0}) (hN : ∀ a, Nat.card (X a) = n)
    (code : ∀ a b : A, (X a ≃* X b) → C)
    (sep : ∀ (a b r : A) (e : X a ≃* X r) (f : X b ≃* X r),
      code a r e = code b r f → a = b) :
    Nat.card A ≤ Erdos1160.g n * Nat.card C := by
  classical
  let S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  let G (c : S) : FiniteGrp.{0} := c.property.choose
  have rep (c : S) : Nat.card (G c) = n ∧ Quotient.mk _ (G c) = c.val :=
    c.property.choose_spec
  -- A labeled multiplication table determines the isomorphism class.
  let label (c : S) : G c ≃ Fin n := (Finite.equivFin _).trans (finCongr (rep c).1)
  let table (c : S) (x y : Fin n) := label c ((label c).symm x * (label c).symm y)
  have table_inj : Function.Injective table := by
    intro c d h
    let e : G c ≃* G d :=
      { (label c).trans (label d).symm with
        map_mul' := fun x y => by
          change (label d).symm (label c (x * y)) =
            (label d).symm (label c x) * (label d).symm (label c y)
          apply (label d).injective
          simpa [table] using congrFun (congrFun h (label c x)) (label c y) }
    apply Subtype.ext
    rw [← (rep c).2, ← (rep d).2]
    exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) e.toGrpIso⟩
  let : Finite S := Finite.of_injective table table_inj
  let cls (a : A) : S := ⟨Quotient.mk _ (X a), X a, hN a, rfl⟩
  -- Store the class and the code of a comparison with a representative in the family.
  let representative (c : Set.range cls) : A := c.property.choose
  let mark (c : Set.range cls) (a : A) (h : cls a = c.val) : C :=
    code a (representative c) (((inducedFunctor FiniteGrp.toGrp).mapIso
      (Classical.choice (Quotient.exact (congrArg Subtype.val
        (h.trans c.property.choose_spec.symm))))).groupIsoToMulEquiv)
  let encode (a : A) : S × C := (cls a, mark ⟨cls a, a, rfl⟩ a rfl)
  have injective : Function.Injective encode := by
    intro a b h
    have hc : cls a = cls b := congrArg Prod.fst h
    have hm := congrArg Prod.snd h
    change mark ⟨cls a, a, rfl⟩ a rfl = mark ⟨cls b, b, rfl⟩ b rfl at hm
    have hr : (⟨cls a, a, rfl⟩ : Set.range cls) = ⟨cls b, b, rfl⟩ := Subtype.ext hc
    have hm' : mark ⟨cls a, a, rfl⟩ a rfl = mark ⟨cls a, a, rfl⟩ b hc.symm := by
      have step (c : Set.range cls) (he : (⟨cls a, a, rfl⟩ : Set.range cls) = c)
          (hb : cls b = c.val) : mark ⟨cls a, a, rfl⟩ b hc.symm = mark c b hb := by
        subst c
        rfl
      exact hm.trans (step _ hr rfl).symm
    exact sep _ _ _ _ _ hm'
  change Nat.card A ≤ S.ncard * Nat.card C
  simpa only [Nat.card_prod, Nat.card_coe_set_eq] using
    Nat.card_le_card_of_injective encode injective

end Erdos1160.PresentationCount

namespace Erdos1160Growth

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- The central extension built from an arbitrary biadditive map, with two visible coordinates. -/
structure BilinearExtension (B : V →+ V →+ W) where
  base : V
  fiber : W

namespace BilinearExtension

variable {B : V →+ V →+ W}

theorem ext {x y : BilinearExtension B} (hb : x.base = y.base) (hf : x.fiber = y.fiber) : x = y := by
  cases x
  cases y
  simp_all

instance : Mul (BilinearExtension B) :=
  ⟨fun x y => ⟨x.base + y.base, x.fiber + y.fiber + B x.base y.base⟩⟩

instance : One (BilinearExtension B) := ⟨⟨0, 0⟩⟩

instance : Inv (BilinearExtension B) :=
  ⟨fun x => ⟨-x.base, -x.fiber + B x.base x.base⟩⟩

@[simp] theorem mul_base (x y : BilinearExtension B) :
    (x * y).base = x.base + y.base := rfl
@[simp] theorem mul_fiber (x y : BilinearExtension B) :
    (x * y).fiber = x.fiber + y.fiber + B x.base y.base := rfl
@[simp] theorem inv_base (x : BilinearExtension B) : (x⁻¹).base = -x.base := rfl
@[simp] theorem inv_fiber (x : BilinearExtension B) :
    (x⁻¹).fiber = -x.fiber + B x.base x.base := rfl
@[simp] theorem one_base : (1 : BilinearExtension B).base = 0 := rfl
@[simp] theorem one_fiber : (1 : BilinearExtension B).fiber = 0 := rfl

instance : Group (BilinearExtension B) where
  mul_assoc x y z := by
    apply BilinearExtension.ext <;> simp [map_add] <;> abel
  one_mul x := by
    apply BilinearExtension.ext <;> simp
  mul_one x := by
    apply BilinearExtension.ext <;> simp
  inv_mul_cancel x := by
    apply BilinearExtension.ext <;> simp

def coordinateEquiv (B : V →+ V →+ W) : BilinearExtension B ≃ V × W where
  toFun x := (x.base, x.fiber)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card (B : V →+ V →+ W) :
    Nat.card (BilinearExtension B) = Nat.card V * Nat.card W := by
  rw [Nat.card_congr (coordinateEquiv B), Nat.card_prod]

open scoped commutatorElement

theorem commutator_formula (x y : BilinearExtension B) :
    ⁅x, y⁆ = ⟨0, B x.base y.base - B y.base x.base⟩ := by
  rw [commutatorElement_def]
  apply BilinearExtension.ext <;> simp [map_add, map_neg]
  abel

private theorem double_zero {s : ℕ} (w : Fin s → ZMod 2) : w + w = 0 := by
  funext i
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h (w i)

theorem lift_square_eq_of_base_eq {V : Type*} [AddCommGroup V] {s : ℕ}
    {B : V →+ V →+ (Fin s → ZMod 2)} {a b : BilinearExtension B} (h : a.base = b.base) :
    a * a = b * b := by
  apply BilinearExtension.ext
  · simp only [mul_base, h]
  · simp only [mul_fiber, double_zero, zero_add, h]

theorem lift_commutator_eq_of_base_eq {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    {B : V →+ V →+ W} {a b c d : BilinearExtension B}
    (hac : a.base = c.base) (hbd : b.base = d.base) :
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

def form (t : Param d s) : V d →+ V d →+ V s where
  toFun a :=
    { toFun := fun b k => ∑ i, ∑ j, a i * b j * entry t i j k
      map_zero' := by funext k; simp
      map_add' := by
        intro b c
        funext k
        simp [mul_add, add_mul, Finset.sum_add_distrib] }
  map_zero' := by ext b k; simp
  map_add' := by
    intro a b
    ext c k
    simp [add_mul, Finset.sum_add_distrib]

abbrev G (t : Param d s) := BilinearExtension (form t)

def gen (t : Param d s) (i : Fin d) : G t := ⟨basis i, 0⟩
def Z (t : Param d s) (z : V s) : G t := ⟨0, z⟩

lemma eval_basis (t : Param d s) (i j : Fin d) :
    form t (basis i) (basis j) = entry t i j := by
  funext k
  change (∑ a, ∑ b, basis i a * basis j b * entry t a b k) = _
  simp [basis, Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq']

theorem double_zero {k : ℕ} (v : V k) : v + v = 0 := by
  funext j
  exact (show ∀ x : ZMod 2, x + x = 0 by decide) (v j)

theorem gen_sq (t : Param d s) (i : Fin d) : gen t i * gen t i = Z t (entry t i i) := by
  apply BilinearExtension.ext
  · exact double_zero (basis i)
  · change 0 + 0 + form t (basis i) (basis i) = entry t i i
    rw [zero_add, zero_add, eval_basis]

theorem gen_comm (t : Param d s) (i j : Fin d) (h : j < i) :
    ⁅gen t i, gen t j⁆ = Z t (entry t i j) := by
  rw [BilinearExtension.commutator_formula]
  apply BilinearExtension.ext
  · rfl
  · change form t (basis i) (basis j) - form t (basis j) (basis i) = _
    rw [eval_basis, eval_basis, entry_upper h, sub_zero]
    rfl

theorem Z_injective (t : Param d s) : Function.Injective (Z t) :=
  fun _ _ h => congrArg BilinearExtension.fiber h

theorem Z_add (t : Param d s) (u v : V s) : Z t (u + v) = Z t u * Z t v := by
  apply BilinearExtension.ext <;> simp [Z]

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
    (h : ∀ i : Fin d, (e (gen t i)).base = (f (gen u i)).base) : t = u := by
  have hsquare (i : Fin d) : e (Z t (entry t i i)) = f (Z u (entry u i i)) := by
    rw [← gen_sq, ← gen_sq, map_mul, map_mul]
    exact BilinearExtension.lift_square_eq_of_base_eq (h i)
  have hfix (i : Fin s) : e (Z t (basis i)) = f (Z u (basis i)) := by
    simpa only [entry_fixed i hs] using hsquare (Fin.castLE hs i)
  have recover {v w : V s} (hv : e (Z t v) = f (Z u w)) : v = w := by
    have hsame := map_Z_agree e.toMonoidHom f.toMonoidHom hfix v
    exact Z_injective u (f.injective (hsame.symm.trans hv))
  apply entry_injective
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [entry_upper hij, entry_upper hij]
  · exact recover (hsquare i)
  · apply recover
    rw [← gen_comm t i j hji, ← gen_comm u i j hji, map_commutatorElement, map_commutatorElement]
    exact BilinearExtension.lift_commutator_eq_of_base_eq (h i) (h j)

theorem triangular_card (d : ℕ) :
    Nat.card ((i : Fin d) × Fin i.val) = d * (d - 1) / 2 := by
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d).trans (Finset.sum_range_id d)

private instance {d s : ℕ} (t : Param d s) : Finite (G t) :=
  Finite.of_equiv _ (BilinearExtension.coordinateEquiv (form t)).symm

private def bundled {d s : ℕ} (t : Param d s) : FiniteGrp.{0} := FiniteGrp.of (G t)

private theorem bundled_order {d s : ℕ} (t : Param d s) : Nat.card (bundled t) = 2 ^ (d + s) := by
  change Nat.card (BilinearExtension (form t)) = _
  rw [BilinearExtension.card]
  simp only [V, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_add]

theorem parameter_card {d s : ℕ} (hs : s ≤ d) :
    Nat.card (Param d s) = 2 ^ (s * (d * (d - 1) / 2 + d - s)) := by
  change Nat.card (Slot d s → Fin s → ZMod 2) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]
  unfold Slot
  rw [Nat.card_sum, triangular_card, Nat.card_fin]
  have h : d * (d - 1) / 2 + (d - s) = d * (d - 1) / 2 + d - s := by omega
  rw [h]

/-- Lower bound from the explicit family with s diagonal squares fixed to a
fiber basis. A comparison with a representative needs only d base vectors
of d bits each. -/
theorem sharp_parameter_lower {d s : ℕ} (hs : s ≤ d) :
    2 ^ (s * (d * (d - 1) / 2 + d - s)) ≤
      Erdos1160.g (2 ^ (d + s)) * 2 ^ (d * d) := by
  let code (a r : Param d s) (e : bundled a ≃* bundled r) (i : Fin d) : V d :=
    (e (gen a i) : G r).base
  have sep (a b r : Param d s) (e : bundled a ≃* bundled r) (f : bundled b ≃* bundled r)
      (h : code a r e = code b r f) : a = b :=
    recover_of_equal_base hs a b r e f (congrFun h)
  have h := Erdos1160.PresentationCount.card_le_of_relative_codes bundled bundled_order code sep
  rw [parameter_card hs] at h
  change _ ≤ _ * Nat.card (Fin d → Fin d → ZMod 2) at h
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul] using h

private theorem converted_bound (m d s : ℕ) (hs : s ≤ d) (horder : d + s = m)
    (hexp : 2 * m ^ 3 + (d * d) * 27 ≤ (s * (d * (d - 1) / 2 + d - s)) * 27 + 12 * m ^ 2) :
    2 ^ (2 * m ^ 3) ≤ Erdos1160.g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := by
  have count := Nat.pow_le_pow_left (sharp_parameter_lower hs) 27
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, horder] at count
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ ((d * d) * 27)) _ (Nat.pow_pos (by decide))
  calc
    2 ^ (2 * m ^ 3) * 2 ^ ((d * d) * 27) = 2 ^ (2 * m ^ 3 + (d * d) * 27) := (pow_add _ _ _).symm
    _ ≤ 2 ^ ((s * (d * (d - 1) / 2 + d - s)) * 27 + 12 * m ^ 2) := Nat.pow_le_pow_right (by decide) hexp
    _ = _ := pow_add _ _ _
    _ ≤ (Erdos1160.g (2 ^ m) ^ 27 * 2 ^ ((d * d) * 27)) * 2 ^ (12 * m ^ 2) :=
      Nat.mul_le_mul_right _ count
    _ = _ := Nat.mul_right_comm _ _ _

private theorem triangle_even (u : ℕ) :
    (2 * u) * (2 * u - 1) / 2 = u * (2 * u - 1) := by
  rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]

private theorem triangle_odd (u : ℕ) :
    (2 * u + 1) * (2 * u + 1 - 1) / 2 = (2 * u + 1) * u := by
  have h : 2 * u + 1 - 1 = 2 * u := by omega
  rw [h, show (2 * u + 1) * (2 * u) = (2 * u + 1) * u * 2 by ring, Nat.mul_div_cancel _ (by decide)]

/-- The sharp cubic and quadratic terms of Higman's lower bound, with all denominators
cleared and a single estimate valid in each of the three residue classes. -/
theorem higman_lower_all (m : ℕ) (hm : 3 ≤ m) :
    2 ^ (2 * m ^ 3) ≤ Erdos1160.g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := by
  let k := m / 3 - 1
  have cases_m : m = 3 * (k + 1) ∨ m = 3 * (k + 1) + 1 ∨ m = 3 * (k + 1) + 2 := by
    dsimp [k]
    omega
  have even_pred : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rcases cases_m with h | h | h
  · apply converted_bound m (2 * (k + 1)) (k + 1) (by omega) (by omega)
    rw [h, triangle_even, even_pred]
    have sub_id : (k + 1) * (2 * k + 1) + 2 * (k + 1) - (k + 1) = (k + 1) * (2 * k + 1) + (k + 1) := by omega
    rw [sub_id]
    exact le_of_eq (by ring)
  · apply converted_bound m (2 * (k + 1)) (k + 2) (by omega) (by omega)
    rw [h, triangle_even, even_pred]
    have sub_id : (k + 1) * (2 * k + 1) + 2 * (k + 1) - (k + 2) = (k + 1) * (2 * k + 1) + k := by omega
    rw [sub_id]
    apply Nat.le.intro (k := 27 * k + 10)
    ring
  · apply converted_bound m (2 * (k + 1) + 1) (k + 2) (by omega) (by omega)
    rw [h, triangle_odd]
    have sub_id : (2 * (k + 1) + 1) * (k + 1) + (2 * (k + 1) + 1) - (k + 2) =
        (2 * (k + 1) + 1) * (k + 1) + (k + 1) := by omega
    rw [sub_id]
    apply Nat.le.intro (k := 18 * k + 23)
    ring

end Erdos1160Growth.SharpFamily

namespace Erdos1160LargePrime

open CategoryTheory

/-- Convert a `MulEquiv` between bundled `FiniteGrp.{0}` objects to a categorical isomorphism. -/
noncomputable def mulEquivToIso {G H : FiniteGrp.{0}} (e : G ≃* H) : G ≅ H where
  hom := FiniteGrp.ofHom e.toMonoidHom
  inv := FiniteGrp.ofHom e.symm.toMonoidHom
  hom_inv_id := by
    ext x
    exact e.symm_apply_apply x
  inv_hom_id := by
    ext x
    exact e.apply_symm_apply x

/-- Convert a categorical isomorphism between bundled `FiniteGrp.{0}` objects to a `MulEquiv`. -/
noncomputable def isoToMulEquiv {G H : FiniteGrp.{0}} (e : G ≅ H) : G ≃* H where
  toFun := e.hom
  invFun := e.inv
  left_inv x := by
    have h := congrFun (congrArg (fun f : G ⟶ G => (f : G → G)) e.hom_inv_id) x
    simpa using h
  right_inv x := by
    have h := congrFun (congrArg (fun f : H ⟶ H => (f : H → H)) e.inv_hom_id) x
    simpa using h
  map_mul' := fun x y => map_mul e.hom.hom.hom x y

/-- Quotient classes of groups of order `n`. -/
def classesOfOrder (n : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = n}

lemma g_eq_ncard (n : ℕ) : Erdos1160.g n = (classesOfOrder n).ncard := rfl

/-- `classesOfOrder n` is finite for every `n : ℕ` (injects into binary tables on `Fin n`). -/
lemma classesOfOrder_finite (n : ℕ) : (classesOfOrder n).Finite := by
  classical
  let rep : classesOfOrder n → FiniteGrp.{0} := fun c => c.property.choose
  have hrep_card : ∀ c, Nat.card (rep c) = n := fun c => c.property.choose_spec.1
  have hrep_mk : ∀ c, Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (rep c) = c.val :=
    fun c => c.property.choose_spec.2
  let eqv : ∀ c, rep c ≃ Fin n := fun c =>
    (Finite.equivFinOfCardEq (hrep_card c))
  let tab : classesOfOrder n → (Fin n → Fin n → Fin n) := fun c i j =>
    eqv c ((eqv c).symm i * (eqv c).symm j)
  have hinj : Function.Injective tab := by
    intro c₁ c₂ htab
    let e : rep c₁ ≃* rep c₂ :=
      { toEquiv := (eqv c₁).trans (eqv c₂).symm
        map_mul' := fun x y => by
          have h := congrFun (congrFun htab (eqv c₁ x)) (eqv c₁ y)
          dsimp only [tab] at h
          simp only [Equiv.symm_apply_apply] at h
          have h' := congrArg (eqv c₂).symm h
          simpa using h' }
    apply Subtype.ext
    rw [← hrep_mk c₁, ← hrep_mk c₂]
    exact Quotient.sound ⟨mulEquivToIso e⟩
  haveI : Finite (classesOfOrder n) := Finite.of_injective tab hinj
  exact Set.toFinite _

lemma g_eq_natCard (n : ℕ) : Erdos1160.g n = Nat.card (classesOfOrder n) := by
  rw [g_eq_ncard, ← Nat.card_coe_set_eq]

/-- Monotonicity of `g` along powers of two, via Lovász cancellation from `R1`. -/
lemma g_pow_two_mono {a b : ℕ} (h : a ≤ b) : Erdos1160.g (2 ^ a) ≤ Erdos1160.g (2 ^ b) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [pow_succ']
    exact ih.trans (OMA.R_Erdos1160_erdos_1160_R1.g_le_g_two_mul _)

/-- Generic fibered bound: if `classesOfOrder n` injects into a sigma type over `classesOfOrder m`
with fibers of size at most `B`, then `g n ≤ g m * B`. -/
lemma g_le_mul_of_sigma_inj {n m B : ℕ}
    (C : classesOfOrder m → Type*)
    [∀ c, Finite (C c)]
    (hB : ∀ c, Nat.card (C c) ≤ B)
    (f : classesOfOrder n → (c : classesOfOrder m) × C c)
    (hf : Function.Injective f) :
    Erdos1160.g n ≤ Erdos1160.g m * B := by
  classical
  haveI : Finite (classesOfOrder m) := (classesOfOrder_finite m).to_subtype
  haveI : Fintype (classesOfOrder m) := Fintype.ofFinite _
  haveI : ∀ c, Fintype (C c) := fun c => Fintype.ofFinite _
  haveI : Finite ((c : classesOfOrder m) × C c) := inferInstance
  rw [g_eq_natCard n, g_eq_natCard m]
  calc
    Nat.card (classesOfOrder n)
      ≤ Nat.card ((c : classesOfOrder m) × C c) := Nat.card_le_card_of_injective f hf
    _ = Fintype.card ((c : classesOfOrder m) × C c) := Nat.card_eq_fintype_card
    _ = ∑ c : classesOfOrder m, Fintype.card (C c) := Fintype.card_sigma
    _ ≤ ∑ _c : classesOfOrder m, B := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [← Nat.card_eq_fintype_card]
        exact hB c
    _ = Fintype.card (classesOfOrder m) * B := by simp
    _ = Nat.card (classesOfOrder m) * B := by rw [Nat.card_eq_fintype_card]

/-- Covering bound into `Nat.card ι`. -/
lemma g_le_of_inj {n : ℕ} {ι : Type*} [Finite ι]
    (f : classesOfOrder n → ι) (hf : Function.Injective f) :
    Erdos1160.g n ≤ Nat.card ι := by
  rw [g_eq_natCard n]
  exact Nat.card_le_card_of_injective f hf

/-- Every group of order `2 ^ a` is generated by `a` elements (with repetitions allowed). -/
lemma exists_gen_tuple_two_pow {G : Type*} [Group G] [Finite G] {a : ℕ}
    (hcard : Nat.card G = 2 ^ a) :
    ∃ gen : Fin a → G, Subgroup.closure (Set.range gen) = ⊤ := by
  classical
  have aux : ∀ k : ℕ, ∀ H : Subgroup G, 2 ^ (a - k) ≤ Nat.card H →
      ∃ v : Fin k → G, H ⊔ Subgroup.closure (Set.range v) = ⊤ := by
    intro k
    induction k with
    | zero =>
      intro H hH
      refine ⟨Fin.elim0, ?_⟩
      simp only [Set.range_eq_empty, Subgroup.closure_empty, sup_bot_eq]
      haveI : Fintype G := Fintype.ofFinite G
      haveI : Fintype H := Fintype.ofFinite H
      have hle : Nat.card H ≤ Nat.card G := Subgroup.card_le_card_group H
      have heq : Nat.card H = Nat.card G := by
        rw [Nat.sub_zero] at hH
        omega
      exact Subgroup.eq_top_of_card_eq H (by simpa only [Nat.card_eq_fintype_card] using heq)
    | succ k ih =>
      intro H hH
      by_cases htop : H = ⊤
      · exact ⟨fun _ => 1, by simp [htop]⟩
      · have hex : ∃ x : G, x ∉ H := by
          by_contra hall
          push_neg at hall
          exact htop (eq_top_iff.mpr fun x _ => hall x)
        rcases hex with ⟨x, hx⟩
        let H' : Subgroup G := H ⊔ Subgroup.closure {x}
        have hlt : H < H' := lt_of_le_of_ne le_sup_left fun heq => by
          have hx' : x ∈ H' := Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_singleton x))
          exact hx (heq ▸ hx')
        have hdvd : Nat.card H ∣ Nat.card H' := Subgroup.card_dvd_of_le hlt.le
        have hpos : 0 < Nat.card H := Nat.card_pos
        have hclt : Nat.card H < Nat.card H' := by
          haveI : Fintype H := Fintype.ofFinite H
          haveI : Fintype H' := Fintype.ofFinite H'
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Set.card_lt_card hlt
        rcases hdvd with ⟨q, hq⟩
        have hq2 : 2 ≤ q := by nlinarith
        have h2 : 2 * Nat.card H ≤ Nat.card H' := by nlinarith
        have hH' : 2 ^ (a - k) ≤ Nat.card H' := by
          by_cases hka : k + 1 ≤ a
          · have hsub : a - k = (a - (k + 1)) + 1 := by omega
            rw [hsub, pow_succ']
            exact (Nat.mul_le_mul_left 2 hH).trans h2
          · have hsub : a - k = 0 := by omega
            rw [hsub, pow_zero]
            exact Nat.card_pos
        rcases ih H' hH' with ⟨v, hv⟩
        refine ⟨Fin.cons x v, ?_⟩
        have hrange : Set.range (Fin.cons x v : Fin (k + 1) → G) = {x} ∪ Set.range v := by
          ext y
          simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro ⟨i, rfl⟩
            refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
          · rintro (rfl | ⟨j, rfl⟩)
            · exact ⟨0, rfl⟩
            · exact ⟨j.succ, rfl⟩
        rw [hrange, Subgroup.closure_union, ← sup_assoc]
        exact hv
  have h0 : 2 ^ (a - a) ≤ Nat.card (⊥ : Subgroup G) := by simp
  rcases aux a ⊥ h0 with ⟨gen, hgen⟩
  exact ⟨gen, by simpa using hgen⟩

private lemma mem_or_index_two {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    (hidx : N.index = 2) {x : G} (hx : x ∉ N) (g : G) :
    g ∈ N ∨ g * x⁻¹ ∈ N := by
  classical
  by_cases hg : g ∈ N
  · exact Or.inl hg
  · right
    letI : Fintype (G ⧸ N) := Fintype.ofFinite _
    have hfin : Fintype.card (G ⧸ N) = 2 := by
      rw [← Nat.card_eq_fintype_card]; exact hidx
    have hxne : (x : G ⧸ N) ≠ 1 := fun h => hx ((QuotientGroup.eq_one_iff x).mp h)
    have hgne : (g : G ⧸ N) ≠ 1 := fun h => hg ((QuotientGroup.eq_one_iff g).mp h)
    have heq : (g : G ⧸ N) = (x : G ⧸ N) := by
      by_contra hne
      have h3 : ({1, (x : G ⧸ N), (g : G ⧸ N)} : Finset (G ⧸ N)).card = 3 := by
        simp [Ne.symm hxne, Ne.symm hgne, Ne.symm hne]
      have hle : ({1, (x : G ⧸ N), (g : G ⧸ N)} : Finset (G ⧸ N)).card ≤ Fintype.card (G ⧸ N) :=
        Finset.card_le_univ _
      omega
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, heq, mul_inv_cancel]

private lemma mul_self_mem_index_two {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    (hidx : N.index = 2) (x : G) : x * x ∈ N := by
  letI : Fintype (G ⧸ N) := Fintype.ofFinite _
  have hfin : Fintype.card (G ⧸ N) = 2 := by
    rw [← Nat.card_eq_fintype_card]; exact hidx
  have h2 : x ^ 2 ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hfin]
    exact pow_card_eq_one (x := (x : G ⧸ N))
  simpa [sq] using h2

/-- Index-2 isomorphism recovery: two groups with normal index-2 subgroups `N₁, N₂`,
elements `xᵢ ∉ Nᵢ`, and an isomorphism `e : N₁ ≃* N₂` intertwining conjugation by `xᵢ`
and mapping `x₁ ^ 2` to `x₂ ^ 2` are isomorphic. -/
lemma index_two_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    {N₁ : Subgroup G₁} {N₂ : Subgroup G₂} [hN₁ : N₁.Normal] [hN₂ : N₂.Normal]
    (hidx₁ : N₁.index = 2) (hidx₂ : N₂.index = 2)
    {x₁ : G₁} {x₂ : G₂} (hx₁ : x₁ ∉ N₁) (hx₂ : x₂ ∉ N₂)
    (e : N₁ ≃* N₂)
    (hconj : ∀ n : N₁, (e ⟨x₁ * n.1 * x₁⁻¹, hN₁.conj_mem n.1 n.2 x₁⟩ : G₂) =
        x₂ * (e n : G₂) * x₂⁻¹)
    (hsq : (e ⟨x₁ * x₁, mul_self_mem_index_two hidx₁ x₁⟩ : G₂) = x₂ * x₂) :
    Nonempty (G₁ ≃* G₂) := by
  classical
  have hx₁_sq : x₁ * x₁ ∈ N₁ := mul_self_mem_index_two hidx₁ x₁
  let f : G₁ → G₂ := fun g =>
    if hg : g ∈ N₁ then (e ⟨g, hg⟩ : G₂)
    else (e ⟨g * x₁⁻¹, (mem_or_index_two hidx₁ hx₁ g).resolve_left hg⟩ : G₂) * x₂
  have hf_mem : ∀ (n : N₁), f n = (e n : G₂) := fun n => by simp [f, n.2]
  have hf_coset : ∀ (n : N₁), f (n * x₁) = (e n : G₂) * x₂ := fun n => by
    have hnot : (n : G₁) * x₁ ∉ N₁ := fun h =>
      hx₁ (by simpa using N₁.mul_mem (N₁.inv_mem n.2) h)
    simp only [f, hnot, ↓reduceDIte, mul_inv_cancel_right]
  have hmul : ∀ a b : G₁, f (a * b) = f a * f b := by
    intro a b
    rcases mem_or_index_two hidx₁ hx₁ a with ha | ha <;>
      rcases mem_or_index_two hidx₁ hx₁ b with hb | hb
    · rw [show a = (⟨a, ha⟩ : N₁) from rfl, show b = (⟨b, hb⟩ : N₁) from rfl,
        ← N₁.coe_mul, hf_mem, hf_mem, hf_mem, map_mul, N₂.coe_mul]
    · let na : N₁ := ⟨a, ha⟩
      let nb : N₁ := ⟨b * x₁⁻¹, hb⟩
      have hb_eq : b = (nb : G₁) * x₁ := by simp [nb]
      rw [hb_eq, show a = (na : G₁) from rfl, ← mul_assoc, ← N₁.coe_mul,
        hf_coset, hf_mem, hf_coset, map_mul, N₂.coe_mul, mul_assoc]
    · let na : N₁ := ⟨a * x₁⁻¹, ha⟩
      let nb : N₁ := ⟨b, hb⟩
      have ha_eq : a = (na : G₁) * x₁ := by simp [na]
      let cnb : N₁ := ⟨x₁ * nb.1 * x₁⁻¹, hN₁.conj_mem nb.1 nb.2 x₁⟩
      have hab : a * b = ((na * cnb : N₁) : G₁) * x₁ := by
        rw [ha_eq]
        simp only [Subgroup.coe_mul, cnb, nb]
        group
      rw [hab, hf_coset, ha_eq, hf_coset, show b = (nb : G₁) from rfl, hf_mem,
        map_mul, N₂.coe_mul, hconj nb]
      group
    · let na : N₁ := ⟨a * x₁⁻¹, ha⟩
      let nb : N₁ := ⟨b * x₁⁻¹, hb⟩
      have ha_eq : a = (na : G₁) * x₁ := by simp [na]
      have hb_eq : b = (nb : G₁) * x₁ := by simp [nb]
      let cnb : N₁ := ⟨x₁ * nb.1 * x₁⁻¹, hN₁.conj_mem nb.1 nb.2 x₁⟩
      let sq₁ : N₁ := ⟨x₁ * x₁, hx₁_sq⟩
      have hab : a * b = ((na * cnb * sq₁ : N₁) : G₁) := by
        rw [ha_eq, hb_eq]
        simp only [Subgroup.coe_mul, cnb, sq₁]
        group
      rw [hab, hf_mem, ha_eq, hb_eq, hf_coset, hf_coset,
        map_mul, map_mul, N₂.coe_mul, N₂.coe_mul, hconj nb, hsq]
      group
  let φ : G₁ →* G₂ := ⟨⟨f, by simpa using hf_mem 1⟩, hmul⟩
  have hsurj : Function.Surjective φ := by
    intro y
    rcases mem_or_index_two hidx₂ hx₂ y with hy | hy
    · refine ⟨(e.symm ⟨y, hy⟩ : G₁), ?_⟩
      change f (e.symm ⟨y, hy⟩ : N₁) = y
      rw [hf_mem]
      simp
    · refine ⟨(e.symm ⟨y * x₂⁻¹, hy⟩ : G₁) * x₁, ?_⟩
      change f ((e.symm ⟨y * x₂⁻¹, hy⟩ : N₁) * x₁) = y
      rw [hf_coset]
      simp
  have hcard_eq : Nat.card G₁ = Nat.card G₂ := by
    have h1 := N₁.card_mul_index
    have h2 := N₂.card_mul_index
    have he : Nat.card N₁ = Nat.card N₂ := Nat.card_congr e.toEquiv
    rw [hidx₁] at h1
    rw [hidx₂] at h2
    omega
  letI : Fintype G₁ := Fintype.ofFinite G₁
  letI : Fintype G₂ := Fintype.ofFinite G₂
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).mpr
      ⟨hsurj, by simpa only [Nat.card_eq_fintype_card] using hcard_eq⟩
  exact ⟨MulEquiv.ofBijective φ hbij⟩

private lemma index_two_iso_of_sigma_code {a : ℕ}
    {repA : classesOfOrder (2 ^ a) → FiniteGrp.{0}}
    {genA : ∀ c, Fin a → repA c}
    (hgenA : ∀ c, Subgroup.closure (Set.range (genA c)) = ⊤)
    {G₁ G₂ : Type} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    {N₁ : Subgroup G₁} {N₂ : Subgroup G₂} [hN₁ : N₁.Normal] [hN₂ : N₂.Normal]
    (hidx₁ : N₁.index = 2) (hidx₂ : N₂.index = 2)
    {x₁ : G₁} {x₂ : G₂} (hx₁ : x₁ ∉ N₁) (hx₂ : x₂ ∉ N₂)
    {k₁ k₂ : classesOfOrder (2 ^ a)}
    (e₁ : N₁ ≃* repA k₁) (e₂ : N₂ ≃* repA k₂)
    (conj₁ : N₁ →* N₁) (conj₂ : N₂ →* N₂)
    (hc₁ : ∀ n : N₁, (conj₁ n : G₁) = x₁ * n.1 * x₁⁻¹)
    (hc₂ : ∀ n : N₂, (conj₂ n : G₂) = x₂ * n.1 * x₂⁻¹)
    {d₁ : (Fin a → repA k₁) × repA k₁} {d₂ : (Fin a → repA k₂) × repA k₂}
    (hd₁ : d₁ = (fun i => e₁ (conj₁ (e₁.symm (genA k₁ i))),
              e₁ ⟨x₁ * x₁, mul_self_mem_index_two hidx₁ x₁⟩))
    (hd₂ : d₂ = (fun i => e₂ (conj₂ (e₂.symm (genA k₂ i))),
              e₂ ⟨x₂ * x₂, mul_self_mem_index_two hidx₂ x₂⟩))
    (heq : (⟨k₁, d₁⟩ : (c : classesOfOrder (2 ^ a)) × ((Fin a → repA c) × repA c)) =
           ⟨k₂, d₂⟩) :
    Nonempty (G₁ ≃* G₂) := by
  cases heq
  have hpair := hd₁.symm.trans hd₂
  have hfst : ∀ i : Fin a,
      e₁ (conj₁ (e₁.symm (genA k₁ i))) = e₂ (conj₂ (e₂.symm (genA k₁ i))) := fun i =>
    congrFun (congrArg Prod.fst hpair) i
  have hsnd : e₁ ⟨x₁ * x₁, mul_self_mem_index_two hidx₁ x₁⟩ =
      e₂ ⟨x₂ * x₂, mul_self_mem_index_two hidx₂ x₂⟩ :=
    congrArg Prod.snd hpair
  let e₁₂ : N₁ ≃* N₂ := e₁.trans e₂.symm
  have hhom : (e₁.toMonoidHom.comp conj₁).comp e₁.symm.toMonoidHom =
      (e₂.toMonoidHom.comp conj₂).comp e₂.symm.toMonoidHom := by
    apply MonoidHom.eq_of_eqOn_dense (hgenA k₁)
    rintro _ ⟨i, rfl⟩
    exact hfst i
  have hconj : ∀ n : N₁,
      (e₁₂ ⟨x₁ * n.1 * x₁⁻¹, hN₁.conj_mem n.1 n.2 x₁⟩ : G₂) =
      x₂ * (e₁₂ n : G₂) * x₂⁻¹ := by
    intro n
    have h1 : (⟨x₁ * n.1 * x₁⁻¹, hN₁.conj_mem n.1 n.2 x₁⟩ : N₁) = conj₁ n :=
      Subtype.ext (hc₁ n).symm
    rw [h1]
    have h2 := congrArg (fun φ : repA k₁ →* repA k₁ => (e₂.symm (φ (e₁ n)) : G₂)) hhom
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] at h2
    rw [show (e₁₂ (conj₁ n) : G₂) = (e₂.symm (e₁ (conj₁ n)) : G₂) from rfl, h2, hc₂]
    rfl
  have hsq : (e₁₂ ⟨x₁ * x₁, mul_self_mem_index_two hidx₁ x₁⟩ : G₂) = x₂ * x₂ := by
    have h := congrArg (fun y => (e₂.symm y : G₂)) hsnd
    simpa [e₁₂] using h
  exact index_two_mulEquiv hidx₁ hidx₂ hx₁ hx₂ e₁₂ hconj hsq

/-- One step of the elementary 2-group counting bound: `g (2 ^ (a + 1)) ≤ g (2 ^ a) * 2 ^ ((a + 1) * a)`. -/
lemma g_two_pow_succ_le (a : ℕ) :
    Erdos1160.g (2 ^ (a + 1)) ≤ Erdos1160.g (2 ^ a) * 2 ^ ((a + 1) * a) := by
  classical
  let repA : classesOfOrder (2 ^ a) → FiniteGrp.{0} := fun c => c.property.choose
  have hrepA_card : ∀ c, Nat.card (repA c) = 2 ^ a := fun c => c.property.choose_spec.1
  have hrepA_mk : ∀ c, Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (repA c) = c.val :=
    fun c => c.property.choose_spec.2
  let genA : ∀ c, Fin a → repA c := fun c => (exists_gen_tuple_two_pow (hrepA_card c)).choose
  have hgenA : ∀ c, Subgroup.closure (Set.range (genA c)) = ⊤ :=
    fun c => (exists_gen_tuple_two_pow (hrepA_card c)).choose_spec
  let C : classesOfOrder (2 ^ a) → Type := fun c => (Fin a → repA c) × repA c
  have hC_card : ∀ c, Nat.card (C c) ≤ 2 ^ ((a + 1) * a) := fun c => by
    dsimp only [C]
    rw [Nat.card_prod, Nat.card_fun, hrepA_card c, Nat.card_fin, ← pow_mul, ← pow_add]
    exact le_of_eq (congrArg (2 ^ ·) (by ring))
  let repS : classesOfOrder (2 ^ (a + 1)) → FiniteGrp.{0} := fun c => c.property.choose
  have hrepS_card : ∀ c, Nat.card (repS c) = 2 ^ (a + 1) := fun c => c.property.choose_spec.1
  have hrepS_mk : ∀ c, Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (repS c) = c.val :=
    fun c => c.property.choose_spec.2
  have hex_sub : ∀ c : classesOfOrder (2 ^ (a + 1)),
      ∃ N : Subgroup (repS c), Nat.card N = 2 ^ a := fun c => by
    have hdvd : 2 ^ a ∣ Nat.card (repS c) := by
      rw [hrepS_card c]
      exact Nat.pow_dvd_pow 2 (Nat.le_succ a)
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact Sylow.exists_subgroup_card_pow_prime 2 hdvd
  let Nof : ∀ c, Subgroup (repS c) := fun c => (hex_sub c).choose
  have hN_card : ∀ c, Nat.card (Nof c) = 2 ^ a := fun c => (hex_sub c).choose_spec
  have hN_idx : ∀ c, (Nof c).index = 2 := fun c => by
    have h := (Nof c).card_mul_index
    rw [hN_card c, hrepS_card c, pow_succ] at h
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h
  have hN_norm : ∀ c, (Nof c).Normal := fun c => Subgroup.normal_of_index_eq_two (hN_idx c)
  have : ∀ c, (Nof c).Normal := hN_norm
  have hex_x : ∀ c, ∃ x : repS c, x ∉ Nof c := fun c => by
    by_contra hall
    push_neg at hall
    have htop : Nof c = ⊤ := eq_top_iff.mpr fun x _ => hall x
    have h := hN_idx c
    rw [htop, Subgroup.index_top] at h
    omega
  let xof : ∀ c, repS c := fun c => (hex_x c).choose
  have hx_not : ∀ c, xof c ∉ Nof c := fun c => (hex_x c).choose_spec
  let clsN : classesOfOrder (2 ^ (a + 1)) → classesOfOrder (2 ^ a) := fun c =>
    ⟨Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of (Nof c)),
      ⟨FiniteGrp.of (Nof c), show Nat.card (Nof c) = 2 ^ a from hN_card c, rfl⟩⟩
  have heqv_ex : ∀ c, Nonempty (Nof c ≃* repA (clsN c)) := fun c => by
    have hq : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of (Nof c)) =
        Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (repA (clsN c)) :=
      (hrepA_mk (clsN c)).symm
    rcases Quotient.exact hq with ⟨iso⟩
    exact ⟨isoToMulEquiv iso⟩
  let eof : ∀ c, Nof c ≃* repA (clsN c) := fun c => (heqv_ex c).some
  let conjAut : ∀ c, Nof c →* Nof c := fun c =>
    { toFun := fun n => ⟨xof c * n.1 * (xof c)⁻¹, (hN_norm c).conj_mem n.1 n.2 (xof c)⟩
      map_one' := by ext; simp
      map_mul' := fun u v => by ext; simp [mul_assoc] }
  have hx_sq : ∀ c, xof c * xof c ∈ Nof c := fun c =>
    @mul_self_mem_index_two (repS c) _ _ (Nof c) (hN_norm c) (hN_idx c) (xof c)
  let code : classesOfOrder (2 ^ (a + 1)) → (c : classesOfOrder (2 ^ a)) × C c := fun c =>
    ⟨clsN c,
      (fun i => eof c (conjAut c ((eof c).symm (genA (clsN c) i))),
       eof c ⟨xof c * xof c, hx_sq c⟩)⟩
  apply g_le_mul_of_sigma_inj C hC_card code
  intro c₁ c₂ hcode
  have : (Nof c₁).Normal := hN_norm c₁
  have : (Nof c₂).Normal := hN_norm c₂
  rcases index_two_iso_of_sigma_code hgenA (hN_idx c₁) (hN_idx c₂) (hx_not c₁) (hx_not c₂)
      (eof c₁) (eof c₂) (conjAut c₁) (conjAut c₂) (fun _ => rfl) (fun _ => rfl) rfl rfl hcode
    with ⟨iso⟩
  apply Subtype.ext
  rw [← hrepS_mk c₁, ← hrepS_mk c₂]
  exact Quotient.sound ⟨mulEquivToIso iso⟩

lemma g_one_eq_one : Erdos1160.g 1 ≤ 1 := by
  let f : classesOfOrder 1 → Unit := fun _ => ()
  have hf : Function.Injective f := by
    intro c₁ c₂ _
    have : Subsingleton c₁.property.choose :=
      Finite.card_le_one_iff_subsingleton.mp c₁.property.choose_spec.1.le
    have : Subsingleton c₂.property.choose :=
      Finite.card_le_one_iff_subsingleton.mp c₂.property.choose_spec.1.le
    let e : c₁.property.choose ≃* c₂.property.choose :=
      { toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun x => Subsingleton.elim _ _
        right_inv := fun x => Subsingleton.elim _ _
        map_mul' := fun _ _ => by simp }
    apply Subtype.ext
    rw [← c₁.property.choose_spec.2, ← c₂.property.choose_spec.2]
    exact Quotient.sound ⟨mulEquivToIso e⟩
  simpa using g_le_of_inj f hf

/-- Elementary upper bound `g (2 ^ a) ≤ 2 ^ (a * (a - 1) * (a + 1) / 3)` for all `a : ℕ`. -/
lemma g_two_pow_le (a : ℕ) :
    Erdos1160.g (2 ^ a) ≤ 2 ^ (a * (a - 1) * (a + 1) / 3) := by
  induction a with
  | zero => simpa using g_one_eq_one
  | succ a ih =>
    have hstep := g_two_pow_succ_le a
    calc
      Erdos1160.g (2 ^ (a + 1))
        ≤ Erdos1160.g (2 ^ a) * 2 ^ ((a + 1) * a) := hstep
      _ ≤ 2 ^ (a * (a - 1) * (a + 1) / 3) * 2 ^ ((a + 1) * a) :=
          Nat.mul_le_mul_right _ ih
      _ = 2 ^ (a * (a - 1) * (a + 1) / 3 + (a + 1) * a) := (pow_add _ _ _).symm
      _ = 2 ^ ((a + 1) * a * (a + 2) / 3) := by
          congr 1
          have hdiv3 : 3 ∣ a * (a - 1) * (a + 1) := by
            have h3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
            rcases h3 with h | h | h
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega : 3 ∣ a - 1) _) _
            · exact dvd_mul_of_dvd_right (by omega : 3 ∣ a + 1) _
          have hid : a * (a - 1) * (a + 1) + 3 * ((a + 1) * a) = (a + 1) * a * (a + 2) := by
            cases a with
            | zero => simp
            | succ b => simp only [Nat.add_sub_cancel]; ring
          omega

/-- In a finite cyclic group `C`, at most `d` elements satisfy `x ^ d = 1` (for `d ≥ 1`). -/
lemma card_pow_eq_one_le_of_cyclic {C : Type*} [Group C] [Finite C] [IsCyclic C]
    {d : ℕ} (hd : 0 < d) :
    Nat.card {x : C // x ^ d = 1} ≤ d := by
  classical
  haveI : Fintype C := Fintype.ofFinite C
  let m := Nat.card C
  have hm : 0 < m := Nat.card_pos
  rcases IsCyclic.exists_generator (α := C) with ⟨g, hg⟩
  have hord : orderOf g = m := orderOf_eq_card_of_forall_mem_zpowers hg
  let g_d := Nat.gcd m d
  have hgd_pos : 0 < g_d := Nat.gcd_pos_of_pos_left d hm
  have hgd_le : g_d ≤ d := Nat.gcd_le_right m hd
  let q := m / g_d
  have hmq : q * g_d = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m d)
  let r := d / g_d
  have hdr : r * g_d = d := Nat.div_mul_cancel (Nat.gcd_dvd_right m d)
  have hcop : Nat.Coprime q r := by
    rw [show q = m / Nat.gcd m d from rfl, show r = d / Nat.gcd m d from rfl]
    exact Nat.coprime_div_gcd_div_gcd hgd_pos
  have hex_k : ∀ x : C, ∃ k : ℕ, k < m ∧ g ^ k = x := fun x => by
    rcases mem_powers_iff_mem_zpowers.mpr (hg x) with ⟨k, hk⟩
    refine ⟨k % m, Nat.mod_lt k hm, ?_⟩
    have hgm : g ^ m = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
    calc
      g ^ (k % m) = (g ^ m) ^ (k / m) * g ^ (k % m) := by simp [hgm]
      _ = g ^ (m * (k / m) + k % m) := by rw [pow_add, pow_mul]
      _ = g ^ k := by rw [Nat.div_add_mod]
      _ = x := hk
  let idx : {x : C // x ^ d = 1} → Fin g_d := fun x =>
    let k := (hex_k x.1).choose
    ⟨k / q, by
      have hklt : k < m := (hex_k x.1).choose_spec.1
      rw [← hmq] at hklt
      exact Nat.div_lt_of_lt_mul hklt⟩
  have hinj : Function.Injective idx := by
    intro x₁ x₂ h
    have hq_dvd : ∀ x : {x : C // x ^ d = 1}, q ∣ (hex_k x.1).choose := fun x => by
      have hk := (hex_k x.1).choose_spec.2
      have h1 : g ^ ((hex_k x.1).choose * d) = 1 := by rw [pow_mul, hk, x.2]
      have hdvd0 : orderOf g ∣ (hex_k x.1).choose * d := orderOf_dvd_iff_pow_eq_one.mpr h1
      have hdvd : m ∣ (hex_k x.1).choose * d := by
        rcases hdvd0 with ⟨t, ht⟩
        exact ⟨t, ht.trans (congrArg (· * t) hord)⟩
      have hdvd_mul : q * g_d ∣ ((hex_k x.1).choose * r) * g_d := by
        rcases hdvd with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        calc
          (hex_k x.1).choose * r * g_d = (hex_k x.1).choose * (r * g_d) := by ring
          _ = (hex_k x.1).choose * d := congrArg ((hex_k x.1).choose * ·) hdr
          _ = m * t := ht
          _ = q * g_d * t := congrArg (· * t) hmq.symm
      have hdvd' : q ∣ (hex_k x.1).choose * r :=
        (Nat.mul_dvd_mul_iff_right hgd_pos).mp hdvd_mul
      exact hcop.dvd_of_dvd_mul_right hdvd'
    have hdiv_eq : (hex_k x₁.1).choose / q = (hex_k x₂.1).choose / q := congrArg Fin.val h
    have hk_eq : (hex_k x₁.1).choose = (hex_k x₂.1).choose := by
      have h1 := Nat.mul_div_cancel' (hq_dvd x₁)
      have h2 := Nat.mul_div_cancel' (hq_dvd x₂)
      rw [← h1, ← h2, hdiv_eq]
    apply Subtype.ext
    rw [← (hex_k x₁.1).choose_spec.2, ← (hex_k x₂.1).choose_spec.2, hk_eq]
  exact (Nat.card_le_card_of_injective idx hinj).trans (by rw [Nat.card_fin]; exact hgd_le)

/-- For any finite abelian group `A` and any finite cyclic group `C`, `|Hom(A, C)| ≤ |A|`. -/
lemma card_hom_cyclic_le_of_comm.{u, v} {A : Type u} {C : Type v}
    [CommGroup A] [Finite A] [Group C] [Finite C] [IsCyclic C] :
    Nat.card (A →* C) ≤ Nat.card A := by
  classical
  letI : CommGroup C := IsCyclic.commGroup
  suffices h : ∀ n : ℕ, ∀ (B : Type u) [CommGroup B] [Finite B],
      Nat.card B = n → Nat.card (B →* C) ≤ n from h (Nat.card A) A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B _ _ hB
    have hpos : 0 < n := hB ▸ Nat.card_pos
    by_cases hn1 : n = 1
    · haveI : Subsingleton B := Finite.card_le_one_iff_subsingleton.mp (by omega)
      haveI : Subsingleton (B →* C) := ⟨fun f g => by ext x; rw [Subsingleton.elim x 1, map_one, map_one]⟩
      rw [hn1]
      exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
    · have hgt1 : 1 < n := by omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have : Fact p.Prime := ⟨hp⟩
      letI : Fintype B := Fintype.ofFinite B
      have hdvd : p ∣ Fintype.card B := by
        rw [← Nat.card_eq_fintype_card, hB]
        exact Nat.minFac_dvd n
      rcases exists_prime_orderOf_dvd_card p hdvd with ⟨x, hx⟩
      let N : Subgroup B := Subgroup.zpowers x
      have hNcard : Nat.card N = p := by rw [Nat.card_zpowers, hx]
      have hQmul : Nat.card N * Nat.card (B ⧸ N) = n := by
        change Nat.card N * N.index = n
        rw [Subgroup.card_mul_index, hB]
      have hQlt : Nat.card (B ⧸ N) < n := by
        have hp2 : 2 ≤ p := hp.two_le
        have hqpos : 0 < Nat.card (B ⧸ N) := Nat.card_pos
        rw [hNcard] at hQmul
        nlinarith
      have hQbound : Nat.card (B ⧸ N →* C) ≤ Nat.card (B ⧸ N) :=
        ih (Nat.card (B ⧸ N)) hQlt (B ⧸ N) rfl
      have hNbound : Nat.card (N →* C) ≤ p := by
        let ev : (N →* C) → {c : C // c ^ p = 1} := fun φ =>
          ⟨φ ⟨x, Subgroup.mem_zpowers x⟩, by
            rw [← map_pow]
            have : (⟨x, Subgroup.mem_zpowers x⟩ : N) ^ p = 1 := by
              ext; simp [← hx, pow_orderOf_eq_one]
            rw [this, map_one]⟩
        have hev : Function.Injective ev := by
          intro f g hfg
          ext ⟨y, hy⟩
          rcases Subgroup.mem_zpowers_iff.mp hy with ⟨k, rfl⟩
          have heq : f ⟨x, Subgroup.mem_zpowers x⟩ = g ⟨x, Subgroup.mem_zpowers x⟩ :=
            congrArg Subtype.val hfg
          have hmem : (⟨x ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩ : N) =
              (⟨x, Subgroup.mem_zpowers x⟩ : N) ^ k := by ext; simp
          rw [hmem, map_zpow, map_zpow, heq]
        exact (Nat.card_le_card_of_injective ev hev).trans (card_pow_eq_one_le_of_cyclic hp.pos)
      let res : (B →* C) → (N →* C) := fun φ => φ.comp N.subtype
      have : Finite (B →* C) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
      have : Finite (N →* C) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
      have : Finite (B ⧸ N →* C) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
      letI : Fintype (B →* C) := Fintype.ofFinite _
      letI : Fintype (N →* C) := Fintype.ofFinite _
      letI : Fintype (B ⧸ N →* C) := Fintype.ofFinite _
      have hfib : ∀ ψ : N →* C,
          Nat.card {φ : B →* C // res φ = ψ} ≤ Nat.card (B ⧸ N →* C) := by
        intro ψ
        by_cases hne : Nonempty {φ : B →* C // res φ = ψ}
        · rcases hne with ⟨⟨φ₀, hφ₀⟩⟩
          let diff : {φ : B →* C // res φ = ψ} → (B ⧸ N →* C) := fun φ =>
            QuotientGroup.lift N
              { toFun := fun b => φ.1 b * (φ₀ b)⁻¹
                map_one' := by simp
                map_mul' := fun u v => by
                  simp only [map_mul, mul_inv]
                  exact mul_mul_mul_comm _ _ _ _ }
              (fun b hb => by
                have h1 : φ.1 b = ψ ⟨b, hb⟩ := congrArg (fun f => f ⟨b, hb⟩) φ.2
                have h2 : φ₀ b = ψ ⟨b, hb⟩ := congrArg (fun f => f ⟨b, hb⟩) hφ₀
                simp [h1, h2])
          have hdiff : Function.Injective diff := by
            intro φ₁ φ₂ h
            apply Subtype.ext
            ext b
            have hb := congrArg (fun f : B ⧸ N →* C => f (b : B ⧸ N)) h
            simp only [diff, QuotientGroup.lift_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hb
            exact mul_right_cancel hb
          exact Nat.card_le_card_of_injective diff hdiff
        · haveI : IsEmpty {φ : B →* C // res φ = ψ} := not_nonempty_iff.mp hne
          simp
      calc
        Nat.card (B →* C)
          = Nat.card ((ψ : N →* C) × {φ : B →* C // res φ = ψ}) := by
              refine Nat.card_congr ?_
              exact
                { toFun := fun φ => ⟨res φ, ⟨φ, rfl⟩⟩
                  invFun := fun p => p.2.1
                  left_inv := fun _ => rfl
                  right_inv := fun ⟨ψ, ⟨φ, h⟩⟩ => by subst h; rfl }
        _ = Fintype.card ((ψ : N →* C) × {φ : B →* C // res φ = ψ}) := Nat.card_eq_fintype_card
        _ = ∑ ψ : N →* C, Fintype.card {φ : B →* C // res φ = ψ} := Fintype.card_sigma
        _ ≤ ∑ _ψ : N →* C, Nat.card (B ⧸ N →* C) := by
            refine Finset.sum_le_sum fun ψ _ => ?_
            rw [← Nat.card_eq_fintype_card]
            exact hfib ψ
        _ = Nat.card (N →* C) * Nat.card (B ⧸ N →* C) := by
            simp [Nat.card_eq_fintype_card]
        _ ≤ p * Nat.card (B ⧸ N) := Nat.mul_le_mul hNbound hQbound
        _ = n := by rw [← hNcard, hQmul]

/-- For any finite group `G` and finite cyclic group `C`, `|Hom(G, C)| ≤ |G ⧸ commutator G|`. -/
lemma card_hom_cyclic_le_abelianization {G C : Type*} [Group G] [Finite G]
    [Group C] [Finite C] [IsCyclic C] :
    Nat.card (G →* C) ≤ Nat.card (G ⧸ commutator G) := by
  classical
  letI : CommGroup C := IsCyclic.commGroup
  letI : CommGroup (G ⧸ commutator G) := Abelianization.commGroup G
  let liftF : (G →* C) → (G ⧸ commutator G →* C) := fun φ =>
    QuotientGroup.lift (commutator G) φ (by
      intro x hx
      rw [commutator_eq_closure] at hx
      refine Subgroup.closure_induction (p := fun y _ => φ y = 1)
        (fun y hy => by
          rcases hy with ⟨a, b, rfl⟩
          rw [commutatorElement_def]
          simp only [map_mul, map_inv]
          rw [mul_right_comm (φ a) (φ b), mul_inv_cancel, one_mul, mul_inv_cancel])
        (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
        (fun a _ ha => by simp [ha]) hx)
  have hinj : Function.Injective liftF := by
    intro f g h
    ext x
    exact congrArg (fun k : G ⧸ commutator G →* C => k (x : G ⧸ commutator G)) h
  have : Finite (G ⧸ commutator G →* C) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective liftF hinj).trans card_hom_cyclic_le_of_comm

/-- For any finite group `G` and finite cyclic group `C`, `|Hom(G, C)| ≤ |G|`. -/
lemma card_hom_cyclic_le {G C : Type*} [Group G] [Finite G]
    [Group C] [Finite C] [IsCyclic C] :
    Nat.card (G →* C) ≤ Nat.card G := by
  refine card_hom_cyclic_le_abelianization.trans ?_
  have h := Subgroup.card_mul_index (commutator G)
  have hpos : 0 < Nat.card (commutator G) := Nat.card_pos
  change Nat.card (G ⧸ commutator G) ≤ Nat.card G
  have hidx : (commutator G).index = Nat.card (G ⧸ commutator G) := rfl
  rw [hidx] at h
  exact Nat.le_of_mul_le_mul_left (by nlinarith) hpos

/-- Explicit isomorphism `MulAut (Multiplicative (ZMod n)) ≃* (ZMod n)ˣ` for `n ≠ 0`. -/
def mulAutZModEquivUnits (n : ℕ) [NeZero n] :
    MulAut (Multiplicative (ZMod n)) ≃* (ZMod n)ˣ where
  toFun φ :=
    { val := (φ (Multiplicative.ofAdd 1)).toAdd
      inv := (φ.symm (Multiplicative.ofAdd 1)).toAdd
      val_inv := by
        have h : ∀ k : ZMod n,
            (φ (Multiplicative.ofAdd k)).toAdd = k * (φ (Multiplicative.ofAdd 1)).toAdd := by
          intro k
          have hk : Multiplicative.ofAdd k = (Multiplicative.ofAdd (1 : ZMod n)) ^ k.val := by
            rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
          rw [hk, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
        have h1 := h (φ.symm (Multiplicative.ofAdd 1)).toAdd
        simp only [ofAdd_toAdd, MulEquiv.apply_symm_apply, toAdd_ofAdd] at h1
        rw [mul_comm]
        exact h1.symm
      inv_val := by
        have h : ∀ k : ZMod n,
            (φ.symm (Multiplicative.ofAdd k)).toAdd =
              k * (φ.symm (Multiplicative.ofAdd 1)).toAdd := by
          intro k
          have hk : Multiplicative.ofAdd k = (Multiplicative.ofAdd (1 : ZMod n)) ^ k.val := by
            rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
          rw [hk, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
        have h1 := h (φ (Multiplicative.ofAdd 1)).toAdd
        simp only [ofAdd_toAdd, MulEquiv.symm_apply_apply, toAdd_ofAdd] at h1
        rw [mul_comm]
        exact h1.symm }
  invFun u :=
    { toFun := fun x => Multiplicative.ofAdd (x.toAdd * (u : ZMod n))
      invFun := fun x => Multiplicative.ofAdd (x.toAdd * (u⁻¹ : (ZMod n)ˣ))
      left_inv := fun x => by simp [mul_assoc]
      right_inv := fun x => by simp [mul_assoc]
      map_mul' := fun x y => by simp [add_mul, ofAdd_add] }
  left_inv φ := by
    ext x
    have hk : x = (Multiplicative.ofAdd (1 : ZMod n)) ^ x.toAdd.val := by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    change (Multiplicative.ofAdd (x.toAdd * (φ (Multiplicative.ofAdd 1)).toAdd)) = φ x
    conv_rhs => rw [hk, map_pow]
    apply Multiplicative.toAdd.injective
    simp [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  right_inv u := by
    ext
    simp
  map_mul' φ ψ := by
    ext
    change (φ (ψ (Multiplicative.ofAdd 1))).toAdd =
      (φ (Multiplicative.ofAdd 1)).toAdd * (ψ (Multiplicative.ofAdd 1)).toAdd
    have hk : ψ (Multiplicative.ofAdd 1) =
        (Multiplicative.ofAdd (1 : ZMod n)) ^ (ψ (Multiplicative.ofAdd 1)).toAdd.val := by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    conv_lhs => rw [hk, map_pow]
    simp [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

/-- Any group of order `h * p ^ e` with `p` prime, `1 ≤ e`, and `0 < h < p` splits as a
semidirect product `P ⋊ H` with `|P| = p ^ e` and `|H| = h`. -/
lemma split_unique_sylow {G : Type} [Group G] [Finite G] {h p e : ℕ}
    (hp : p.Prime) (_he : 1 ≤ e) (hh : 0 < h) (hlt : h < p)
    (hcard : Nat.card G = h * p ^ e) :
    ∃ (P H : Subgroup G) (_ : P.Normal),
      Nat.card P = p ^ e ∧ Nat.card H = h ∧ P.IsComplement' H := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fintype G := Fintype.ofFinite G
  let P : Sylow p G := default
  have hcop : Nat.Coprime h p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hh hlt)).symm
  have hfac : (Nat.card G).factorization p = e := by
    rw [hcard, Nat.factorization_mul hh.ne' (pow_ne_zero e hp.ne_zero),
      Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same]
    have hnd : ¬ p ∣ h := Nat.not_dvd_of_pos_of_lt hh hlt
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]
  have hPcard : Nat.card P = p ^ e := by
    rw [P.card_eq_multiplicity, hfac]
  have hPidx : P.toSubgroup.index = h := by
    have hm := P.toSubgroup.card_mul_index
    rw [hPcard, hcard, mul_comm h (p ^ e)] at hm
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) hm
  have hns_dvd : Nat.card (Sylow p G) ∣ h := by
    rw [← hPidx]
    exact P.card_dvd_index
  have hns_mod : Nat.card (Sylow p G) ≡ 1 [MOD p] := card_sylow_modEq_one p G
  have hns_pos : 0 < Nat.card (Sylow p G) := Nat.card_pos
  have hns_le : Nat.card (Sylow p G) ≤ h := Nat.le_of_dvd hh hns_dvd
  have hns_eq : Nat.card (Sylow p G) = 1 := by
    rw [Nat.ModEq] at hns_mod
    have h1 : Nat.card (Sylow p G) % p = Nat.card (Sylow p G) := Nat.mod_eq_of_lt (by omega)
    have h2 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    omega
  haveI : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hns_eq.le
  haveI : P.toSubgroup.Normal := P.normal_of_subsingleton
  have hcop_idx : Nat.Coprime (Nat.card P.toSubgroup) P.toSubgroup.index := by
    rw [hPcard, hPidx]
    exact hcop.symm.pow_left e
  rcases Subgroup.exists_right_complement'_of_coprime hcop_idx with ⟨H, hcomp⟩
  have hHcard : Nat.card H = h := by
    have hm := hcomp.card_mul_card
    rw [hPcard, hcard, mul_comm h (p ^ e)] at hm
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) hm
  exact ⟨P.toSubgroup, H, inferInstance, hPcard, hHcard, hcomp⟩

private lemma semidirect_iso_of_sigma_eq {R₀ : Type} [Group R₀] {h : ℕ}
    {repH : classesOfOrder h → FiniteGrp.{0}} {G₁ G₂ : FiniteGrp.{0}}
    {k₁ k₂ : classesOfOrder h} {φ₁ : repH k₁ →* MulAut R₀} {φ₂ : repH k₂ →* MulAut R₀}
    (heq : (⟨k₁, φ₁⟩ : (c : classesOfOrder h) × (repH c →* MulAut R₀)) = ⟨k₂, φ₂⟩)
    (e₁ : G₁ ≃* SemidirectProduct R₀ (repH k₁) φ₁)
    (e₂ : G₂ ≃* SemidirectProduct R₀ (repH k₂) φ₂) :
    Nonempty (G₁ ≃* G₂) := by
  cases heq
  exact ⟨e₁.trans e₂.symm⟩

/-- Single prime tower step: for any prime `r` and `0 < h < r`, `g (h * r) ≤ g h * h`. -/
lemma g_mul_large_prime_le {h r : ℕ} (hr : r.Prime) (hh : 0 < h) (hlt : h < r) :
    Erdos1160.g (h * r) ≤ Erdos1160.g h * h := by
  classical
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : NeZero r := ⟨hr.ne_zero⟩
  let repH : classesOfOrder h → FiniteGrp.{0} := fun c => c.property.choose
  have hrepH_card : ∀ c, Nat.card (repH c) = h := fun c => c.property.choose_spec.1
  have hrepH_mk : ∀ c, Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (repH c) = c.val :=
    fun c => c.property.choose_spec.2
  let R₀ : Type := Multiplicative (ZMod r)
  haveI : IsCyclic (MulAut R₀) :=
    isCyclic_of_surjective (mulAutZModEquivUnits r).symm (mulAutZModEquivUnits r).symm.surjective
  let C : classesOfOrder h → Type := fun c => (repH c →* MulAut R₀)
  have : ∀ c, Finite (C c) := fun c => Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hC_card : ∀ c, Nat.card (C c) ≤ h := fun c => by
    dsimp only [C]
    exact card_hom_cyclic_le.trans (le_of_eq (hrepH_card c))
  have hdecomp : ∀ c : classesOfOrder (h * r),
      ∃ (ch : classesOfOrder h) (φ : repH ch →* MulAut R₀),
        Nonempty (c.property.choose ≃* SemidirectProduct R₀ (repH ch) φ) := by
    intro c
    let G := c.property.choose
    have hGcard : Nat.card G = h * r ^ 1 := by simpa using c.property.choose_spec.1
    rcases split_unique_sylow hr le_rfl hh hlt hGcard with ⟨P, H, hPN, hPcard, hHcard, hcomp⟩
    have : P.Normal := hPN
    rw [pow_one] at hPcard
    have : IsCyclic P := isCyclic_of_prime_card hPcard
    rcases IsCyclic.exists_generator (α := P) with ⟨g, hg⟩
    have hord : orderOf g = r := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, hPcard]
    let toP : R₀ →* P :=
      { toFun := fun k => g ^ k.toAdd.val
        map_one' := by simp
        map_mul' := fun x y => by
          rw [toAdd_mul, ZMod.val_add]
          have hgr : g ^ r = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
          let s := x.toAdd.val + y.toAdd.val
          calc
            g ^ (s % r) = (g ^ r) ^ (s / r) * g ^ (s % r) := by simp [hgr]
            _ = g ^ (r * (s / r) + s % r) := by rw [pow_add, pow_mul]
            _ = g ^ s := by rw [Nat.div_add_mod]
            _ = g ^ x.toAdd.val * g ^ y.toAdd.val := pow_add g _ _ }
    letI : Fintype P := Fintype.ofFinite P
    let eR : P ≃* R₀ :=
      (MulEquiv.ofBijective toP
        ((Fintype.bijective_iff_injective_and_card toP).mpr ⟨fun x y hxy => by
            have h1 : g ^ x.toAdd.val = g ^ y.toAdd.val := hxy
            have hmod : x.toAdd.val % orderOf g = y.toAdd.val % orderOf g :=
              (pow_inj_mod).mp h1
            rw [hord, Nat.mod_eq_of_lt (ZMod.val_lt x.toAdd),
              Nat.mod_eq_of_lt (ZMod.val_lt y.toAdd)] at hmod
            exact Multiplicative.toAdd.injective (ZMod.val_injective r hmod),
          by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
              Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hPcard]⟩)).symm
    let ch : classesOfOrder h :=
      ⟨Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of H),
        ⟨FiniteGrp.of H, show Nat.card H = h from hHcard, rfl⟩⟩
    have hq : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of H) =
        Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (repH ch) := (hrepH_mk ch).symm
    rcases Quotient.exact hq with ⟨isoH⟩
    let eH : H ≃* repH ch := isoToMulEquiv isoH
    refine ⟨ch, _, ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
      (SemidirectProduct.congr' eR eH)⟩⟩
  let code : classesOfOrder (h * r) → (c : classesOfOrder h) × C c := fun c =>
    ⟨(hdecomp c).choose, (hdecomp c).choose_spec.choose⟩
  apply g_le_mul_of_sigma_inj C hC_card code
  intro c₁ c₂ heq
  rcases semidirect_iso_of_sigma_eq heq
      (hdecomp c₁).choose_spec.choose_spec.some
      (hdecomp c₂).choose_spec.choose_spec.some with ⟨e⟩
  apply Subtype.ext
  rw [← c₁.property.choose_spec.2, ← c₂.property.choose_spec.2]
  exact Quotient.sound ⟨mulEquivToIso e⟩

/-- Conjugating the action of a semidirect product by `c : MulAut N` yields an isomorphic group. -/
def semidirectConjEquiv {N H : Type*} [Group N] [Group H]
    {φ₁ φ₂ : H →* MulAut N} (c : MulAut N)
    (hc : ∀ h : H, φ₂ h = c * φ₁ h * c⁻¹) :
    SemidirectProduct N H φ₁ ≃* SemidirectProduct N H φ₂ where
  toFun x := ⟨c x.left, x.right⟩
  invFun x := ⟨c.symm x.left, x.right⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by
    ext
    · simp [SemidirectProduct.mul_left, hc x.right, MulAut.mul_apply]
    · simp

end Erdos1160LargePrime


namespace Erdos1160R1H2R1H3R2H2R1H3

open CategoryTheory Erdos1160LargePrime
open scoped commutatorElement

/-- Helper extracting `2 ^ e ≤ g (2 ^ m)` from `sharp_parameter_lower` and `g_pow_two_mono`. -/
lemma two_pow_le_g_of_sharp {d s e m : ℕ} (hs : s ≤ d) (hm : d + s ≤ m)
    (hexp : e + d * d ≤ s * (d * (d - 1) / 2 + d - s)) :
    2 ^ e ≤ Erdos1160.g (2 ^ m) := by
  have h1 := Erdos1160Growth.SharpFamily.sharp_parameter_lower hs
  have h2 : 2 ^ e * 2 ^ (d * d) ≤ Erdos1160.g (2 ^ (d + s)) * 2 ^ (d * d) := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) hexp).trans h1
  exact (Nat.le_of_mul_le_mul_right h2 (by positivity)).trans (g_pow_two_mono hm)

private lemma zmod_mulEquiv_of_orderOf_eq {G : Type*} [Group G] [Finite G]
    {n : ℕ} (hn : 0 < n) (hc : Nat.card G = n) {g : G} (ho : orderOf g = n) :
    ∃ e : Multiplicative (ZMod n) ≃* G, e (Multiplicative.ofAdd 1) = g := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let φ : Multiplicative (ZMod n) →* G :=
    { toFun := fun k => g ^ k.toAdd.val
      map_one' := by simp
      map_mul' := fun x y => by
        rw [toAdd_mul, ZMod.val_add]
        have hgn : g ^ n = 1 := by rw [← ho]; exact pow_orderOf_eq_one g
        let s := x.toAdd.val + y.toAdd.val
        calc
          g ^ (s % n) = (g ^ n) ^ (s / n) * g ^ (s % n) := by simp [hgn]
          _ = g ^ (n * (s / n) + s % n) := by rw [pow_add, pow_mul]
          _ = g ^ s := by rw [Nat.div_add_mod]
          _ = g ^ x.toAdd.val * g ^ y.toAdd.val := pow_add g _ _ }
  letI : Fintype G := Fintype.ofFinite G
  have hinj : Function.Injective φ := fun x y hxy => by
    have hmod : x.toAdd.val % orderOf g = y.toAdd.val % orderOf g := pow_inj_mod.mp hxy
    rw [ho, Nat.mod_eq_of_lt (ZMod.val_lt x.toAdd),
      Nat.mod_eq_of_lt (ZMod.val_lt y.toAdd)] at hmod
    exact Multiplicative.toAdd.injective (ZMod.val_injective n hmod)
  have hcard : Fintype.card (Multiplicative (ZMod n)) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hc]
  refine ⟨MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩), ?_⟩
  change g ^ (1 : ZMod n).val = g
  by_cases hn1 : n = 1
  · subst hn1
    have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact Subsingleton.elim _ _
  · have : Fact (1 < n) := ⟨by omega⟩
    rw [ZMod.val_one, pow_one]

/-- Cyclic isomorphism of two groups generated by elements of the same order `n`. -/
lemma mulEquiv_of_orderOf_eq {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    {n : ℕ} (hn : 0 < n) (hc₁ : Nat.card G₁ = n) (hc₂ : Nat.card G₂ = n)
    {g₁ : G₁} {g₂ : G₂} (ho₁ : orderOf g₁ = n) (ho₂ : orderOf g₂ = n) :
    ∃ e : G₁ ≃* G₂, e g₁ = g₂ := by
  rcases zmod_mulEquiv_of_orderOf_eq hn hc₁ ho₁ with ⟨e₁, he₁⟩
  rcases zmod_mulEquiv_of_orderOf_eq hn hc₂ ho₂ with ⟨e₂, he₂⟩
  refine ⟨e₁.symm.trans e₂, ?_⟩
  change e₂ (e₁.symm g₁) = g₂
  rw [← he₁, e₁.symm_apply_apply, he₂]

/-- Unique non-identity element in a group of order 2. -/
lemma eq_of_ne_one_card_two {G : Type*} [Group G] [Finite G] (hc : Nat.card G = 2)
    {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) : x = y := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  have hf : Fintype.card G = 2 := by rw [← Nat.card_eq_fintype_card]; exact hc
  by_contra hne
  have h3 : ({1, x, y} : Finset G).card = 3 := by
    simp [Finset.card_insert_of_notMem, Ne.symm hx, Ne.symm hy, hne]
  have hle : ({1, x, y} : Finset G).card ≤ Fintype.card G := Finset.card_le_univ _
  omega

/-- `g 4 ≤ 2`. -/
lemma g_four_le_two : Erdos1160.g 4 ≤ 2 := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hex : ∀ c : classesOfOrder 4,
      ∃ (N : Subgroup c.property.choose) (x : c.property.choose),
        Nat.card N = 2 ∧ x ∉ N := by
    intro c
    have hdvd : 2 ^ 1 ∣ Nat.card c.property.choose := by
      rw [c.property.choose_spec.1]; decide
    rcases Sylow.exists_subgroup_card_pow_prime 2 hdvd with ⟨N, hN⟩
    rw [pow_one] at hN
    have hex_x : ∃ x : c.property.choose, x ∉ N := by
      by_contra hall; push_neg at hall
      have htop : N = ⊤ := eq_top_iff.mpr fun x _ => hall x
      have hidx := N.card_mul_index
      rw [hN, htop, Subgroup.index_top, c.property.choose_spec.1] at hidx
      omega
    rcases hex_x with ⟨x, hx⟩
    exact ⟨N, x, hN, hx⟩
  let f : classesOfOrder 4 → Bool := fun c =>
    let x := (hex c).choose_spec.choose
    decide (x * x = 1)
  have hf : Function.Injective f := by
    intro c₁ c₂ h
    let N₁ := (hex c₁).choose
    let x₁ := (hex c₁).choose_spec.choose
    have hN₁ : Nat.card N₁ = 2 := (hex c₁).choose_spec.choose_spec.1
    have hx₁ : x₁ ∉ N₁ := (hex c₁).choose_spec.choose_spec.2
    let N₂ := (hex c₂).choose
    let x₂ := (hex c₂).choose_spec.choose
    have hN₂ : Nat.card N₂ = 2 := (hex c₂).choose_spec.choose_spec.1
    have hx₂ : x₂ ∉ N₂ := (hex c₂).choose_spec.choose_spec.2
    have hidx₁ : N₁.index = 2 := by
      have hm := N₁.card_mul_index; rw [hN₁, c₁.property.choose_spec.1] at hm; omega
    have hidx₂ : N₂.index = 2 := by
      have hm := N₂.card_mul_index; rw [hN₂, c₂.property.choose_spec.1] at hm; omega
    have hnorm₁ : N₁.Normal := Subgroup.normal_of_index_eq_two hidx₁
    have hnorm₂ : N₂.Normal := Subgroup.normal_of_index_eq_two hidx₂
    have hex_n : ∀ {K : Type} [Group K] [Finite K], Nat.card K = 2 →
        ∃ u : K, orderOf u = 2 := by
      intro K _ _ hK
      haveI : Fintype K := Fintype.ofFinite K
      have hd : 2 ∣ Fintype.card K := by rw [← Nat.card_eq_fintype_card, hK]
      exact exists_prime_orderOf_dvd_card 2 hd
    rcases hex_n hN₁ with ⟨u₁, hu₁⟩
    rcases hex_n hN₂ with ⟨u₂, hu₂⟩
    rcases mulEquiv_of_orderOf_eq (by decide) hN₁ hN₂ hu₁ hu₂ with ⟨e, _⟩
    have hconj : ∀ n : N₁,
        (e ⟨x₁ * n.1 * x₁⁻¹, hnorm₁.conj_mem n.1 n.2 x₁⟩ : c₂.property.choose) =
        x₂ * (e n : c₂.property.choose) * x₂⁻¹ := by
      intro n
      by_cases hn1 : n = 1
      · subst hn1; simp
      · have hne1 : (⟨x₁ * n.1 * x₁⁻¹, hnorm₁.conj_mem n.1 n.2 x₁⟩ : N₁) ≠ 1 := by
          intro h0
          have h0' : x₁ * n.1 * x₁⁻¹ = 1 := congrArg Subtype.val h0
          apply hn1; ext
          have h1 : x₁ * n.1 = x₁ := by
            have := congrArg (· * x₁) h0'
            simpa [mul_assoc] using this
          exact mul_left_cancel (by simpa using h1 : x₁ * n.1 = x₁ * 1)
        have hleft : (⟨x₁ * n.1 * x₁⁻¹, hnorm₁.conj_mem n.1 n.2 x₁⟩ : N₁) = n :=
          eq_of_ne_one_card_two hN₁ hne1 hn1
        have hen : e n ≠ 1 := fun h0 => hn1 (e.injective (by simpa using h0))
        have hne2 : (⟨x₂ * (e n).1 * x₂⁻¹, hnorm₂.conj_mem (e n).1 (e n).2 x₂⟩ : N₂) ≠ 1 := by
          intro h0
          have h0' : x₂ * (e n).1 * x₂⁻¹ = 1 := congrArg Subtype.val h0
          apply hen; ext
          have h1 : x₂ * (e n).1 = x₂ := by
            have := congrArg (· * x₂) h0'
            simpa [mul_assoc] using this
          exact mul_left_cancel (by simpa using h1 : x₂ * (e n).1 = x₂ * 1)
        have hright : (⟨x₂ * (e n).1 * x₂⁻¹, hnorm₂.conj_mem (e n).1 (e n).2 x₂⟩ : N₂) = e n :=
          eq_of_ne_one_card_two hN₂ hne2 hen
        rw [hleft]
        exact (congrArg Subtype.val hright).symm
    have hsq_iff : x₁ * x₁ = 1 ↔ x₂ * x₂ = 1 := decide_eq_decide.mp h
    have hsq₁ : x₁ * x₁ ∈ N₁ := @mul_self_mem_index_two _ _ _ N₁ hnorm₁ hidx₁ x₁
    have hsq₂ : x₂ * x₂ ∈ N₂ := @mul_self_mem_index_two _ _ _ N₂ hnorm₂ hidx₂ x₂
    have hsq : (e ⟨x₁ * x₁, hsq₁⟩ : c₂.property.choose) = x₂ * x₂ := by
      by_cases h1 : x₁ * x₁ = 1
      · have h2 : x₂ * x₂ = 1 := hsq_iff.mp h1
        have hs1 : (⟨x₁ * x₁, hsq₁⟩ : N₁) = 1 := Subtype.ext h1
        rw [hs1, map_one, h2]; rfl
      · have h2 : x₂ * x₂ ≠ 1 := fun h2' => h1 (hsq_iff.mpr h2')
        have hs1 : (⟨x₁ * x₁, hsq₁⟩ : N₁) ≠ 1 := fun h0 => h1 (congrArg Subtype.val h0)
        have hes1 : e ⟨x₁ * x₁, hsq₁⟩ ≠ 1 := fun h0 => hs1 (e.injective (by simpa using h0))
        have hs2 : (⟨x₂ * x₂, hsq₂⟩ : N₂) ≠ 1 := fun h0 => h2 (congrArg Subtype.val h0)
        exact congrArg Subtype.val (eq_of_ne_one_card_two hN₂ hes1 hs2)
    rcases @index_two_mulEquiv _ _ _ _ _ _ N₁ N₂ hnorm₁ hnorm₂ hidx₁ hidx₂
        x₁ x₂ hx₁ hx₂ e hconj hsq with ⟨iso⟩
    apply Subtype.ext
    rw [← c₁.property.choose_spec.2, ← c₂.property.choose_spec.2]
    exact Quotient.sound ⟨mulEquivToIso iso⟩
  have hle := g_le_of_inj f hf
  rwa [Nat.card_eq_fintype_card, Fintype.card_bool] at hle

/-- Element-order counting invariant `c_k(G) = |{x : G // x ^ k = 1}|`. -/
noncomputable def cPow (k : ℕ) (G : Type*) [Group G] : ℕ :=
  Nat.card {x : G // x ^ k = 1}

lemma cPow_congr {k : ℕ} {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    cPow k G = cPow k H :=
  Nat.card_congr
    { toFun := fun x => ⟨e x.1, by rw [← map_pow, x.2, map_one]⟩
      invFun := fun y => ⟨e.symm y.1, by rw [← map_pow, y.2, map_one]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }

lemma cPow_prod {k : ℕ} {G H : Type*} [Group G] [Group H] :
    cPow k (G × H) = cPow k G * cPow k H := by
  rw [cPow, cPow, cPow, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun x => (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), Prod.ext p.1.2 p.2.2⟩
      left_inv := fun x => rfl
      right_inv := fun p => rfl }

lemma cPow_zmod_pow_two (e j : ℕ) :
    cPow (2 ^ j) (Multiplicative (ZMod (2 ^ e))) = 2 ^ min e j := by
  haveI : NeZero (2 ^ e) := ⟨by positivity⟩
  let s := e - min e j
  have hadd : min e j + s = e := by omega
  let toSub : Fin (2 ^ min e j) → {x : Multiplicative (ZMod (2 ^ e)) // x ^ (2 ^ j) = 1} :=
    fun t => ⟨Multiplicative.ofAdd ((t.1 * 2 ^ s : ℕ) : ZMod (2 ^ e)), by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, ← Nat.cast_mul,
        ZMod.natCast_eq_zero_iff]
      have hd : 2 ^ e ∣ 2 ^ j * 2 ^ s := by
        rw [← pow_add]
        exact Nat.pow_dvd_pow 2 (by omega)
      rw [show 2 ^ j * (t.1 * 2 ^ s) = t.1 * (2 ^ j * 2 ^ s) by ring]
      exact dvd_mul_of_dvd_right hd t.1⟩
  have hbij : Function.Bijective toSub := by
    constructor
    · intro t₁ t₂ h
      have hv := congrArg (fun z => z.1.toAdd.val) h
      simp only [toSub, toAdd_ofAdd] at hv
      have hlt₁ : t₁.1 * 2 ^ s < 2 ^ e :=
        calc
          t₁.1 * 2 ^ s < 2 ^ min e j * 2 ^ s := Nat.mul_lt_mul_of_pos_right t₁.2 (by positivity)
          _ = 2 ^ (min e j + s) := (pow_add _ _ _).symm
          _ = 2 ^ e := congrArg (2 ^ ·) hadd
      have hlt₂ : t₂.1 * 2 ^ s < 2 ^ e :=
        calc
          t₂.1 * 2 ^ s < 2 ^ min e j * 2 ^ s := Nat.mul_lt_mul_of_pos_right t₂.2 (by positivity)
          _ = 2 ^ (min e j + s) := (pow_add _ _ _).symm
          _ = 2 ^ e := congrArg (2 ^ ·) hadd
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by positivity) hv)
    · rintro ⟨x, hx⟩
      have h0 : 2 ^ e ∣ 2 ^ j * x.toAdd.val := by
        have hx' := congrArg Multiplicative.toAdd hx
        rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ← ZMod.natCast_zmod_val x.toAdd,
          ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hx'
        exact hx'
      have hsdvd : 2 ^ s ∣ x.toAdd.val := by
        by_cases hle : e ≤ j
        · have hs0 : s = 0 := by omega
          simp [hs0]
        · have hm : min e j = j := by omega
          have heq : 2 ^ j * 2 ^ s = 2 ^ e := by
            rw [← pow_add, ← hm]; exact congrArg (2 ^ ·) hadd
          have h0' : 2 ^ j * 2 ^ s ∣ 2 ^ j * x.toAdd.val := by
            rcases h0 with ⟨q, hq⟩
            exact ⟨q, hq.trans (congrArg (· * q) heq.symm)⟩
          exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp h0'
      rcases hsdvd with ⟨k, hk⟩
      have hklt : k < 2 ^ min e j := by
        have hxlt : x.toAdd.val < 2 ^ e := ZMod.val_lt x.toAdd
        rw [hk, ← hadd, pow_add, mul_comm (2 ^ min e j)] at hxlt
        exact Nat.lt_of_mul_lt_mul_left hxlt
      refine ⟨⟨k, hklt⟩, Subtype.ext (Multiplicative.toAdd.injective ?_)⟩
      simp only [toSub, toAdd_ofAdd, mul_comm k, ← hk, ZMod.natCast_zmod_val]
  rw [cPow, ← Nat.card_congr (Equiv.ofBijective toSub hbij), Nat.card_fin]

/-- Explicit lower bound `8 ≤ g (2 ^ 6)` via 8 pairwise non-isomorphic abelian groups of order 64. -/
lemma eight_le_g_64 : 8 ≤ Erdos1160.g (2 ^ 6) := by
  let C : ℕ → Type := fun e => Multiplicative (ZMod (2 ^ e))
  let G : Fin 8 → FiniteGrp.{0}
    | ⟨0, _⟩ => FiniteGrp.of (C 6)
    | ⟨1, _⟩ => FiniteGrp.of (C 5 × C 1)
    | ⟨2, _⟩ => FiniteGrp.of (C 4 × C 2)
    | ⟨3, _⟩ => FiniteGrp.of (C 4 × C 1 × C 1)
    | ⟨4, _⟩ => FiniteGrp.of (C 3 × C 3)
    | ⟨5, _⟩ => FiniteGrp.of (C 3 × C 2 × C 1)
    | ⟨6, _⟩ => FiniteGrp.of (C 3 × C 1 × C 1 × C 1)
    | ⟨7, _⟩ => FiniteGrp.of (C 1 × C 1 × C 1 × C 1 × C 1 × C 1)
  have hC : ∀ e, Nat.card (C e) = 2 ^ e := fun e => by
    rw [show C e = Multiplicative (ZMod (2 ^ e)) from rfl,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hof : ∀ (X : Type) [Group X] [Finite X], Nat.card (FiniteGrp.of X) = Nat.card X :=
    fun _ => rfl
  have hcof : ∀ k (X : Type) [Group X] [Finite X], cPow k (FiniteGrp.of X) = cPow k X :=
    fun _ _ => rfl
  have hord : ∀ i : Fin 8, Nat.card (G i) = 2 ^ 6 := fun i => by
    fin_cases i <;> simp only [G, hof, Nat.card_prod, hC] <;> norm_num
  let inv : Fin 8 → ℕ × ℕ × ℕ := fun i => (cPow (2 ^ 1) (G i), cPow (2 ^ 2) (G i), cPow (2 ^ 3) (G i))
  have hinv_inj : Function.Injective inv := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [inv, G, C, hcof, cPow_prod, cPow_zmod_pow_two] at hij <;>
      first | rfl | norm_num at hij
  let mk : Fin 8 → classesOfOrder (2 ^ 6) := fun i =>
    ⟨Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (G i), ⟨G i, hord i, rfl⟩⟩
  have hmk : Function.Injective mk := by
    intro i j hij
    have hq := congrArg Subtype.val hij
    rcases Quotient.exact hq with ⟨iso⟩
    let e := isoToMulEquiv iso
    apply hinv_inj
    exact Prod.ext (cPow_congr e) (Prod.ext (cPow_congr e) (cPow_congr e))
  have : Finite (classesOfOrder (2 ^ 6)) := (classesOfOrder_finite _).to_subtype
  rw [g_eq_natCard]
  simpa [Nat.card_fin] using Nat.card_le_card_of_injective mk hmk

/-- Elementary abelian group of order 8 is isomorphic to `Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)`. -/
lemma mulEquiv_elemAb_eight {G : Type*} [Group G] [Finite G]
    (hc : Nat.card G = 8) (hexp : ∀ x : G, x * x = 1) :
    Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) := by
  classical
  have hcomm : ∀ x y : G, x * y = y * x := fun x y => by
    have hinv : ∀ z : G, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_right (hexp z)
    calc
      x * y = (x * y)⁻¹ := (hinv _).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hinv, hinv]
  letI : Fintype G := Fintype.ofFinite G
  have hpick : ∀ H : Subgroup G, Nat.card H < 8 → ∃ x : G, x ∉ H := fun H hlt => by
    by_contra hall; push_neg at hall
    have htop : H = ⊤ := eq_top_iff.mpr fun x _ => hall x
    have : Nat.card H = 8 := by rw [htop, Subgroup.card_top, hc]
    omega
  rcases hpick ⊥ (by simp) with ⟨e₁, he₁⟩
  let H₁ : Subgroup G := Subgroup.closure {e₁}
  have hH₁_card : Nat.card H₁ ≤ 2 := by
    let s : Fin 2 → G := fun i => if i.1 = 0 then 1 else e₁
    have hmem : ∀ x ∈ H₁, x ∈ Set.range s := fun x hx =>
      Subgroup.closure_induction (p := fun y _ => y ∈ Set.range s)
        (fun y hy => by rcases hy with rfl; exact ⟨1, by simp [s]⟩)
        ⟨0, by simp [s]⟩
        (fun a b _ _ ha hb => by
          rcases ha with ⟨i, rfl⟩; rcases hb with ⟨j, rfl⟩
          fin_cases i <;> fin_cases j <;> simp [s, hexp] <;>
            first | exact ⟨0, by simp [s]⟩ | exact ⟨1, by simp [s]⟩)
        (fun a _ ha => by
          rcases ha with ⟨i, rfl⟩
          have : (s i)⁻¹ = s i := inv_eq_of_mul_eq_one_right (hexp _)
          rw [this]; exact ⟨i, rfl⟩)
        hx
    letI : Fintype H₁ := Fintype.ofFinite H₁
    have hsub : Finset.univ.filter (· ∈ H₁) ⊆ Finset.univ.image s := fun x hx => by
      rcases hmem x (Finset.mem_filter.mp hx).2 with ⟨i, rfl⟩
      exact Finset.mem_image_of_mem s (Finset.mem_univ i)
    calc
      Nat.card H₁ = Fintype.card H₁ := Nat.card_eq_fintype_card
      _ = (Finset.univ.filter (· ∈ H₁)).card := Fintype.card_subtype _
      _ ≤ (Finset.univ.image s).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
      _ = 2 := by decide
  rcases hpick H₁ (by omega) with ⟨e₂, he₂⟩
  let H₂ : Subgroup G := Subgroup.closure {e₁, e₂}
  have hH₂_card : Nat.card H₂ ≤ 4 := by
    let s : Fin 2 × Fin 2 → G := fun p =>
      (if p.1.1 = 0 then 1 else e₁) * (if p.2.1 = 0 then 1 else e₂)
    have hmul_s : ∀ p q : Fin 2 × Fin 2, s p * s q ∈ Set.range s := fun p q => by
      rcases p with ⟨i₁, i₂⟩; rcases q with ⟨j₁, j₂⟩
      refine ⟨(i₁ + j₁, i₂ + j₂), ?_⟩
      let a₁ := if i₁.1 = 0 then (1 : G) else e₁
      let a₂ := if i₂.1 = 0 then (1 : G) else e₂
      let b₁ := if j₁.1 = 0 then (1 : G) else e₁
      let b₂ := if j₂.1 = 0 then (1 : G) else e₂
      have hrearr : (a₁ * a₂) * (b₁ * b₂) = (a₁ * b₁) * (a₂ * b₂) := by
        calc
          (a₁ * a₂) * (b₁ * b₂) = a₁ * (a₂ * b₁) * b₂ := by simp only [mul_assoc]
          _ = a₁ * (b₁ * a₂) * b₂ := by rw [hcomm a₂ b₁]
          _ = (a₁ * b₁) * (a₂ * b₂) := by simp only [mul_assoc]
      change (if (i₁ + j₁).1 = 0 then 1 else e₁) * (if (i₂ + j₂).1 = 0 then 1 else e₂) =
        (a₁ * a₂) * (b₁ * b₂)
      rw [hrearr]
      congr 1
      · dsimp only [a₁, b₁]; fin_cases i₁ <;> fin_cases j₁ <;> simp [hexp]
      · dsimp only [a₂, b₂]; fin_cases i₂ <;> fin_cases j₂ <;> simp [hexp]
    have hmem : ∀ x ∈ H₂, x ∈ Set.range s := fun x hx =>
      Subgroup.closure_induction (p := fun y _ => y ∈ Set.range s)
        (fun y hy => by
          rcases hy with rfl | rfl
          · exact ⟨(1, 0), by simp [s]⟩
          · exact ⟨(0, 1), by simp [s]⟩)
        ⟨(0, 0), by simp [s]⟩
        (fun a b _ _ ha hb => by rcases ha with ⟨p, rfl⟩; rcases hb with ⟨q, rfl⟩; exact hmul_s p q)
        (fun a _ ha => by
          rcases ha with ⟨p, rfl⟩
          rw [inv_eq_of_mul_eq_one_right (hexp _)]; exact ⟨p, rfl⟩)
        hx
    letI : Fintype H₂ := Fintype.ofFinite H₂
    have hsub : Finset.univ.filter (· ∈ H₂) ⊆ Finset.univ.image s := fun x hx => by
      rcases hmem x (Finset.mem_filter.mp hx).2 with ⟨p, rfl⟩
      exact Finset.mem_image_of_mem s (Finset.mem_univ p)
    calc
      Nat.card H₂ = Fintype.card H₂ := Nat.card_eq_fintype_card
      _ = (Finset.univ.filter (· ∈ H₂)).card := Fintype.card_subtype _
      _ ≤ (Finset.univ.image s).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin 2 × Fin 2)).card := Finset.card_image_le
      _ = 4 := by decide
  rcases hpick H₂ (by omega) with ⟨e₃, he₃⟩
  let φ : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* G :=
    { toFun := fun v => e₁ ^ v.toAdd.1.val * e₂ ^ v.toAdd.2.1.val * e₃ ^ v.toAdd.2.2.val
      map_one' := by simp
      map_mul' := fun x y => by
        rcases hx : x.toAdd with ⟨a₁, a₂, a₃⟩
        rcases hy : y.toAdd with ⟨b₁, b₂, b₃⟩
        simp only [toAdd_mul, hx, hy, Prod.fst_add, Prod.snd_add]
        have hsq : ∀ (g : G) (u v : ZMod 2), g ^ (u + v).val = g ^ u.val * g ^ v.val := by
          intro g u v
          fin_cases u <;> fin_cases v
          · change g ^ ((0 : ZMod 2) + 0).val = g ^ (0 : ZMod 2).val * g ^ (0 : ZMod 2).val
            simp
          · change g ^ ((0 : ZMod 2) + 1).val = g ^ (0 : ZMod 2).val * g ^ (1 : ZMod 2).val
            simp
          · change g ^ ((1 : ZMod 2) + 0).val = g ^ (1 : ZMod 2).val * g ^ (0 : ZMod 2).val
            simp
          · change g ^ ((1 : ZMod 2) + 1).val = g ^ (1 : ZMod 2).val * g ^ (1 : ZMod 2).val
            rw [show ((1 : ZMod 2) + 1).val = 0 by decide, show (1 : ZMod 2).val = 1 by decide]
            simp [hexp]
        rw [hsq e₁, hsq e₂, hsq e₃]
        have hc12 : e₁ ^ b₁.val * e₂ ^ a₂.val = e₂ ^ a₂.val * e₁ ^ b₁.val := hcomm _ _
        have hc13 : e₁ ^ b₁.val * e₃ ^ a₃.val = e₃ ^ a₃.val * e₁ ^ b₁.val := hcomm _ _
        have hc23 : e₂ ^ b₂.val * e₃ ^ a₃.val = e₃ ^ a₃.val * e₂ ^ b₂.val := hcomm _ _
        calc
          e₁ ^ a₁.val * e₁ ^ b₁.val * (e₂ ^ a₂.val * e₂ ^ b₂.val) * (e₃ ^ a₃.val * e₃ ^ b₃.val)
            = e₁ ^ a₁.val * (e₁ ^ b₁.val * e₂ ^ a₂.val) * e₂ ^ b₂.val * (e₃ ^ a₃.val * e₃ ^ b₃.val) := by
                simp only [mul_assoc]
          _ = e₁ ^ a₁.val * e₂ ^ a₂.val * e₁ ^ b₁.val * (e₂ ^ b₂.val * e₃ ^ a₃.val) * e₃ ^ b₃.val := by
                rw [hc12]; simp only [mul_assoc]
          _ = e₁ ^ a₁.val * e₂ ^ a₂.val * (e₁ ^ b₁.val * e₃ ^ a₃.val) * e₂ ^ b₂.val * e₃ ^ b₃.val := by
                rw [hc23]; simp only [mul_assoc]
          _ = (e₁ ^ a₁.val * e₂ ^ a₂.val * e₃ ^ a₃.val) * (e₁ ^ b₁.val * e₂ ^ b₂.val * e₃ ^ b₃.val) := by
                rw [hc13]; simp only [mul_assoc] }
  have hker : ∀ v, φ v = 1 → v = 1 := by
    intro v hv
    apply Multiplicative.toAdd.injective
    rcases hv' : v.toAdd with ⟨a₁, a₂, a₃⟩
    have heq : e₁ ^ a₁.val * e₂ ^ a₂.val * e₃ ^ a₃.val = 1 := by simpa [φ, hv'] using hv
    have ha3 : a₃ = 0 := by
      fin_cases a₃
      · rfl
      · exfalso; apply he₃
        have heq1 : (e₁ ^ a₁.val * e₂ ^ a₂.val) * e₃ = 1 := by
          change e₁ ^ a₁.val * e₂ ^ a₂.val * e₃ ^ (1 : ZMod 2).val = 1 at heq
          rwa [ZMod.val_one, pow_one] at heq
        have : e₃ = (e₁ ^ a₁.val * e₂ ^ a₂.val)⁻¹ := eq_inv_of_mul_eq_one_right heq1
        rw [this]
        exact H₂.inv_mem (H₂.mul_mem
          (H₂.pow_mem (Subgroup.subset_closure (by simp)) _)
          (H₂.pow_mem (Subgroup.subset_closure (by simp)) _))
    subst ha3
    have ha2 : a₂ = 0 := by
      fin_cases a₂
      · rfl
      · exfalso; apply he₂
        have heq1 : e₁ ^ a₁.val * e₂ = 1 := by
          change e₁ ^ a₁.val * e₂ ^ (1 : ZMod 2).val * e₃ ^ (0 : ZMod 2).val = 1 at heq
          simpa only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, mul_one] using heq
        have : e₂ = (e₁ ^ a₁.val)⁻¹ := eq_inv_of_mul_eq_one_right heq1
        rw [this]
        exact H₁.inv_mem (H₁.pow_mem (Subgroup.subset_closure (by simp)) _)
    subst ha2
    have ha1 : a₁ = 0 := by
      fin_cases a₁
      · rfl
      · exfalso; apply he₁
        have heq1 : e₁ = 1 := by
          change e₁ ^ (1 : ZMod 2).val * e₂ ^ (0 : ZMod 2).val * e₃ ^ (0 : ZMod 2).val = 1 at heq
          simpa only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, mul_one] using heq
        simp [heq1]
    subst ha1
    rfl
  have hinj : Function.Injective φ := fun x y hxy => by
    have : x * y⁻¹ = 1 := hker (x * y⁻¹) (by simp [map_mul, map_inv, hxy])
    exact eq_of_mul_inv_eq_one this
  letI : Fintype G := Fintype.ofFinite G
  have hcard : Fintype.card (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod, Nat.card_zmod, hc]
  exact ⟨(MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩)).symm⟩

/-- Every group of order 8 fits into 5 isomorphism classes: 3 abelian (`0, 1, 2`) and
2 non-abelian (`3, 4`). -/
lemma classify_order_eight :
    ∃ code : classesOfOrder 8 → Fin 5,
      Function.Injective code ∧
      ∀ c : classesOfOrder 8, 3 ≤ (code c).1 →
        ¬ ∀ x y : c.property.choose, x * y = y * x := by
  classical
  have exists_ord4 : ∀ {G : Type} [Group G] [Finite G], Nat.card G = 8 →
      (¬ ∃ x : G, orderOf x = 8) → (¬ ∀ x : G, x * x = 1) →
      ∃ a : G, orderOf a = 4 := by
    intro G _ _ hc hno8 hno2
    push_neg at hno2
    rcases hno2 with ⟨a, ha⟩
    have hdvd : orderOf a ∣ 8 := hc ▸ orderOf_dvd_natCard a
    have hne1 : orderOf a ≠ 1 := fun h => ha (by rw [orderOf_eq_one_iff.mp h, mul_one])
    have hne2 : orderOf a ≠ 2 := fun h => ha (by
      have := pow_orderOf_eq_one a; rw [h, sq] at this; exact this)
    have hne8 : orderOf a ≠ 8 := fun h => hno8 ⟨a, h⟩
    have h4 : orderOf a = 4 := by
      have hle : orderOf a ≤ 8 := Nat.le_of_dvd (by decide) hdvd
      have hpos : 0 < orderOf a := orderOf_pos a
      interval_cases h : orderOf a <;> simp_all
    exact ⟨a, h4⟩
  have zpowers_idx2 : ∀ {G : Type} [Group G] [Finite G], Nat.card G = 8 →
      ∀ {a : G}, orderOf a = 4 → (Subgroup.zpowers a).index = 2 := by
    intro G _ _ hc a ha
    have hm := (Subgroup.zpowers a).card_mul_index
    rw [Nat.card_zpowers, ha, hc] at hm
    omega
  have ab_of_conj_eq : ∀ {G : Type} [Group G] [Finite G], Nat.card G = 8 →
      ∀ {a b : G} (ha : orderOf a = 4), b ∉ Subgroup.zpowers a →
      b * a * b⁻¹ = a → ∀ x y : G, x * y = y * x := by
    intro G _ _ hc a b ha hb hba
    let A := Subgroup.zpowers a
    have hidx : A.index = 2 := zpowers_idx2 hc ha
    have hnorm : A.Normal := Subgroup.normal_of_index_eq_two hidx
    have hcom_ab : b * a = a * b := by
      have := congrArg (· * b) hba; simpa [mul_assoc] using this
    have hcom_b : ∀ n ∈ A, b * n = n * b := by
      intro n hn
      rcases Subgroup.mem_zpowers_iff.mp hn with ⟨k, rfl⟩
      exact (Commute.zpow_right hcom_ab k).eq
    have hcom_A : ∀ m ∈ A, ∀ n ∈ A, m * n = n * m := by
      intro m hm n hn
      rcases Subgroup.mem_zpowers_iff.mp hm with ⟨k, rfl⟩
      rcases Subgroup.mem_zpowers_iff.mp hn with ⟨l, rfl⟩
      exact (Commute.zpow_zpow_self a k l).eq
    intro x y
    rcases @mem_or_index_two G _ _ A hnorm hidx b hb x with hx | hx <;>
      rcases @mem_or_index_two G _ _ A hnorm hidx b hb y with hy | hy
    · exact hcom_A x hx y hy
    · have hy_eq : y = (y * b⁻¹) * b := by simp
      rw [hy_eq, ← mul_assoc, hcom_A x hx _ hy, mul_assoc, ← hcom_b x hx, ← mul_assoc]
    · have hx_eq : x = (x * b⁻¹) * b := by simp
      rw [hx_eq, mul_assoc, hcom_b y hy, ← mul_assoc, hcom_A _ hx y hy, mul_assoc]
    · have hx_eq : x = (x * b⁻¹) * b := by simp
      have hy_eq : y = (y * b⁻¹) * b := by simp
      rw [hx_eq, hy_eq]
      calc
        x * b⁻¹ * b * (y * b⁻¹ * b)
          = x * b⁻¹ * (b * (y * b⁻¹)) * b := by simp only [mul_assoc]
        _ = x * b⁻¹ * (y * b⁻¹) * b * b := by rw [hcom_b _ hy]; simp only [mul_assoc]
        _ = y * b⁻¹ * (x * b⁻¹) * b * b := by rw [hcom_A _ hx _ hy]
        _ = y * b⁻¹ * ((x * b⁻¹) * b) * b := by simp only [mul_assoc]
        _ = y * b⁻¹ * (b * (x * b⁻¹)) * b := by rw [← hcom_b _ hx]
        _ = y * b⁻¹ * b * (x * b⁻¹ * b) := by simp only [mul_assoc]
  have ord4_mem_cases : ∀ {G : Type} [Group G], ∀ {a : G}, orderOf a = 4 →
      ∀ z ∈ Subgroup.zpowers a, z = 1 ∨ z = a ∨ z = a ^ 2 ∨ z = a⁻¹ := by
    intro G _ a ha z hz
    rcases Subgroup.mem_zpowers_iff.mp hz with ⟨k, rfl⟩
    have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    have hzmod : a ^ (k % 4) = a ^ k := by
      have := zpow_mod_orderOf a k
      rw [ha] at this
      exact this
    rw [← hzmod]
    have ha4 : a ^ 4 = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
    rcases hm with h | h | h | h
    · left; rw [h]; simp
    · right; left; rw [h]; simp
    · right; right; left; rw [h, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    · right; right; right; rw [h, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, ha4]
  have nonab_pair_inv : ∀ {G : Type} [Group G] [Finite G], Nat.card G = 8 →
      (¬ ∀ x y : G, x * y = y * x) →
      ∀ {a b : G}, orderOf a = 4 → b ∉ Subgroup.zpowers a →
        b * a * b⁻¹ = a⁻¹ ∧ (b * b = 1 ∨ b * b = a ^ 2) := by
    intro G _ _ hc hna a b ha hb
    let A := Subgroup.zpowers a
    have hidx : A.index = 2 := zpowers_idx2 hc ha
    have hnorm : A.Normal := Subgroup.normal_of_index_eq_two hidx
    have hmem : b * a * b⁻¹ ∈ A := hnorm.conj_mem a (Subgroup.mem_zpowers a) b
    have hord_c : orderOf (b * a * b⁻¹) = 4 := by
      have : b * a * b⁻¹ = (MulAut.conj b) a := rfl
      rw [this, MulEquiv.orderOf_eq, ha]
    have ha_ne1 : a ≠ 1 := fun h => by rw [h, orderOf_one] at ha; omega
    have ha2_ne1 : a ^ 2 ≠ 1 := fun h => by
      have := orderOf_dvd_of_pow_eq_one h; rw [ha] at this; norm_num at this
    have hinv : b * a * b⁻¹ = a⁻¹ := by
      rcases ord4_mem_cases ha _ hmem with h | h | h | h
      · rw [h, orderOf_one] at hord_c; omega
      · exact absurd (ab_of_conj_eq hc ha hb h) hna
      · have hsq1 : (a ^ 2) ^ 2 = 1 := by
          rw [← pow_mul, show 2 * 2 = 4 by decide, ← ha]; exact pow_orderOf_eq_one a
        have := orderOf_dvd_of_pow_eq_one (h ▸ hsq1); rw [hord_c] at this; norm_num at this
      · exact h
    have hsq_mem : b * b ∈ A := @mul_self_mem_index_two G _ _ A hnorm hidx b
    have hsq_fix : b * (b * b) * b⁻¹ = b * b := by group
    have hsq_cases : b * b = 1 ∨ b * b = a ^ 2 := by
      rcases ord4_mem_cases ha _ hsq_mem with h | h | h | h
      · exact Or.inl h
      · exfalso; rw [h, hinv] at hsq_fix
        have : a ^ 2 = 1 := by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr hsq_fix.symm
        exact ha2_ne1 this
      · exact Or.inr h
      · exfalso; rw [h] at hsq_fix
        have hci : b * a⁻¹ * b⁻¹ = a := by
          have := congrArg (·⁻¹) hinv; simpa [mul_assoc] using this
        rw [hci] at hsq_fix
        have : a ^ 2 = 1 := by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr hsq_fix
        exact ha2_ne1 this
    exact ⟨hinv, hsq_cases⟩
  have iso_of_rel : ∀ {G₁ G₂ : Type} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂],
      Nat.card G₁ = 8 → Nat.card G₂ = 8 →
      ∀ {a₁ b₁ : G₁} {a₂ b₂ : G₂}, orderOf a₁ = 4 → orderOf a₂ = 4 →
      b₁ ∉ Subgroup.zpowers a₁ → b₂ ∉ Subgroup.zpowers a₂ →
      ∀ (invFlag : Bool) (sqFlag : Bool),
      (if invFlag then b₁ * a₁ * b₁⁻¹ = a₁⁻¹ else b₁ * a₁ * b₁⁻¹ = a₁) →
      (if invFlag then b₂ * a₂ * b₂⁻¹ = a₂⁻¹ else b₂ * a₂ * b₂⁻¹ = a₂) →
      (if sqFlag then b₁ * b₁ = a₁ ^ 2 else b₁ * b₁ = 1) →
      (if sqFlag then b₂ * b₂ = a₂ ^ 2 else b₂ * b₂ = 1) →
      Nonempty (G₁ ≃* G₂) := by
    intro G₁ G₂ _ _ _ _ hc₁ hc₂ a₁ b₁ a₂ b₂ ha₁ ha₂ hb₁ hb₂ invF sqF hc1 hc2 hs1 hs2
    let A₁ := Subgroup.zpowers a₁
    let A₂ := Subgroup.zpowers a₂
    have hidx₁ : A₁.index = 2 := zpowers_idx2 hc₁ ha₁
    have hidx₂ : A₂.index = 2 := zpowers_idx2 hc₂ ha₂
    have hnorm₁ : A₁.Normal := Subgroup.normal_of_index_eq_two hidx₁
    have hnorm₂ : A₂.Normal := Subgroup.normal_of_index_eq_two hidx₂
    have hA₁ : Nat.card A₁ = 4 := by rw [Nat.card_zpowers, ha₁]
    have hA₂ : Nat.card A₂ = 4 := by rw [Nat.card_zpowers, ha₂]
    let g₁ : A₁ := ⟨a₁, Subgroup.mem_zpowers a₁⟩
    let g₂ : A₂ := ⟨a₂, Subgroup.mem_zpowers a₂⟩
    have hg₁ : orderOf g₁ = 4 := by simpa [g₁] using ha₁
    have hg₂ : orderOf g₂ = 4 := by simpa [g₂] using ha₂
    rcases mulEquiv_of_orderOf_eq (by decide) hA₁ hA₂ hg₁ hg₂ with ⟨e, heg⟩
    have he_zpow : ∀ k : ℤ, (e (g₁ ^ k) : G₂) = a₂ ^ k := fun k => by
      rw [map_zpow, heg]; rfl
    have hconj : ∀ n : A₁,
        (e ⟨b₁ * n.1 * b₁⁻¹, hnorm₁.conj_mem n.1 n.2 b₁⟩ : G₂) =
        b₂ * (e n : G₂) * b₂⁻¹ := by
      intro n
      rcases Subgroup.mem_zpowers_iff.mp n.2 with ⟨k, hk⟩
      have hn_eq : n = g₁ ^ k := Subtype.ext (by simpa [g₁] using hk.symm)
      subst hn_eq
      cases invF <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hc2
      · have h1 : b₁ * a₁ ^ k * b₁⁻¹ = a₁ ^ k := by
          have : (MulAut.conj b₁) (a₁ ^ k) = ((MulAut.conj b₁) a₁) ^ k := map_zpow _ a₁ k
          simpa [MulAut.conj_apply, hc1] using this
        have h2 : b₂ * a₂ ^ k * b₂⁻¹ = a₂ ^ k := by
          have : (MulAut.conj b₂) (a₂ ^ k) = ((MulAut.conj b₂) a₂) ^ k := map_zpow _ a₂ k
          simpa [MulAut.conj_apply, hc2] using this
        have hsub : (⟨b₁ * (g₁ ^ k).1 * b₁⁻¹, hnorm₁.conj_mem (g₁ ^ k).1 (g₁ ^ k).2 b₁⟩ : A₁) = g₁ ^ k :=
          Subtype.ext h1
        rw [hsub, he_zpow, h2]
      · have h1 : b₁ * a₁ ^ k * b₁⁻¹ = a₁ ^ (-k) := by
          have : (MulAut.conj b₁) (a₁ ^ k) = ((MulAut.conj b₁) a₁) ^ k := map_zpow _ a₁ k
          simpa [MulAut.conj_apply, hc1] using this
        have h2 : b₂ * a₂ ^ k * b₂⁻¹ = a₂ ^ (-k) := by
          have : (MulAut.conj b₂) (a₂ ^ k) = ((MulAut.conj b₂) a₂) ^ k := map_zpow _ a₂ k
          simpa [MulAut.conj_apply, hc2] using this
        have hsub : (⟨b₁ * (g₁ ^ k).1 * b₁⁻¹, hnorm₁.conj_mem (g₁ ^ k).1 (g₁ ^ k).2 b₁⟩ : A₁) = g₁ ^ (-k) :=
          Subtype.ext h1
        rw [hsub, he_zpow, he_zpow, h2]
    have hsq₁m : b₁ * b₁ ∈ A₁ := @mul_self_mem_index_two G₁ _ _ A₁ hnorm₁ hidx₁ b₁
    have hsq : (e ⟨b₁ * b₁, hsq₁m⟩ : G₂) = b₂ * b₂ := by
      cases sqF <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs1 hs2
      · have hsub : (⟨b₁ * b₁, hsq₁m⟩ : A₁) = 1 := Subtype.ext hs1
        rw [hsub, map_one, hs2]; rfl
      · have hsub : (⟨b₁ * b₁, hsq₁m⟩ : A₁) = g₁ ^ 2 := Subtype.ext hs1
        rw [hsub, map_pow, heg, hs2]; rfl
    exact @index_two_mulEquiv _ _ _ _ _ _ A₁ A₂ hnorm₁ hnorm₂ hidx₁ hidx₂
      b₁ b₂ hb₁ hb₂ e hconj hsq
  let code : classesOfOrder 8 → Fin 5 := fun c =>
    let G := c.property.choose
    if ∃ x : G, orderOf x = 8 then 0
    else if ∀ x : G, x * x = 1 then 1
    else if ∀ x y : G, x * y = y * x then 2
    else if ∃ a b : G, orderOf a = 4 ∧ b ∉ Subgroup.zpowers a ∧ b * b = 1 then 3
    else 4
  have ite5_eq : ∀ {p0 p1 p2 p3 q0 q1 q2 q3 : Prop}
      [Decidable p0] [Decidable p1] [Decidable p2] [Decidable p3]
      [Decidable q0] [Decidable q1] [Decidable q2] [Decidable q3],
      (if p0 then (0 : Fin 5) else if p1 then 1 else if p2 then 2 else if p3 then 3 else 4) =
      (if q0 then (0 : Fin 5) else if q1 then 1 else if q2 then 2 else if q3 then 3 else 4) →
      (p0 ∧ q0) ∨ (¬p0 ∧ ¬q0 ∧ p1 ∧ q1) ∨
      (¬p0 ∧ ¬q0 ∧ ¬p1 ∧ ¬q1 ∧ p2 ∧ q2) ∨
      (¬p0 ∧ ¬q0 ∧ ¬p1 ∧ ¬q1 ∧ ¬p2 ∧ ¬q2 ∧ p3 ∧ q3) ∨
      (¬p0 ∧ ¬q0 ∧ ¬p1 ∧ ¬q1 ∧ ¬p2 ∧ ¬q2 ∧ ¬p3 ∧ ¬q3) := by
    intro p0 p1 p2 p3 q0 q1 q2 q3 _ _ _ _ _ _ _ _ heq
    by_cases hp0 : p0 <;> by_cases hq0 : q0
    · exact Or.inl ⟨hp0, hq0⟩
    · rw [if_pos hp0, if_neg hq0] at heq; split_ifs at heq <;> cases heq
    · rw [if_neg hp0, if_pos hq0] at heq; split_ifs at heq <;> cases heq
    · rw [if_neg hp0, if_neg hq0] at heq
      by_cases hp1 : p1 <;> by_cases hq1 : q1
      · exact Or.inr (Or.inl ⟨hp0, hq0, hp1, hq1⟩)
      · rw [if_pos hp1, if_neg hq1] at heq; split_ifs at heq <;> cases heq
      · rw [if_neg hp1, if_pos hq1] at heq; split_ifs at heq <;> cases heq
      · rw [if_neg hp1, if_neg hq1] at heq
        by_cases hp2 : p2 <;> by_cases hq2 : q2
        · exact Or.inr (Or.inr (Or.inl ⟨hp0, hq0, hp1, hq1, hp2, hq2⟩))
        · rw [if_pos hp2, if_neg hq2] at heq; split_ifs at heq <;> cases heq
        · rw [if_neg hp2, if_pos hq2] at heq; split_ifs at heq <;> cases heq
        · rw [if_neg hp2, if_neg hq2] at heq
          by_cases hp3 : p3 <;> by_cases hq3 : q3
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp0, hq0, hp1, hq1, hp2, hq2, hp3, hq3⟩)))
          · rw [if_pos hp3, if_neg hq3] at heq; cases heq
          · rw [if_neg hp3, if_pos hq3] at heq; cases heq
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp0, hq0, hp1, hq1, hp2, hq2, hp3, hq3⟩)))
  refine ⟨code, ?_, ?_⟩
  · intro c₁ c₂ hcode
    let G₁ := c₁.property.choose
    let G₂ := c₂.property.choose
    have hc₁ : Nat.card G₁ = 8 := c₁.property.choose_spec.1
    have hc₂ : Nat.card G₂ = 8 := c₂.property.choose_spec.1
    have hiso : Nonempty (G₁ ≃* G₂) := by
      rcases ite5_eq hcode with
        ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ |
        ⟨_, _, h1₁, h1₂⟩ |
        ⟨h0₁, h0₂, h1₁, h1₂, h2₁, h2₂⟩ |
        ⟨_, _, _, _, h2₁, h2₂, ⟨a₁, b₁, ha₁, hb₁, hs₁⟩, ⟨a₂, b₂, ha₂, hb₂, hs₂⟩⟩ |
        ⟨h0₁, h0₂, h1₁, h1₂, h2₁, h2₂, h3₁, h3₂⟩
      · exact ⟨(mulEquiv_of_orderOf_eq (by decide) hc₁ hc₂ hx₁ hx₂).choose⟩
      · rcases mulEquiv_elemAb_eight hc₁ h1₁ with ⟨e₁⟩
        rcases mulEquiv_elemAb_eight hc₂ h1₂ with ⟨e₂⟩
        exact ⟨e₁.trans e₂.symm⟩
      · have mkAbPair : ∀ {G : Type} [Group G] [Finite G], Nat.card G = 8 →
            (¬ ∃ x : G, orderOf x = 8) → (¬ ∀ x : G, x * x = 1) →
            (∀ x y : G, x * y = y * x) →
            ∃ a b : G, orderOf a = 4 ∧ b ∉ Subgroup.zpowers a ∧ b * b = 1 := by
          intro G _ _ hc hn8 hn2 hab
          rcases exists_ord4 hc hn8 hn2 with ⟨a, ha⟩
          have hidx := zpowers_idx2 hc ha
          have hnorm : (Subgroup.zpowers a).Normal := Subgroup.normal_of_index_eq_two hidx
          have hex_b : ∃ b : G, b ∉ Subgroup.zpowers a := by
            by_contra hall; push_neg at hall
            have htop : Subgroup.zpowers a = ⊤ := eq_top_iff.mpr fun x _ => hall x
            rw [htop, Subgroup.index_top] at hidx; omega
          rcases hex_b with ⟨b, hb⟩
          have hbb := @mul_self_mem_index_two G _ _ (Subgroup.zpowers a) hnorm hidx b
          rcases ord4_mem_cases ha _ hbb with h | h | h | h
          · exact ⟨a, b, ha, hb, h⟩
          · exfalso; apply hn8; refine ⟨b, ?_⟩
            have hd : orderOf b ∣ 2 ^ 3 := by simpa [hc] using orderOf_dvd_natCard b
            have hb4 : b ^ 4 ≠ 1 := by
              have hb4_eq : b ^ 4 = a ^ 2 := by
                rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, sq, h, ← sq]
              rw [hb4_eq]; intro h0
              have := orderOf_dvd_of_pow_eq_one h0; rw [ha] at this; norm_num at this
            rcases (Nat.dvd_prime_pow Nat.prime_two).mp hd with ⟨k, hk, hok⟩
            interval_cases k
            · exact absurd (orderOf_dvd_iff_pow_eq_one.mp (by rw [hok]; decide)) hb4
            · exact absurd (orderOf_dvd_iff_pow_eq_one.mp (by rw [hok]; decide)) hb4
            · exact absurd (orderOf_dvd_iff_pow_eq_one.mp (by rw [hok]; decide)) hb4
            · exact hok
          · refine ⟨a, b * a, ha, fun hm => hb ?_, ?_⟩
            · simpa using (Subgroup.zpowers a).mul_mem hm
                ((Subgroup.zpowers a).inv_mem (Subgroup.mem_zpowers a))
            · calc
                (b * a) * (b * a) = b * (a * b) * a := by simp only [mul_assoc]
                _ = (b * b) * (a * a) := by rw [hab a b]; simp only [mul_assoc]
                _ = a ^ 2 * a ^ 2 := by rw [h, sq]
                _ = a ^ 4 := by rw [← pow_add]
                _ = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
          · exfalso; apply hn8; refine ⟨b, ?_⟩
            have hd : orderOf b ∣ 2 ^ 3 := by simpa [hc] using orderOf_dvd_natCard b
            have hb4 : b ^ 4 ≠ 1 := by
              have hb4_eq : b ^ 4 = (a ^ 2)⁻¹ := by
                rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, sq, h, ← mul_inv_rev, ← sq]
              intro h0
              rw [hb4_eq, inv_eq_one] at h0
              have := orderOf_dvd_of_pow_eq_one h0; rw [ha] at this; norm_num at this
            rcases (Nat.dvd_prime_pow Nat.prime_two).mp hd with ⟨k, hk, hok⟩
            interval_cases k
            · exact absurd (orderOf_dvd_iff_pow_eq_one.mp (by rw [hok]; decide)) hb4
            · exact absurd (orderOf_dvd_iff_pow_eq_one.mp (by rw [hok]; decide)) hb4
            · exact absurd (orderOf_dvd_iff_pow_eq_one.mp (by rw [hok]; decide)) hb4
            · exact hok
        rcases mkAbPair hc₁ h0₁ h1₁ h2₁ with ⟨a₁, b₁, ha₁, hb₁, hs₁⟩
        rcases mkAbPair hc₂ h0₂ h1₂ h2₂ with ⟨a₂, b₂, ha₂, hb₂, hs₂⟩
        exact iso_of_rel hc₁ hc₂ ha₁ ha₂ hb₁ hb₂ false false
          (by change b₁ * a₁ * b₁⁻¹ = a₁; rw [h2₁ b₁ a₁]; group)
          (by change b₂ * a₂ * b₂⁻¹ = a₂; rw [h2₂ b₂ a₂]; group) hs₁ hs₂
      · exact iso_of_rel hc₁ hc₂ ha₁ ha₂ hb₁ hb₂ true false
          (nonab_pair_inv hc₁ h2₁ ha₁ hb₁).1
          (nonab_pair_inv hc₂ h2₂ ha₂ hb₂).1 hs₁ hs₂
      · rcases exists_ord4 hc₁ h0₁ h1₁ with ⟨a₁, ha₁⟩
        rcases exists_ord4 hc₂ h0₂ h1₂ with ⟨a₂, ha₂⟩
        have pickOut : ∀ {G : Type} [Group G] [Finite G], Nat.card G = 8 →
            ∀ {a : G}, orderOf a = 4 → ∃ b : G, b ∉ Subgroup.zpowers a := by
          intro G _ _ hc a ha
          have hidx := zpowers_idx2 hc ha
          by_contra hall; push_neg at hall
          rw [show Subgroup.zpowers a = ⊤ from eq_top_iff.mpr fun x _ => hall x,
            Subgroup.index_top] at hidx; omega
        rcases pickOut hc₁ ha₁ with ⟨b₁, hb₁⟩
        rcases pickOut hc₂ ha₂ with ⟨b₂, hb₂⟩
        have hp₁ := nonab_pair_inv hc₁ h2₁ ha₁ hb₁
        have hp₂ := nonab_pair_inv hc₂ h2₂ ha₂ hb₂
        have hs₁ : b₁ * b₁ = a₁ ^ 2 := hp₁.2.resolve_left fun h => h3₁ ⟨a₁, b₁, ha₁, hb₁, h⟩
        have hs₂ : b₂ * b₂ = a₂ ^ 2 := hp₂.2.resolve_left fun h => h3₂ ⟨a₂, b₂, ha₂, hb₂, h⟩
        exact iso_of_rel hc₁ hc₂ ha₁ ha₂ hb₁ hb₂ true true hp₁.1 hp₂.1 hs₁ hs₂
    rcases hiso with ⟨e⟩
    apply Subtype.ext
    rw [← c₁.property.choose_spec.2, ← c₂.property.choose_spec.2]
    exact Quotient.sound ⟨mulEquivToIso e⟩
  · intro c hge hab
    dsimp only [code] at hge
    by_cases h0 : ∃ x : c.property.choose, orderOf x = 8
    · rw [if_pos h0] at hge; simp at hge
    · rw [if_neg h0] at hge
      by_cases h1 : ∀ x : c.property.choose, x * x = 1
      · rw [if_pos h1] at hge; simp at hge
      · rw [if_neg h1, if_pos hab] at hge; simp at hge

/-- `g 8 ≤ 5`. -/
lemma g_eight_le_five : Erdos1160.g 8 ≤ 5 := by
  rcases classify_order_eight with ⟨code, hinj, _⟩
  simpa [Nat.card_fin] using g_le_of_inj code hinj

/-- Sharp bound `g (8 * p) ≤ 32` for every prime `p > 8` (`3 * 8 + 2 * 4 = 32`). -/
lemma g_eight_mul_prime_le {p : ℕ} (hp : p.Prime) (hgt : 8 < p) :
    Erdos1160.g (8 * p) ≤ 32 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rcases classify_order_eight with ⟨tag, htag_inj, htag_na⟩
  let repH : classesOfOrder 8 → FiniteGrp.{0} := fun c => c.property.choose
  have hrepH_card : ∀ c, Nat.card (repH c) = 8 := fun c => c.property.choose_spec.1
  have hrepH_mk : ∀ c, Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (repH c) = c.val :=
    fun c => c.property.choose_spec.2
  let R₀ : Type := Multiplicative (ZMod p)
  have : IsCyclic (MulAut R₀) :=
    isCyclic_of_surjective (mulAutZModEquivUnits p).symm (mulAutZModEquivUnits p).symm.surjective
  let C : classesOfOrder 8 → Type := fun c => (repH c →* MulAut R₀)
  have : ∀ c, Finite (C c) := fun c => Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hdecomp : ∀ c : classesOfOrder (8 * p),
      ∃ (ch : classesOfOrder 8) (φ : repH ch →* MulAut R₀),
        Nonempty (c.property.choose ≃* SemidirectProduct R₀ (repH ch) φ) := by
    intro c
    have hGcard : Nat.card c.property.choose = 8 * p ^ 1 := by simpa using c.property.choose_spec.1
    rcases split_unique_sylow hp le_rfl (by decide) hgt hGcard with ⟨P, H, hPN, hPcard, hHcard, hcomp⟩
    have : P.Normal := hPN
    rw [pow_one] at hPcard
    have : IsCyclic P := isCyclic_of_prime_card hPcard
    rcases IsCyclic.exists_generator (α := P) with ⟨g, hg⟩
    have hord : orderOf g = p := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hPcard]
    have hRcard : Nat.card R₀ = p := by
      rw [show R₀ = Multiplicative (ZMod p) from rfl,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hRord : orderOf (Multiplicative.ofAdd (1 : ZMod p)) = p := by
      haveI : Fact (1 < p) := ⟨hp.one_lt⟩
      rw [orderOf_eq_iff hp.pos]
      refine ⟨by apply Multiplicative.toAdd.injective; simp [toAdd_pow], fun m hmlt hm0 hpow => ?_⟩
      have h0 := congrArg Multiplicative.toAdd hpow
      rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h0
      exact absurd (Nat.le_of_dvd hm0 h0) (not_le.mpr hmlt)
    rcases mulEquiv_of_orderOf_eq hp.pos hPcard hRcard hord hRord with ⟨eR, _⟩
    let ch : classesOfOrder 8 :=
      ⟨Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of H),
        ⟨FiniteGrp.of H, show Nat.card H = 8 from hHcard, rfl⟩⟩
    rcases Quotient.exact (hrepH_mk ch).symm with ⟨isoH⟩
    refine ⟨ch, _, ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
      (SemidirectProduct.congr' eR (isoToMulEquiv isoH))⟩⟩
  let f : classesOfOrder (8 * p) → (c : classesOfOrder 8) × C c := fun c =>
    ⟨(hdecomp c).choose, (hdecomp c).choose_spec.choose⟩
  have hfinj : Function.Injective f := by
    intro c₁ c₂ heq
    have hiso : Nonempty (c₁.property.choose ≃* c₂.property.choose) := by
      have aux : ∀ {k₁ k₂ : classesOfOrder 8} {φ₁ : C k₁} {φ₂ : C k₂},
          (⟨k₁, φ₁⟩ : (c : classesOfOrder 8) × C c) = ⟨k₂, φ₂⟩ →
          (c₁.property.choose ≃* SemidirectProduct R₀ (repH k₁) φ₁) →
          (c₂.property.choose ≃* SemidirectProduct R₀ (repH k₂) φ₂) →
          Nonempty (c₁.property.choose ≃* c₂.property.choose) := by
        intro k₁ k₂ φ₁ φ₂ h e₁ e₂; cases h; exact ⟨e₁.trans e₂.symm⟩
      exact aux heq (hdecomp c₁).choose_spec.choose_spec.some (hdecomp c₂).choose_spec.choose_spec.some
    rcases hiso with ⟨e⟩
    apply Subtype.ext
    rw [← c₁.property.choose_spec.2, ← c₂.property.choose_spec.2]
    exact Quotient.sound ⟨mulEquivToIso e⟩
  have : Finite (classesOfOrder 8) := (classesOfOrder_finite 8).to_subtype
  letI : Fintype (classesOfOrder 8) := Fintype.ofFinite _
  letI : ∀ c, Fintype (C c) := fun c => Fintype.ofFinite _
  have hC_ab : ∀ c, Fintype.card (C c) ≤ 8 := fun c => by
    rw [← Nat.card_eq_fintype_card]; exact card_hom_cyclic_le.trans (hrepH_card c).le
  have hC_na : ∀ c, 3 ≤ (tag c).1 → Fintype.card (C c) ≤ 4 := fun c h3 => by
    rw [← Nat.card_eq_fintype_card]
    refine card_hom_cyclic_le_abelianization.trans ?_
    have hna := htag_na c h3
    push_neg at hna
    rcases hna with ⟨x, y, hxy⟩
    have hne : commutator (repH c) ≠ ⊥ := by
      intro hbot
      have hmem : ⁅x, y⁆ ∈ commutator (repH c) := Subgroup.commutator_mem_commutator
        (Subgroup.mem_top x) (Subgroup.mem_top y)
      rw [hbot, Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hmem
      exact hxy hmem.eq
    have hcomm_ge2 : 2 ≤ Nat.card (commutator (repH c)) := by
      by_contra hlt
      haveI : Subsingleton (commutator (repH c)) :=
        Finite.card_le_one_iff_subsingleton.mp (by omega)
      apply hne; ext z; simp only [Subgroup.mem_bot]
      exact ⟨fun hz => congrArg Subtype.val (Subsingleton.elim (⟨z, hz⟩ : commutator (repH c)) 1),
        fun hz => hz ▸ Subgroup.one_mem _⟩
    have hm := (commutator (repH c)).card_mul_index
    rw [hrepH_card c] at hm
    change (commutator (repH c)).index ≤ 4
    nlinarith
  let w : Fin 5 → ℕ := fun i => if i.1 < 3 then 8 else 4
  rw [g_eq_natCard]
  calc
    Nat.card (classesOfOrder (8 * p))
      ≤ Nat.card ((c : classesOfOrder 8) × C c) := Nat.card_le_card_of_injective f hfinj
    _ = ∑ c : classesOfOrder 8, Fintype.card (C c) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ ≤ ∑ c : classesOfOrder 8, w (tag c) := by
        refine Finset.sum_le_sum fun c _ => ?_
        dsimp only [w]
        split_ifs with hlt
        · exact hC_ab c
        · exact hC_na c (by omega)
    _ ≤ ∑ i : Fin 5, w i := by
        have hsub : Finset.image tag Finset.univ ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_image (f := w) (fun a _ b _ hab => htag_inj hab)]
        exact Finset.sum_le_sum_of_subset hsub
    _ = 32 := by decide

theorem main_proof : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H2_R1.H3 := by
  intro a p m _hm ha _ham hp hp9 hgt _hlo hhi
  have hm_ge : 2 * a + 1 ≤ m := by
    have hpow : 2 ^ (2 * a) < 2 ^ m := by
      rw [two_mul, pow_add]
      exact (Nat.mul_lt_mul_of_pos_left hgt (by positivity)).trans hhi
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    omega
  have hstep : Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ a) * 2 ^ a :=
    g_mul_large_prime_le hp (by positivity) hgt
  by_cases ha2 : a = 2
  · subst ha2
    have hm6 : 6 ≤ m := by
      have : 2 ^ 5 < 2 ^ m := lt_of_lt_of_le (by omega : 2 ^ 5 < 2 ^ 2 * p) hhi.le
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
      omega
    calc
      Erdos1160.g (2 ^ 2 * p) ≤ Erdos1160.g 4 * 4 := hstep
      _ ≤ 2 * 4 := Nat.mul_le_mul_right 4 g_four_le_two
      _ = 8 := by decide
      _ ≤ Erdos1160.g (2 ^ 6) := eight_le_g_64
      _ ≤ Erdos1160.g (2 ^ m) := g_pow_two_mono hm6
  · by_cases ha3 : a = 3
    · subst ha3
      exact (g_eight_mul_prime_le hp hgt).trans
        (two_pow_le_g_of_sharp (d := 4) (s := 3) (e := 5) (by decide) (by omega) (by decide))
    · by_cases ha4 : a = 4
      · subst ha4
        have hg16 : Erdos1160.g (2 ^ 4) ≤ 5 * 2 ^ 12 := by
          have := g_two_pow_succ_le 3
          exact this.trans (Nat.mul_le_mul_right _ g_eight_le_five)
        calc
          Erdos1160.g (2 ^ 4 * p) ≤ Erdos1160.g (2 ^ 4) * 16 := hstep
          _ ≤ (5 * 2 ^ 12) * 16 := Nat.mul_le_mul_right 16 hg16
          _ ≤ 2 ^ 19 := by decide
          _ ≤ Erdos1160.g (2 ^ m) :=
              two_pow_le_g_of_sharp (d := 5) (s := 4) (e := 19) (by decide) (by omega) (by decide)
      · have hup : Erdos1160.g (2 ^ a * p) ≤ 2 ^ (a * (a - 1) * (a + 1) / 3 + a) := by
          rw [pow_add]
          exact hstep.trans (Nat.mul_le_mul_right _ (g_two_pow_le a))
        by_cases ha5 : a = 5
        · subst ha5
          exact hup.trans ((Nat.pow_le_pow_right (by decide) (by decide : _ ≤ 47)).trans
            (two_pow_le_g_of_sharp (d := 7) (s := 4) (e := 47) (by decide) (by omega) (by decide)))
        · by_cases ha6 : a = 6
          · subst ha6
            exact hup.trans ((Nat.pow_le_pow_right (by decide) (by decide : _ ≤ 91)).trans
              (two_pow_le_g_of_sharp (d := 8) (s := 5) (e := 91) (by decide) (by omega) (by decide)))
          · by_cases ha7 : a = 7
            · subst ha7
              exact hup.trans ((Nat.pow_le_pow_right (by decide) (by decide : _ ≤ 153)).trans
                (two_pow_le_g_of_sharp (d := 9) (s := 6) (e := 153) (by decide) (by omega) (by decide)))
            · have ha8 : 8 ≤ a := by omega
              have hlow := Erdos1160Growth.SharpFamily.higman_lower_all m (by omega)
              have hexp : 27 * (a * (a - 1) * (a + 1) / 3 + a) + 12 * m ^ 2 ≤ 2 * m ^ 3 := by
                have hpc : 3 * (a * (a - 1) * (a + 1) / 3) ≤ a ^ 3 := by
                  have h1 := Nat.mul_div_le (a * (a - 1) * (a + 1)) 3
                  have h2 : a * (a - 1) * (a + 1) ≤ a ^ 3 := by
                    cases a with
                    | zero => simp
                    | succ b => simp only [Nat.add_sub_cancel]; nlinarith
                  exact h1.trans h2
                have hmono : ∀ x y : ℕ, 4 ≤ x → x ≤ y →
                    2 * x ^ 3 + 12 * y ^ 2 ≤ 2 * y ^ 3 + 12 * x ^ 2 := by
                  intro x y hx hxy
                  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hx
                  exact Nat.le.intro (k := 2 * d ^ 3 + 6 * s * d ^ 2 + 12 * d ^ 2 + 6 * (s + 4) * s * d)
                    (by ring)
                have hmono_m := hmono (2 * a + 1) m (by omega) hm_ge
                have hbase : 9 * a ^ 3 + 27 * a + 12 * (2 * a + 1) ^ 2 ≤ 2 * (2 * a + 1) ^ 3 := by
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ha8
                  exact Nat.le.intro (k := 7 * t ^ 3 + 144 * t ^ 2 + 897 * t + 1534) (by ring)
                omega
              have hpow27 : Erdos1160.g (2 ^ a * p) ^ 27 * 2 ^ (12 * m ^ 2) ≤
                  Erdos1160.g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := by
                calc
                  Erdos1160.g (2 ^ a * p) ^ 27 * 2 ^ (12 * m ^ 2)
                    ≤ (2 ^ (a * (a - 1) * (a + 1) / 3 + a)) ^ 27 * 2 ^ (12 * m ^ 2) :=
                      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hup 27)
                  _ = 2 ^ (27 * (a * (a - 1) * (a + 1) / 3 + a) + 12 * m ^ 2) := by
                      rw [← pow_mul, mul_comm _ 27, ← pow_add]
                  _ ≤ 2 ^ (2 * m ^ 3) := Nat.pow_le_pow_right (by decide) hexp
                  _ ≤ Erdos1160.g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := hlow
              have h27 := Nat.le_of_mul_le_mul_right hpow27 (by positivity)
              by_contra hlt
              push_neg at hlt
              exact absurd (Nat.pow_lt_pow_left hlt (by decide : 27 ≠ 0)) (not_lt.mpr h27)

end Erdos1160R1H2R1H3R2H2R1H3

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H2_R1.H3 :=
  Erdos1160R1H2R1H3R2H2R1H3.main_proof
