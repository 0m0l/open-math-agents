import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H1_R1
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
# Proof of `Erdos1160.erdos_1160.R1.H2.R1.H3.R2.H1.R1.H3`

Proves `g (2 * ps.prod) ≤ g (2 ^ m)` for every super-increasing list `ps` of at least `3` odd
primes (`∀ i, (ps.take i).prod < ps[i]`, without needing a factor of `2` in the gap condition)
and every `m` with `2 ^ (m - 1) < 2 * ps.prod < 2 ^ m`.

For any odd `b` and prime `r > b`, every group `G` of order `2 * (b * r)` has an index-2
subgroup `K` of order `b * r` (`index_two_model`), whose unique Sylow `r`-subgroup `R` is
characteristic in `K`, hence normal in `G`, and complemented by Schur-Zassenhaus. Counting
homomorphisms into the cyclic group `Aut(ℤ/r) ≃ (ℤ/r)ˣ` gives `g (2 * (b * r)) ≤ g (2 * b) * (2 * b)`.
Iterating along `ps` yields `g (2 * ps.prod) ≤ 2 ^ ps.length * ps.prod ≤ ps.prod ^ 2 < 2 ^ (2 * m)`.
Since `ps.prod ≥ 3 * 5 * 17 = 255`, `2 * ps.prod ≥ 510 > 2 ^ 8`, so `m ≥ 9`, where Higman's
class-two lower bound (`2 * m ^ 3 ≥ 12 * m ^ 2 + 54 * m`, tight with equality at `m = 9`) closes
the inequality.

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

namespace Erdos1160R1H2R1H3R2H1R1Core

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

end Erdos1160R1H2R1H3R2H1R1Core


namespace Erdos1160R1H2R1H3R2H1R1H3

open Erdos1160R1H2R1H3R2H1R1Core
open CategoryTheory

private lemma g_two_le_one : Erdos1160.g 2 ≤ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : classesOfOrder 2 → Unit := fun _ => ()
  have hf : Function.Injective f := by
    intro c₁ c₂ _
    have e := mulEquivOfPrimeCardEq c₁.property.choose_spec.1 c₂.property.choose_spec.1
    apply Subtype.ext
    rw [← c₁.property.choose_spec.2, ← c₂.property.choose_spec.2]
    exact Quotient.sound ⟨mulEquivToIso e⟩
  simpa [Nat.card_eq_fintype_card] using g_le_of_inj f hf

/-- Index-two unique-Sylow step: for odd `b` and odd prime `r > b`, `g (2 * (b * r)) ≤ g (2 * b) * (2 * b)`. -/
lemma g_two_mul_mul_prime_le {b r : ℕ} (hb : Odd b) (hr : r.Prime) (hr3 : 3 ≤ r) (hlt : b < r) :
    Erdos1160.g (2 * (b * r)) ≤ Erdos1160.g (2 * b) * (2 * b) := by
  classical
  have hodd_r : Odd r := hr.odd_of_ne_two (by omega)
  have hcop : Nat.Coprime r (2 * b) := by
    refine hr.coprime_iff_not_dvd.mpr fun hd => ?_
    rcases hr.dvd_mul.mp hd with h2 | hbd
    · have := Nat.le_of_dvd (by decide) h2; omega
    · have := Nat.le_of_dvd hb.pos hbd; omega
  have : NeZero r := ⟨hr.ne_zero⟩
  have : Fact r.Prime := ⟨hr⟩
  let repH : classesOfOrder (2 * b) → FiniteGrp.{0} := fun c => c.property.choose
  have hrepH_card : ∀ c, Nat.card (repH c) = 2 * b := fun c => c.property.choose_spec.1
  have hrepH_mk : ∀ c, Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (repH c) = c.val :=
    fun c => c.property.choose_spec.2
  let C : classesOfOrder (2 * b) → Type :=
    fun c => repH c →* MulAut (Multiplicative (ZMod r))
  have hC_card : ∀ c, Nat.card (C c) ≤ 2 * b := fun c => by
    let eqv : C c ≃ (repH c →* (ZMod r)ˣ) :=
      { toFun := fun φ => (mulAutZModEquivUnits r).toMonoidHom.comp φ
        invFun := fun ψ => (mulAutZModEquivUnits r).symm.toMonoidHom.comp ψ
        left_inv := fun φ => by ext x y; simp
        right_inv := fun ψ => by ext x; simp }
    rw [Nat.card_congr eqv]
    exact card_hom_cyclic_le.trans (hrepH_card c).le
  have hdecomp : ∀ c : classesOfOrder (2 * (b * r)),
      ∃ (ch : classesOfOrder (2 * b)) (φ : C ch),
        Nonempty (c.property.choose ≃* SemidirectProduct (Multiplicative (ZMod r)) (repH ch) φ) := by
    intro c
    rcases OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2.index_two_model
        c.property.choose (hb.mul hodd_r) c.property.choose_spec.1
      with ⟨K, A, hKcard, ⟨eG⟩⟩
    let S := SemidirectProduct K (Multiplicative (ZMod 2)) A
    have hfinS : Finite S := Finite.of_equiv (K × Multiplicative (ZMod 2))
      ⟨fun p => ⟨p.1, p.2⟩, fun s => (s.left, s.right), fun _ => rfl, fun _ => rfl⟩
    have hScard : Nat.card S = 2 * (b * r) :=
      (Nat.card_congr eG.toEquiv).symm.trans c.property.choose_spec.1
    have hKcard' : Nat.card K = b * r ^ 1 := by simpa using hKcard
    rcases split_unique_sylow hr (by decide) hb.pos hlt hKcard'
      with ⟨R₀, _, hR₀N, hR₀card, _, _⟩
    have hR₀card' : Nat.card R₀ = r := by simpa using hR₀card
    -- R₀ is the unique subgroup of K of order r (elements of order dividing r stay in R₀)
    have hR₀_char : ∀ (α : MulAut K), ∀ x ∈ R₀, α x ∈ R₀ := fun α x hx => by
      have : R₀.Normal := hR₀N
      have hxpow : x ^ r = 1 := by
        let : Fintype R₀ := Fintype.ofFinite R₀
        have hc : Fintype.card R₀ = r := by rw [← Nat.card_eq_fintype_card]; exact hR₀card'
        have := congrArg Subtype.val (pow_card_eq_one (x := (⟨x, hx⟩ : R₀)))
        simpa [hc] using this
      have hqcard : Nat.card (K ⧸ R₀) = b := by
        have hm := R₀.card_mul_index
        change Nat.card R₀ * Nat.card (K ⧸ R₀) = Nat.card K at hm
        rw [hR₀card', hKcard, mul_comm] at hm
        exact Nat.eq_of_mul_eq_mul_right hr.pos hm
      have hq1 : ((α x : K) : K ⧸ R₀) ^ r = 1 := by
        rw [← QuotientGroup.mk_pow, ← map_pow, hxpow, map_one]; rfl
      have hq2 : ((α x : K) : K ⧸ R₀) ^ b = 1 := by
        let : Fintype (K ⧸ R₀) := Fintype.ofFinite _
        have hc : Fintype.card (K ⧸ R₀) = b := by rw [← Nat.card_eq_fintype_card]; exact hqcard
        rw [← hc]; exact pow_card_eq_one
      have hcop_rb : Nat.Coprime r b :=
        hr.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd hb.pos hd; omega
      have h1 : ((α x : K) : K ⧸ R₀) = 1 :=
        orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop_rb.gcd_eq_one ▸ Nat.dvd_gcd
          (orderOf_dvd_of_pow_eq_one hq1) (orderOf_dvd_of_pow_eq_one hq2)))
      exact (QuotientGroup.eq_one_iff (α x)).mp h1
    let R : Subgroup S := R₀.map SemidirectProduct.inl
    have hRN : R.Normal := by
      constructor
      rintro _ ⟨x, hx, rfl⟩ ⟨k, t⟩
      refine ⟨k * A t x * k⁻¹, ?_, ?_⟩
      · exact hR₀N.conj_mem _ (hR₀_char (A t) x hx) k
      · refine eq_mul_inv_of_mul_eq (SemidirectProduct.ext ?_ ?_)
        · change (k * A t x * k⁻¹) * A 1 k = k * A t x
          rw [map_one, MulAut.one_apply, inv_mul_cancel_right]
        · change (1 : Multiplicative (ZMod 2)) * t = t * 1
          rw [one_mul, mul_one]
    have hRcard : Nat.card R = r := by
      have eqv : R₀ ≃ R :=
        { toFun := fun x => ⟨SemidirectProduct.inl x.1, x.1, x.2, rfl⟩
          invFun := fun y => ⟨y.1.left, by rcases y.2 with ⟨x, hx, heq⟩; rw [← heq]; exact hx⟩
          left_inv := fun _ => rfl
          right_inv := fun y => by rcases y with ⟨_, x, _, rfl⟩; rfl }
      rw [← Nat.card_congr eqv, hR₀card']
    have hRidx : R.index = 2 * b := by
      have hm := R.card_mul_index
      rw [hRcard, hScard] at hm
      exact Nat.eq_of_mul_eq_mul_left hr.pos (by linarith)
    have hcop_idx : Nat.Coprime (Nat.card R) R.index := by rw [hRcard, hRidx]; exact hcop
    rcases Subgroup.exists_right_complement'_of_coprime hcop_idx with ⟨H, hcomp⟩
    have hHcard : Nat.card H = 2 * b := by
      have hm := H.card_mul_index
      rw [hcomp.index_eq_card, hRcard, hScard] at hm
      exact Nat.eq_of_mul_eq_mul_right hr.pos (by linarith)
    have hCr : Nat.card (Multiplicative (ZMod r)) = r := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    let eR : R ≃* Multiplicative (ZMod r) := mulEquivOfPrimeCardEq hRcard hCr
    let ch : classesOfOrder (2 * b) :=
      ⟨Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of H),
        ⟨FiniteGrp.of H, show Nat.card H = 2 * b from hHcard, rfl⟩⟩
    rcases Quotient.exact (hrepH_mk ch).symm with ⟨isoH⟩
    let eH : H ≃* repH ch := isoToMulEquiv isoH
    refine ⟨ch, _, ⟨eG.trans ((SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
      (SemidirectProduct.congr' eR eH))⟩⟩
  have : ∀ c, Finite (C c) := fun _ => Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let code : classesOfOrder (2 * (b * r)) → (c : classesOfOrder (2 * b)) × C c := fun c =>
    ⟨(hdecomp c).choose, (hdecomp c).choose_spec.choose⟩
  apply g_le_mul_of_sigma_inj C hC_card code
  intro c₁ c₂ heq
  rcases semidirect_iso_of_sigma_eq heq
    (hdecomp c₁).choose_spec.choose_spec.some
    (hdecomp c₂).choose_spec.choose_spec.some with ⟨e⟩
  apply Subtype.ext
  rw [← c₁.property.choose_spec.2, ← c₂.property.choose_spec.2]
  exact Quotient.sound ⟨mulEquivToIso e⟩

/-- Recursive factor for iterating `g_two_mul_mul_prime_le` along an odd prime list. -/
def oddTowerFactor : ℕ → List ℕ → ℕ
  | _, [] => 1
  | b, r :: rs => (2 * b) * oddTowerFactor (b * r) rs

lemma g_two_mul_tower_le : ∀ (rs : List ℕ) (b : ℕ), Odd b →
    (∀ p ∈ rs, p.Prime ∧ 3 ≤ p) →
    (∀ i : Fin rs.length, b * (rs.take i.1).prod < rs[i]) →
    Erdos1160.g (2 * (b * rs.prod)) ≤ Erdos1160.g (2 * b) * oddTowerFactor b rs
  | [], b, _, _, _ => by simp [oddTowerFactor]
  | r :: rs, b, hb, hpr, hinc => by
    have hr : r.Prime := (hpr r List.mem_cons_self).1
    have hr3 : 3 ≤ r := (hpr r List.mem_cons_self).2
    have hbr : b < r := by simpa using hinc ⟨0, Nat.succ_pos _⟩
    have hstep := g_two_mul_mul_prime_le hb hr hr3 hbr
    have hbr_odd : Odd (b * r) := hb.mul (hr.odd_of_ne_two (by omega))
    have hih := g_two_mul_tower_le rs (b * r) hbr_odd
      (fun p hp => hpr p (List.mem_cons_of_mem r hp))
      (fun i => by
        have hi := hinc ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        simpa [List.take_succ_cons, List.prod_cons, mul_assoc] using hi)
    calc
      Erdos1160.g (2 * (b * (r :: rs).prod))
        = Erdos1160.g (2 * (b * r * rs.prod)) := by rw [List.prod_cons, mul_assoc]
      _ ≤ Erdos1160.g (2 * (b * r)) * oddTowerFactor (b * r) rs := hih
      _ ≤ (Erdos1160.g (2 * b) * (2 * b)) * oddTowerFactor (b * r) rs :=
            Nat.mul_le_mul_right _ hstep
      _ = Erdos1160.g (2 * b) * oddTowerFactor b (r :: rs) := by
            simp [oddTowerFactor, mul_assoc]

lemma oddTowerFactor_le : ∀ (rs : List ℕ) (b : ℕ),
    (∀ i : Fin rs.length, b * (rs.take i.1).prod < rs[i]) →
    oddTowerFactor b rs ≤ 2 ^ rs.length * rs.prod
  | [], _, _ => by simp [oddTowerFactor]
  | r :: rs, b, hinc => by
    have hbr : b ≤ r := le_of_lt (by simpa using hinc ⟨0, Nat.succ_pos _⟩)
    have hih := oddTowerFactor_le rs (b * r) (fun i => by
      have hi := hinc ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
      simpa [List.take_succ_cons, List.prod_cons, mul_assoc] using hi)
    calc
      oddTowerFactor b (r :: rs)
        = (2 * b) * oddTowerFactor (b * r) rs := rfl
      _ ≤ (2 * b) * (2 ^ rs.length * rs.prod) := Nat.mul_le_mul_left _ hih
      _ = 2 ^ (rs.length + 1) * (b * rs.prod) := by rw [pow_succ']; ring
      _ ≤ 2 ^ (rs.length + 1) * (r * rs.prod) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hbr)
      _ = 2 ^ (r :: rs).length * (r :: rs).prod := by simp [List.prod_cons]

lemma two_pow_length_le_prod : ∀ (ps : List ℕ), (∀ p ∈ ps, 3 ≤ p) → 2 ^ ps.length ≤ ps.prod
  | [], _ => by simp
  | p :: ps, h => by
    have hp : 2 ≤ p := by have := h p List.mem_cons_self; omega
    have hih := two_pow_length_le_prod ps (fun q hq => h q (List.mem_cons_of_mem p hq))
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul hp hih

theorem main_proof : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H1_R1.H3 := by
  intro ps m hlen hpr hinc _hm _hlo hhi
  have hm9 : 9 ≤ m := by
    match ps, hlen, hpr, hinc, hhi with
    | p₀ :: p₁ :: p₂ :: rest, _, hpr, hinc, hhi =>
      have hp0_3 : 3 ≤ p₀ := (hpr p₀ (by simp)).2
      have hp1_pr : p₁.Prime := (hpr p₁ (by simp)).1
      have hp2_pr : p₂.Prime := (hpr p₂ (by simp)).1
      have h01 : p₀ < p₁ := by simpa using hinc ⟨1, by simp⟩
      have h12 : p₀ * p₁ < p₂ := by simpa [List.prod_cons] using hinc ⟨2, by simp⟩
      have hp1_5 : 5 ≤ p₁ := by
        by_contra hlt
        have : p₁ = 4 := by omega
        subst this; exact (by decide : ¬ Nat.Prime 4) hp1_pr
      have hp2_17 : 17 ≤ p₂ := by
        have h15 : 15 < p₂ := by nlinarith
        by_contra hlt
        have : p₂ = 16 := by omega
        subst this; exact (by decide : ¬ Nat.Prime 16) hp2_pr
      have hrest : 1 ≤ rest.prod := by
        have hpos : ∀ q ∈ rest, 0 < q := fun q hq => by
          have := (hpr q (by simp [hq])).2; omega
        exact Nat.pos_of_ne_zero (List.prod_ne_zero fun h0 => by have := hpos 0 h0; omega)
      have h2q : 2 ^ 8 < 2 * (p₀ :: p₁ :: p₂ :: rest).prod := by
        simp only [List.prod_cons]
        have h85 : 85 ≤ p₁ * p₂ := by nlinarith
        have h255 : 255 ≤ p₀ * (p₁ * p₂) := by nlinarith
        have h255' : 255 ≤ p₀ * (p₁ * (p₂ * rest.prod)) := by
          calc 255 ≤ p₀ * (p₁ * p₂) := h255
            _ = p₀ * (p₁ * (p₂ * 1)) := by ring
            _ ≤ p₀ * (p₁ * (p₂ * rest.prod)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrest))
        omega
      have hlt_pow : 2 ^ 8 < 2 ^ m := h2q.trans hhi
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_pow
      omega
  have hup_q : Erdos1160.g (2 * ps.prod) ≤ ps.prod * ps.prod := by
    have h1 := g_two_mul_tower_le ps 1 odd_one hpr (fun i => by simpa using hinc i)
    have h2 := oddTowerFactor_le ps 1 (fun i => by simpa using hinc i)
    have h3 := two_pow_length_le_prod ps (fun p hp => (hpr p hp).2)
    rw [one_mul, mul_one] at h1
    calc
      Erdos1160.g (2 * ps.prod) ≤ Erdos1160.g 2 * oddTowerFactor 1 ps := h1
      _ ≤ 1 * oddTowerFactor 1 ps := Nat.mul_le_mul_right _ g_two_le_one
      _ = oddTowerFactor 1 ps := one_mul _
      _ ≤ 2 ^ ps.length * ps.prod := h2
      _ ≤ ps.prod * ps.prod := Nat.mul_le_mul_right _ h3
  have hup : Erdos1160.g (2 * ps.prod) ≤ 2 ^ (2 * m) := by
    have hq_le : ps.prod ≤ 2 ^ m := by omega
    calc
      Erdos1160.g (2 * ps.prod) ≤ ps.prod * ps.prod := hup_q
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hq_le hq_le
      _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
  have hlow := Erdos1160Growth.SharpFamily.higman_lower_all m (by omega)
  have hexp : 27 * (2 * m) + 12 * m ^ 2 ≤ 2 * m ^ 3 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm9
    exact Nat.le.intro (k := 2 * t ^ 3 + 42 * t ^ 2 + 216 * t) (by ring)
  have hpow27 : Erdos1160.g (2 * ps.prod) ^ 27 * 2 ^ (12 * m ^ 2) ≤
      Erdos1160.g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := by
    calc
      Erdos1160.g (2 * ps.prod) ^ 27 * 2 ^ (12 * m ^ 2)
        ≤ (2 ^ (2 * m)) ^ 27 * 2 ^ (12 * m ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hup 27)
      _ = 2 ^ (27 * (2 * m) + 12 * m ^ 2) := by
          rw [← pow_mul, mul_comm _ 27, ← pow_add]
      _ ≤ 2 ^ (2 * m ^ 3) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ Erdos1160.g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := hlow
  have h27 := Nat.le_of_mul_le_mul_right hpow27 (by positivity)
  by_contra hlt
  push_neg at hlt
  exact absurd (Nat.pow_lt_pow_left hlt (by decide : 27 ≠ 0)) (not_lt.mpr h27)

end Erdos1160R1H2R1H3R2H1R1H3

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H1_R1.H3 :=
  Erdos1160R1H2R1H3R2H1R1H3.main_proof
