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
# Proof of `Erdos1160.erdos_1160.R1.H2.R1.H3.R2.H2.R1.H1`

Proves `g (2 ^ a * p ^ 2) ≤ g (2 ^ m)` for every `a ≥ 2` and every prime `p > 2 ^ a`,
across all `m` with `2^(m-1) < 2^a * p^2 < 2^m` (no asymptotic threshold on `m`).

Every group of order `2^a * p^2` (`p > 2^a`) has a unique normal Sylow `p`-subgroup `P`
(`ZMod (p^2)` or `ZMod p × ZMod p`) complemented by a Sylow 2-subgroup `S` of order `2^a`.
* On `P = ZMod (p^2)`, reduction modulo `p` has odd kernel of size `p`, giving at most `2^a`
  actions of `S`.
* On `P = ZMod p × ZMod p` for `a ≥ 3`, Sylow-2 conjugacy in `GL₂(F_p)` yields a
  `p`-independent linear-exponent bound:
  - for `p ≡ 1 (mod 4)`, inside the odd-index monomial subgroup `W` of order `2(p - 1)^2`
    (giving `≤ 2^(2a) + 2^(4a - 3)` classes);
  - for `p ≡ 3 (mod 4)`, inside the odd-index subgroup `F_p[i]ˣ ⋊ ⟨J⟩` of order `2(p^2 - 1)`
    using Hilbert 90 to collapse off-diagonal elements to `{J, z₀ * J}` (giving `≤ 2^a + 2^(2a)`).
  Together `g (2^a * p^2) ≤ g (2^a) * 2^(4a - 2) ≤ 2^(a(a-1)(a+1)/3 + 4a - 2)`, beaten by
  `higman_lower_all` for all `m ≥ 3a + 1` (`a ≥ 3`).
* For `a = 2` (`p ≥ 5`, `m ≥ 7`), explicit `GL₂(F_p)` normal forms for `C₄` and `V₄` give
  `g (4 * p^2) ≤ 4 + 4 + 10 + 10 + 1 = 29 ≤ 32 = 2^5 ≤ g (2^7) ≤ g (2^m)`.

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


namespace Erdos1160R1H2R1H3R2H2R1H1

open CategoryTheory Erdos1160LargePrime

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
    Nonempty (G ≃* Multiplicative (ZMod n)) := by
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
  exact ⟨(MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩)).symm⟩

/-- Every group of order `p ^ 2` (`p` prime) is isomorphic to `ZMod (p ^ 2)` or `ZMod p × ZMod p`. -/
lemma card_prime_sq_cases {P : Type*} [Group P] [Finite P] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card P = p ^ 2) :
    Nonempty (P ≃* Multiplicative (ZMod (p ^ 2))) ∨
    Nonempty (P ≃* Multiplicative (ZMod p × ZMod p)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  letI : CommGroup P := IsPGroup.commGroupOfCardEqPrimeSq hcard
  by_cases hcyc : ∃ x : P, orderOf x = p ^ 2
  · rcases hcyc with ⟨x, hx⟩
    exact Or.inl (zmod_mulEquiv_of_orderOf_eq (pow_pos hp.pos 2) hcard hx)
  · right
    have hexp : ∀ x : P, x ^ p = 1 := by
      intro x
      have hd : orderOf x ∣ p ^ 2 := hcard ▸ orderOf_dvd_natCard x
      rcases (Nat.dvd_prime_pow hp).mp hd with ⟨k, hk, hok⟩
      have hk1 : k ≤ 1 := by
        by_contra hgt
        have : k = 2 := by omega
        subst this
        exact hcyc ⟨x, hok⟩
      exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hok]; simpa using Nat.pow_dvd_pow p hk1)
    have hex1 : ∃ e₁ : P, e₁ ≠ 1 := by
      by_contra hall; push_neg at hall
      have : Subsingleton P := ⟨fun a b => by rw [hall a, hall b]⟩
      have := Finite.card_le_one_iff_subsingleton.mpr this
      have hp2 := hp.two_le
      nlinarith
    rcases hex1 with ⟨e₁, he₁⟩
    have ho₁ : orderOf e₁ = p := by
      have hd := orderOf_dvd_of_pow_eq_one (hexp e₁)
      rcases (Nat.dvd_prime hp).mp hd with h1 | h1
      · exact absurd (orderOf_eq_one_iff.mp h1) he₁
      · exact h1
    let H₁ := Subgroup.zpowers e₁
    have hH₁ : Nat.card H₁ = p := by rw [Nat.card_zpowers, ho₁]
    have hex2 : ∃ e₂ : P, e₂ ∉ H₁ := by
      by_contra hall; push_neg at hall
      have htop : H₁ = ⊤ := eq_top_iff.mpr fun x _ => hall x
      have hm := H₁.card_mul_index
      rw [hH₁, htop, Subgroup.index_top, mul_one, hcard] at hm
      have hp2 := hp.two_le
      nlinarith
    rcases hex2 with ⟨e₂, he₂⟩
    let φ : Multiplicative (ZMod p × ZMod p) →* P :=
      { toFun := fun v => e₁ ^ v.toAdd.1.val * e₂ ^ v.toAdd.2.val
        map_one' := by simp
        map_mul' := fun x y => by
          rcases hx : x.toAdd with ⟨a₁, a₂⟩
          rcases hy : y.toAdd with ⟨b₁, b₂⟩
          simp only [toAdd_mul, hx, hy, Prod.fst_add, Prod.snd_add]
          have hpow : ∀ (g : P) (u v : ZMod p), g ^ (u + v).val = g ^ u.val * g ^ v.val := by
            intro g u v
            rw [ZMod.val_add]
            let s := u.val + v.val
            calc
              g ^ (s % p) = (g ^ p) ^ (s / p) * g ^ (s % p) := by simp [hexp g]
              _ = g ^ (p * (s / p) + s % p) := by rw [pow_add, pow_mul]
              _ = g ^ s := by rw [Nat.div_add_mod]
              _ = g ^ u.val * g ^ v.val := pow_add g _ _
          rw [hpow e₁, hpow e₂]
          exact mul_mul_mul_comm _ _ _ _ }
    have hker : ∀ v, φ v = 1 → v = 1 := by
      intro v hv
      apply Multiplicative.toAdd.injective
      rcases hv' : v.toAdd with ⟨a, b⟩
      have hab : e₁ ^ a.val * e₂ ^ b.val = 1 := by simpa [φ, hv'] using hv
      have hb0 : b = 0 := by
        by_contra hbne
        have hblt : b.val < p := ZMod.val_lt b
        have hbpos : 0 < b.val := Nat.pos_of_ne_zero fun h => hbne ((ZMod.val_eq_zero b).mp h)
        have hcop : Nat.Coprime b.val p :=
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hbpos hblt)).symm
        have he2b : e₂ ^ b.val ∈ H₁ := by
          have : e₂ ^ b.val = (e₁ ^ a.val)⁻¹ := eq_inv_of_mul_eq_one_right hab
          rw [this]
          exact H₁.inv_mem (H₁.pow_mem (Subgroup.mem_zpowers e₁) _)
        have hbez : (b.val : ℤ) * Nat.gcdA b.val p + (p : ℤ) * Nat.gcdB b.val p = 1 := by
          have := Nat.gcd_eq_gcd_ab b.val p
          rw [hcop.gcd_eq_one, Nat.cast_one] at this
          linarith
        have he2_mem : e₂ ∈ H₁ := by
          have heq : e₂ = (e₂ ^ b.val) ^ (Nat.gcdA b.val p) * (e₂ ^ p) ^ (Nat.gcdB b.val p) := by
            rw [← zpow_natCast e₂ b.val, ← zpow_mul, ← zpow_natCast e₂ p, ← zpow_mul,
              ← zpow_add, hbez, zpow_one]
          rw [heq, hexp e₂, one_zpow, mul_one]
          exact H₁.zpow_mem he2b _
        exact he₂ he2_mem
      subst hb0
      have ha1 : e₁ ^ a.val = 1 := by simpa using hab
      have hdvd : p ∣ a.val := by
        rcases orderOf_dvd_of_pow_eq_one ha1 with ⟨t, ht⟩
        exact ⟨t, ht.trans (congrArg (· * t) ho₁)⟩
      have ha0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt a)
      exact Prod.ext ((ZMod.val_eq_zero a).mp ha0) rfl
    have hinj : Function.Injective φ := fun x y hxy =>
      eq_of_mul_inv_eq_one (hker (x * y⁻¹) (by simp [map_mul, map_inv, hxy]))
    letI : Fintype P := Fintype.ofFinite P
    have hcard_eq : Fintype.card (Multiplicative (ZMod p × ZMod p)) = Fintype.card P := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, hcard, sq]
    exact ⟨(MulEquiv.ofBijective φ
      ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_eq⟩)).symm⟩

/-- `|Hom(S, MulAut (ZMod (p ^ 2)))| ≤ 2 ^ a` for every 2-group `S` of order `2 ^ a` and odd prime `p`.
Uses reduction mod `p` (whose kernel has odd order `p`) to avoid needing cyclicity of `(ZMod (p^2))ˣ`. -/
lemma card_hom_two_group_zmod_sq_le {S : Type*} [Group S] [Finite S] {a p : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hS : Nat.card S = 2 ^ a) :
    Nat.card (S →* MulAut (Multiplicative (ZMod (p ^ 2)))) ≤ 2 ^ a := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let redRing : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  let red : (ZMod (p ^ 2))ˣ →* (ZMod p)ˣ := Units.map redRing.toMonoidHom
  let comp : (S →* MulAut (Multiplicative (ZMod (p ^ 2)))) → (S →* (ZMod p)ˣ) := fun φ =>
    red.comp ((mulAutZModEquivUnits (p ^ 2)).toMonoidHom.comp φ)
  have hker_pow : ∀ u : (ZMod (p ^ 2))ˣ, red u = 1 → u ^ p = 1 := by
    intro u hu
    have h0 : redRing (u : ZMod (p ^ 2)) = 1 := congrArg Units.val hu
    have hsub : redRing ((u : ZMod (p ^ 2)) - 1) = 0 := by rw [map_sub, h0, map_one, sub_self]
    have hdvd : p ∣ ((u : ZMod (p ^ 2)) - 1).val := by
      have : (((((u : ZMod (p ^ 2)) - 1).val : ℕ) : ZMod p)) = 0 := by
        simpa [redRing, map_natCast, ZMod.natCast_zmod_val] using hsub
      exact (ZMod.natCast_eq_zero_iff _ p).mp this
    rcases hdvd with ⟨k, hk⟩
    have hu_eq : (u : ZMod (p ^ 2)) = 1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
      have h1 : ((u : ZMod (p ^ 2)) - 1) = (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
        rw [← ZMod.natCast_zmod_val ((u : ZMod (p ^ 2)) - 1), hk, Nat.cast_mul]
      linear_combination h1
    ext
    push_cast
    rw [hu_eq]
    have hpsq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
    have hbin : ∀ m : ℕ, (1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) ^ m =
        1 + (m : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hps : (1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) ^ (m + 1) =
            (1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) ^ m *
            (1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) := pow_succ _ m
        rw [hps, ih, Nat.cast_add, Nat.cast_one]
        calc
          (1 + (m : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))) *
              (1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))
            = 1 + ((m : ZMod (p ^ 2)) + 1) * ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) +
                (m : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
                  ((k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) := by ring
          _ = 1 + ((m : ZMod (p ^ 2)) + 1) * ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) := by
                rw [hpsq]; ring
    rw [hbin p]
    calc
      1 + (p : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))
        = 1 + ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (k : ZMod (p ^ 2)) := by ring
      _ = 1 := by rw [hpsq]; ring
  have hinj : Function.Injective comp := by
    intro φ₁ φ₂ h
    apply DFunLike.ext; intro s
    let u₁ := mulAutZModEquivUnits (p ^ 2) (φ₁ s)
    let u₂ := mulAutZModEquivUnits (p ^ 2) (φ₂ s)
    suffices hu : u₁ = u₂ from (mulAutZModEquivUnits (p ^ 2)).injective hu
    let u := u₁ * u₂⁻¹
    have hred1 : red u = 1 := by
      have hs := congrArg (fun f : S →* (ZMod p)ˣ => f s) h
      simp only [comp, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hs
      simp [u, u₁, u₂, map_mul, map_inv, hs]
    have hup : u ^ p = 1 := hker_pow u hred1
    have hu2a : u ^ (2 ^ a) = 1 := by
      have hspow : s ^ (2 ^ a) = 1 := by
        letI : Fintype S := Fintype.ofFinite S
        have hf : Fintype.card S = 2 ^ a := by rw [← Nat.card_eq_fintype_card]; exact hS
        rw [← hf]; exact pow_card_eq_one
      have h1 : u₁ ^ (2 ^ a) = 1 := by
        dsimp only [u₁]; rw [← map_pow, ← map_pow, hspow, map_one, map_one]
      have h2 : u₂ ^ (2 ^ a) = 1 := by
        dsimp only [u₂]; rw [← map_pow, ← map_pow, hspow, map_one, map_one]
      simp [u, mul_pow, inv_pow, h1, h2]
    have hcop : Nat.Coprime p (2 ^ a) := by
      have h2p : Nat.Coprime p 2 := by
        rw [Nat.coprime_two_right]; exact hodd
      exact h2p.pow_right a
    have hord_eq : orderOf u = 1 :=
      Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd
        (orderOf_dvd_of_pow_eq_one hup) (orderOf_dvd_of_pow_eq_one hu2a))
    exact eq_of_mul_inv_eq_one (orderOf_eq_one_iff.mp hord_eq)
  have : Finite (S →* (ZMod p)ˣ) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective comp hinj).trans (card_hom_cyclic_le.trans hS.le)

/-- Lightweight `2 × 2` matrix over a ring. -/
structure Mat2 (F : Type) where
  a : F
  b : F
  c : F
  d : F
  deriving DecidableEq

namespace Mat2

lemma ext {F : Type} {M N : Mat2 F} (ha : M.a = N.a) (hb : M.b = N.b)
    (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; congr

def det {F : Type} [CommRing F] (M : Mat2 F) : F := M.a * M.d - M.b * M.c

def one {F : Type} [CommRing F] : Mat2 F := ⟨1, 0, 0, 1⟩

def mul {F : Type} [CommRing F] (M N : Mat2 F) : Mat2 F :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def act {F : Type} [CommRing F] (M : Mat2 F) (v : F × F) : F × F :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

lemma det_one {F : Type} [CommRing F] : (one : Mat2 F).det = 1 := by simp [det, one]

lemma det_mul {F : Type} [CommRing F] (M N : Mat2 F) : (mul M N).det = M.det * N.det := by
  simp only [det, mul]; ring

lemma mul_assoc' {F : Type} [CommRing F] (M N K : Mat2 F) :
    mul (mul M N) K = mul M (mul N K) := by
  apply Mat2.ext <;> simp only [mul] <;> ring

lemma one_mul' {F : Type} [CommRing F] (M : Mat2 F) : mul one M = M := by
  apply Mat2.ext <;> simp only [mul, one] <;> ring

lemma mul_one' {F : Type} [CommRing F] (M : Mat2 F) : mul M one = M := by
  apply Mat2.ext <;> simp only [mul, one] <;> ring

lemma act_mul {F : Type} [CommRing F] (M N : Mat2 F) (v : F × F) :
    act (mul M N) v = act M (act N v) := by
  ext <;> simp only [act, mul] <;> ring

lemma act_one {F : Type} [CommRing F] (v : F × F) : act one v = v := by
  ext <;> simp only [act, one] <;> ring

lemma act_add {F : Type} [CommRing F] (M : Mat2 F) (v w : F × F) :
    act M (v + w) = act M v + act M w := by
  ext <;> simp only [act, Prod.fst_add, Prod.snd_add] <;> ring

lemma act_smul {F : Type} [CommRing F] (M : Mat2 F) (r : F) (v : F × F) :
    act M (r * v.1, r * v.2) = (r * (act M v).1, r * (act M v).2) := by
  ext <;> simp only [act] <;> ring

def inv {F : Type} [Field F] (M : Mat2 F) : Mat2 F :=
  let di := M.det⁻¹
  ⟨M.d * di, -M.b * di, -M.c * di, M.a * di⟩

lemma inv_mul' {F : Type} [Field F] {M : Mat2 F} (h : M.det ≠ 0) : mul (inv M) M = one := by
  apply Mat2.ext <;> simp only [mul, inv, one]
  · have : M.d * M.det⁻¹ * M.a + -M.b * M.det⁻¹ * M.c = M.det * M.det⁻¹ := by
      simp only [det]; ring
    rw [this, mul_inv_cancel₀ h]
  · ring
  · ring
  · have : -M.c * M.det⁻¹ * M.b + M.a * M.det⁻¹ * M.d = M.det * M.det⁻¹ := by
      simp only [det]; ring
    rw [this, mul_inv_cancel₀ h]

lemma det_inv' {F : Type} [Field F] {M : Mat2 F} (h : M.det ≠ 0) : (inv M).det ≠ 0 := by
  intro h0
  have := det_mul (inv M) M
  rw [inv_mul' h, det_one, h0, zero_mul] at this
  exact one_ne_zero this

end Mat2

/-- Invertible `2 × 2` matrices over `ZMod p`. -/
def GL2 (p : ℕ) := {M : Mat2 (ZMod p) // M.det ≠ 0}

instance instGroupGL2 (p : ℕ) [Fact p.Prime] : Group (GL2 p) where
  one := ⟨Mat2.one, by rw [Mat2.det_one]; exact one_ne_zero⟩
  mul M N := ⟨Mat2.mul M.1 N.1, by rw [Mat2.det_mul]; exact mul_ne_zero M.2 N.2⟩
  inv M := ⟨Mat2.inv M.1, Mat2.det_inv' M.2⟩
  mul_assoc M N K := Subtype.ext (Mat2.mul_assoc' M.1 N.1 K.1)
  one_mul M := Subtype.ext (Mat2.one_mul' M.1)
  mul_one M := Subtype.ext (Mat2.mul_one' M.1)
  inv_mul_cancel M := Subtype.ext (Mat2.inv_mul' M.2)

@[simp] lemma GL2.one_val (p : ℕ) [Fact p.Prime] : (1 : GL2 p).1 = Mat2.one := rfl
@[simp] lemma GL2.mul_val {p : ℕ} [Fact p.Prime] (M N : GL2 p) : (M * N).1 = Mat2.mul M.1 N.1 := rfl
@[simp] lemma GL2.inv_val {p : ℕ} [Fact p.Prime] (M : GL2 p) : (M⁻¹).1 = Mat2.inv M.1 := rfl

private lemma finite_semidirect {N H : Type*} [Group N] [Group H] [Finite N] [Finite H]
    (φ : H →* MulAut N) : Finite (SemidirectProduct N H φ) :=
  Finite.of_equiv (N × H)
    ⟨fun x => ⟨x.1, x.2⟩, fun x => (x.left, x.right), fun _ => rfl, fun _ => rfl⟩

instance instFiniteSemidirect {N H : Type*} [Group N] [Group H] [Finite N] [Finite H]
    (φ : H →* MulAut N) : Finite (SemidirectProduct N H φ) :=
  Finite.of_equiv (N × H)
    ⟨fun p => ⟨p.1, p.2⟩, fun s => (s.left, s.right), fun _ => rfl, fun _ => rfl⟩

instance instFiniteGL2 (p : ℕ) [NeZero p] : Finite (GL2 p) := by
  let emb : GL2 p → ZMod p × ZMod p × ZMod p × ZMod p :=
    fun M => (M.1.a, M.1.b, M.1.c, M.1.d)
  exact Finite.of_injective emb fun M N h => by
    apply Subtype.ext
    rcases M with ⟨⟨a₁, b₁, c₁, d₁⟩, _⟩
    rcases N with ⟨⟨a₂, b₂, c₂, d₂⟩, _⟩
    simp only [emb, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Explicit isomorphism `MulAut (Multiplicative (ZMod p × ZMod p)) ≃* GL2 p`. -/
def mulAutVecEquivGL2 (p : ℕ) [Fact p.Prime] :
    MulAut (Multiplicative (ZMod p × ZMod p)) ≃* GL2 p := by
  have hlin : ∀ (φ : Multiplicative (ZMod p × ZMod p) →* Multiplicative (ZMod p × ZMod p))
      (v : ZMod p × ZMod p),
      (φ (Multiplicative.ofAdd v)).toAdd =
        Mat2.act ⟨(φ (Multiplicative.ofAdd (1, 0))).toAdd.1,
                  (φ (Multiplicative.ofAdd (0, 1))).toAdd.1,
                  (φ (Multiplicative.ofAdd (1, 0))).toAdd.2,
                  (φ (Multiplicative.ofAdd (0, 1))).toAdd.2⟩ v := by
    intro φ v
    have hv : Multiplicative.ofAdd v =
        (Multiplicative.ofAdd ((1, 0) : ZMod p × ZMod p)) ^ v.1.val *
        (Multiplicative.ofAdd ((0, 1) : ZMod p × ZMod p)) ^ v.2.val := by
      apply Multiplicative.toAdd.injective
      ext <;> simp [toAdd_mul, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [hv, map_mul, map_pow, map_pow, toAdd_mul, toAdd_pow, toAdd_pow]
    ext <;> simp [Mat2.act, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  let toM : (Multiplicative (ZMod p × ZMod p) →* Multiplicative (ZMod p × ZMod p)) →
      Mat2 (ZMod p) := fun φ =>
    ⟨(φ (Multiplicative.ofAdd (1, 0))).toAdd.1,
     (φ (Multiplicative.ofAdd (0, 1))).toAdd.1,
     (φ (Multiplicative.ofAdd (1, 0))).toAdd.2,
     (φ (Multiplicative.ofAdd (0, 1))).toAdd.2⟩
  have htoM_mul : ∀ φ ψ, toM (φ.comp ψ) = Mat2.mul (toM φ) (toM ψ) := by
    intro φ ψ
    apply Mat2.ext
    · have := congrArg Prod.fst (hlin φ (ψ (Multiplicative.ofAdd (1, 0))).toAdd)
      simpa [toM, Mat2.mul, Mat2.act] using this
    · have := congrArg Prod.fst (hlin φ (ψ (Multiplicative.ofAdd (0, 1))).toAdd)
      simpa [toM, Mat2.mul, Mat2.act] using this
    · have := congrArg Prod.snd (hlin φ (ψ (Multiplicative.ofAdd (1, 0))).toAdd)
      simpa [toM, Mat2.mul, Mat2.act] using this
    · have := congrArg Prod.snd (hlin φ (ψ (Multiplicative.ofAdd (0, 1))).toAdd)
      simpa [toM, Mat2.mul, Mat2.act] using this
  have htoM_one : toM (MonoidHom.id _) = Mat2.one := by apply Mat2.ext <;> simp [toM, Mat2.one]
  exact
    { toFun := fun φ => ⟨toM φ.toMonoidHom, fun h0 => by
        have hcomp : φ.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id _ :=
          MonoidHom.ext fun x => φ.apply_symm_apply x
        have hd := congrArg Mat2.det (htoM_mul φ.toMonoidHom φ.symm.toMonoidHom)
        rw [hcomp, htoM_one, Mat2.det_one, Mat2.det_mul, h0, zero_mul] at hd
        exact one_ne_zero hd⟩
      invFun := fun M =>
        { toFun := fun x => Multiplicative.ofAdd (Mat2.act M.1 x.toAdd)
          invFun := fun x => Multiplicative.ofAdd (Mat2.act (M⁻¹).1 x.toAdd)
          left_inv := fun x => by
            apply Multiplicative.toAdd.injective
            simp only [toAdd_ofAdd, ← Mat2.act_mul]
            change Mat2.act (M⁻¹ * M).1 x.toAdd = x.toAdd
            rw [inv_mul_cancel]; exact Mat2.act_one _
          right_inv := fun x => by
            apply Multiplicative.toAdd.injective
            simp only [toAdd_ofAdd, ← Mat2.act_mul]
            change Mat2.act (M * M⁻¹).1 x.toAdd = x.toAdd
            rw [mul_inv_cancel]; exact Mat2.act_one _
          map_mul' := fun x y => by
            apply Multiplicative.toAdd.injective
            simp only [toAdd_mul, toAdd_ofAdd, Mat2.act_add] }
      left_inv := fun φ => by
        apply DFunLike.ext; intro x
        apply Multiplicative.toAdd.injective
        simp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd]
        rw [← hlin φ.toMonoidHom x.toAdd, ofAdd_toAdd]
        rfl
      right_inv := fun M => by
        apply Subtype.ext
        apply Mat2.ext <;> simp [toM, Mat2.act]
      map_mul' := fun φ ψ => Subtype.ext (htoM_mul φ.toMonoidHom ψ.toMonoidHom) }

/-- Exact cardinality `|GL2 p| = (p ^ 2 - 1) * (p ^ 2 - p)` for prime `p`. -/
lemma card_GL2 {p : ℕ} (hp : p.Prime) :
    Nat.card (GL2 p) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let Col0 := {v : ZMod p × ZMod p // v ≠ (0, 0)}
  let Col1 (v : Col0) := {w : ZMod p × ZMod p // v.1.1 * w.2 - w.1 * v.1.2 ≠ 0}
  have heqv : GL2 p ≃ (v : Col0) × Col1 v :=
    { toFun := fun M =>
        ⟨⟨(M.1.a, M.1.c), fun h => by
            rcases Prod.mk.inj h with ⟨ha, hc⟩
            apply M.2; simp [Mat2.det, ha, hc]⟩,
         ⟨(M.1.b, M.1.d), M.2⟩⟩
      invFun := fun s => ⟨⟨s.1.1.1, s.2.1.1, s.1.1.2, s.2.1.2⟩, s.2.2⟩
      left_inv := fun M => Subtype.ext (by rcases M with ⟨⟨_, _, _, _⟩, _⟩; rfl)
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl }
  have hCol0 : Fintype.card Col0 = p ^ 2 - 1 := by
    have h1 : Fintype.card {v : ZMod p × ZMod p // v = (0, 0)} = 1 :=
      Fintype.card_unique
    have h2 : Fintype.card Col0 = Fintype.card (ZMod p × ZMod p) -
        Fintype.card {v : ZMod p × ZMod p // v = (0, 0)} :=
      Fintype.card_subtype_compl (fun v : ZMod p × ZMod p => v = (0, 0))
    rw [h2, h1, Fintype.card_prod, ZMod.card, sq]
  have hCol1 : ∀ v : Col0, Fintype.card (Col1 v) = p ^ 2 - p := by
    intro v
    have hcomp : Fintype.card {w : ZMod p × ZMod p // v.1.1 * w.2 - w.1 * v.1.2 = 0} = p := by
      by_cases ha : v.1.1 ≠ 0
      · let eqv : ZMod p ≃ {w : ZMod p × ZMod p // v.1.1 * w.2 - w.1 * v.1.2 = 0} :=
          { toFun := fun b => ⟨(b, v.1.1⁻¹ * (b * v.1.2)), by
              rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_self]⟩
            invFun := fun w => w.1.1
            left_inv := fun _ => rfl
            right_inv := fun w => by
              apply Subtype.ext; apply Prod.ext
              · rfl
              · have h0 : v.1.1 * w.1.2 = w.1.1 * v.1.2 := sub_eq_zero.mp w.2
                have := congrArg (v.1.1⁻¹ * ·) h0
                simpa [← mul_assoc, inv_mul_cancel₀ ha] using this.symm }
        rw [← Fintype.card_congr eqv, ZMod.card]
      · push_neg at ha
        have hc : v.1.2 ≠ 0 := fun h => v.2 (Prod.ext ha h)
        let eqv : ZMod p ≃ {w : ZMod p × ZMod p // v.1.1 * w.2 - w.1 * v.1.2 = 0} :=
          { toFun := fun d => ⟨(0, d), by simp [ha]⟩
            invFun := fun w => w.1.2
            left_inv := fun _ => rfl
            right_inv := fun w => by
              apply Subtype.ext; apply Prod.ext
              · have h0 : w.1.1 * v.1.2 = 0 := by simpa [ha] using w.2
                exact ((mul_eq_zero.mp h0).resolve_right hc).symm
              · rfl }
        rw [← Fintype.card_congr eqv, ZMod.card]
    have hsub := Fintype.card_subtype_compl (fun w : ZMod p × ZMod p => v.1.1 * w.2 - w.1 * v.1.2 = 0)
    have htot : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by
      rw [Fintype.card_prod, ZMod.card, sq]
    change Fintype.card {w : ZMod p × ZMod p // ¬ v.1.1 * w.2 - w.1 * v.1.2 = 0} = p ^ 2 - p
    rw [hsub, htot, hcomp]
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [hCol1, hCol0]

/-- Every finite 2-subgroup `H ≤ G` conjugates into any odd-index subgroup `W ≤ G`. -/
lemma exists_conj_le_of_odd_index {G : Type*} [Group G] [Finite G]
    (W : Subgroup G) (hodd : Odd W.index)
    (H : Subgroup G) (hH : IsPGroup 2 H) :
    ∃ c : G, ∀ x ∈ H, c * x * c⁻¹ ∈ W := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let TW : Sylow 2 W := default
  let T₀ : Subgroup G := TW.toSubgroup.map W.subtype
  have hT₀_card : Nat.card T₀ = Nat.card TW := by
    let eqv : TW ≃ T₀ := Equiv.ofBijective
      (fun x : TW => ⟨(x.1 : G), ⟨x.1, x.2, rfl⟩⟩)
      ⟨fun ⟨⟨a, ha⟩, ha'⟩ ⟨⟨b, hb⟩, hb'⟩ h => by
          have hab : a = b := congrArg Subtype.val h
          subst hab; rfl,
       fun ⟨_, ⟨w, hw, rfl⟩⟩ => ⟨⟨w, hw⟩, rfl⟩⟩
    exact (Nat.card_congr eqv).symm
  have hfac : (Nat.card G).factorization 2 = (Nat.card W).factorization 2 := by
    have hm := W.card_mul_index
    rw [← hm, Nat.factorization_mul Nat.card_pos.ne' (Subgroup.index_ne_zero_of_finite),
      Finsupp.coe_add, Pi.add_apply]
    have hnd : ¬ 2 ∣ W.index := by
      rcases hodd with ⟨k, hk⟩; omega
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  have hT₀_p : IsPGroup 2 T₀ := by
    refine IsPGroup.of_card (n := (Nat.card W).factorization 2) ?_
    rw [hT₀_card, TW.card_eq_multiplicity]
  rcases hT₀_p.exists_le_sylow with ⟨S₀, hT₀_le⟩
  have hT₀_eq : T₀ = S₀.toSubgroup := by
    letI : Fintype T₀ := Fintype.ofFinite T₀
    letI : Fintype S₀.toSubgroup := Fintype.ofFinite _
    apply SetLike.ext'
    have hc_le : Nat.card S₀.toSubgroup ≤ Nat.card T₀ := by
      change Nat.card S₀ ≤ Nat.card T₀
      rw [hT₀_card, TW.card_eq_multiplicity, S₀.card_eq_multiplicity, hfac]
    exact Set.eq_of_subset_of_card_le hT₀_le (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hc_le)
  rcases hH.exists_le_sylow with ⟨SH, hH_le⟩
  rcases MulAction.exists_smul_eq G SH S₀ with ⟨c, hc⟩
  refine ⟨c, fun x hx => ?_⟩
  have hmem : c * x * c⁻¹ ∈ S₀.toSubgroup := by
    rw [← hc]
    exact ⟨x, hH_le hx, rfl⟩
  rw [← hT₀_eq] at hmem
  rcases hmem with ⟨w, _, hw⟩
  rw [← hw]
  exact w.2

/-- Abstract index-2 action-conjugacy bound: if `sgn : W →* C₂` has kernel `D`, and every element
`w ∈ W \ D` with `w ^ (2 ^ a) = 1` is `D`-conjugate to `toW r` for some `r : Rep`, then every
`φ : S →* W` (`|S| = 2 ^ a`) maps to an index in a type of size `≤ BD + 2 ^ a * BD₀ * |Rep|`
such that equal indices give `W`-conjugate homomorphisms. -/
lemma exists_index_two_conj_code {W S : Type} [Group W] [Finite W] [Group S] [Finite S]
    {a BD BD₀ : ℕ} (ha : 1 ≤ a) (hS : Nat.card S = 2 ^ a)
    (sgn : W →* Multiplicative (ZMod 2))
    (hBD : Nat.card (S →* sgn.ker) ≤ BD)
    (hBD₀ : ∀ (K : Subgroup S), Nat.card K = 2 ^ (a - 1) → Nat.card (K →* sgn.ker) ≤ BD₀)
    {Rep : Type} [Finite Rep] (toW : Rep → W)
    (hrep : ∀ w : W, sgn w ≠ 1 → w ^ (2 ^ a) = 1 →
      ∃ d : sgn.ker, ∃ r : Rep, d.1 * w * d.1⁻¹ = toW r) :
    ∃ (ι : Type) (_ : Finite ι) (code : (S →* W) → ι),
      Nat.card ι ≤ BD + 2 ^ a * (BD₀ * Nat.card Rep) ∧
      ∀ φ₁ φ₂ : S →* W, code φ₁ = code φ₂ →
        ∃ c : W, ∀ s : S, φ₂ s = c * φ₁ s * c⁻¹ := by
  classical
  let C2 := Multiplicative (ZMod 2)
  let Nontriv := {χ : S →* C2 // χ ≠ 1}
  have hex_s0 : ∀ χ : Nontriv, ∃ s : S, χ.1 s ≠ 1 := fun χ => by
    by_contra hall; push_neg at hall
    exact χ.2 (by ext s; exact hall s)
  let s0 : Nontriv → S := fun χ => (hex_s0 χ).choose
  have hs0 : ∀ χ : Nontriv, χ.1 (s0 χ) ≠ 1 := fun χ => (hex_s0 χ).choose_spec
  have hker_card : ∀ χ : Nontriv, Nat.card χ.1.ker = 2 ^ (a - 1) := by
    intro χ
    have hsurj : Function.Surjective χ.1 := by
      intro y
      by_cases hy : y = 1
      · exact ⟨1, by simp [hy]⟩
      · refine ⟨s0 χ, ?_⟩
        have hy' : y.toAdd = 1 :=
          ((by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) y.toAdd).resolve_left
            fun h => hy (Multiplicative.toAdd.injective h)
        have hs' : (χ.1 (s0 χ)).toAdd = 1 :=
          ((by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (χ.1 (s0 χ)).toAdd).resolve_left
            fun h => hs0 χ (Multiplicative.toAdd.injective h)
        exact Multiplicative.toAdd.injective (hs'.trans hy'.symm)
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective χ.1 hsurj).toEquiv
    have hm := χ.1.ker.card_mul_index
    change Nat.card χ.1.ker * Nat.card (S ⧸ χ.1.ker) = Nat.card S at hm
    rw [hq, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hS] at hm
    have hpow : 2 ^ a = 2 ^ (a - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel ha]
    omega
  let ι : Type := (S →* sgn.ker) ⊕ ((χ : Nontriv) × ((χ.1.ker →* sgn.ker) × Rep))
  have : Finite (S →* sgn.ker) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : Finite (S →* C2) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : ∀ χ : Nontriv, Finite (χ.1.ker →* sgn.ker) := fun _ =>
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hι_fin : Finite ι := inferInstance
  have hι_card : Nat.card ι ≤ BD + 2 ^ a * (BD₀ * Nat.card Rep) := by
    letI : Fintype (S →* sgn.ker) := Fintype.ofFinite _
    letI : Fintype Nontriv := Fintype.ofFinite _
    letI : ∀ χ : Nontriv, Fintype (χ.1.ker →* sgn.ker) := fun _ => Fintype.ofFinite _
    letI : Fintype Rep := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma]
    have hsum : ∑ χ : Nontriv, Fintype.card ((χ.1.ker →* sgn.ker) × Rep) ≤
        2 ^ a * (BD₀ * Nat.card Rep) := by
      calc
        ∑ χ : Nontriv, Fintype.card ((χ.1.ker →* sgn.ker) × Rep)
          = ∑ χ : Nontriv, Nat.card (χ.1.ker →* sgn.ker) * Nat.card Rep := by
              refine Finset.sum_congr rfl fun χ _ => ?_
              rw [Fintype.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        _ ≤ ∑ _χ : Nontriv, (BD₀ * Nat.card Rep) :=
              Finset.sum_le_sum fun χ _ => Nat.mul_le_mul_right _ (hBD₀ χ.1.ker (hker_card χ))
        _ = Fintype.card Nontriv * (BD₀ * Nat.card Rep) := by simp
        _ ≤ 2 ^ a * (BD₀ * Nat.card Rep) := by
              refine Nat.mul_le_mul_right _ ?_
              rw [← Nat.card_eq_fintype_card]
              have hsub : Nat.card Nontriv ≤ Nat.card (S →* C2) :=
                Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
              exact hsub.trans (card_hom_cyclic_le.trans hS.le)
    rw [← Nat.card_eq_fintype_card (α := S →* sgn.ker)]
    exact Nat.add_le_add hBD hsum
  have hconj_data : ∀ (φ : S →* W) (hnt : sgn.comp φ ≠ 1),
      ∃ (d : sgn.ker) (r : Rep), d.1 * φ (s0 ⟨sgn.comp φ, hnt⟩) * d.1⁻¹ = toW r := by
    intro φ hnt
    apply hrep (φ (s0 ⟨sgn.comp φ, hnt⟩)) (hs0 ⟨sgn.comp φ, hnt⟩)
    rw [← map_pow]
    letI : Fintype S := Fintype.ofFinite S
    have hf : Fintype.card S = 2 ^ a := by rw [← Nat.card_eq_fintype_card]; exact hS
    rw [← hf, pow_card_eq_one, map_one]
  let conjHom : ∀ (d : sgn.ker) (φ : S →* W), S →* W := fun d φ =>
    { toFun := fun s => d.1 * φ s * d.1⁻¹
      map_one' := by simp
      map_mul' := fun x y => by simp [map_mul, mul_assoc] }
  have hsgn_conj : ∀ d φ s, sgn (conjHom d φ s) = sgn (φ s) := fun d φ s => by
    simp only [conjHom, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_inv]
    have hd : sgn d.1 = 1 := d.2
    simp [hd]
  let code : (S →* W) → ι := fun φ =>
    if h1 : sgn.comp φ = 1 then
      Sum.inl
        { toFun := fun s => ⟨φ s, congrArg (fun f : S →* C2 => f s) h1⟩
          map_one' := by ext; simp
          map_mul' := fun x y => by ext; simp }
    else
      let χ : Nontriv := ⟨sgn.comp φ, h1⟩
      let d : sgn.ker := (hconj_data φ h1).choose
      let r : Rep := (hconj_data φ h1).choose_spec.choose
      Sum.inr ⟨χ,
        ({ toFun := fun s => ⟨conjHom d φ s.1, by
             change sgn (conjHom d φ s.1) = 1
             rw [hsgn_conj]; exact s.2⟩
           map_one' := by ext; simp
           map_mul' := fun x y => by ext; simp [map_mul] }, r)⟩
  refine ⟨ι, hι_fin, code, hι_card, ?_⟩
  intro φ₁ φ₂ heq
  by_cases h1 : sgn.comp φ₁ = 1 <;> by_cases h2 : sgn.comp φ₂ = 1
  · dsimp only [code] at heq
    rw [dif_pos h1, dif_pos h2] at heq
    injection heq with heq_f
    refine ⟨1, fun s => ?_⟩
    simp only [one_mul, inv_one, mul_one]
    exact (congrArg Subtype.val (DFunLike.congr_fun heq_f s)).symm
  · dsimp only [code] at heq; rw [dif_pos h1, dif_neg h2] at heq; cases heq
  · dsimp only [code] at heq; rw [dif_neg h1, dif_pos h2] at heq; cases heq
  · dsimp only [code] at heq
    rw [dif_neg h1, dif_neg h2] at heq
    injection heq with hsig
    let d₁ := (hconj_data φ₁ h1).choose
    let r₁ := (hconj_data φ₁ h1).choose_spec.choose
    have hr₁ : d₁.1 * φ₁ (s0 ⟨sgn.comp φ₁, h1⟩) * d₁.1⁻¹ = toW r₁ :=
      (hconj_data φ₁ h1).choose_spec.choose_spec
    let d₂ := (hconj_data φ₂ h2).choose
    let r₂ := (hconj_data φ₂ h2).choose_spec.choose
    have hr₂ : d₂.1 * φ₂ (s0 ⟨sgn.comp φ₂, h2⟩) * d₂.1⁻¹ = toW r₂ :=
      (hconj_data φ₂ h2).choose_spec.choose_spec
    have haux : ∀ {χ₁ χ₂ : Nontriv} {ψ₁ : χ₁.1.ker →* sgn.ker} {ψ₂ : χ₂.1.ker →* sgn.ker}
        {u₁ u₂ : Rep},
        (⟨χ₁, (ψ₁, u₁)⟩ : (χ : Nontriv) × ((χ.1.ker →* sgn.ker) × Rep)) = ⟨χ₂, (ψ₂, u₂)⟩ →
        (χ₁.1 = sgn.comp φ₁) → (χ₂.1 = sgn.comp φ₂) →
        (∀ s : χ₁.1.ker, (ψ₁ s).1 = d₁.1 * φ₁ s.1 * d₁.1⁻¹) →
        (∀ s : χ₂.1.ker, (ψ₂ s).1 = d₂.1 * φ₂ s.1 * d₂.1⁻¹) →
        (d₁.1 * φ₁ (s0 χ₁) * d₁.1⁻¹ = toW u₁) →
        (d₂.1 * φ₂ (s0 χ₂) * d₂.1⁻¹ = toW u₂) →
        ∀ s : S, d₂.1 * φ₂ s * d₂.1⁻¹ = d₁.1 * φ₁ s * d₁.1⁻¹ := by
      intro χ₁ χ₂ ψ₁ ψ₂ u₁ u₂ h hχ₁ hχ₂ hψ₁ hψ₂ hru₁ hru₂ s
      cases h
      by_cases hs : χ₁.1 s = 1
      · rw [← hψ₁ ⟨s, hs⟩, ← hψ₂ ⟨s, hs⟩]
      · have hs' : χ₁.1 (s * (s0 χ₁)⁻¹) = 1 := by
          rw [map_mul, map_inv]
          apply Multiplicative.toAdd.injective
          have ha1 : (χ₁.1 s).toAdd = 1 :=
            ((by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (χ₁.1 s).toAdd).resolve_left
              fun h0 => hs (Multiplicative.toAdd.injective h0)
          have ha2 : (χ₁.1 (s0 χ₁)).toAdd = 1 :=
            ((by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (χ₁.1 (s0 χ₁)).toAdd).resolve_left
              fun h0 => hs0 χ₁ (Multiplicative.toAdd.injective h0)
          rw [toAdd_mul, toAdd_inv, ha1, ha2]; decide
        have ht : d₂.1 * φ₂ (s * (s0 χ₁)⁻¹) * d₂.1⁻¹ = d₁.1 * φ₁ (s * (s0 χ₁)⁻¹) * d₁.1⁻¹ := by
          rw [← hψ₁ ⟨s * (s0 χ₁)⁻¹, hs'⟩, ← hψ₂ ⟨s * (s0 χ₁)⁻¹, hs'⟩]
        have hs0eq : d₂.1 * φ₂ (s0 χ₁) * d₂.1⁻¹ = d₁.1 * φ₁ (s0 χ₁) * d₁.1⁻¹ :=
          hru₂.trans hru₁.symm
        calc
          d₂.1 * φ₂ s * d₂.1⁻¹
            = (d₂.1 * φ₂ (s * (s0 χ₁)⁻¹) * d₂.1⁻¹) * (d₂.1 * φ₂ (s0 χ₁) * d₂.1⁻¹) := by
                simp only [map_mul, map_inv]; group
          _ = (d₁.1 * φ₁ (s * (s0 χ₁)⁻¹) * d₁.1⁻¹) * (d₁.1 * φ₁ (s0 χ₁) * d₁.1⁻¹) := by
                rw [ht, hs0eq]
          _ = d₁.1 * φ₁ s * d₁.1⁻¹ := by simp only [map_mul, map_inv]; group
    have heq' : (⟨⟨sgn.comp φ₁, h1⟩,
        ({ toFun := fun s => ⟨conjHom d₁ φ₁ s.1, by
             change sgn (conjHom d₁ φ₁ s.1) = 1; rw [hsgn_conj]; exact s.2⟩
           map_one' := by ext; simp
           map_mul' := fun x y => by ext; simp [map_mul] }, r₁)⟩ :
          (χ : Nontriv) × ((χ.1.ker →* sgn.ker) × Rep)) =
        ⟨⟨sgn.comp φ₂, h2⟩,
        ({ toFun := fun s => ⟨conjHom d₂ φ₂ s.1, by
             change sgn (conjHom d₂ φ₂ s.1) = 1; rw [hsgn_conj]; exact s.2⟩
           map_one' := by ext; simp
           map_mul' := fun x y => by ext; simp [map_mul] }, r₂)⟩ := hsig
    have hall := haux heq' rfl rfl (fun _ => rfl) (fun _ => rfl) hr₁ hr₂
    refine ⟨d₂.1⁻¹ * d₁.1, fun s => ?_⟩
    have := congrArg (fun x => d₂.1⁻¹ * x * d₂.1) (hall s)
    simpa [mul_assoc] using this

/-- `p % 4 = 1`: monomial subgroup bound `≤ 2 ^ (2 * a) + 2 ^ (4 * a - 3)` on `GL2 p`-conjugacy classes
of homomorphisms `S →* GL2 p` for `|S| = 2 ^ a` (`a ≥ 1`). -/
lemma gl2_conj_bound_mod1 {S : Type} [Group S] [Finite S] {a p : ℕ} [Fact p.Prime]
    (hp : p.Prime) (hp1 : p % 4 = 1) (ha : 1 ≤ a) (hS : Nat.card S = 2 ^ a) :
    ∃ (ι : Type) (_ : Finite ι) (code : (S →* GL2 p) → ι),
      Nat.card ι ≤ 2 ^ (2 * a) + 2 ^ (4 * a - 3) ∧
      ∀ φ₁ φ₂ : S →* GL2 p, code φ₁ = code φ₂ →
        ∃ c : GL2 p, ∀ s : S, φ₂ s = c * φ₁ s * c⁻¹ := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let W : Subgroup (GL2 p) :=
    { carrier := {M | (M.1.b = 0 ∧ M.1.c = 0) ∨ (M.1.a = 0 ∧ M.1.d = 0)}
      one_mem' := Or.inl ⟨rfl, rfl⟩
      mul_mem' := by
        rintro M N (⟨hb₁, hc₁⟩ | ⟨ha₁, hd₁⟩) (⟨hb₂, hc₂⟩ | ⟨ha₂, hd₂⟩)
        · left; exact ⟨by change M.1.a * N.1.b + M.1.b * N.1.d = 0; simp [hb₁, hb₂],
                       by change M.1.c * N.1.a + M.1.d * N.1.c = 0; simp [hc₁, hc₂]⟩
        · right; exact ⟨by change M.1.a * N.1.a + M.1.b * N.1.c = 0; simp [hb₁, ha₂],
                        by change M.1.c * N.1.b + M.1.d * N.1.d = 0; simp [hc₁, hd₂]⟩
        · right; exact ⟨by change M.1.a * N.1.a + M.1.b * N.1.c = 0; simp [ha₁, hc₂],
                        by change M.1.c * N.1.b + M.1.d * N.1.d = 0; simp [hd₁, hb₂]⟩
        · left; exact ⟨by change M.1.a * N.1.b + M.1.b * N.1.d = 0; simp [ha₁, hd₂],
                       by change M.1.c * N.1.a + M.1.d * N.1.c = 0; simp [hd₁, ha₂]⟩
      inv_mem' := by
        rintro M (⟨hb, hc⟩ | ⟨ha', hd⟩)
        · left; exact ⟨by change -M.1.b * M.1.det⁻¹ = 0; simp [hb],
                       by change -M.1.c * M.1.det⁻¹ = 0; simp [hc]⟩
        · right; exact ⟨by change M.1.d * M.1.det⁻¹ = 0; simp [hd],
                        by change M.1.a * M.1.det⁻¹ = 0; simp [ha']⟩ }
  have hdisj : ∀ M : GL2 p, ¬ ((M.1.b = 0 ∧ M.1.c = 0) ∧ (M.1.a = 0 ∧ M.1.d = 0)) := by
    intro M ⟨⟨hb, _⟩, ⟨ha', _⟩⟩
    apply M.2; simp [Mat2.det, ha', hb]
  have hW_card : Nat.card W = 2 * (p - 1) ^ 2 := by
    let eqv : ((ZMod p)ˣ × (ZMod p)ˣ) ⊕ ((ZMod p)ˣ × (ZMod p)ˣ) ≃ W :=
      { toFun := fun
          | Sum.inl (u, v) =>
              ⟨⟨⟨u, 0, 0, v⟩, by simp [Mat2.det, u.ne_zero, v.ne_zero]⟩, Or.inl ⟨rfl, rfl⟩⟩
          | Sum.inr (u, v) =>
              ⟨⟨⟨0, u, v, 0⟩, by simp [Mat2.det, u.ne_zero, v.ne_zero]⟩, Or.inr ⟨rfl, rfl⟩⟩
        invFun := fun M =>
          if h : M.1.1.b = 0 ∧ M.1.1.c = 0 then
            have ha0 : M.1.1.a ≠ 0 := fun hz => M.1.2 (by simp [Mat2.det, hz, h.1])
            have hd0 : M.1.1.d ≠ 0 := fun hz => M.1.2 (by simp [Mat2.det, hz, h.1])
            Sum.inl (Units.mk0 M.1.1.a ha0, Units.mk0 M.1.1.d hd0)
          else
            have h2 := M.2.resolve_left h
            have hb0 : M.1.1.b ≠ 0 := fun hz => M.1.2 (by simp [Mat2.det, hz, h2.1])
            have hc0 : M.1.1.c ≠ 0 := fun hz => M.1.2 (by simp [Mat2.det, hz, h2.1])
            Sum.inr (Units.mk0 M.1.1.b hb0, Units.mk0 M.1.1.c hc0)
        left_inv := fun
          | Sum.inl (u, v) => by simp
          | Sum.inr (u, v) => by
              have hne : ¬ ((u : ZMod p) = 0 ∧ (v : ZMod p) = 0) := fun h => u.ne_zero h.1
              simp [hne]
        right_inv := fun M => by
          apply Subtype.ext; apply Subtype.ext
          by_cases h : M.1.1.b = 0 ∧ M.1.1.c = 0
          · simp only [h, and_self, ↓reduceDIte]; apply Mat2.ext <;> simp [h.1, h.2]
          · have h2 := M.2.resolve_left h
            simp only [h, ↓reduceDIte]; apply Mat2.ext <;> simp [h2.1, h2.2] }
    rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
    ring
  have hodd : Odd W.index := by
    have hm := W.card_mul_index
    rw [hW_card, card_GL2 hp] at hm
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    have hidx : W.index = p * ((p + 1) / 2) := by
      have hp1_pos : 0 < p - 1 := by omega
      have hpos : 0 < 2 * (p - 1) ^ 2 := by positivity
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [hm]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ p by omega)
      have hdiv : (1 + k + 1) / 2 * 2 = k + 2 := by omega
      have hmul : (2 * ((1 + k) - 1) ^ 2) * ((1 + k) * ((1 + k + 1) / 2)) =
          k ^ 2 * (1 + k) * (2 * ((1 + k + 1) / 2)) := by
        simp only [Nat.add_sub_cancel_left]; ring
      rw [hmul, mul_comm 2, hdiv]
      have hsub1 : (1 + k) ^ 2 - 1 = k * (k + 2) := by
        have : (1 + k) ^ 2 = k * (k + 2) + 1 := by ring
        omega
      have hsub2 : (1 + k) ^ 2 - (1 + k) = k * (1 + k) := by
        have : (1 + k) ^ 2 = k * (1 + k) + (1 + k) := by ring
        omega
      rw [hsub1, hsub2]; ring
    rw [hidx]
    exact Nat.odd_mul.mpr ⟨⟨p / 2, by omega⟩, ⟨((p + 1) / 2) / 2, by omega⟩⟩
  let sgn : W →* Multiplicative (ZMod 2) :=
    { toFun := fun M => if M.1.1.b = 0 ∧ M.1.1.c = 0 then 1 else Multiplicative.ofAdd 1
      map_one' := by
        have h1 : (1 : W).1.1.b = 0 ∧ (1 : W).1.1.c = 0 := ⟨rfl, rfl⟩
        simp only [h1, and_self, ↓reduceIte]
      map_mul' := fun M N => by
        rcases M.2 with hm | hm <;> rcases N.2 with hn | hn
        · have hmn : (M * N).1.1.b = 0 ∧ (M * N).1.1.c = 0 :=
            ⟨by change M.1.1.a * N.1.1.b + M.1.1.b * N.1.1.d = 0; simp [hm.1, hn.1],
             by change M.1.1.c * N.1.1.a + M.1.1.d * N.1.1.c = 0; simp [hm.2, hn.2]⟩
          simp only [hm, hn, hmn, and_self, ↓reduceIte, mul_one]
        · have hmn' : (M * N).1.1.a = 0 ∧ (M * N).1.1.d = 0 :=
            ⟨by change M.1.1.a * N.1.1.a + M.1.1.b * N.1.1.c = 0; simp [hm.1, hn.1],
             by change M.1.1.c * N.1.1.b + M.1.1.d * N.1.1.d = 0; simp [hm.2, hn.2]⟩
          have hnn : ¬ (N.1.1.b = 0 ∧ N.1.1.c = 0) := fun h => hdisj N.1 ⟨h, hn⟩
          have hmn : ¬ ((M * N).1.1.b = 0 ∧ (M * N).1.1.c = 0) := fun h => hdisj (M * N).1 ⟨h, hmn'⟩
          simp only [hm, hnn, hmn, and_self, ↓reduceIte, one_mul]
        · have hmn' : (M * N).1.1.a = 0 ∧ (M * N).1.1.d = 0 :=
            ⟨by change M.1.1.a * N.1.1.a + M.1.1.b * N.1.1.c = 0; simp [hm.1, hn.2],
             by change M.1.1.c * N.1.1.b + M.1.1.d * N.1.1.d = 0; simp [hm.2, hn.1]⟩
          have hmm : ¬ (M.1.1.b = 0 ∧ M.1.1.c = 0) := fun h => hdisj M.1 ⟨h, hm⟩
          have hmn : ¬ ((M * N).1.1.b = 0 ∧ (M * N).1.1.c = 0) := fun h => hdisj (M * N).1 ⟨h, hmn'⟩
          simp only [hmm, hn, hmn, and_self, ↓reduceIte, mul_one]
        · have hmn : (M * N).1.1.b = 0 ∧ (M * N).1.1.c = 0 :=
            ⟨by change M.1.1.a * N.1.1.b + M.1.1.b * N.1.1.d = 0; simp [hm.1, hn.2],
             by change M.1.1.c * N.1.1.a + M.1.1.d * N.1.1.c = 0; simp [hm.2, hn.1]⟩
          have hmm : ¬ (M.1.1.b = 0 ∧ M.1.1.c = 0) := fun h => hdisj M.1 ⟨h, hm⟩
          have hnn : ¬ (N.1.1.b = 0 ∧ N.1.1.c = 0) := fun h => hdisj N.1 ⟨h, hn⟩
          simp only [hmm, hnn, hmn, and_self, ↓reduceIte]
          apply Multiplicative.toAdd.injective; decide }
  let diagEqv : sgn.ker ≃* (ZMod p)ˣ × (ZMod p)ˣ :=
    { toFun := fun M =>
        have hbc : M.1.1.1.b = 0 ∧ M.1.1.1.c = 0 := by
          by_contra h
          have hm := M.2
          simp only [MonoidHom.mem_ker, sgn, MonoidHom.coe_mk, OneHom.coe_mk, h, ↓reduceIte] at hm
          exact absurd (congrArg Multiplicative.toAdd hm) (by decide)
        (Units.mk0 M.1.1.1.a fun hz => M.1.1.2 (by simp [Mat2.det, hz, hbc.1]),
         Units.mk0 M.1.1.1.d fun hz => M.1.1.2 (by simp [Mat2.det, hz, hbc.1]))
      invFun := fun uv =>
        ⟨⟨⟨⟨uv.1, 0, 0, uv.2⟩, by simp [Mat2.det, uv.1.ne_zero, uv.2.ne_zero]⟩, Or.inl ⟨rfl, rfl⟩⟩,
         by simp [sgn]⟩
      left_inv := fun M => by
        have hbc : M.1.1.1.b = 0 ∧ M.1.1.1.c = 0 := by
          by_contra h
          have hm := M.2
          simp only [MonoidHom.mem_ker, sgn, MonoidHom.coe_mk, OneHom.coe_mk, h, ↓reduceIte] at hm
          exact absurd (congrArg Multiplicative.toAdd hm) (by decide)
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Mat2.ext <;> simp [hbc.1, hbc.2]
      right_inv := fun ⟨u, v⟩ => by ext <;> simp
      map_mul' := fun M N => by
        have hm : M.1.1.1.b = 0 ∧ M.1.1.1.c = 0 := by
          by_contra h; have h2 := M.2
          simp only [MonoidHom.mem_ker, sgn, MonoidHom.coe_mk, OneHom.coe_mk, h, ↓reduceIte] at h2
          exact absurd (congrArg Multiplicative.toAdd h2) (by decide)
        have hn : N.1.1.1.b = 0 ∧ N.1.1.1.c = 0 := by
          by_contra h; have h2 := N.2
          simp only [MonoidHom.mem_ker, sgn, MonoidHom.coe_mk, OneHom.coe_mk, h, ↓reduceIte] at h2
          exact absurd (congrArg Multiplicative.toAdd h2) (by decide)
        ext
        · change M.1.1.1.a * N.1.1.1.a + M.1.1.1.b * N.1.1.1.c = M.1.1.1.a * N.1.1.1.a
          simp [hm.1]
        · change M.1.1.1.c * N.1.1.1.b + M.1.1.1.d * N.1.1.1.d = M.1.1.1.d * N.1.1.1.d
          simp [hm.2] }
  have hhomD : ∀ (K : Type) [Group K] [Finite K] {k : ℕ}, Nat.card K = 2 ^ k →
      Nat.card (K →* sgn.ker) ≤ 2 ^ (2 * k) := by
    intro K _ _ k hK
    let emb : (K →* sgn.ker) → (K →* (ZMod p)ˣ) × (K →* (ZMod p)ˣ) := fun φ =>
      ((MonoidHom.fst _ _).comp (diagEqv.toMonoidHom.comp φ),
       (MonoidHom.snd _ _).comp (diagEqv.toMonoidHom.comp φ))
    have hemb : Function.Injective emb := fun f g h => by
      apply DFunLike.ext; intro x; apply diagEqv.injective
      exact Prod.ext
        (congrArg (fun p => p.1 x) h) (congrArg (fun p => p.2 x) h)
    have : Finite (K →* (ZMod p)ˣ) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    calc
      Nat.card (K →* sgn.ker)
        ≤ Nat.card ((K →* (ZMod p)ˣ) × (K →* (ZMod p)ˣ)) := Nat.card_le_card_of_injective emb hemb
      _ = Nat.card (K →* (ZMod p)ˣ) * Nat.card (K →* (ZMod p)ˣ) := Nat.card_prod _ _
      _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul (card_hom_cyclic_le.trans hK.le)
            (card_hom_cyclic_le.trans hK.le)
      _ = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
  let Rep := {t : (ZMod p)ˣ // t ^ (2 ^ (a - 1)) = 1}
  let toW : Rep → W := fun t =>
    ⟨⟨⟨0, 1, t.1, 0⟩, by simp [Mat2.det, t.1.ne_zero]⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hrep : ∀ w : W, sgn w ≠ 1 → w ^ (2 ^ a) = 1 →
      ∃ d : sgn.ker, ∃ r : Rep, d.1 * w * d.1⁻¹ = toW r := by
    intro w hs hw
    have hnot : ¬ (w.1.1.b = 0 ∧ w.1.1.c = 0) := fun h => hs (by simp [sgn, h])
    have had : w.1.1.a = 0 ∧ w.1.1.d = 0 := w.2.resolve_left hnot
    have hb0 : w.1.1.b ≠ 0 := fun h => w.1.2 (by simp [Mat2.det, had.1, h])
    have hc0 : w.1.1.c ≠ 0 := fun h => w.1.2 (by simp [Mat2.det, had.1, h])
    let bu := Units.mk0 w.1.1.b hb0
    let cu := Units.mk0 w.1.1.c hc0
    let d : sgn.ker := diagEqv.symm (bu⁻¹, 1)
    let t : (ZMod p)ˣ := bu * cu
    have hconj : (d.1 * w * d.1⁻¹).1.1 = ⟨0, 1, (t : ZMod p), 0⟩ := by
      have hdinv : (d.1⁻¹ : W).1.1 = ⟨(bu : ZMod p), 0, 0, 1⟩ := by
        have : d⁻¹ = diagEqv.symm (bu, 1) := by
          apply diagEqv.injective; simp [d]
        have := congrArg (fun x : sgn.ker => x.1.1.1) this
        simpa [diagEqv] using this
      change Mat2.mul (Mat2.mul d.1.1.1 w.1.1) (d.1⁻¹).1.1 = _
      rw [hdinv]
      apply Mat2.ext <;> simp [d, diagEqv, Mat2.mul, had.1, had.2, bu, cu, t, inv_mul_cancel₀ hb0, mul_comm]
    have ht_pow : t ^ (2 ^ (a - 1)) = 1 := by
      let y : W := d.1 * w * d.1⁻¹
      have hy_pow : y ^ (2 ^ a) = 1 := by
        have : y = (MulAut.conj d.1) w := rfl
        rw [this, ← map_pow, hw, map_one]
      have hy2 : (y ^ 2).1.1 = ⟨(t : ZMod p), 0, 0, (t : ZMod p)⟩ := by
        rw [sq]
        change Mat2.mul y.1.1 y.1.1 = _
        rw [hconj]; apply Mat2.ext <;> simp [Mat2.mul]
      have hscal : ∀ k : ℕ, ((y ^ 2) ^ k).1.1 = ⟨((t ^ k : (ZMod p)ˣ) : ZMod p), 0, 0,
          ((t ^ k : (ZMod p)ˣ) : ZMod p)⟩ := by
        intro k
        induction k with
        | zero => apply Mat2.ext <;> simp [pow_zero, Mat2.one]
        | succ k ih =>
          rw [pow_succ]
          change Mat2.mul ((y ^ 2) ^ k).1.1 (y ^ 2).1.1 = _
          rw [ih, hy2]; apply Mat2.ext <;> simp [Mat2.mul, pow_succ]
      have h1 : (y ^ 2) ^ (2 ^ (a - 1)) = 1 := by
        rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel ha, hy_pow]
      have h2 := congrArg (fun m : W => m.1.1.a) h1
      rw [hscal] at h2
      exact Units.ext h2
    refine ⟨d, ⟨t, ht_pow⟩, Subtype.ext (Subtype.ext hconj)⟩
  rcases exists_index_two_conj_code ha hS sgn (hhomD S hS) (fun K hK => hhomD K hK) toW hrep
    with ⟨ι, hfin, codeW, hcard_ι, hsepW⟩
  have hRep_le : Nat.card Rep ≤ 2 ^ (a - 1) := card_pow_eq_one_le_of_cyclic (by positivity)
  have hcard_bound : Nat.card ι ≤ 2 ^ (2 * a) + 2 ^ (4 * a - 3) := by
    refine hcard_ι.trans (Nat.add_le_add_left ?_ _)
    calc
      2 ^ a * (2 ^ (2 * (a - 1)) * Nat.card Rep)
        ≤ 2 ^ a * (2 ^ (2 * (a - 1)) * 2 ^ (a - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hRep_le)
      _ = 2 ^ (a + (2 * (a - 1) + (a - 1))) := by rw [← pow_add, ← pow_add]
      _ = 2 ^ (4 * a - 3) := congrArg (2 ^ ·) (by omega)
  have hconj_into : ∀ φ : S →* GL2 p, ∃ c : GL2 p, ∀ s : S, c * φ s * c⁻¹ ∈ W := by
    intro φ
    have hpS : IsPGroup 2 (⊤ : Subgroup S) := by
      refine IsPGroup.of_card (n := a) ?_
      rw [Subgroup.card_top, hS]
    have hpR : IsPGroup 2 φ.range := by
      have : φ.range = (⊤ : Subgroup S).map φ := by ext x; simp
      rw [this]; exact hpS.map φ
    rcases exists_conj_le_of_odd_index W hodd φ.range hpR with ⟨c, hc⟩
    exact ⟨c, fun s => hc (φ s) ⟨s, rfl⟩⟩
  let toWHom : (S →* GL2 p) → (S →* W) := fun φ =>
    let c := (hconj_into φ).choose
    { toFun := fun s => ⟨c * φ s * c⁻¹, (hconj_into φ).choose_spec s⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp [map_mul, mul_assoc] }
  refine ⟨ι, hfin, fun φ => codeW (toWHom φ), hcard_bound, ?_⟩
  intro φ₁ φ₂ heq
  rcases hsepW (toWHom φ₁) (toWHom φ₂) heq with ⟨d, hd⟩
  let c₁ := (hconj_into φ₁).choose
  let c₂ := (hconj_into φ₂).choose
  refine ⟨c₂⁻¹ * d.1 * c₁, fun s => ?_⟩
  have hs := congrArg Subtype.val (hd s)
  change c₂ * φ₂ s * c₂⁻¹ = d.1 * (c₁ * φ₁ s * c₁⁻¹) * d.1⁻¹ at hs
  have hs' := congrArg (fun x => c₂⁻¹ * x * c₂) hs
  simpa [mul_assoc] using hs'

/-- Gaussian extension `F_p[i]` for `p % 4 = 3`. -/
structure FpI (p : ℕ) where
  re : ZMod p
  im : ZMod p
  deriving DecidableEq

lemma FpI.ext {p : ℕ} {z w : FpI p} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; congr

lemma sq_add_sq_ne_zero_of_mod3 {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    {x y : ZMod p} (h : x ≠ 0 ∨ y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro h0
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := h.resolve_right (not_not.mpr rfl)
    have : x ^ 2 = 0 := by simpa using h0
    exact hx (sq_eq_zero_iff.mp this)
  · let z : ZMod p := x * y⁻¹
    have hz2 : z ^ 2 = -1 := by
      have : x ^ 2 = - (y ^ 2) := eq_neg_of_add_eq_zero_left h0
      dsimp only [z]; rw [mul_pow, this, inv_pow]
      have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
      rw [neg_mul, mul_inv_cancel₀ hy2]
    have hz0 : z ≠ 0 := fun hz => by
      rw [hz, zero_pow (by decide : 2 ≠ 0)] at hz2
      exact one_ne_zero (neg_eq_zero.mp hz2.symm)
    let u : (ZMod p)ˣ := Units.mk0 z hz0
    have hu2 : u ^ 2 = -1 := Units.ext (by simpa [u] using hz2)
    have hu4 : u ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hu2]; simp
    have hneg1 : (-1 : (ZMod p)ˣ) ≠ 1 := by
      intro heq
      have h20 : (2 : ZMod p) = 0 := by
        have : (-1 : ZMod p) = 1 := congrArg Units.val heq
        linear_combination -this
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    have ho : orderOf u = 4 := by
      have hd : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one hu4
      have hpos : 0 < orderOf u := orderOf_pos u
      have hle : orderOf u ≤ 4 := Nat.le_of_dvd (by decide) hd
      interval_cases h : orderOf u
      · have hu1 : u = 1 := orderOf_eq_one_iff.mp h
        rw [hu1, one_pow] at hu2; exact absurd hu2.symm hneg1
      · have hu1 : u ^ 2 = 1 := h ▸ pow_orderOf_eq_one u
        rw [hu1] at hu2; exact absurd hu2.symm hneg1
      · norm_num at hd
      · rfl
    have hlag : 4 ∣ Nat.card (ZMod p)ˣ := ho ▸ orderOf_dvd_natCard u
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hlag
    omega

lemma exists_sq_add_sq_zmod {p : ℕ} (hp : p.Prime) (hodd : Odd p) (c : ZMod p) :
    ∃ x y : ZMod p, x ^ 2 + y ^ 2 = c := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let S : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  let T : Finset (ZMod p) := Finset.univ.image (fun y : ZMod p => c - y ^ 2)
  have hS : p + 1 ≤ 2 * S.card := by
    have h0S : (0 : ZMod p) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    have hpart : Fintype.card (ZMod p) =
        ∑ s ∈ S, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = s)).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
        (f := fun x : ZMod p => x ^ 2) (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))]
    have hf0 : (Finset.univ.filter (fun x : ZMod p => x ^ 2 = 0)).card ≤ 1 := by
      have hsub : Finset.univ.filter (fun x : ZMod p => x ^ 2 = 0) ⊆ {0} := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx ⊢
        exact sq_eq_zero_iff.mp hx
      exact (Finset.card_le_card hsub).trans (by simp)
    have hfs : ∀ s ∈ S, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = s)).card ≤ 2 := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨x₀, _, rfl⟩
      have hsub : Finset.univ.filter (fun x : ZMod p => x ^ 2 = x₀ ^ 2) ⊆ {x₀, -x₀} := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        have : (x - x₀) * (x + x₀) = 0 := by linear_combination hx
        rcases mul_eq_zero.mp this with h1 | h1
        · left; exact sub_eq_zero.mp h1
        · right; exact eq_neg_of_add_eq_zero_left h1
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    rw [ZMod.card, ← Finset.add_sum_erase _ _ h0S] at hpart
    have hrest : ∑ s ∈ S.erase 0, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = s)).card ≤
        2 * (S.card - 1) := by
      calc
        ∑ s ∈ S.erase 0, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = s)).card
          ≤ ∑ _s ∈ S.erase 0, 2 := Finset.sum_le_sum fun s hs => hfs s (Finset.mem_of_mem_erase hs)
        _ = (S.erase 0).card * 2 := by simp
        _ = 2 * (S.card - 1) := by rw [Finset.card_erase_of_mem h0S, mul_comm]
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
    omega
  have hT_eq : T.card = S.card := by
    have hT : T = S.image (fun s => c - s) := by
      ext z; simp [S, T]
    rw [hT, Finset.card_image_of_injective S (fun a b h => by linear_combination -h)]
  have hnd : ¬ Disjoint S T := by
    intro hd
    have hle := Finset.card_le_univ (S ∪ T)
    rw [Finset.card_union_of_disjoint hd, hT_eq, ZMod.card] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnd
  rcases hnd with ⟨s, hs, ht⟩
  rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp ht with ⟨y, _, hy⟩
  exact ⟨x, y, by linear_combination -hy⟩

noncomputable def instFieldFpI {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) : Field (FpI p) :=
  letI : Fact p.Prime := ⟨hp⟩
  letI : Zero (FpI p) := ⟨⟨0, 0⟩⟩
  letI : One (FpI p) := ⟨⟨1, 0⟩⟩
  letI : Add (FpI p) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
  letI : Neg (FpI p) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
  letI : Sub (FpI p) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
  letI : Mul (FpI p) := ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩
  letI : Inv (FpI p) := ⟨fun z =>
    ⟨(z.re ^ 2 + z.im ^ 2)⁻¹ * z.re, -((z.re ^ 2 + z.im ^ 2)⁻¹ * z.im)⟩⟩
  letI : CommRing (FpI p) :=
    { add_assoc := fun a b c => by apply FpI.ext <;> exact add_assoc _ _ _
      zero_add := fun a => by apply FpI.ext <;> exact zero_add _
      add_zero := fun a => by apply FpI.ext <;> exact add_zero _
      add_comm := fun a b => by apply FpI.ext <;> exact add_comm _ _
      neg_add_cancel := fun a => by apply FpI.ext <;> exact neg_add_cancel _
      sub_eq_add_neg := fun a b => by apply FpI.ext <;> exact sub_eq_add_neg _ _
      nsmul := nsmulRec
      zsmul := zsmulRec
      npow := npowRec
      mul_assoc := fun a b c => by
        apply FpI.ext
        · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
            a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re); ring
        · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
            a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im); ring
      one_mul := fun a => by
        apply FpI.ext
        · change 1 * a.re - 0 * a.im = a.re; ring
        · change 1 * a.im + 0 * a.re = a.im; ring
      mul_one := fun a => by
        apply FpI.ext
        · change a.re * 1 - a.im * 0 = a.re; ring
        · change a.re * 0 + a.im * 1 = a.im; ring
      left_distrib := fun a b c => by
        apply FpI.ext
        · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
            (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im); ring
        · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
            (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring
      right_distrib := fun a b c => by
        apply FpI.ext
        · change (a.re + b.re) * c.re - (a.im + b.im) * c.im =
            (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im); ring
        · change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
            (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring
      zero_mul := fun a => by
        apply FpI.ext
        · change 0 * a.re - 0 * a.im = 0; ring
        · change 0 * a.im + 0 * a.re = 0; ring
      mul_zero := fun a => by
        apply FpI.ext
        · change a.re * 0 - a.im * 0 = 0; ring
        · change a.re * 0 + a.im * 0 = 0; ring
      mul_comm := fun a b => by
        apply FpI.ext
        · change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im; ring
        · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring }
  { ‹CommRing (FpI p)› with
    inv := Inv.inv
    inv_zero := by
      apply FpI.ext
      · change ((0 : ZMod p) ^ 2 + 0 ^ 2)⁻¹ * 0 = 0; simp
      · change -(((0 : ZMod p) ^ 2 + 0 ^ 2)⁻¹ * 0) = 0; simp
    mul_inv_cancel := fun z hz => by
      have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
        by_contra hall; push_neg at hall
        exact hz (FpI.ext hall.1 hall.2)
      have hn : z.re ^ 2 + z.im ^ 2 ≠ 0 := sq_add_sq_ne_zero_of_mod3 hp hp3 hne
      apply FpI.ext
      · change z.re * ((z.re ^ 2 + z.im ^ 2)⁻¹ * z.re) -
          z.im * -((z.re ^ 2 + z.im ^ 2)⁻¹ * z.im) = 1
        have : z.re * ((z.re ^ 2 + z.im ^ 2)⁻¹ * z.re) -
            z.im * -((z.re ^ 2 + z.im ^ 2)⁻¹ * z.im) =
            (z.re ^ 2 + z.im ^ 2) * (z.re ^ 2 + z.im ^ 2)⁻¹ := by ring
        rw [this, mul_inv_cancel₀ hn]
      · change z.re * -((z.re ^ 2 + z.im ^ 2)⁻¹ * z.im) +
          z.im * ((z.re ^ 2 + z.im ^ 2)⁻¹ * z.re) = 0
        ring
    exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, fun h => zero_ne_one (congrArg FpI.re h)⟩
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

/-- `p % 4 = 3`: Hilbert-90 bound `≤ 2 ^ a + 2 ^ (2 * a)` on `GL2 p`-conjugacy classes
of homomorphisms `S →* GL2 p` for `|S| = 2 ^ a` (`a ≥ 1`). -/
lemma gl2_conj_bound_mod3 {S : Type} [Group S] [Finite S] {a p : ℕ} [Fact p.Prime]
    (hp : p.Prime) (hp3 : p % 4 = 3) (ha : 1 ≤ a) (hS : Nat.card S = 2 ^ a) :
    ∃ (ι : Type) (_ : Finite ι) (code : (S →* GL2 p) → ι),
      Nat.card ι ≤ 2 ^ a + 2 ^ (2 * a) ∧
      ∀ φ₁ φ₂ : S →* GL2 p, code φ₁ = code φ₂ →
        ∃ c : GL2 p, ∀ s : S, φ₂ s = c * φ₁ s * c⁻¹ := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  letI : Field (FpI p) := instFieldFpI hp hp3
  haveI : Finite (FpI p) := Finite.of_equiv (ZMod p × ZMod p)
    ⟨fun v => ⟨v.1, v.2⟩, fun z => (z.re, z.im), fun _ => rfl, fun _ => rfl⟩
  letI : Fintype (FpI p) := Fintype.ofFinite (FpI p)
  have hFpI_card : Fintype.card (FpI p) = p ^ 2 := by
    rw [Fintype.card_congr (show FpI p ≃ ZMod p × ZMod p from
      ⟨fun z => (z.re, z.im), fun v => ⟨v.1, v.2⟩, fun _ => rfl, fun _ => rfl⟩),
      Fintype.card_prod, ZMod.card, sq]
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide) hd
    omega
  let W : Subgroup (GL2 p) :=
    { carrier := {M | (M.1.a = M.1.d ∧ M.1.c = -M.1.b) ∨ (M.1.a = -M.1.d ∧ M.1.c = M.1.b)}
      one_mem' := Or.inl ⟨rfl, by change (0 : ZMod p) = -0; simp⟩
      mul_mem' := by
        rintro M N (⟨had₁, hcb₁⟩ | ⟨had₁, hcb₁⟩) (⟨had₂, hcb₂⟩ | ⟨had₂, hcb₂⟩)
        · left; refine ⟨?_, ?_⟩
          · change M.1.a * N.1.a + M.1.b * N.1.c = M.1.c * N.1.b + M.1.d * N.1.d
            rw [had₁, hcb₁, had₂, hcb₂]; ring
          · change M.1.c * N.1.a + M.1.d * N.1.c = -(M.1.a * N.1.b + M.1.b * N.1.d)
            rw [had₁, hcb₁, had₂, hcb₂]; ring
        · right; refine ⟨?_, ?_⟩
          · change M.1.a * N.1.a + M.1.b * N.1.c = -(M.1.c * N.1.b + M.1.d * N.1.d)
            rw [had₁, hcb₁, had₂, hcb₂]; ring
          · change M.1.c * N.1.a + M.1.d * N.1.c = M.1.a * N.1.b + M.1.b * N.1.d
            rw [had₁, hcb₁, had₂, hcb₂]; ring
        · right; refine ⟨?_, ?_⟩
          · change M.1.a * N.1.a + M.1.b * N.1.c = -(M.1.c * N.1.b + M.1.d * N.1.d)
            rw [had₁, hcb₁, had₂, hcb₂]; ring
          · change M.1.c * N.1.a + M.1.d * N.1.c = M.1.a * N.1.b + M.1.b * N.1.d
            rw [had₁, hcb₁, had₂, hcb₂]; ring
        · left; refine ⟨?_, ?_⟩
          · change M.1.a * N.1.a + M.1.b * N.1.c = M.1.c * N.1.b + M.1.d * N.1.d
            rw [had₁, hcb₁, had₂, hcb₂]; ring
          · change M.1.c * N.1.a + M.1.d * N.1.c = -(M.1.a * N.1.b + M.1.b * N.1.d)
            rw [had₁, hcb₁, had₂, hcb₂]; ring
      inv_mem' := by
        rintro M (⟨had, hcb⟩ | ⟨had, hcb⟩)
        · left; refine ⟨?_, ?_⟩
          · change M.1.d * M.1.det⁻¹ = M.1.a * M.1.det⁻¹; rw [had]
          · change -M.1.c * M.1.det⁻¹ = -(-M.1.b * M.1.det⁻¹); rw [hcb]; ring
        · right; refine ⟨?_, ?_⟩
          · change M.1.d * M.1.det⁻¹ = -(M.1.a * M.1.det⁻¹); rw [had]; ring
          · change -M.1.c * M.1.det⁻¹ = -M.1.b * M.1.det⁻¹; rw [hcb] }
  have hdisj : ∀ M : GL2 p,
      ¬ ((M.1.a = M.1.d ∧ M.1.c = -M.1.b) ∧ (M.1.a = -M.1.d ∧ M.1.c = M.1.b)) := by
    intro M ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have hd0 : M.1.d = 0 := (mul_eq_zero.mp (show (2 : ZMod p) * M.1.d = 0 by
      linear_combination h3 - h1)).resolve_left h2ne0
    have hb0 : M.1.b = 0 := (mul_eq_zero.mp (show (2 : ZMod p) * M.1.b = 0 by
      linear_combination h2 - h4)).resolve_left h2ne0
    apply M.2; simp [Mat2.det, hd0, hb0]
  have hW_card : Nat.card W = 2 * (p ^ 2 - 1) := by
    let eqv : (FpI p)ˣ ⊕ (FpI p)ˣ ≃ W :=
      { toFun := fun
          | Sum.inl z =>
              have hne : z.1.re ≠ 0 ∨ z.1.im ≠ 0 := by
                by_contra h; push_neg at h; exact z.ne_zero (FpI.ext h.1 h.2)
              ⟨⟨⟨z.1.re, -z.1.im, z.1.im, z.1.re⟩, by
                  have hdet : z.1.re * z.1.re - -z.1.im * z.1.im = z.1.re ^ 2 + z.1.im ^ 2 := by ring
                  change z.1.re * z.1.re - -z.1.im * z.1.im ≠ 0
                  rw [hdet]; exact sq_add_sq_ne_zero_of_mod3 hp hp3 hne⟩,
               Or.inl ⟨rfl, by simp⟩⟩
          | Sum.inr z =>
              have hne : z.1.re ≠ 0 ∨ z.1.im ≠ 0 := by
                by_contra h; push_neg at h; exact z.ne_zero (FpI.ext h.1 h.2)
              ⟨⟨⟨z.1.re, z.1.im, z.1.im, -z.1.re⟩, by
                  have hdet : z.1.re * -z.1.re - z.1.im * z.1.im = -(z.1.re ^ 2 + z.1.im ^ 2) := by ring
                  change z.1.re * -z.1.re - z.1.im * z.1.im ≠ 0
                  rw [hdet]; exact neg_ne_zero.mpr (sq_add_sq_ne_zero_of_mod3 hp hp3 hne)⟩,
               Or.inr ⟨by simp, rfl⟩⟩
        invFun := fun M =>
          if h : M.1.1.a = M.1.1.d ∧ M.1.1.c = -M.1.1.b then
            Sum.inl (Units.mk0 ⟨M.1.1.a, M.1.1.c⟩ fun hz => M.1.2 (by
              have ha0 : M.1.1.a = 0 := congrArg FpI.re hz
              have hc0 : M.1.1.c = 0 := congrArg FpI.im hz
              simp [Mat2.det, ha0, hc0]))
          else
            Sum.inr (Units.mk0 ⟨M.1.1.a, M.1.1.c⟩ fun hz => M.1.2 (by
              have ha0 : M.1.1.a = 0 := congrArg FpI.re hz
              have hc0 : M.1.1.c = 0 := congrArg FpI.im hz
              simp [Mat2.det, ha0, hc0]))
        left_inv := fun
          | Sum.inl z => by
              dsimp only
              rw [dif_pos ⟨rfl, by simp⟩]
              apply congrArg Sum.inl; apply Units.ext; apply FpI.ext <;> rfl
          | Sum.inr z => by
              have hnot : ¬ (z.1.re = -z.1.re ∧ z.1.im = -z.1.im) := by
                intro ⟨h1, h2⟩
                have hr : z.1.re = 0 := (mul_eq_zero.mp (show (2 : ZMod p) * z.1.re = 0 by
                  linear_combination h1)).resolve_left h2ne0
                have hi : z.1.im = 0 := (mul_eq_zero.mp (show (2 : ZMod p) * z.1.im = 0 by
                  linear_combination h2)).resolve_left h2ne0
                exact z.ne_zero (FpI.ext hr hi)
              dsimp only
              rw [dif_neg hnot]
              apply congrArg Sum.inr; apply Units.ext; apply FpI.ext <;> rfl
        right_inv := fun M => by
          apply Subtype.ext; apply Subtype.ext
          by_cases h : M.1.1.a = M.1.1.d ∧ M.1.1.c = -M.1.1.b
          · dsimp only; rw [dif_pos h]; apply Mat2.ext
            · rfl
            · change -M.1.1.c = M.1.1.b; linear_combination -h.2
            · rfl
            · exact h.1
          · have h2 := M.2.resolve_left h
            dsimp only; rw [dif_neg h]; apply Mat2.ext
            · rfl
            · exact h2.2
            · rfl
            · change -M.1.1.a = M.1.1.d; linear_combination -h2.1 }
    rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sum,
      Fintype.card_units, hFpI_card]
    ring
  have hodd : Odd W.index := by
    have hm := W.card_mul_index
    rw [hW_card, card_GL2 hp] at hm
    have hp_ge : 3 ≤ p := by have := hp.two_le; omega
    have hidx : W.index = p * ((p - 1) / 2) := by
      have hp1 : 1 < p ^ 2 := by nlinarith
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 * (p ^ 2 - 1) by omega)
      rw [hm]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ p by omega)
      have hdiv : ((1 + k) - 1) / 2 * 2 = k := by omega
      have hsub1 : (1 + k) ^ 2 - 1 = k * (k + 2) := by
        have : (1 + k) ^ 2 = k * (k + 2) + 1 := by ring
        omega
      have hsub2 : (1 + k) ^ 2 - (1 + k) = k * (1 + k) := by
        have : (1 + k) ^ 2 = k * (1 + k) + (1 + k) := by ring
        omega
      rw [hsub1, hsub2]
      symm
      calc
        2 * (k * (k + 2)) * ((1 + k) * ((1 + k - 1) / 2))
          = (k * (k + 2)) * (1 + k) * ((1 + k - 1) / 2 * 2) := by ring
        _ = (k * (k + 2)) * (1 + k) * k := by rw [hdiv]
        _ = k * (k + 2) * (k * (1 + k)) := by ring
    rw [hidx]
    exact Nat.odd_mul.mpr ⟨⟨p / 2, by omega⟩, ⟨((p - 1) / 2) / 2, by omega⟩⟩
  let sgn : W →* Multiplicative (ZMod 2) :=
    { toFun := fun M => if M.1.1.a = M.1.1.d ∧ M.1.1.c = -M.1.1.b then 1
                        else Multiplicative.ofAdd 1
      map_one' := by
        have h1 : (1 : W).1.1.a = (1 : W).1.1.d ∧ (1 : W).1.1.c = -(1 : W).1.1.b :=
          ⟨rfl, by change (0 : ZMod p) = -0; simp⟩
        simp only [h1, and_self, ↓reduceIte]
      map_mul' := fun M N => by
        rcases M.2 with hm | hm <;> rcases N.2 with hn | hn
        · have hmn : (M * N).1.1.a = (M * N).1.1.d ∧ (M * N).1.1.c = -(M * N).1.1.b := by
            constructor
            · change M.1.1.a * N.1.1.a + M.1.1.b * N.1.1.c = M.1.1.c * N.1.1.b + M.1.1.d * N.1.1.d
              rw [hm.1, hm.2, hn.1, hn.2]; ring
            · change M.1.1.c * N.1.1.a + M.1.1.d * N.1.1.c = -(M.1.1.a * N.1.1.b + M.1.1.b * N.1.1.d)
              rw [hm.1, hm.2, hn.1, hn.2]; ring
          simp only [hm, hn, hmn, and_self, ↓reduceIte, mul_one]
        · have hmn' : (M * N).1.1.a = -(M * N).1.1.d ∧ (M * N).1.1.c = (M * N).1.1.b := by
            constructor
            · change M.1.1.a * N.1.1.a + M.1.1.b * N.1.1.c = -(M.1.1.c * N.1.1.b + M.1.1.d * N.1.1.d)
              rw [hm.1, hm.2, hn.1, hn.2]; ring
            · change M.1.1.c * N.1.1.a + M.1.1.d * N.1.1.c = M.1.1.a * N.1.1.b + M.1.1.b * N.1.1.d
              rw [hm.1, hm.2, hn.1, hn.2]; ring
          have hnn : ¬ (N.1.1.a = N.1.1.d ∧ N.1.1.c = -N.1.1.b) := fun h => hdisj N.1 ⟨h, hn⟩
          have hmn : ¬ ((M * N).1.1.a = (M * N).1.1.d ∧ (M * N).1.1.c = -(M * N).1.1.b) :=
            fun h => hdisj (M * N).1 ⟨h, hmn'⟩
          simp only [hm, hnn, hmn, and_self, ↓reduceIte, one_mul]
        · have hmn' : (M * N).1.1.a = -(M * N).1.1.d ∧ (M * N).1.1.c = (M * N).1.1.b := by
            constructor
            · change M.1.1.a * N.1.1.a + M.1.1.b * N.1.1.c = -(M.1.1.c * N.1.1.b + M.1.1.d * N.1.1.d)
              rw [hm.1, hm.2, hn.1, hn.2]; ring
            · change M.1.1.c * N.1.1.a + M.1.1.d * N.1.1.c = M.1.1.a * N.1.1.b + M.1.1.b * N.1.1.d
              rw [hm.1, hm.2, hn.1, hn.2]; ring
          have hmm : ¬ (M.1.1.a = M.1.1.d ∧ M.1.1.c = -M.1.1.b) := fun h => hdisj M.1 ⟨h, hm⟩
          have hmn : ¬ ((M * N).1.1.a = (M * N).1.1.d ∧ (M * N).1.1.c = -(M * N).1.1.b) :=
            fun h => hdisj (M * N).1 ⟨h, hmn'⟩
          simp only [hmm, hn, hmn, and_self, ↓reduceIte, mul_one]
        · have hmn : (M * N).1.1.a = (M * N).1.1.d ∧ (M * N).1.1.c = -(M * N).1.1.b := by
            constructor
            · change M.1.1.a * N.1.1.a + M.1.1.b * N.1.1.c = M.1.1.c * N.1.1.b + M.1.1.d * N.1.1.d
              rw [hm.1, hm.2, hn.1, hn.2]; ring
            · change M.1.1.c * N.1.1.a + M.1.1.d * N.1.1.c = -(M.1.1.a * N.1.1.b + M.1.1.b * N.1.1.d)
              rw [hm.1, hm.2, hn.1, hn.2]; ring
          have hmm : ¬ (M.1.1.a = M.1.1.d ∧ M.1.1.c = -M.1.1.b) := fun h => hdisj M.1 ⟨h, hm⟩
          have hnn : ¬ (N.1.1.a = N.1.1.d ∧ N.1.1.c = -N.1.1.b) := fun h => hdisj N.1 ⟨h, hn⟩
          simp only [hmm, hnn, hmn, and_self, ↓reduceIte]
          apply Multiplicative.toAdd.injective; decide }
  let embedK : (FpI p)ˣ ≃* sgn.ker :=
    { toFun := fun z =>
        have hne : z.1.re ≠ 0 ∨ z.1.im ≠ 0 := by
          by_contra h; push_neg at h; exact z.ne_zero (FpI.ext h.1 h.2)
        ⟨⟨⟨⟨z.1.re, -z.1.im, z.1.im, z.1.re⟩, by
            change z.1.re * z.1.re - -z.1.im * z.1.im ≠ 0
            rw [show z.1.re * z.1.re - -z.1.im * z.1.im = z.1.re ^ 2 + z.1.im ^ 2 by ring]
            exact sq_add_sq_ne_zero_of_mod3 hp hp3 hne⟩, Or.inl ⟨rfl, by simp⟩⟩,
         by simp [sgn]⟩
      invFun := fun M =>
        Units.mk0 ⟨M.1.1.1.a, M.1.1.1.c⟩ fun hz => M.1.1.2 (by
          have ha0 : M.1.1.1.a = 0 := congrArg FpI.re hz
          have hc0 : M.1.1.1.c = 0 := congrArg FpI.im hz
          simp [Mat2.det, ha0, hc0])
      left_inv := fun z => by apply Units.ext; apply FpI.ext <;> rfl
      right_inv := fun M => by
        have hm : M.1.1.1.a = M.1.1.1.d ∧ M.1.1.1.c = -M.1.1.1.b := by
          by_contra h; have h2 := M.2
          simp only [MonoidHom.mem_ker, sgn, MonoidHom.coe_mk, OneHom.coe_mk, h, ↓reduceIte] at h2
          exact absurd (congrArg Multiplicative.toAdd h2) (by decide)
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Mat2.ext
        · rfl
        · change -M.1.1.1.c = M.1.1.1.b; linear_combination -hm.2
        · rfl
        · exact hm.1
      map_mul' := fun z w => by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        apply Mat2.ext
        · change z.1.re * w.1.re - z.1.im * w.1.im = z.1.re * w.1.re + -z.1.im * w.1.im; ring
        · change -(z.1.re * w.1.im + z.1.im * w.1.re) = z.1.re * -w.1.im + -z.1.im * w.1.re; ring
        · change z.1.re * w.1.im + z.1.im * w.1.re = z.1.im * w.1.re + z.1.re * w.1.im; ring
        · change z.1.re * w.1.re - z.1.im * w.1.im = z.1.im * -w.1.im + z.1.re * w.1.re; ring }
  haveI : IsCyclic sgn.ker := isCyclic_of_surjective embedK embedK.surjective
  -- Reflection J = diag(1, -1)
  let J : W := ⟨⟨⟨1, 0, 0, -1⟩, by simp [Mat2.det]⟩, Or.inr ⟨by simp, rfl⟩⟩
  -- Norm homomorphism norm : (FpI p)ˣ →* (ZMod p)ˣ
  let normH : (FpI p)ˣ →* (ZMod p)ˣ :=
    { toFun := fun z => Units.mk0 (z.1.re ^ 2 + z.1.im ^ 2) (by
        apply sq_add_sq_ne_zero_of_mod3 hp hp3
        by_contra h; push_neg at h; exact z.ne_zero (FpI.ext h.1 h.2))
      map_one' := by ext; change (1 : ZMod p) ^ 2 + 0 ^ 2 = 1; ring
      map_mul' := fun z w => by
        ext
        change (z.1.re * w.1.re - z.1.im * w.1.im) ^ 2 + (z.1.re * w.1.im + z.1.im * w.1.re) ^ 2 =
          (z.1.re ^ 2 + z.1.im ^ 2) * (w.1.re ^ 2 + w.1.im ^ 2)
        ring }
  have hnorm_surj : Function.Surjective normH := by
    intro c
    rcases exists_sq_add_sq_zmod hp ⟨p / 2, by omega⟩ (c : ZMod p) with ⟨x, y, hxy⟩
    have hne : (⟨x, y⟩ : FpI p) ≠ 0 := fun h => c.ne_zero (by
      have hx0 : x = 0 := congrArg FpI.re h
      have hy0 : y = 0 := congrArg FpI.im h
      rw [← hxy, hx0, hy0]; simp)
    exact ⟨Units.mk0 ⟨x, y⟩ hne, Units.ext hxy⟩
  -- Hilbert 90 map sqBar : (FpI p)ˣ →* (FpI p)ˣ, u ↦ u * (conj u)⁻¹
  let conjI : (FpI p)ˣ →* (FpI p)ˣ :=
    { toFun := fun u => Units.mk0 ⟨u.1.re, -u.1.im⟩ fun h => u.ne_zero (by
        have hr0 : u.1.re = 0 := congrArg FpI.re h
        have hi0 : -u.1.im = 0 := congrArg FpI.im h
        exact FpI.ext hr0 (neg_eq_zero.mp hi0))
      map_one' := by
        apply Units.ext; apply FpI.ext
        · rfl
        · change -(0 : ZMod p) = 0; simp
      map_mul' := fun u v => by
        apply Units.ext; apply FpI.ext
        · change u.1.re * v.1.re - u.1.im * v.1.im = u.1.re * v.1.re - -u.1.im * -v.1.im; ring
        · change -(u.1.re * v.1.im + u.1.im * v.1.re) = u.1.re * -v.1.im + -u.1.im * v.1.re; ring }
  let sqBar : (FpI p)ˣ →* (FpI p)ˣ :=
    { toFun := fun u => u * (conjI u)⁻¹
      map_one' := by simp
      map_mul' := fun u v => by simp only [map_mul, mul_inv]; exact mul_mul_mul_comm _ _ _ _ }
  have hrange_le : sqBar.range ≤ normH.ker := by
    rintro _ ⟨u, rfl⟩
    show normH (u * (conjI u)⁻¹) = 1
    rw [map_mul, map_inv]
    have hc : normH (conjI u) = normH u := by
      ext; change u.1.re ^ 2 + (-u.1.im) ^ 2 = u.1.re ^ 2 + u.1.im ^ 2; ring
    rw [hc, mul_inv_cancel]
  have hker_sqBar : Nat.card sqBar.ker = p - 1 := by
    let eqv : (ZMod p)ˣ ≃ sqBar.ker :=
      { toFun := fun r => ⟨Units.mk0 ⟨r, 0⟩ fun h => r.ne_zero (congrArg FpI.re h), by
          show Units.mk0 ⟨r, 0⟩ _ * (conjI (Units.mk0 ⟨r, 0⟩ _))⁻¹ = 1
          rw [mul_inv_eq_one]; apply Units.ext; apply FpI.ext <;> simp [conjI]⟩
        invFun := fun u => Units.mk0 u.1.1.re fun h0 => by
          have hfix : u.1 = conjI u.1 := mul_inv_eq_one.mp u.2
          have him : u.1.1.im = -u.1.1.im := congrArg (fun x : (FpI p)ˣ => x.1.im) hfix
          have hi0 : u.1.1.im = 0 := (mul_eq_zero.mp (show (2 : ZMod p) * u.1.1.im = 0 by
            linear_combination him)).resolve_left h2ne0
          exact u.1.ne_zero (FpI.ext h0 hi0)
        left_inv := fun r => Units.ext rfl
        right_inv := fun u => by
          apply Subtype.ext; apply Units.ext; apply FpI.ext
          · rfl
          · change (0 : ZMod p) = u.1.1.im
            have hfix : u.1 = conjI u.1 := mul_inv_eq_one.mp u.2
            have him : u.1.1.im = -u.1.1.im := congrArg (fun x : (FpI p)ˣ => x.1.im) hfix
            exact ((mul_eq_zero.mp (show (2 : ZMod p) * u.1.1.im = 0 by
              linear_combination him)).resolve_left h2ne0).symm }
    rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp]
  have hrange_eq : sqBar.range = normH.ker := by
    have hcz : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hcf : Nat.card (FpI p)ˣ = p ^ 2 - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, hFpI_card]
    have hn_card : Nat.card normH.ker * (p - 1) = p ^ 2 - 1 := by
      have hm := normH.ker.card_mul_index
      change Nat.card normH.ker * Nat.card ((FpI p)ˣ ⧸ normH.ker) = Nat.card (FpI p)ˣ at hm
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective normH hnorm_surj).toEquiv,
        hcz, hcf] at hm
      exact hm
    have hs_card : (p - 1) * Nat.card sqBar.range = p ^ 2 - 1 := by
      have hm := sqBar.ker.card_mul_index
      change Nat.card sqBar.ker * Nat.card ((FpI p)ˣ ⧸ sqBar.ker) = Nat.card (FpI p)ˣ at hm
      rw [hker_sqBar, Nat.card_congr (QuotientGroup.quotientKerEquivRange sqBar).toEquiv,
        hcf] at hm
      exact hm
    have heq_c : Nat.card normH.ker = Nat.card sqBar.range :=
      Nat.eq_of_mul_eq_mul_left (show 0 < p - 1 by have := hp.two_le; omega)
        (by rw [mul_comm, hn_card, ← hs_card])
    letI : Fintype sqBar.range := Fintype.ofFinite _
    letI : Fintype normH.ker := Fintype.ofFinite _
    apply SetLike.ext'
    exact Set.eq_of_subset_of_card_le hrange_le (by
      have h1 : Fintype.card normH.ker = Nat.card normH.ker := (Nat.card_eq_fintype_card).symm
      have h2 : Fintype.card sqBar.range = Nat.card sqBar.range := (Nat.card_eq_fintype_card).symm
      change Fintype.card normH.ker ≤ Fintype.card sqBar.range
      rw [h1, h2, heq_c])
  have hJ_conj : ∀ u : (FpI p)ˣ, J * (embedK u).1 * J⁻¹ = (embedK (conjI u)).1 := fun u => by
    have hJinv : J⁻¹ = J := inv_eq_of_mul_eq_one_right (by
      apply Subtype.ext; apply Subtype.ext
      change Mat2.mul J.1.1 J.1.1 = Mat2.one
      apply Mat2.ext <;> simp [J, Mat2.mul, Mat2.one])
    rw [hJinv]; apply Subtype.ext; apply Subtype.ext
    change Mat2.mul (Mat2.mul J.1.1 (embedK u).1.1.1) J.1.1 = (embedK (conjI u)).1.1.1
    apply Mat2.ext <;> simp [J, embedK, conjI, Mat2.mul]
  rcases hnorm_surj (-1) with ⟨z₀, hz₀⟩
  let toW : Bool → W := fun b => if b then (embedK z₀).1 * J else J
  have hrep : ∀ w : W, sgn w ≠ 1 → w ^ (2 ^ a) = 1 →
      ∃ d : sgn.ker, ∃ r : Bool, d.1 * w * d.1⁻¹ = toW r := by
    intro w hs hw
    have hnot : ¬ (w.1.1.a = w.1.1.d ∧ w.1.1.c = -w.1.1.b) := fun h => hs (by simp [sgn, h])
    have hanti : w.1.1.a = -w.1.1.d ∧ w.1.1.c = w.1.1.b := w.2.resolve_left hnot
    let z : (FpI p)ˣ := Units.mk0 ⟨w.1.1.a, w.1.1.c⟩ fun h => w.1.2 (by
      have ha0 : w.1.1.a = 0 := congrArg FpI.re h
      have hc0 : w.1.1.c = 0 := congrArg FpI.im h
      simp [Mat2.det, ha0, hc0])
    have hw_eq : w = (embedK z).1 * J := by
      apply Subtype.ext; apply Subtype.ext
      apply Mat2.ext
      · change w.1.1.a = w.1.1.a * 1 + -w.1.1.c * 0; ring
      · change w.1.1.b = w.1.1.a * 0 + -w.1.1.c * -1; rw [hanti.2]; ring
      · change w.1.1.c = w.1.1.c * 1 + w.1.1.a * 0; ring
      · change w.1.1.d = w.1.1.c * 0 + w.1.1.a * -1; rw [hanti.1]; ring
    have hw2 : (w ^ 2).1.1 = ⟨(normH z : ZMod p), 0, 0, (normH z : ZMod p)⟩ := by
      rw [sq, hw_eq]
      change Mat2.mul (Mat2.mul (embedK z).1.1.1 J.1.1) (Mat2.mul (embedK z).1.1.1 J.1.1) = _
      apply Mat2.ext <;> simp [embedK, J, normH, Mat2.mul] <;> ring
    have hscal : ∀ k : ℕ, ((w ^ 2) ^ k).1.1 =
        ⟨((normH z ^ k : (ZMod p)ˣ) : ZMod p), 0, 0,
         ((normH z ^ k : (ZMod p)ˣ) : ZMod p)⟩ := by
      intro k
      induction k with
      | zero => apply Mat2.ext <;> simp [Mat2.one]
      | succ k ih =>
        rw [pow_succ]; change Mat2.mul ((w ^ 2) ^ k).1.1 (w ^ 2).1.1 = _
        rw [ih, hw2]; apply Mat2.ext <;> simp [Mat2.mul, pow_succ]
    have hn_pow : normH z ^ (2 ^ (a - 1)) = 1 := by
      have h1 : (w ^ 2) ^ (2 ^ (a - 1)) = 1 := by
        rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel ha, hw]
      have h2 := congrArg (fun m : W => m.1.1.a) h1
      rw [hscal] at h2
      exact Units.ext h2
    have hn_pm : normH z ^ (p - 1) = 1 := by
      have hc : Fintype.card (ZMod p)ˣ = p - 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
      rw [← hc]; exact pow_card_eq_one
    have hgcd2 : Nat.gcd (2 ^ (a - 1)) (p - 1) ∣ 2 := by
      have hd1 : Nat.gcd (2 ^ (a - 1)) (p - 1) ∣ 2 ^ (a - 1) := Nat.gcd_dvd_left _ _
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hd1 with ⟨k, _, hk⟩
      rw [hk]
      have hk1 : k ≤ 1 := by
        by_contra hgt
        have h4 : 4 ∣ p - 1 := (Nat.pow_dvd_pow 2 (by omega : 2 ≤ k)).trans
          (hk ▸ Nat.gcd_dvd_right _ _)
        omega
      exact Nat.pow_dvd_pow 2 hk1
    have hn2 : normH z ^ 2 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp ((Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hn_pow)
        (orderOf_dvd_of_pow_eq_one hn_pm)).trans hgcd2)
    have hpm : normH z = 1 ∨ normH z = -1 := by
      have h0 : ((normH z : ZMod p) - 1) * ((normH z : ZMod p) + 1) = 0 := by
        have hsq : (normH z : ZMod p) ^ 2 = 1 := congrArg Units.val hn2
        linear_combination hsq
      rcases mul_eq_zero.mp h0 with h1 | h1
      · left; exact Units.ext (sub_eq_zero.mp h1)
      · right; exact Units.ext (eq_neg_of_add_eq_zero_left h1)
    have hconj_step : ∀ u : (FpI p)ˣ,
        (embedK u).1 * w * (embedK u).1⁻¹ = (embedK (z * sqBar u)).1 * J := by
      intro u
      have hJinv : J * (embedK u).1⁻¹ * J⁻¹ = (embedK (conjI u)⁻¹).1 := by
        have := congrArg (·⁻¹) (hJ_conj u)
        simpa [mul_assoc, map_inv] using this
      calc
        (embedK u).1 * w * (embedK u).1⁻¹
          = (embedK u).1 * (embedK z).1 * (J * (embedK u).1⁻¹ * J⁻¹) * J := by
              rw [hw_eq]; group
        _ = (embedK u).1 * (embedK z).1 * (embedK (conjI u)⁻¹).1 * J := by rw [hJinv]
        _ = (embedK (u * z * (conjI u)⁻¹)).1 * J := by
              simp only [map_mul, Subgroup.coe_mul]
        _ = (embedK (z * sqBar u)).1 * J := by
              apply congrArg (· * J); apply congrArg Subtype.val; apply congrArg embedK
              show u * z * (conjI u)⁻¹ = z * (u * (conjI u)⁻¹)
              rw [mul_comm u z, mul_assoc]
    rcases hpm with h1 | h1
    · have hmem : z⁻¹ ∈ sqBar.range := by
        rw [hrange_eq]; show normH z⁻¹ = 1; simp [h1]
      rcases hmem with ⟨u, hu⟩
      refine ⟨embedK u, false, ?_⟩
      rw [hconj_step u, hu, mul_inv_cancel, map_one]; simp [toW]
    · have hmem : z₀ * z⁻¹ ∈ sqBar.range := by
        rw [hrange_eq]; show normH (z₀ * z⁻¹) = 1; simp [hz₀, h1]
      rcases hmem with ⟨u, hu⟩
      refine ⟨embedK u, true, ?_⟩
      have hz0eq : z * (z₀ * z⁻¹) = z₀ := by rw [mul_comm z, mul_assoc, inv_mul_cancel, mul_one]
      rw [hconj_step u, hu, hz0eq]; rfl
  rcases exists_index_two_conj_code ha hS sgn
      (card_hom_cyclic_le.trans hS.le)
      (fun K hK => card_hom_cyclic_le.trans hK.le)
      toW hrep with ⟨ι, hfin, codeW, hcard_ι, hsepW⟩
  have hcard_bound : Nat.card ι ≤ 2 ^ a + 2 ^ (2 * a) := by
    refine hcard_ι.trans (Nat.add_le_add_left ?_ _)
    rw [Nat.card_eq_fintype_card, Fintype.card_bool, ← pow_succ, Nat.sub_add_cancel ha,
      ← pow_add, two_mul]
  have hconj_into : ∀ φ : S →* GL2 p, ∃ c : GL2 p, ∀ s : S, c * φ s * c⁻¹ ∈ W := by
    intro φ
    have hpS : IsPGroup 2 (⊤ : Subgroup S) := IsPGroup.of_card (by rw [Subgroup.card_top, hS])
    have hpR : IsPGroup 2 φ.range := by
      have : φ.range = (⊤ : Subgroup S).map φ := by ext x; simp
      rw [this]; exact hpS.map φ
    rcases exists_conj_le_of_odd_index W hodd φ.range hpR with ⟨c, hc⟩
    exact ⟨c, fun s => hc (φ s) ⟨s, rfl⟩⟩
  let toWHom : (S →* GL2 p) → (S →* W) := fun φ =>
    let c := (hconj_into φ).choose
    { toFun := fun s => ⟨c * φ s * c⁻¹, (hconj_into φ).choose_spec s⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp [map_mul, mul_assoc] }
  refine ⟨ι, hfin, fun φ => codeW (toWHom φ), hcard_bound, ?_⟩
  intro φ₁ φ₂ heq
  rcases hsepW (toWHom φ₁) (toWHom φ₂) heq with ⟨d, hd⟩
  let c₁ := (hconj_into φ₁).choose
  let c₂ := (hconj_into φ₂).choose
  refine ⟨c₂⁻¹ * d.1 * c₁, fun s => ?_⟩
  have hs := congrArg Subtype.val (hd s)
  change c₂ * φ₂ s * c₂⁻¹ = d.1 * (c₁ * φ₁ s * c₁⁻¹) * d.1⁻¹ at hs
  simpa [mul_assoc] using congrArg (fun x => c₂⁻¹ * x * c₂) hs

/-- Helper: build invertible change-of-basis matrix from two linearly independent columns. -/
private def basisMat {p : ℕ} [Fact p.Prime] (v₁ v₂ : ZMod p × ZMod p)
    (hv₁ : v₁ ≠ (0, 0)) (hv₂ : ∀ r : ZMod p, v₂ ≠ (r * v₁.1, r * v₁.2)) : GL2 p :=
  ⟨⟨v₁.1, v₂.1, v₁.2, v₂.2⟩, fun hdet => by
    change v₁.1 * v₂.2 - v₂.1 * v₁.2 = 0 at hdet
    by_cases ha : v₁.1 ≠ 0
    · apply hv₂ (v₂.1 * v₁.1⁻¹)
      apply Prod.ext
      · rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
      · have h0 : v₁.1 * v₂.2 = v₂.1 * v₁.2 := sub_eq_zero.mp hdet
        have h1 := congrArg (v₁.1⁻¹ * ·) h0
        rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul] at h1
        exact h1.trans (by ring)
    · push_neg at ha
      have hc : v₁.2 ≠ 0 := fun h => hv₁ (Prod.ext ha h)
      have hb0 : v₂.1 = 0 := (mul_eq_zero.mp (by simpa [ha] using hdet)).resolve_right hc
      apply hv₂ (v₂.2 * v₁.2⁻¹)
      apply Prod.ext
      · simp [ha, hb0]
      · dsimp only; rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩

private lemma exists_not_smul {p : ℕ} (hp : p.Prime) (v : ZMod p × ZMod p) :
    ∃ w : ZMod p × ZMod p, ∀ r : ZMod p, w ≠ (r * v.1, r * v.2) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let line : Finset (ZMod p × ZMod p) := Finset.univ.image (fun r : ZMod p => (r * v.1, r * v.2))
  have hlt : line.card < Fintype.card (ZMod p × ZMod p) := by
    have h1 : line.card ≤ p := by
      simpa [ZMod.card] using Finset.card_image_le (s := (Finset.univ : Finset (ZMod p)))
        (f := fun r : ZMod p => (r * v.1, r * v.2))
    rw [Fintype.card_prod, ZMod.card]
    have := hp.two_le; nlinarith
  have hex : ∃ w : ZMod p × ZMod p, w ∉ line := by
    by_contra hall; push_neg at hall
    have : line = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [this, Finset.card_univ] at hlt; omega
  rcases hex with ⟨w, hw⟩
  exact ⟨w, fun r hr => hw (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩)⟩

private lemma gl2_eq_conj {p : ℕ} [Fact p.Prime] {X Y Z : GL2 p}
    (hEq : X * Y = Y * Z) : Y⁻¹ * X * Y = Z := by
  rw [mul_assoc, hEq]; group

/-- Simultaneous diagonalization of two commuting involutions in `GL2 p` (`p ≥ 5`). -/
private lemma gl2_sim_diag {p : ℕ} [Fact p.Prime] [NeZero p] (hp : p.Prime)
    (h2ne0 : (2 : ZMod p) ≠ 0) (A B : GL2 p)
    (hA2 : A * A = 1) (hB2 : B * B = 1) (hAB : A * B = B * A) :
    ∃ (P : GL2 p) (e₁ d₁ e₂ d₂ : Bool),
      P⁻¹ * A * P = ⟨⟨if e₁ then 1 else -1, 0, 0, if e₂ then 1 else -1⟩, by
        cases e₁ <;> cases e₂ <;> simp [Mat2.det]⟩ ∧
      P⁻¹ * B * P = ⟨⟨if d₁ then 1 else -1, 0, 0, if d₂ then 1 else -1⟩, by
        cases d₁ <;> cases d₂ <;> simp [Mat2.det]⟩ := by
  let h : ZMod p := (2 : ZMod p)⁻¹
  have hh : h + h = 1 := by
    have : h + h = (2 : ZMod p) * (2 : ZMod p)⁻¹ := by dsimp only [h]; ring
    rw [this, mul_inv_cancel₀ h2ne0]
  have hAa : ∀ v, Mat2.act A.1 (Mat2.act A.1 v) = v := fun v => by
    rw [← Mat2.act_mul]; change Mat2.act (A * A).1 v = v; rw [hA2]; exact Mat2.act_one v
  have hBa : ∀ v, Mat2.act B.1 (Mat2.act B.1 v) = v := fun v => by
    rw [← Mat2.act_mul]; change Mat2.act (B * B).1 v = v; rw [hB2]; exact Mat2.act_one v
  have hABa : ∀ v, Mat2.act A.1 (Mat2.act B.1 v) = Mat2.act B.1 (Mat2.act A.1 v) := fun v => by
    rw [← Mat2.act_mul, ← Mat2.act_mul]
    change Mat2.act (A * B).1 v = Mat2.act (B * A).1 v; rw [hAB]
  let sm : ZMod p → ZMod p × ZMod p → ZMod p × ZMod p := fun r v => (r * v.1, r * v.2)
  let proj : Bool → Bool → ZMod p × ZMod p → ZMod p × ZMod p := fun e d v =>
    let w := sm h (v + if e then Mat2.act A.1 v else -Mat2.act A.1 v)
    sm h (w + if d then Mat2.act B.1 w else -Mat2.act B.1 w)
  have hsum : ∀ v, proj true true v + proj true false v +
      proj false true v + proj false false v = v := fun v => by
    have hpair : ∀ x y : ZMod p, h * (x + y) + h * (x + -y) = x := fun x y => by
      calc h * (x + y) + h * (x + -y) = (h + h) * x := by ring
        _ = x := by rw [hh, one_mul]
    apply Prod.ext
    · simp only [proj, sm, Prod.fst_add, Prod.fst_neg, ↓reduceIte, Bool.false_eq_true]
      rw [hpair, add_assoc, hpair]; exact hpair _ _
    · simp only [proj, sm, Prod.snd_add, Prod.snd_neg, ↓reduceIte, Bool.false_eq_true]
      rw [hpair, add_assoc, hpair]; exact hpair _ _
  have hact_neg : ∀ (M : Mat2 (ZMod p)) (v : ZMod p × ZMod p),
      Mat2.act M (-v) = -Mat2.act M v := fun M v => by ext <;> simp [Mat2.act] <;> ring
  have heigA : ∀ e d v,
      Mat2.act A.1 (proj e d v) = sm (if e then 1 else -1) (proj e d v) := by
    intro e d v
    let w := sm h (v + if e then Mat2.act A.1 v else -Mat2.act A.1 v)
    have hwA : Mat2.act A.1 w = sm (if e then 1 else -1) w := by
      cases e <;> simp only [w, sm, ↓reduceIte, Bool.false_eq_true]
      · rw [Mat2.act_smul, Mat2.act_add, hact_neg, hAa]
        ext <;> dsimp <;> ring
      · rw [Mat2.act_smul, Mat2.act_add, hAa]
        ext <;> dsimp <;> ring
    show Mat2.act A.1 (sm h (w + if d then Mat2.act B.1 w else -Mat2.act B.1 w)) =
      sm (if e then 1 else -1) (sm h (w + if d then Mat2.act B.1 w else -Mat2.act B.1 w))
    cases d <;> simp only [sm, ↓reduceIte, Bool.false_eq_true]
    · rw [Mat2.act_smul, Mat2.act_add, hact_neg, hABa, hwA]
      dsimp only [sm]; rw [Mat2.act_smul]
      cases e <;> apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add,
        Prod.fst_neg, Prod.snd_neg, ↓reduceIte, Bool.false_eq_true] <;> ring
    · rw [Mat2.act_smul, Mat2.act_add, hABa, hwA]
      dsimp only [sm]; rw [Mat2.act_smul]
      cases e <;> apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add,
        ↓reduceIte, Bool.false_eq_true] <;> ring
  have heigB : ∀ e d v,
      Mat2.act B.1 (proj e d v) = sm (if d then 1 else -1) (proj e d v) := by
    intro e d v
    dsimp only [proj]
    cases d <;> simp only [sm, ↓reduceIte, Bool.false_eq_true]
    · rw [Mat2.act_smul, Mat2.act_add, hact_neg, hBa]
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add,
        Prod.fst_neg, Prod.snd_neg] <;> ring
    · rw [Mat2.act_smul, Mat2.act_add, hBa]
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  have hv1_ex : ∃ e₁ d₁, proj e₁ d₁ (1, 0) ≠ (0, 0) := by
    by_contra hall; push_neg at hall
    have h0 := hsum (1, 0)
    rw [hall true true, hall true false, hall false true, hall false false] at h0
    have h1 : ((0 : ZMod p), (0 : ZMod p)).1 = (1, 0).1 := by
      simpa using congrArg Prod.fst h0
    exact one_ne_zero h1.symm
  rcases hv1_ex with ⟨e₁, d₁, hv1_ne⟩
  let v₁ := proj e₁ d₁ (1, 0)
  rcases exists_not_smul hp v₁ with ⟨u, hu⟩
  have hv2_ex : ∃ e₂ d₂, ∀ r : ZMod p, proj e₂ d₂ u ≠ (r * v₁.1, r * v₁.2) := by
    by_contra hall; push_neg at hall
    rcases hall true true with ⟨r₁, hr₁⟩
    rcases hall true false with ⟨r₂, hr₂⟩
    rcases hall false true with ⟨r₃, hr₃⟩
    rcases hall false false with ⟨r₄, hr₄⟩
    apply hu (r₁ + r₂ + r₃ + r₄)
    rw [← hsum u, hr₁, hr₂, hr₃, hr₄]
    ext <;> dsimp <;> ring
  rcases hv2_ex with ⟨e₂, d₂, hv2_ind⟩
  let v₂ := proj e₂ d₂ u
  let P := basisMat v₁ v₂ hv1_ne hv2_ind
  refine ⟨P, e₁, d₁, e₂, d₂, ?_, ?_⟩
  · apply gl2_eq_conj
    apply Subtype.ext
    change Mat2.mul A.1 P.1 = Mat2.mul P.1 _
    have h1 := heigA e₁ d₁ (1, 0)
    have h2 := heigA e₂ d₂ u
    apply Mat2.ext
    · exact (congrArg Prod.fst h1).trans (by
        change (if e₁ then (1 : ZMod p) else -1) * v₁.1 = v₁.1 * (if e₁ then 1 else -1) + v₂.1 * 0
        ring)
    · exact (congrArg Prod.fst h2).trans (by
        change (if e₂ then (1 : ZMod p) else -1) * v₂.1 = v₁.1 * 0 + v₂.1 * (if e₂ then 1 else -1)
        ring)
    · exact (congrArg Prod.snd h1).trans (by
        change (if e₁ then (1 : ZMod p) else -1) * v₁.2 = v₁.2 * (if e₁ then 1 else -1) + v₂.2 * 0
        ring)
    · exact (congrArg Prod.snd h2).trans (by
        change (if e₂ then (1 : ZMod p) else -1) * v₂.2 = v₁.2 * 0 + v₂.2 * (if e₂ then 1 else -1)
        ring)
  · apply gl2_eq_conj
    apply Subtype.ext
    change Mat2.mul B.1 P.1 = Mat2.mul P.1 _
    have h1 := heigB e₁ d₁ (1, 0)
    have h2 := heigB e₂ d₂ u
    apply Mat2.ext
    · exact (congrArg Prod.fst h1).trans (by
        change (if d₁ then (1 : ZMod p) else -1) * v₁.1 = v₁.1 * (if d₁ then 1 else -1) + v₂.1 * 0
        ring)
    · exact (congrArg Prod.fst h2).trans (by
        change (if d₂ then (1 : ZMod p) else -1) * v₂.1 = v₁.1 * 0 + v₂.1 * (if d₂ then 1 else -1)
        ring)
    · exact (congrArg Prod.snd h1).trans (by
        change (if d₁ then (1 : ZMod p) else -1) * v₁.2 = v₁.2 * (if d₁ then 1 else -1) + v₂.2 * 0
        ring)
    · exact (congrArg Prod.snd h2).trans (by
        change (if d₂ then (1 : ZMod p) else -1) * v₂.2 = v₁.2 * 0 + v₂.2 * (if d₂ then 1 else -1)
        ring)

/-- Normal form for `A ∈ GL2 p` with `A ^ 4 = 1` (`p ≥ 5`): diagonal over `F_p` or conjugate to `Jrot`. -/
private lemma gl2_c4_nf {p : ℕ} [Fact p.Prime] [NeZero p] (hp : p.Prime)
    (h4ne0 : (4 : ZMod p) ≠ 0) (A : GL2 p) (hA4 : A ^ 4 = 1) :
    (∃ (P : GL2 p) (c d : {c : (ZMod p)ˣ // c ^ 4 = 1}),
      P⁻¹ * A * P = ⟨⟨c.1, 0, 0, d.1⟩, by simp [Mat2.det, c.1.ne_zero, d.1.ne_zero]⟩) ∨
    (∃ P : GL2 p, P⁻¹ * A * P = ⟨⟨0, -1, 1, 0⟩, by simp [Mat2.det]⟩) := by
  let R4 := {c : (ZMod p)ˣ // c ^ 4 = 1}
  by_cases heig : ∃ (v : ZMod p × ZMod p) (c : ZMod p),
      v ≠ (0, 0) ∧ Mat2.act A.1 v = (c * v.1, c * v.2)
  · left
    rcases heig with ⟨v, c, hvne, hAv⟩
    rcases exists_not_smul hp v with ⟨w, hw⟩
    let P₀ := basisMat v w hvne hw
    let M := P₀⁻¹ * A * P₀
    have hM_col0 : M.1.a = c ∧ M.1.c = 0 := by
      have hPM : P₀ * M = A * P₀ := by simp [M, mul_assoc]
      have h1 : Mat2.act P₀.1 (M.1.a, M.1.c) = Mat2.act P₀.1 (c, 0) := by
        calc
          Mat2.act P₀.1 (M.1.a, M.1.c) = Mat2.act (P₀ * M).1 (1, 0) := by
            rw [GL2.mul_val P₀ M, Mat2.act_mul]; simp [Mat2.act]
          _ = Mat2.act (A * P₀).1 (1, 0) := by rw [hPM]
          _ = Mat2.act A.1 v := by rw [GL2.mul_val A P₀, Mat2.act_mul]; simp [P₀, basisMat, Mat2.act]
          _ = (c * v.1, c * v.2) := hAv
          _ = Mat2.act P₀.1 (c, 0) := by
            change (c * v.1, c * v.2) = (v.1 * c + w.1 * 0, v.2 * c + w.2 * 0)
            ext <;> dsimp <;> ring
      have := congrArg (Mat2.act (P₀⁻¹).1) h1
      rw [← Mat2.act_mul, ← Mat2.act_mul] at this
      change Mat2.act (P₀⁻¹ * P₀).1 _ = Mat2.act (P₀⁻¹ * P₀).1 _ at this
      rw [inv_mul_cancel, GL2.one_val, Mat2.act_one, Mat2.act_one] at this
      exact Prod.mk.inj this
    let b := M.1.b
    let d := M.1.d
    have hM4 : M ^ 4 = 1 := by
      have : M = (MulAut.conj P₀⁻¹) A := by simp [M]
      rw [this, ← map_pow, hA4, map_one]
    have hM4_entries : (M ^ 4).1 =
        ⟨c ^ 4, b * (c ^ 3 + c ^ 2 * d + c * d ^ 2 + d ^ 3), 0, d ^ 4⟩ := by
      have hM_eq : M.1 = ⟨c, b, 0, d⟩ := Mat2.ext hM_col0.1 rfl hM_col0.2 rfl
      rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, sq]
      change Mat2.mul (Mat2.mul M.1 M.1) (Mat2.mul M.1 M.1) = _
      rw [hM_eq]; apply Mat2.ext <;> simp [Mat2.mul] <;> ring
    have hc4 : c ^ 4 = 1 := by
      have := congrArg (fun x : GL2 p => x.1.a) hM4; rw [hM4_entries] at this; exact this
    have hd4 : d ^ 4 = 1 := by
      have := congrArg (fun x : GL2 p => x.1.d) hM4; rw [hM4_entries] at this; exact this
    have hb_eq : b * (c ^ 3 + c ^ 2 * d + c * d ^ 2 + d ^ 3) = 0 := by
      have := congrArg (fun x : GL2 p => x.1.b) hM4; rw [hM4_entries] at this; exact this
    have hc0 : c ≠ 0 := fun h => by rw [h, zero_pow (by decide : 4 ≠ 0)] at hc4; exact zero_ne_one hc4
    have hd0 : d ≠ 0 := fun h => by rw [h, zero_pow (by decide : 4 ≠ 0)] at hd4; exact zero_ne_one hd4
    let cu : R4 := ⟨Units.mk0 c hc0, Units.ext hc4⟩
    let du : R4 := ⟨Units.mk0 d hd0, Units.ext hd4⟩
    by_cases hcd : c = d
    · have h4c : 4 * c ^ 3 ≠ 0 := mul_ne_zero h4ne0 (pow_ne_zero 3 hc0)
      have hbeq' : b * (4 * c ^ 3) = 0 := by
        rw [← hcd] at hb_eq
        rwa [show c ^ 3 + c ^ 2 * c + c * c ^ 2 + c ^ 3 = 4 * c ^ 3 by ring] at hb_eq
      have hb0 : b = 0 := (mul_eq_zero.mp hbeq').resolve_right h4c
      exact ⟨P₀, cu, cu, Subtype.ext (Mat2.ext hM_col0.1 hb0 hM_col0.2 hcd.symm)⟩
    · let t : ZMod p := b * (d - c)⁻¹
      let Q : GL2 p := ⟨⟨1, t, 0, 1⟩, by simp [Mat2.det]⟩
      refine ⟨P₀ * Q, cu, du, ?_⟩
      rw [show (P₀ * Q)⁻¹ * A * (P₀ * Q) = Q⁻¹ * M * Q by simp only [M]; group]
      apply gl2_eq_conj
      apply Subtype.ext
      have hM_eq : M.1 = ⟨c, b, 0, d⟩ := Mat2.ext hM_col0.1 rfl hM_col0.2 rfl
      change Mat2.mul M.1 Q.1 = Mat2.mul Q.1 ⟨c, 0, 0, d⟩
      rw [hM_eq]; apply Mat2.ext <;> simp only [Q, Mat2.mul]
      · ring
      · have hdc : d - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcd)
        dsimp only [t]
        have : c * (b * (d - c)⁻¹) + b * 1 - (1 * 0 + b * (d - c)⁻¹ * d) =
            b * (1 - (d - c) * (d - c)⁻¹) := by ring
        rw [mul_inv_cancel₀ hdc, sub_self, mul_zero] at this
        linear_combination this
      · ring
      · ring
  · right
    let v : ZMod p × ZMod p := (1, 0)
    have hvne : v ≠ (0, 0) := fun h => one_ne_zero (congrArg Prod.fst h)
    let w : ZMod p × ZMod p := Mat2.act (A ^ 2).1 v + v
    have hwA2 : Mat2.act (A ^ 2).1 w = w := by
      dsimp only [w]
      rw [Mat2.act_add, ← Mat2.act_mul]
      change Mat2.act (A ^ 2 * A ^ 2).1 v + _ = _
      rw [← pow_add, show 2 + 2 = 4 by decide, hA4, GL2.one_val, Mat2.act_one, add_comm]
    have hw0 : w = (0, 0) := by
      by_contra hne
      by_cases hp1 : Mat2.act A.1 w + w = (0, 0)
      · apply heig; refine ⟨w, -1, hne, ?_⟩
        have : Mat2.act A.1 w = -w := eq_neg_of_add_eq_zero_left hp1
        rw [this]; ext <;> simp
      · apply heig; refine ⟨Mat2.act A.1 w + w, 1, hp1, ?_⟩
        rw [Mat2.act_add, ← Mat2.act_mul]
        change Mat2.act (A * A).1 w + Mat2.act A.1 w = _
        rw [← sq, hwA2, add_comm]; ext <;> simp
    have hA2v : Mat2.act A.1 (Mat2.act A.1 v) = -v := by
      have : Mat2.act (A ^ 2).1 v = -v := eq_neg_of_add_eq_zero_left hw0
      rw [sq, GL2.mul_val, Mat2.act_mul] at this; exact this
    have hind : ∀ r : ZMod p, Mat2.act A.1 v ≠ (r * v.1, r * v.2) := fun r hr =>
      heig ⟨v, r, hvne, hr⟩
    let P := basisMat v (Mat2.act A.1 v) hvne hind
    refine ⟨P, ?_⟩
    apply gl2_eq_conj
    apply Subtype.ext
    change Mat2.mul A.1 P.1 = Mat2.mul P.1 ⟨0, -1, 1, 0⟩
    apply Mat2.ext
    · change (Mat2.act A.1 v).1 = (Mat2.act P.1 (0, 1)).1; simp [P, basisMat, Mat2.act]
    · change (Mat2.act A.1 (Mat2.act A.1 v)).1 = (Mat2.act P.1 (-1, 0)).1
      rw [hA2v]; simp [P, basisMat, Mat2.act]
    · change (Mat2.act A.1 v).2 = (Mat2.act P.1 (0, 1)).2; simp [P, basisMat, Mat2.act]
    · change (Mat2.act A.1 (Mat2.act A.1 v)).2 = (Mat2.act P.1 (-1, 0)).2
      rw [hA2v]; simp [P, basisMat, Mat2.act]

/-- Sharp elementary bound `g (4 * p ^ 2) ≤ 29` for every prime `p ≥ 5`. -/
lemma g_four_mul_prime_sq_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Erdos1160.g (4 * p ^ 2) ≤ 29 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h0 => by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0); omega
  have h4ne0 : (4 : ZMod p) ≠ 0 := fun h0 => by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 4 p).mp h0); omega
  let sim_diag := gl2_sim_diag hp h2ne0
  let R4 := {c : (ZMod p)ˣ // c ^ 4 = 1}
  have hR4_le : Nat.card R4 ≤ 4 := card_pow_eq_one_le_of_cyclic (by decide)
  have hex_embR4 : ∃ emb : R4 → Fin 4, Function.Injective emb := by
    let eqv := Finite.equivFin R4
    have hlt : Nat.card R4 ≤ 4 := hR4_le
    refine ⟨fun r => ⟨(eqv r).1, by
      have := (eqv r).2; omega⟩, ?_⟩
    intro a b h
    exact eqv.injective (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h))
  rcases hex_embR4 with ⟨embR4, hembR4⟩
  let c4_nf := gl2_c4_nf hp h4ne0
  -- Swap matrix for ordering diagonal entries
  let swapM : GL2 p := ⟨⟨0, 1, 1, 0⟩, by simp [Mat2.det]⟩
  have hswap_inv : swapM⁻¹ = swapM := inv_eq_of_mul_eq_one_right (by
    apply Subtype.ext; change Mat2.mul swapM.1 swapM.1 = Mat2.one
    apply Mat2.ext <;> simp [swapM, Mat2.mul, Mat2.one])
  have hswap_diag : ∀ (u v : ZMod p)
      (h1 : (⟨u, 0, 0, v⟩ : Mat2 (ZMod p)).det ≠ 0)
      (h2 : (⟨v, 0, 0, u⟩ : Mat2 (ZMod p)).det ≠ 0),
      swapM⁻¹ * ⟨⟨u, 0, 0, v⟩, h1⟩ * swapM = ⟨⟨v, 0, 0, u⟩, h2⟩ := by
    intro u v _ _; rw [hswap_inv]; apply Subtype.ext
    change Mat2.mul (Mat2.mul swapM.1 ⟨u, 0, 0, v⟩) swapM.1 = ⟨v, 0, 0, u⟩
    apply Mat2.ext <;> simp [swapM, Mat2.mul]
  -- Unordered pairs from Fin 4 (card 10)
  let Pair4 := {ij : Fin 4 × Fin 4 // ij.1 ≤ ij.2}
  have hPair4 : Nat.card Pair4 = 10 := by
    rw [Nat.card_eq_fintype_card]; decide
  let boolPairToFin4 : Bool × Bool → Fin 4
    | (false, false) => 0
    | (false, true) => 1
    | (true, false) => 2
    | (true, true) => 3
  have hbp_inj : Function.Injective boolPairToFin4 := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h; cases a <;> cases b <;> cases c <;> cases d <;> cases h <;> rfl
  -- Index type of card 4 + 4 + 10 + 10 + 1 = 29
  let C4 := Multiplicative (ZMod 4)
  let V4 := Multiplicative (ZMod 2 × ZMod 2)
  let Q1 := Multiplicative (ZMod (p ^ 2))
  let Q2 := Multiplicative (ZMod p × ZMod p)
  let Code := (C4 →* MulAut Q1) ⊕ (V4 →* MulAut Q1) ⊕ Pair4 ⊕ Pair4 ⊕ Unit
  have : Finite (C4 →* MulAut Q1) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : Finite (V4 →* MulAut Q1) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hCode_card : Nat.card Code ≤ 29 := by
    letI : Fintype (C4 →* MulAut Q1) := Fintype.ofFinite _
    letI : Fintype (V4 →* MulAut Q1) := Fintype.ofFinite _
    letI : Fintype Pair4 := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_unit]
    have h1 : Fintype.card (C4 →* MulAut Q1) ≤ 4 := by
      rw [← Nat.card_eq_fintype_card]
      exact card_hom_two_group_zmod_sq_le (a := 2) hp hodd
        (by rw [show C4 = Multiplicative (ZMod 4) from rfl,
          Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; decide)
    have h2 : Fintype.card (V4 →* MulAut Q1) ≤ 4 := by
      rw [← Nat.card_eq_fintype_card]
      exact card_hom_two_group_zmod_sq_le (a := 2) hp hodd
        (by rw [show V4 = Multiplicative (ZMod 2 × ZMod 2) from rfl,
          Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]; decide)
    have hp4 : Fintype.card Pair4 = 10 := by rw [← Nat.card_eq_fintype_card]; exact hPair4
    omega
  -- Map each code directly to a representative group!
  let fromPairV4 : Pair4 → (V4 →* MulAut Q2) := fun ij =>
    let dec : Fin 4 → Bool × Bool
      | ⟨0, _⟩ => (false, false)
      | ⟨1, _⟩ => (false, true)
      | ⟨2, _⟩ => (true, false)
      | ⟨3, _⟩ => (true, true)
    let (e₁, d₁) := dec ij.1.1
    let (e₂, d₂) := dec ij.1.2
    let A : GL2 p := ⟨⟨if e₁ then 1 else -1, 0, 0, if e₂ then 1 else -1⟩, by
      cases e₁ <;> cases e₂ <;> simp [Mat2.det]⟩
    let B : GL2 p := ⟨⟨if d₁ then 1 else -1, 0, 0, if d₂ then 1 else -1⟩, by
      cases d₁ <;> cases d₂ <;> simp [Mat2.det]⟩
    have hA2 : A * A = 1 := by
      apply Subtype.ext; change Mat2.mul A.1 A.1 = Mat2.one
      cases e₁ <;> cases e₂ <;> apply Mat2.ext <;> simp [A, Mat2.mul, Mat2.one]
    have hB2 : B * B = 1 := by
      apply Subtype.ext; change Mat2.mul B.1 B.1 = Mat2.one
      cases d₁ <;> cases d₂ <;> apply Mat2.ext <;> simp [B, Mat2.mul, Mat2.one]
    have hAB : A * B = B * A := by
      apply Subtype.ext; change Mat2.mul A.1 B.1 = Mat2.mul B.1 A.1
      apply Mat2.ext <;> simp only [A, B, Mat2.mul] <;> ring
    (mulAutVecEquivGL2 p).symm.toMonoidHom.comp
      { toFun := fun v => A ^ v.toAdd.1.val * B ^ v.toAdd.2.val
        map_one' := by simp
        map_mul' := fun x y => by
          rcases hx : x.toAdd with ⟨x₁, x₂⟩
          rcases hy : y.toAdd with ⟨y₁, y₂⟩
          have hxy : (x * y).toAdd = (x₁ + y₁, x₂ + y₂) := by
            rw [show (x * y).toAdd = x.toAdd + y.toAdd from toAdd_mul x y, hx, hy]; rfl
          rw [hxy]
          have hsq : ∀ (M : GL2 p), M * M = 1 → ∀ u v : ZMod 2,
              M ^ (u + v).val = M ^ u.val * M ^ v.val := by
            intro M hM u v
            fin_cases u <;> fin_cases v
            · change M ^ ((0 : ZMod 2) + 0).val = M ^ (0 : ZMod 2).val * M ^ (0 : ZMod 2).val; simp
            · change M ^ ((0 : ZMod 2) + 1).val = M ^ (0 : ZMod 2).val * M ^ (1 : ZMod 2).val; simp
            · change M ^ ((1 : ZMod 2) + 0).val = M ^ (1 : ZMod 2).val * M ^ (0 : ZMod 2).val; simp
            · change M ^ ((1 : ZMod 2) + 1).val = M ^ (1 : ZMod 2).val * M ^ (1 : ZMod 2).val
              rw [show ((1 : ZMod 2) + 1).val = 0 by decide, show (1 : ZMod 2).val = 1 by decide]
              simp [hM]
          change A ^ (x₁ + y₁).val * B ^ (x₂ + y₂).val =
            (A ^ x₁.val * B ^ x₂.val) * (A ^ y₁.val * B ^ y₂.val)
          rw [hsq A hA2, hsq B hB2]
          have hcom : A ^ y₁.val * B ^ x₂.val = B ^ x₂.val * A ^ y₁.val :=
            ((Commute.pow_right (Commute.pow_left hAB y₁.val) x₂.val)).eq
          calc
            A ^ x₁.val * A ^ y₁.val * (B ^ x₂.val * B ^ y₂.val)
              = A ^ x₁.val * (A ^ y₁.val * B ^ x₂.val) * B ^ y₂.val := by simp only [mul_assoc]
            _ = A ^ x₁.val * B ^ x₂.val * (A ^ y₁.val * B ^ y₂.val) := by
                rw [hcom]; simp only [mul_assoc] }
  let mkC4Hom : ∀ A : GL2 p, A ^ 4 = 1 → (C4 →* MulAut Q2) := fun A hA4 =>
    (mulAutVecEquivGL2 p).symm.toMonoidHom.comp
      { toFun := fun k => A ^ k.toAdd.val
        map_one' := by simp
        map_mul' := fun x y => by
          rw [toAdd_mul, ZMod.val_add]
          let s := x.toAdd.val + y.toAdd.val
          calc
            A ^ (s % 4) = (A ^ 4) ^ (s / 4) * A ^ (s % 4) := by simp [hA4]
            _ = A ^ (4 * (s / 4) + s % 4) := by rw [pow_add, pow_mul]
            _ = A ^ s := by rw [Nat.div_add_mod]
            _ = A ^ x.toAdd.val * A ^ y.toAdd.val := pow_add A _ _ }
  let Jrot : GL2 p := ⟨⟨0, -1, 1, 0⟩, by simp [Mat2.det]⟩
  have hJrot4 : Jrot ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, sq]
    apply Subtype.ext
    change Mat2.mul (Mat2.mul Jrot.1 Jrot.1) (Mat2.mul Jrot.1 Jrot.1) = Mat2.one
    apply Mat2.ext <;> simp [Jrot, Mat2.mul, Mat2.one]
  haveI : ∀ φ : C4 →* MulAut Q1, Finite (SemidirectProduct Q1 C4 φ) := finite_semidirect
  haveI : ∀ φ : V4 →* MulAut Q1, Finite (SemidirectProduct Q1 V4 φ) := finite_semidirect
  haveI : ∀ φ : V4 →* MulAut Q2, Finite (SemidirectProduct Q2 V4 φ) := finite_semidirect
  haveI : ∀ φ : C4 →* MulAut Q2, Finite (SemidirectProduct Q2 C4 φ) := finite_semidirect
  let fromPairC4 : Pair4 → (C4 →* MulAut Q2) := fun ij =>
    if h : (∃ c : R4, embR4 c = ij.1.1) ∧ (∃ d : R4, embR4 d = ij.1.2) then
      let c := h.1.choose
      let d := h.2.choose
      let A : GL2 p := ⟨⟨c.1, 0, 0, d.1⟩, by simp [Mat2.det, c.1.ne_zero, d.1.ne_zero]⟩
      have hA4 : A ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, sq]
        apply Subtype.ext
        change Mat2.mul (Mat2.mul A.1 A.1) (Mat2.mul A.1 A.1) = Mat2.one
        apply Mat2.ext <;> simp [A, Mat2.mul, Mat2.one]
        · have hc4 : (c.1 : ZMod p) ^ 4 = 1 := by simpa using congrArg Units.val c.2
          linear_combination hc4
        · have hd4 : (d.1 : ZMod p) ^ 4 = 1 := by simpa using congrArg Units.val d.2
          linear_combination hd4
      mkC4Hom A hA4
    else mkC4Hom Jrot hJrot4
  let repGrp : Code → FiniteGrp.{0}
    | Sum.inl φ => FiniteGrp.of (SemidirectProduct Q1 C4 φ)
    | Sum.inr (Sum.inl φ) => FiniteGrp.of (SemidirectProduct Q1 V4 φ)
    | Sum.inr (Sum.inr (Sum.inl ij)) => FiniteGrp.of (SemidirectProduct Q2 V4 (fromPairV4 ij))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ij))) =>
        FiniteGrp.of (SemidirectProduct Q2 C4 (fromPairC4 ij))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) =>
        FiniteGrp.of (SemidirectProduct Q2 C4 (mkC4Hom Jrot hJrot4))
  have hcov : ∀ G : FiniteGrp.{0}, Nat.card G = 4 * p ^ 2 →
      ∃ x : Code, Nonempty (G ≃* repGrp x) := by
    intro G hG
    rcases split_unique_sylow hp (by decide) (by decide) (by omega) hG
      with ⟨P, S, hPN, hPcard, hScard, hcomp⟩
    have : P.Normal := hPN
    have hS4 : Nat.card S = 2 ^ 2 := hScard
    have hScases := card_prime_sq_cases Nat.prime_two hS4
    have hPcases := card_prime_sq_cases hp hPcard
    rcases hPcases with hP | hP <;> rcases hP with ⟨eP⟩ <;>
      rcases hScases with hS | hS <;> rcases hS with ⟨eS⟩
    · let eq1 := (SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
        (SemidirectProduct.congr' eP eS)
      exact ⟨Sum.inl _, ⟨eq1⟩⟩
    · let eq1 := (SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
        (SemidirectProduct.congr' eP eS)
      exact ⟨Sum.inr (Sum.inl _), ⟨eq1⟩⟩
    · have hexφ : ∃ φ : C4 →* MulAut Q2, Nonempty (G ≃* SemidirectProduct Q2 C4 φ) :=
        ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
          (SemidirectProduct.congr' eP eS)⟩⟩
      rcases hexφ with ⟨φ, ⟨eq1⟩⟩
      let A : GL2 p := mulAutVecEquivGL2 p (φ (Multiplicative.ofAdd 1))
      have hA4 : A ^ 4 = 1 := by
        dsimp only [A]; rw [← map_pow, ← map_pow]
        have : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 4 = 1 := by
          apply Multiplicative.toAdd.injective; decide
        rw [this, map_one, map_one]
      have hφ_eq : φ = mkC4Hom A hA4 := by
        apply DFunLike.ext; intro k
        have hk : k = (Multiplicative.ofAdd (1 : ZMod 4)) ^ (Multiplicative.toAdd k).val := by
          apply Multiplicative.toAdd.injective
          have h1 : Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ZMod 4)) ^
              (Multiplicative.toAdd k).val) =
              (Multiplicative.toAdd k).val • (1 : ZMod 4) := toAdd_pow _ _
          rw [h1, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
        conv_lhs => rw [hk, map_pow]
        apply (mulAutVecEquivGL2 p).injective
        simp [mkC4Hom, A, map_pow]
      rcases c4_nf A hA4 with ⟨M, c, d, hM⟩ | ⟨M, hM⟩
      · have horder : ∃ (M' : GL2 p) (c' d' : R4), embR4 c' ≤ embR4 d' ∧
            M'⁻¹ * A * M' = ⟨⟨c'.1, 0, 0, d'.1⟩, by
              simp [Mat2.det, c'.1.ne_zero, d'.1.ne_zero]⟩ := by
          by_cases hle : embR4 c ≤ embR4 d
          · exact ⟨M, c, d, hle, hM⟩
          · refine ⟨M * swapM, d, c, le_of_not_ge hle, ?_⟩
            rw [show (M * swapM)⁻¹ * A * (M * swapM) = swapM⁻¹ * (M⁻¹ * A * M) * swapM by group, hM]
            exact hswap_diag _ _ _ _
        rcases horder with ⟨M', c', d', hle, hM'⟩
        let ij : Pair4 := ⟨(embR4 c', embR4 d'), hle⟩
        have hex : (∃ r : R4, embR4 r = ij.1.1) ∧ (∃ r : R4, embR4 r = ij.1.2) :=
          ⟨⟨c', rfl⟩, ⟨d', rfl⟩⟩
        refine ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ij))), ?_⟩
        have hc'_eq : hex.1.choose = c' := hembR4 hex.1.choose_spec
        have hd'_eq : hex.2.choose = d' := hembR4 hex.2.choose_spec
        let D : GL2 p := ⟨⟨hex.1.choose.1, 0, 0, hex.2.choose.1⟩, by
          simp [Mat2.det, hex.1.choose.1.ne_zero, hex.2.choose.1.ne_zero]⟩
        have hD_eq : M'⁻¹ * A * M' = D := by
          rw [hM']; apply Subtype.ext; apply Mat2.ext <;> simp [D, hc'_eq, hd'_eq]
        let cAut : MulAut Q2 := (mulAutVecEquivGL2 p).symm M'⁻¹
        refine ⟨eq1.trans (semidirectConjEquiv cAut fun k => ?_)⟩
        dsimp only [fromPairC4]
        rw [dif_pos hex, hφ_eq]
        apply (mulAutVecEquivGL2 p).injective
        simp only [mkC4Hom, cAut, map_mul, map_inv, MonoidHom.comp_apply,
          MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, MonoidHom.coe_mk, OneHom.coe_mk,
          inv_inv]
        change D ^ (Multiplicative.toAdd k).val = M'⁻¹ * A ^ (Multiplicative.toAdd k).val * M'
        rw [← hD_eq]
        have : (M'⁻¹ * A * M') ^ (Multiplicative.toAdd k).val =
            ((MulAut.conj M'⁻¹) A) ^ (Multiplicative.toAdd k).val := by simp [MulAut.conj_apply]
        rw [this, ← map_pow]; simp [MulAut.conj_apply]
      · refine ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩
        let cAut : MulAut Q2 := (mulAutVecEquivGL2 p).symm M⁻¹
        refine ⟨eq1.trans (semidirectConjEquiv cAut fun k => ?_)⟩
        rw [hφ_eq]
        apply (mulAutVecEquivGL2 p).injective
        simp only [mkC4Hom, Jrot, cAut, map_mul, map_inv, MonoidHom.comp_apply,
          MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, MonoidHom.coe_mk, OneHom.coe_mk,
          inv_inv]
        rw [← hM]
        have : (M⁻¹ * A * M) ^ (Multiplicative.toAdd k).val =
            ((MulAut.conj M⁻¹) A) ^ (Multiplicative.toAdd k).val := by simp [MulAut.conj_apply]
        rw [this, ← map_pow]; simp [MulAut.conj_apply]
    · have hexφ : ∃ φ : V4 →* MulAut Q2, Nonempty (G ≃* SemidirectProduct Q2 V4 φ) :=
        ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
          (SemidirectProduct.congr' eP eS)⟩⟩
      rcases hexφ with ⟨φ, ⟨eq1⟩⟩
      let A : GL2 p := mulAutVecEquivGL2 p (φ (Multiplicative.ofAdd (1, 0)))
      let B : GL2 p := mulAutVecEquivGL2 p (φ (Multiplicative.ofAdd (0, 1)))
      have hA2 : A * A = 1 := by
        dsimp only [A]; rw [← map_mul, ← map_mul]
        have : Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) *
            Multiplicative.ofAdd (1, 0) = 1 := by apply Multiplicative.toAdd.injective; decide
        rw [this, map_one, map_one]
      have hB2 : B * B = 1 := by
        dsimp only [B]; rw [← map_mul, ← map_mul]
        have : Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) *
            Multiplicative.ofAdd (0, 1) = 1 := by apply Multiplicative.toAdd.injective; decide
        rw [this, map_one, map_one]
      have hAB : A * B = B * A := by
        dsimp only [A, B]
        rw [← map_mul (mulAutVecEquivGL2 p), ← map_mul (mulAutVecEquivGL2 p),
          ← map_mul φ, ← map_mul φ]
        apply congrArg (mulAutVecEquivGL2 p); apply congrArg φ
        apply Multiplicative.toAdd.injective
        show ((1, 0) : ZMod 2 × ZMod 2) + (0, 1) = (0, 1) + (1, 0)
        decide
      rcases sim_diag A B hA2 hB2 hAB with ⟨M, e₁, d₁, e₂, d₂, hMA, hMB⟩
      have hord : ∃ (M' : GL2 p) (a₁ b₁ a₂ b₂ : Bool),
          boolPairToFin4 (a₁, b₁) ≤ boolPairToFin4 (a₂, b₂) ∧
          M'⁻¹ * A * M' = ⟨⟨if a₁ then 1 else -1, 0, 0, if a₂ then 1 else -1⟩, by
            cases a₁ <;> cases a₂ <;> simp [Mat2.det]⟩ ∧
          M'⁻¹ * B * M' = ⟨⟨if b₁ then 1 else -1, 0, 0, if b₂ then 1 else -1⟩, by
            cases b₁ <;> cases b₂ <;> simp [Mat2.det]⟩ := by
        by_cases hle : boolPairToFin4 (e₁, d₁) ≤ boolPairToFin4 (e₂, d₂)
        · exact ⟨M, e₁, d₁, e₂, d₂, hle, hMA, hMB⟩
        · refine ⟨M * swapM, e₂, d₂, e₁, d₁, le_of_not_ge hle, ?_, ?_⟩
          · rw [show (M * swapM)⁻¹ * A * (M * swapM) = swapM⁻¹ * (M⁻¹ * A * M) * swapM by group,
              hMA]
            exact hswap_diag _ _ _ _
          · rw [show (M * swapM)⁻¹ * B * (M * swapM) = swapM⁻¹ * (M⁻¹ * B * M) * swapM by group,
              hMB]
            exact hswap_diag _ _ _ _
      rcases hord with ⟨M', a₁, b₁, a₂, b₂, hle, hMA', hMB'⟩
      let ij : Pair4 := ⟨(boolPairToFin4 (a₁, b₁), boolPairToFin4 (a₂, b₂)), hle⟩
      refine ⟨Sum.inr (Sum.inr (Sum.inl ij)), ?_⟩
      let cAut : MulAut Q2 := (mulAutVecEquivGL2 p).symm M'⁻¹
      refine ⟨eq1.trans (semidirectConjEquiv cAut fun v => ?_)⟩
      apply (mulAutVecEquivGL2 p).injective
      have hv : v = (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) ^
            (Multiplicative.toAdd v).1.val *
          (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)) ^
            (Multiplicative.toAdd v).2.val := by
        apply Multiplicative.toAdd.injective
        rw [show Multiplicative.toAdd ((Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) ^
              (Multiplicative.toAdd v).1.val *
            (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)) ^
              (Multiplicative.toAdd v).2.val) =
            (Multiplicative.toAdd v).1.val • ((1, 0) : ZMod 2 × ZMod 2) +
            (Multiplicative.toAdd v).2.val • ((0, 1) : ZMod 2 × ZMod 2) by
          rw [toAdd_mul, toAdd_pow, toAdd_pow]; rfl]
        apply Prod.ext <;> simp [nsmul_eq_mul, ZMod.natCast_zmod_val]
      have hconj_pow : ∀ (X : GL2 p) (k : ℕ),
          (M'⁻¹ * X * M') ^ k = M'⁻¹ * X ^ k * M' := fun X k => by
        have : (M'⁻¹ * X * M') ^ k = ((MulAut.conj M'⁻¹) X) ^ k := by simp [MulAut.conj_apply]
        rw [this, ← map_pow]; simp [MulAut.conj_apply]
      conv_rhs => rw [hv]
      simp only [fromPairV4, ij, cAut, map_mul, map_inv, map_pow, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, MonoidHom.coe_mk, OneHom.coe_mk,
        inv_inv]
      change _ = M'⁻¹ * (A ^ (Multiplicative.toAdd v).1.val *
        B ^ (Multiplicative.toAdd v).2.val) * M'
      rw [show M'⁻¹ * (A ^ (Multiplicative.toAdd v).1.val *
            B ^ (Multiplicative.toAdd v).2.val) * M' =
            (M'⁻¹ * A ^ (Multiplicative.toAdd v).1.val * M') *
            (M'⁻¹ * B ^ (Multiplicative.toAdd v).2.val * M') by group,
        ← hconj_pow A, ← hconj_pow B, hMA', hMB']
      refine congrArg₂ (· * ·) (congrArg (· ^ _) ?_) (congrArg (· ^ _) ?_)
      · apply Subtype.ext; cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> rfl
      · apply Subtype.ext; cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> rfl
  let f : classesOfOrder (4 * p ^ 2) → Code := fun c =>
    (hcov c.property.choose c.property.choose_spec.1).choose
  have hf : Function.Injective f := by
    intro c₁ c₂ heq
    have haux : ∀ {x y : Code}, x = y →
        (c₁.property.choose ≃* repGrp x) → (c₂.property.choose ≃* repGrp y) →
        Nonempty (c₁.property.choose ≃* c₂.property.choose) := fun h e₁ e₂ => by
      cases h; exact ⟨e₁.trans e₂.symm⟩
    have hiso := haux heq
      (hcov c₁.property.choose c₁.property.choose_spec.1).choose_spec.some
      (hcov c₂.property.choose c₂.property.choose_spec.1).choose_spec.some
    rcases hiso with ⟨e⟩
    apply Subtype.ext
    rw [← c₁.property.choose_spec.2, ← c₂.property.choose_spec.2]
    exact Quotient.sound ⟨mulEquivToIso e⟩
  exact (g_le_of_inj f hf).trans hCode_card

/-- General `p`-independent bound for `a ≥ 3` and prime `p > 2 ^ a`:
`g (2 ^ a * p ^ 2) ≤ g (2 ^ a) * 2 ^ (4 * a - 2)`. -/
lemma g_two_pow_mul_prime_sq_le {a p : ℕ} (ha : 3 ≤ a) (hp : p.Prime) (hgt : 2 ^ a < p) :
    Erdos1160.g (2 ^ a * p ^ 2) ≤ Erdos1160.g (2 ^ a) * 2 ^ (4 * a - 2) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hp_ge : 9 ≤ p := by
    have : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha; norm_num at this; omega
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let repS : classesOfOrder (2 ^ a) → FiniteGrp.{0} := fun c => c.property.choose
  have hrepS_card : ∀ c, Nat.card (repS c) = 2 ^ a := fun c => c.property.choose_spec.1
  have hrepS_mk : ∀ c, Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (repS c) = c.val :=
    fun c => c.property.choose_spec.2
  let Q1 : Type := Multiplicative (ZMod (p ^ 2))
  let Q2 : Type := Multiplicative (ZMod p × ZMod p)
  have hgl : ∀ c : classesOfOrder (2 ^ a),
      ∃ (ι : Type) (_ : Finite ι) (code : (repS c →* GL2 p) → ι),
        Nat.card ι ≤ 2 ^ (2 * a) + 2 ^ (4 * a - 3) ∧
        ∀ φ₁ φ₂ : repS c →* GL2 p, code φ₁ = code φ₂ →
          ∃ g : GL2 p, ∀ s : repS c, φ₂ s = g * φ₁ s * g⁻¹ := by
    intro c
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hodd with ⟨k, hk⟩; omega
    rcases hmod with h1 | h3
    · exact gl2_conj_bound_mod1 hp h1 (by omega) (hrepS_card c)
    · rcases gl2_conj_bound_mod3 hp h3 (by omega) (hrepS_card c) with ⟨ι, hf, code, hle, hsep⟩
      refine ⟨ι, hf, code, hle.trans ?_, hsep⟩
      have hpow : 2 ^ a ≤ 2 ^ (4 * a - 3) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  let ι2 : classesOfOrder (2 ^ a) → Type := fun c => (hgl c).choose
  have hι2_fin : ∀ c, Finite (ι2 c) := fun c => (hgl c).choose_spec.choose
  let code2 : ∀ c, (repS c →* GL2 p) → ι2 c := fun c =>
    (hgl c).choose_spec.choose_spec.choose
  have hι2_card : ∀ c, Nat.card (ι2 c) ≤ 2 ^ (2 * a) + 2 ^ (4 * a - 3) := fun c =>
    (hgl c).choose_spec.choose_spec.choose_spec.1
  have hι2_sep : ∀ c (φ₁ φ₂ : repS c →* GL2 p), code2 c φ₁ = code2 c φ₂ →
      ∃ g : GL2 p, ∀ s : repS c, φ₂ s = g * φ₁ s * g⁻¹ := fun c =>
    (hgl c).choose_spec.choose_spec.choose_spec.2
  let Fib : classesOfOrder (2 ^ a) → Type := fun c => (repS c →* MulAut Q1) ⊕ ι2 c
  have : ∀ c, Finite (repS c →* MulAut Q1) := fun _ =>
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : ∀ c, Finite (Fib c) := fun c => by
    have := hι2_fin c; exact inferInstance
  have hFib_card : ∀ c, Nat.card (Fib c) ≤ 2 ^ (4 * a - 2) := fun c => by
    have := hι2_fin c
    letI : Fintype (repS c →* MulAut Q1) := Fintype.ofFinite _
    letI : Fintype (ι2 c) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    have h1 := card_hom_two_group_zmod_sq_le hp hodd (hrepS_card c)
    have h2 := hι2_card c
    have ha1 : 2 ^ a ≤ 2 ^ (4 * a - 4) := Nat.pow_le_pow_right (by decide) (by omega)
    have ha2 : 2 ^ (2 * a) ≤ 2 ^ (4 * a - 4) := Nat.pow_le_pow_right (by decide) (by omega)
    have hsum1 : 2 ^ (4 * a - 4) + 2 ^ (4 * a - 4) = 2 ^ (4 * a - 3) := by
      rw [← two_mul, ← pow_succ']; congr 1; omega
    have hsum2 : 2 ^ (4 * a - 3) + 2 ^ (4 * a - 3) = 2 ^ (4 * a - 2) := by
      rw [← two_mul, ← pow_succ']; congr 1; omega
    linarith
  have hdecomp : ∀ c : classesOfOrder (2 ^ a * p ^ 2),
      ∃ (cs : classesOfOrder (2 ^ a)),
        (∃ φ : repS cs →* MulAut Q1,
          Nonempty (c.property.choose ≃* SemidirectProduct Q1 (repS cs) φ)) ∨
        (∃ φ : repS cs →* MulAut Q2,
          Nonempty (c.property.choose ≃* SemidirectProduct Q2 (repS cs) φ)) := by
    intro c
    rcases split_unique_sylow hp (by decide) (by positivity) hgt c.property.choose_spec.1
      with ⟨P, S, hPN, hPcard, hScard, hcomp⟩
    have : P.Normal := hPN
    let cs : classesOfOrder (2 ^ a) :=
      ⟨Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of S),
        ⟨FiniteGrp.of S, show Nat.card S = 2 ^ a from hScard, rfl⟩⟩
    rcases Quotient.exact (hrepS_mk cs).symm with ⟨isoS⟩
    let eS := isoToMulEquiv isoS
    rcases card_prime_sq_cases hp hPcard with hP | hP
    · rcases hP with ⟨eP⟩
      exact ⟨cs, Or.inl ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
        (SemidirectProduct.congr' eP eS)⟩⟩⟩
    · rcases hP with ⟨eP⟩
      exact ⟨cs, Or.inr ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
        (SemidirectProduct.congr' eP eS)⟩⟩⟩
  let toFib : ∀ (c : classesOfOrder (2 ^ a * p ^ 2)), Fib (hdecomp c).choose := fun c =>
    if h1 : ∃ φ : repS (hdecomp c).choose →* MulAut Q1,
        Nonempty (c.property.choose ≃* SemidirectProduct Q1 (repS (hdecomp c).choose) φ) then
      Sum.inl h1.choose
    else
      let h2 := (hdecomp c).choose_spec.resolve_left h1
      Sum.inr (code2 (hdecomp c).choose ((mulAutVecEquivGL2 p).toMonoidHom.comp h2.choose))
  let code : classesOfOrder (2 ^ a * p ^ 2) → (cs : classesOfOrder (2 ^ a)) × Fib cs := fun c =>
    ⟨(hdecomp c).choose, toFib c⟩
  apply g_le_mul_of_sigma_inj Fib hFib_card code
  intro c₁ c₂ heq
  let Spec : (k : classesOfOrder (2 ^ a)) → FiniteGrp.{0} → Fib k → Prop := fun k G x =>
    match x with
    | Sum.inl φ => Nonempty (G ≃* SemidirectProduct Q1 (repS k) φ)
    | Sum.inr idx => ∃ φ : repS k →* MulAut Q2,
        code2 k ((mulAutVecEquivGL2 p).toMonoidHom.comp φ) = idx ∧
        Nonempty (G ≃* SemidirectProduct Q2 (repS k) φ)
  have hiso_aux : ∀ {G₁ G₂ : FiniteGrp.{0}} {k₁ k₂ : classesOfOrder (2 ^ a)}
      {x₁ : Fib k₁} {x₂ : Fib k₂},
      (⟨k₁, x₁⟩ : (cs : classesOfOrder (2 ^ a)) × Fib cs) = ⟨k₂, x₂⟩ →
      Spec k₁ G₁ x₁ → Spec k₂ G₂ x₂ → Nonempty (G₁ ≃* G₂) := by
    intro G₁ G₂ k₁ k₂ x₁ x₂ h h₁ h₂
    cases h
    cases x₁ with
    | inl φ =>
      rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩; exact ⟨e₁.trans e₂.symm⟩
    | inr idx =>
      rcases h₁ with ⟨φ₁, hc₁, ⟨e₁⟩⟩
      rcases h₂ with ⟨φ₂, hc₂, ⟨e₂⟩⟩
      rcases hι2_sep k₁ _ _ (hc₁.trans hc₂.symm) with ⟨g, hg⟩
      let cAut : MulAut Q2 := (mulAutVecEquivGL2 p).symm g
      have hconj : ∀ s : repS k₁, φ₂ s = cAut * φ₁ s * cAut⁻¹ := fun s => by
        apply (mulAutVecEquivGL2 p).injective
        simpa [cAut, map_mul, map_inv] using hg s
      exact ⟨(e₁.trans (semidirectConjEquiv cAut hconj)).trans e₂.symm⟩
  have hspec : ∀ c : classesOfOrder (2 ^ a * p ^ 2),
      Spec (hdecomp c).choose c.property.choose (toFib c) := by
    intro c
    dsimp only [toFib, Spec]
    split_ifs with h1
    · exact h1.choose_spec
    · exact ⟨((hdecomp c).choose_spec.resolve_left h1).choose, rfl,
        ((hdecomp c).choose_spec.resolve_left h1).choose_spec⟩
  have heq' : (⟨(hdecomp c₁).choose, toFib c₁⟩ : (cs : classesOfOrder (2 ^ a)) × Fib cs) =
      ⟨(hdecomp c₂).choose, toFib c₂⟩ := heq
  rcases hiso_aux heq' (hspec c₁) (hspec c₂) with ⟨e⟩
  apply Subtype.ext
  rw [← c₁.property.choose_spec.2, ← c₂.property.choose_spec.2]
  exact Quotient.sound ⟨mulEquivToIso e⟩

theorem main_proof : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H2_R1.H1 := by
  intro a p m _hm ha _ham hp hgt _hlo hhi
  have hm_ge : 3 * a + 1 ≤ m := by
    have hp2 : 2 ^ (2 * a) < p ^ 2 := by
      rw [two_mul, pow_add, sq]; exact Nat.mul_lt_mul'' hgt hgt
    have hpow : 2 ^ (3 * a) < 2 ^ m := by
      rw [show 3 * a = a + 2 * a by omega, pow_add]
      exact (Nat.mul_lt_mul_of_pos_left hp2 (by positivity)).trans hhi
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    omega
  by_cases ha2 : a = 2
  · subst ha2
    have hp5 : 5 ≤ p := by omega
    calc
      Erdos1160.g (2 ^ 2 * p ^ 2) = Erdos1160.g (4 * p ^ 2) := by norm_num
      _ ≤ 29 := g_four_mul_prime_sq_le hp hp5
      _ ≤ 2 ^ 5 := by decide
      _ ≤ Erdos1160.g (2 ^ m) :=
          two_pow_le_g_of_sharp (d := 4) (s := 3) (e := 5) (by decide) (by omega) (by decide)
  · have ha3 : 3 ≤ a := by omega
    have hup : Erdos1160.g (2 ^ a * p ^ 2) ≤ 2 ^ (a * (a - 1) * (a + 1) / 3 + (4 * a - 2)) := by
      rw [pow_add]
      exact (g_two_pow_mul_prime_sq_le ha3 hp hgt).trans
        (Nat.mul_le_mul_right _ (g_two_pow_le a))
    have hlow := Erdos1160Growth.SharpFamily.higman_lower_all m (by omega)
    have hexp : 27 * (a * (a - 1) * (a + 1) / 3 + (4 * a - 2)) + 12 * m ^ 2 ≤ 2 * m ^ 3 := by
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
      have hmono_m := hmono (3 * a + 1) m (by omega) hm_ge
      have hbase : 9 * a ^ 3 + 27 * (4 * a - 2) + 12 * (3 * a + 1) ^ 2 ≤ 2 * (3 * a + 1) ^ 3 := by
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ha3
        have hsub : 4 * (3 + t) - 2 = 4 * t + 10 := by omega
        rw [hsub]
        exact Nat.le.intro (k := 45 * t ^ 3 + 351 * t ^ 2 + 729 * t + 287) (by ring)
      omega
    have hpow27 : Erdos1160.g (2 ^ a * p ^ 2) ^ 27 * 2 ^ (12 * m ^ 2) ≤
        Erdos1160.g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := by
      calc
        Erdos1160.g (2 ^ a * p ^ 2) ^ 27 * 2 ^ (12 * m ^ 2)
          ≤ (2 ^ (a * (a - 1) * (a + 1) / 3 + (4 * a - 2))) ^ 27 * 2 ^ (12 * m ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hup 27)
        _ = 2 ^ (27 * (a * (a - 1) * (a + 1) / 3 + (4 * a - 2)) + 12 * m ^ 2) := by
            rw [← pow_mul, mul_comm _ 27, ← pow_add]
        _ ≤ 2 ^ (2 * m ^ 3) := Nat.pow_le_pow_right (by decide) hexp
        _ ≤ Erdos1160.g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := hlow
    have h27 := Nat.le_of_mul_le_mul_right hpow27 (by positivity)
    by_contra hlt
    push_neg at hlt
    exact absurd (Nat.pow_lt_pow_left hlt (by decide : 27 ≠ 0)) (not_lt.mpr h27)

end Erdos1160R1H2R1H3R2H2R1H1

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H2_R1.H1 :=
  Erdos1160R1H2R1H3R2H2R1H1.main_proof
