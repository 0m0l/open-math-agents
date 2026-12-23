import OMAReductions.R_Erdos1160_erdos_1160_R2_H4_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Proof of `Erdos1160.erdos_1160.R2.H4.R1.H3`

For every `1 ≤ a`, odd prime `p > 2 ^ a`, and `3 ≤ m` with `2 ^ (m - 1) < 2 ^ a * p < 2 ^ m`,
`Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m)`.

## Credits for reused self-contained sections
* Higman lower bound `Erdos1160Growth.SharpFamily.higman_lower_all`: adapted from merged
  `proofs/Erdos1160.erdos_1160.variants.sum.R3.H2.R2.H3.lean`.
* PC-presentation upper bound `OMA.PC.g_le`: @gertjanvdgoot, adapted from merged
  `proofs/Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H4.lean`.

## Outline of new section `Erdos1160R2H4R1H3`
1. Since `2 ^ a < p`, Sylow counting gives a unique normal Sylow `p`-subgroup `N ≅ C_p`,
   splitting `G ≃* ZMod p ⋊_φ P` for a Sylow `2`-subgroup `P` of order `2 ^ a` and
   `φ : P →* (ZMod p)ˣ`.
2. Induction on `a` using a central involution `z ∈ Z(P)` proves
   `Nat.card (P →* (ZMod p)ˣ) ≤ 2 ^ a`, hence `g (2 ^ a * p) ≤ 2 ^ a * g (2 ^ a)`.
3. Since `2 ^ (2 * a) < 2 ^ a * p < 2 ^ m`, we have `m ≥ 2 * a + 1`. Combining the PC bound
   with Higman closes all `a ≥ 4` (`9 * a ^ 3 + 45 * a + 24 * m ^ 2 ≤ 4 * m ^ 3`) and
   `a = 3, m ≥ 8` (`128 ^ 27 * 2 ^ (12 * m ^ 2) ≤ 2 ^ (2 * m ^ 3)`).
4. Remaining cases `a = 1` (`m ≥ 3`), `a = 2` (`m ≥ 5`), and `a = 3, m = 7` (`p ∈ {11, 13}`)
   follow from torsion-count lower bounds on `g (2 ^ m)` (`2, 8, 28` pairwise non-isomorphic
   products of cyclic and dihedral `2`-groups) and the 5-group classification of order `8`.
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

namespace OMA.PC

instance instNeZeroOfFactPrime (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩

/-- A central series `G = S 0 ≥ S 1 ≥ ... ≥ S n = ⊥` with `|S k| = p^(n-k)`, together with
chosen elements `a k ∈ S k \ S (k+1)` whose `p`-th power lies in `S (k+1)`. -/
structure PCData (p n : ℕ) (G : Type*) [Group G] where
  S : ℕ → Subgroup G
  a : ℕ → G
  S_zero : S 0 = ⊤
  S_anti : ∀ k, S (k + 1) ≤ S k
  card_S : ∀ k ≤ n, Nat.card (S k) = p ^ (n - k)
  a_mem : ∀ k, a k ∈ S k
  a_not_mem : ∀ k < n, a k ∉ S (k + 1)
  pow_mem : ∀ k, a k ^ p ∈ S (k + 1)
  central : ∀ k, ∀ g : G, ∀ x ∈ S k, g * x * g⁻¹ * x⁻¹ ∈ S (k + 1)

variable {p n : ℕ} {G : Type*} [Group G] {H : Type*} [Group H]

/-! ## M1: existence -/

/-- Every group of order `p^n` carries pc data. -/
theorem exists_pcData [Fact p.Prime] [Finite G] (hG : Nat.card G = p ^ n) :
    Nonempty (PCData p n G) := by
  have hp : p.Prime := Fact.out
  induction n generalizing G with
  | zero =>
    exact ⟨{
      S := fun _ => ⊤
      a := fun _ => 1
      S_zero := rfl
      S_anti := fun _ => le_rfl
      card_S := fun k hk => by simp [hG]
      a_mem := fun _ => Subgroup.mem_top _
      a_not_mem := fun k hk => absurd hk (by omega)
      pow_mem := fun _ => Subgroup.mem_top _
      central := fun _ _ _ _ => Subgroup.mem_top _ }⟩
  | succ n ih =>
    -- a central element of order p
    obtain ⟨k, hk0, hk⟩ := IsPGroup.card_center_eq_prime_pow hG (Nat.succ_pos n)
    have hdvd : p ∣ Nat.card (Subgroup.center G) := by
      rw [hk]; exact dvd_pow_self p hk0.ne'
    obtain ⟨⟨z, hzc⟩, hz⟩ := exists_prime_orderOf_dvd_card' p hdvd
    rw [Subgroup.orderOf_mk] at hz
    set Z : Subgroup G := Subgroup.zpowers z with hZdef
    have hZc : Z ≤ Subgroup.center G := (Subgroup.zpowers_le).2 hzc
    have : Z.Normal := ⟨fun x hx g => by
      rw [Subgroup.mem_center_iff.1 (hZc hx) g, mul_inv_cancel_right]; exact hx⟩
    have hZcard : Nat.card Z = p := by rw [hZdef, Nat.card_zpowers, hz]
    have hQ : Nat.card (G ⧸ Z) = p ^ n := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [hG, hZcard, pow_succ] at h
      exact (Nat.eq_of_mul_eq_mul_right hp.pos h).symm
    obtain ⟨dQ⟩ := ih hQ
    have hz1 : z ≠ 1 := by
      intro h; rw [h, orderOf_one] at hz; exact hp.one_lt.ne hz
    have hzZ : z ∈ Z := Subgroup.mem_zpowers z
    have hmk : ∀ x : G, (QuotientGroup.mk' Z x) = (x : G ⧸ Z) := fun _ => rfl
    have cardC : ∀ H : Subgroup (G ⧸ Z),
        Nat.card (H.comap (QuotientGroup.mk' Z)) = p * Nat.card H := by
      intro H
      rw [← hZcard]
      exact QuotientGroup.card_preimage_mk Z (H : Set (G ⧸ Z))
    have hSn : dQ.S n = ⊥ := by
      rw [← Subgroup.card_eq_one, dQ.card_S n le_rfl, Nat.sub_self, pow_zero]
    classical
    refine ⟨{
      S := fun k => if k ≤ n then (dQ.S k).comap (QuotientGroup.mk' Z) else ⊥
      a := fun k => if k < n then (dQ.a k).out else if k = n then z else 1
      S_zero := ?_, S_anti := ?_, card_S := ?_, a_mem := ?_, a_not_mem := ?_,
      pow_mem := ?_, central := ?_ }⟩
    · simp [dQ.S_zero]
    · intro k
      by_cases h1 : k + 1 ≤ n
      · simp only [h1, if_true, show k ≤ n by omega]
        exact Subgroup.comap_mono (dQ.S_anti k)
      · simp only [h1, if_false]; exact bot_le
    · intro k hk
      by_cases h1 : k ≤ n
      · simp only [h1, if_true]
        rw [cardC, dQ.card_S k h1, ← pow_succ']
        congr 1; omega
      · simp only [h1, if_false, Subgroup.card_bot]
        rw [show n + 1 - k = 0 by omega, pow_zero]
    · intro k
      by_cases h1 : k < n
      · simp only [h1, if_true, show k ≤ n by omega, Subgroup.mem_comap, hmk,
          QuotientGroup.out_eq']
        exact dQ.a_mem k
      · by_cases h2 : k = n
        · subst h2
          simp only [lt_irrefl, if_false, if_true, le_rfl, Subgroup.mem_comap, hSn]
          exact (QuotientGroup.eq_one_iff z).2 hzZ
        · simp only [h1, h2, if_false, show ¬ k ≤ n by omega]
          exact Subgroup.one_mem _
    · intro k hk
      by_cases h1 : k < n
      · simp only [h1, if_true, show k + 1 ≤ n by omega, Subgroup.mem_comap, hmk,
          QuotientGroup.out_eq']
        exact dQ.a_not_mem k h1
      · have h2 : k = n := by omega
        subst h2
        simp only [lt_irrefl, if_false, if_true, show ¬ k + 1 ≤ k by omega,
          Subgroup.mem_bot]
        exact hz1
    · intro k
      by_cases h1 : k < n
      · simp only [h1, if_true, show k + 1 ≤ n by omega, Subgroup.mem_comap, hmk]
        rw [QuotientGroup.mk_pow, QuotientGroup.out_eq']
        exact dQ.pow_mem k
      · by_cases h2 : k = n
        · subst h2
          simp only [lt_irrefl, if_false, if_true, show ¬ k + 1 ≤ k by omega,
            Subgroup.mem_bot]
          rw [← hz]; exact pow_orderOf_eq_one z
        · simp only [h1, h2, if_false, show ¬ k + 1 ≤ n by omega, one_pow]
          exact Subgroup.one_mem _
    · intro k g x hx
      by_cases h1 : k + 1 ≤ n
      · simp only [h1, if_true, show k ≤ n by omega, Subgroup.mem_comap] at hx ⊢
        simpa only [map_mul, map_inv] using dQ.central k _ _ hx
      · simp only [h1, if_false, Subgroup.mem_bot]
        have hxZ : x ∈ Z := by
          by_cases h2 : k ≤ n
          · have h3 : k = n := by omega
            subst h3
            simp only [h2, if_true, Subgroup.mem_comap, hSn, Subgroup.mem_bot, hmk] at hx
            exact (QuotientGroup.eq_one_iff x).1 hx
          · simp only [h2, if_false, Subgroup.mem_bot] at hx
            rw [hx]; exact Subgroup.one_mem _
        have hxc : x ∈ Subgroup.center G := hZc hxZ
        rw [Subgroup.mem_center_iff.1 hxc g]
        group

/-! ## M2: normal forms -/

/-- The normal-form product `a 0 ^ e 0 * a 1 ^ e 1 * ... * a (n-1) ^ e (n-1)`. -/
def nf (d : PCData p n G) (e : Fin n → Fin p) : G :=
  (List.ofFn fun i : Fin n => d.a i ^ (e i : ℕ)).prod

lemma S_le (d : PCData p n G) {i j : ℕ} (h : i ≤ j) : d.S j ≤ d.S i :=
  antitone_nat_of_succ_le d.S_anti h

lemma nf_mem_of_zero [Fact p.Prime] (d : PCData p n G) {k : ℕ} (e : Fin n → Fin p)
    (he : ∀ i : Fin n, i.val < k → e i = 0) : nf d e ∈ d.S k := by
  unfold nf
  apply Subgroup.list_prod_mem
  intro x hx
  rw [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  by_cases hi : i.val < k
  · simp [he i hi]
  · exact Subgroup.pow_mem _ (S_le d (not_lt.mp hi) (d.a_mem i)) _

lemma dvd_of_pow_mem [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) {m : ℕ}
    (hm : d.a k ^ m ∈ d.S (k + 1)) : p ∣ m := by
  have hp : p.Prime := Fact.out
  by_contra h
  have hc : Nat.Coprime m p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
  apply d.a_not_mem k hk
  have hg := Nat.gcd_eq_gcd_ab m p
  rw [hc.gcd_eq_one, Nat.cast_one] at hg
  have : d.a k = (d.a k ^ m) ^ (Nat.gcdA m p) * (d.a k ^ p) ^ (Nat.gcdB m p) := by
    rw [← zpow_natCast, ← zpow_natCast (d.a k) p, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hg,
      zpow_one]
  rw [this]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hm _) (Subgroup.zpow_mem _ (d.pow_mem k) _)

lemma pow_mul_inj_aux [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) {e₁ e₂ : ℕ}
    (h12 : e₁ ≤ e₂) (h2 : e₂ < p) {y₁ y₂ : G} (hy₁ : y₁ ∈ d.S (k + 1)) (hy₂ : y₂ ∈ d.S (k + 1))
    (h : d.a k ^ e₁ * y₁ = d.a k ^ e₂ * y₂) : e₁ = e₂ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h12
  rw [pow_add, mul_assoc, mul_right_inj] at h
  have hmem : d.a k ^ c ∈ d.S (k + 1) := by
    have : d.a k ^ c = y₁ * y₂⁻¹ := by rw [h]; group
    rw [this]; exact Subgroup.mul_mem _ hy₁ (Subgroup.inv_mem _ hy₂)
  have := dvd_of_pow_mem d hk hmem
  have hc : c = 0 := Nat.eq_zero_of_dvd_of_lt this (by omega)
  omega

lemma pow_mul_inj [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) {e₁ e₂ : ℕ}
    (h1 : e₁ < p) (h2 : e₂ < p) {y₁ y₂ : G} (hy₁ : y₁ ∈ d.S (k + 1)) (hy₂ : y₂ ∈ d.S (k + 1))
    (h : d.a k ^ e₁ * y₁ = d.a k ^ e₂ * y₂) : e₁ = e₂ := by
  rcases le_total e₁ e₂ with h12 | h12
  · exact pow_mul_inj_aux d hk h12 h2 hy₁ hy₂ h
  · exact (pow_mul_inj_aux d hk h12 h1 hy₂ hy₁ h.symm).symm

lemma update_zero_below [Fact p.Prime] {k : ℕ} (hk : k < n) (f : Fin n → Fin p)
    (hf : ∀ i : Fin n, i.val < k → f i = 0) :
    ∀ i : Fin n, i.val < k + 1 → Function.update f ⟨k, hk⟩ 0 i = 0 := by
  intro i hi
  by_cases hik : i = ⟨k, hk⟩
  · subst hik; simp
  · rw [Function.update_of_ne hik]
    exact hf i (by
      have : i.val ≠ k := fun h' => hik (Fin.ext h')
      omega)

lemma nf_split' [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) (e : Fin n → Fin p)
    (he : ∀ i : Fin n, i.val < k → e i = 0) :
    nf d e = d.a k ^ (e ⟨k, hk⟩ : ℕ) * nf d (Function.update e ⟨k, hk⟩ 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + (m + 1) := ⟨n - k - 1, by omega⟩
  have hnat : (Fin.natAdd k (0 : Fin (m + 1))) = ⟨k, hk⟩ := Fin.ext (by simp)
  have h1 : ∀ f : Fin (k + (m + 1)) → Fin p, (∀ i : Fin (k + (m + 1)), i.val < k → f i = 0) →
      (List.ofFn fun i : Fin k =>
        d.a ↑(i.castLE (Nat.le_add_right k (m + 1))) ^
          (f (i.castLE (Nat.le_add_right k (m + 1))) : ℕ)).prod = 1 := by
    intro f hf
    apply List.prod_eq_one
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    simp [hf (i.castLE (Nat.le_add_right k (m + 1))) i.isLt]
  unfold nf
  rw [List.ofFn_add (n := k) (m := m + 1), List.ofFn_add (n := k) (m := m + 1), List.prod_append, List.prod_append, h1 e he,
    h1 _ (fun i hi => update_zero_below hk e he i (by omega)), one_mul, one_mul,
    List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, hnat]
  simp only [Function.update_self, Fin.val_zero, pow_zero, one_mul]
  congr 2
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [Function.update_of_ne]
  intro h
  have := congrArg Fin.val h
  simp at this

lemma nf_injective_aux [Fact p.Prime] (d : PCData p n G) :
    ∀ j k : ℕ, j + k = n → ∀ e e' : Fin n → Fin p, (∀ i : Fin n, i.val < k → e i = 0) →
      (∀ i : Fin n, i.val < k → e' i = 0) → nf d e = nf d e' → e = e' := by
  intro j
  induction j with
  | zero =>
    intro k hk e e' he he' _
    funext i
    rw [he i (by omega), he' i (by omega)]
  | succ j ih =>
    intro k hjk e e' he he' h
    have hk : k < n := by omega
    rw [nf_split' d hk e he, nf_split' d hk e' he'] at h
    have hu := fun f hf => update_zero_below (p := p) hk f hf
    have hek := pow_mul_inj d hk (e ⟨k, hk⟩).isLt (e' ⟨k, hk⟩).isLt
      (nf_mem_of_zero d _ (hu e he)) (nf_mem_of_zero d _ (hu e' he')) h
    rw [hek, mul_right_inj] at h
    have hupd := ih (k + 1) (by omega) _ _ (hu e he) (hu e' he') h
    funext i
    by_cases hik : i = ⟨k, hk⟩
    · subst hik; exact Fin.ext hek
    · have := congrFun hupd i
      rwa [Function.update_of_ne hik, Function.update_of_ne hik] at this

theorem nf_bijective [Fact p.Prime] [Finite G] (d : PCData p n G) :
    Function.Bijective (nf d) := by
  refine Function.Injective.bijective_of_nat_card_le
    (fun e e' h => nf_injective_aux d n 0 (by omega) e e' (by simp) (by simp) h) ?_
  have := d.card_S 0 (Nat.zero_le _)
  rw [d.S_zero, Subgroup.card_top] at this
  rw [this]
  simp

theorem mem_S_iff [Fact p.Prime] [Finite G] (d : PCData p n G) {k : ℕ} (hk : k ≤ n)
    (e : Fin n → Fin p) : nf d e ∈ d.S k ↔ ∀ i : Fin n, i.val < k → e i = 0 := by
  constructor
  · intro h
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      have hk' : k < n := by omega
      have hz := ih (by omega) (S_le d (Nat.le_succ k) h)
      have hsplit := nf_split' d hk' e hz
      have hy := nf_mem_of_zero d _ (update_zero_below hk' e hz)
      have hmem : d.a k ^ (e ⟨k, hk'⟩ : ℕ) ∈ d.S (k + 1) := by
        have : d.a k ^ (e ⟨k, hk'⟩ : ℕ) =
            nf d e * (nf d (Function.update e ⟨k, hk'⟩ 0))⁻¹ := by
          rw [hsplit]; group
        rw [this]; exact Subgroup.mul_mem _ h (Subgroup.inv_mem _ hy)
      have hek : e ⟨k, hk'⟩ = 0 :=
        Fin.ext (Nat.eq_zero_of_dvd_of_lt (dvd_of_pow_mem d hk' hmem) (e _).isLt)
      intro i hi
      by_cases hik : i.val < k
      · exact hz i hik
      · have : i = ⟨k, hk'⟩ := Fin.ext (by simp; omega)
        rw [this, hek]
  · exact nf_mem_of_zero d e

theorem nf_split [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) (e : Fin n → Fin p)
    (he : ∀ i : Fin n, i.val < k → e i = 0) :
    nf d e = d.a k ^ (e ⟨k, hk⟩ : ℕ) * nf d (Function.update e ⟨k, hk⟩ 0) :=
  nf_split' d hk e he


/-- Coordinates: the inverse of `nf`. -/
noncomputable def coord [Fact p.Prime] [Finite G] (d : PCData p n G) : G → (Fin n → Fin p) :=
  (Equiv.ofBijective _ (nf_bijective d)).symm

/-! ## The code of pc data -/

/-- The code space: power codes and commutator codes, as coordinate vectors. -/
abbrev Code (p n : ℕ) := (Fin n → Fin n → Fin p) × (Fin n → Fin n → Fin n → Fin p)

/-- The code: coordinates of `a i ^ p`, and for `i < j` of `(a j)⁻¹ * ((a i)⁻¹ * a j * a i)`. -/
noncomputable def code [Fact p.Prime] [Finite G] (d : PCData p n G) : Code p n :=
  (fun i => coord d (d.a i ^ p),
   fun i j => if i < j then coord d ((d.a j)⁻¹ * ((d.a i)⁻¹ * d.a j * d.a i)) else 0)

/-- The codes that can occur. -/
def T (p n : ℕ) [Fact p.Prime] : Set (Code p n) :=
  {c | (∀ i t : Fin n, t.val ≤ i.val → c.1 i t = 0) ∧
       (∀ i j t : Fin n, (¬ i < j ∨ t.val ≤ j.val) → c.2 i j t = 0)}

/-! ## M3: rigidity -/


section RigidHelpers

theorem nf_coord [Fact p.Prime] [Finite G] (d : PCData p n G) (g : G) : nf d (coord d g) = g :=
  Equiv.ofBijective_apply_symm_apply _ (nf_bijective d) g

theorem coord_nf [Fact p.Prime] [Finite G] (d : PCData p n G) (e : Fin n → Fin p) :
    coord d (nf d e) = e :=
  Equiv.ofBijective_symm_apply_apply _ (nf_bijective d) e

theorem nf_zero [Fact p.Prime] (d : PCData p n G) : nf d 0 = 1 := by
  simp [nf]

theorem coord_one [Fact p.Prime] [Finite G] (d : PCData p n G) : coord d 1 = 0 := by
  rw [← nf_zero d, coord_nf]

theorem mem_S_coord [Fact p.Prime] [Finite G] (d : PCData p n G) {k : ℕ} (hk : k ≤ n) (x : G) :
    x ∈ d.S k ↔ ∀ i : Fin n, i.val < k → coord d x i = 0 := by
  conv_lhs => rw [← nf_coord d x]
  exact mem_S_iff d hk _

theorem eq_one_of_mem_S_n [Fact p.Prime] [Finite G] (d : PCData p n G) {x : G}
    (hx : x ∈ d.S n) : x = 1 := by
  have h := (mem_S_coord d le_rfl x).1 hx
  have : coord d x = 0 := funext fun i => h i i.isLt
  rw [← nf_coord d x, this, nf_zero]

theorem upd_zero_vanish {k : ℕ} (hk : k < n) (c : Fin n → Fin p) [NeZero p]
    (hc : ∀ i : Fin n, i.val < k → c i = 0) :
    ∀ i : Fin n, i.val ≤ k → Function.update c ⟨k, hk⟩ 0 i = 0 := by
  intro i hi
  by_cases h : i = ⟨k, hk⟩
  · subst h; simp
  · rw [Function.update_of_ne h]
    exact hc i (by have : i.val ≠ k := fun h' => h (Fin.ext h'); omega)

theorem nf_update [Fact p.Prime] (d : PCData p n G) {k : ℕ} (hk : k < n) (c : Fin n → Fin p)
    (hc : ∀ i : Fin n, i.val ≤ k → c i = 0) (v : ℕ) (hv : v < p) :
    nf d (Function.update c ⟨k, hk⟩ ⟨v, hv⟩) = d.a k ^ v * nf d c := by
  rw [nf_split d hk _ (fun i hi => ?_)]
  · rw [Function.update_self, Function.update_idem,
      Function.update_eq_self_iff.mpr (hc _ le_rfl).symm]
  · have hne : i ≠ ⟨k, hk⟩ := ne_of_lt (show i < ⟨k, hk⟩ from hi)
    rw [Function.update_of_ne hne]
    exact hc i hi.le

theorem decomp [Fact p.Prime] [Finite G] (d : PCData p n G) {k : ℕ} (hk : k < n) (x : G)
    (hx : x ∈ d.S k) : ∃ v < p, ∃ y ∈ d.S (k + 1), x = d.a k ^ v * y := by
  have hc : ∀ i : Fin n, i.val < k → coord d x i = 0 := (mem_S_coord d hk.le x).1 hx
  have hz := upd_zero_vanish hk (coord d x) hc
  refine ⟨(coord d x ⟨k, hk⟩).val, (coord d x ⟨k, hk⟩).isLt,
    nf d (Function.update (coord d x) ⟨k, hk⟩ 0), ?_, ?_⟩
  · rw [mem_S_iff d hk]
    intro i hi
    exact hz i (by omega)
  · rw [← nf_update d hk _ hz _ (coord d x ⟨k, hk⟩).isLt, Function.update_idem]
    simp [nf_coord]


theorem conj_mem' (d : PCData p n G) (m : ℕ) {x : G} (hx : x ∈ d.S m) (g : G) :
    g⁻¹ * x * g ∈ d.S m := by
  have := (d.S m).mul_mem (d.S_anti m (d.central m g⁻¹ x hx)) hx
  simpa [mul_assoc] using this

theorem conj_pow' (a c : G) (v : ℕ) : (a⁻¹ * c * a) ^ v = a⁻¹ * c ^ v * a := by
  induction v with
  | zero => simp
  | succ v ih => rw [pow_succ, ih, pow_succ]; group

theorem down_ind {P : ℕ → Prop} (k N : ℕ) (hN : P N)
    (hstep : ∀ m, k ≤ m → m < N → P (m + 1) → P m) : ∀ m, k ≤ m → m ≤ N → P m := by
  suffices ∀ d m, N - m = d → k ≤ m → m ≤ N → P m from fun m h1 h2 => this _ m rfl h1 h2
  intro d
  induction d with
  | zero =>
    intro m hd _ hm
    obtain rfl : m = N := by omega
    exact hN
  | succ d ih =>
    intro m hd hkm hm
    exact hstep m hkm (by omega) (ih (m + 1) (by omega) (by omega) (by omega))

/-- The candidate isomorphism. -/
noncomputable def phi [Fact p.Prime] [Finite G] [Finite H] (dG : PCData p n G)
    (dH : PCData p n H) : G → H :=
  fun x => nf dH (coord dG x)

variable [Fact p.Prime] [Finite G] [Finite H] (dG : PCData p n G) (dH : PCData p n H)

theorem phi_one : phi dG dH 1 = 1 := by
  simp only [phi, coord_one, nf_zero]

theorem phi_step {k : ℕ} (hk : k < n) {e : ℕ} (he : e < p) {y : G} (hy : y ∈ dG.S (k + 1)) :
    phi dG dH (dG.a k ^ e * y) = dH.a k ^ e * phi dG dH y := by
  have hc : ∀ i : Fin n, i.val ≤ k → coord dG y i = 0 := fun i hi =>
    (mem_S_coord dG (Nat.succ_le_of_lt hk) y).1 hy i (by omega)
  have h1 := nf_update dG hk (coord dG y) hc e he
  have h2 := nf_update dH hk (coord dG y) hc e he
  rw [nf_coord] at h1
  unfold phi
  rw [← h1, coord_nf, h2]

theorem phi_code_pow (h : code dG = code dH) {k : ℕ} (hk : k < n) :
    phi dG dH (dG.a k ^ p) = dH.a k ^ p := by
  have hc := congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  dsimp only [code] at hc
  exact (congrArg (nf dH) hc).trans (nf_coord dH _)

theorem phi_conj_gen (h : code dG = code dH) {k j : ℕ} (hkj : k < j) (hj : j < n) :
    phi dG dH ((dG.a k)⁻¹ * dG.a j * dG.a k) = (dH.a k)⁻¹ * dH.a j * dH.a k := by
  have hk : k < n := by omega
  have hc := congrFun (congrFun (congrArg Prod.snd h) ⟨k, hk⟩) ⟨j, hj⟩
  dsimp only [code] at hc
  rw [if_pos (show (⟨k, hk⟩ : Fin n) < ⟨j, hj⟩ from hkj),
    if_pos (show (⟨k, hk⟩ : Fin n) < ⟨j, hj⟩ from hkj)] at hc
  have ht : (dG.a j)⁻¹ * ((dG.a k)⁻¹ * dG.a j * dG.a k) ∈ dG.S (j + 1) := by
    have := dG.central j (dG.a k)⁻¹ (dG.a j)⁻¹ (inv_mem (dG.a_mem j))
    rw [← inv_mem_iff]
    convert this using 1
    group
  have h1 : (dG.a k)⁻¹ * dG.a j * dG.a k =
      dG.a j ^ 1 * ((dG.a j)⁻¹ * ((dG.a k)⁻¹ * dG.a j * dG.a k)) := by
    rw [pow_one, mul_inv_cancel_left]
  have h2 : phi dG dH ((dG.a j)⁻¹ * ((dG.a k)⁻¹ * dG.a j * dG.a k)) =
      (dH.a j)⁻¹ * ((dH.a k)⁻¹ * dH.a j * dH.a k) :=
    (congrArg (nf dH) hc).trans (nf_coord dH _)
  rw [h1, phi_step dG dH hj (Fact.out : p.Prime).one_lt ht, h2, pow_one, mul_inv_cancel_left]

theorem hom_base : ∀ x ∈ dG.S n, ∀ x' ∈ dG.S n,
    phi dG dH (x * x') = phi dG dH x * phi dG dH x' := by
  intro x hx x' hx'
  rw [eq_one_of_mem_S_n dG hx, eq_one_of_mem_S_n dG hx', mul_one, phi_one, mul_one]

theorem hom_step (h : code dG = code dH) {k : ℕ} (hk : k < n)
    (ih : ∀ x ∈ dG.S (k + 1), ∀ x' ∈ dG.S (k + 1),
      phi dG dH (x * x') = phi dG dH x * phi dG dH x') :
    ∀ x ∈ dG.S k, ∀ x' ∈ dG.S k, phi dG dH (x * x') = phi dG dH x * phi dG dH x' := by
  have hpow : ∀ w ∈ dG.S (k + 1), ∀ e : ℕ, phi dG dH (w ^ e) = phi dG dH w ^ e := by
    intro w hw e
    induction e with
    | zero => simp [phi_one]
    | succ e ihe => rw [pow_succ, ih _ (pow_mem hw e) _ hw, ihe, pow_succ]
  have hsig : ∀ m, k + 1 ≤ m → m ≤ n → ∀ z ∈ dG.S m,
      phi dG dH ((dG.a k)⁻¹ * z * dG.a k) = (dH.a k)⁻¹ * phi dG dH z * dH.a k := by
    refine down_ind (P := fun m => ∀ z ∈ dG.S m,
      phi dG dH ((dG.a k)⁻¹ * z * dG.a k) = (dH.a k)⁻¹ * phi dG dH z * dH.a k) (k + 1) n ?_ ?_
    · intro z hz
      rw [eq_one_of_mem_S_n dG hz]
      simp [phi_one]
    · intro m hkm hmn ihm z hz
      obtain ⟨v, hv, y, hy, rfl⟩ := decomp dG hmn z hz
      have e1 : (dG.a k)⁻¹ * (dG.a m ^ v * y) * dG.a k =
          ((dG.a k)⁻¹ * dG.a m * dG.a k) ^ v * ((dG.a k)⁻¹ * y * dG.a k) := by
        rw [conj_pow']; group
      have hyk : y ∈ dG.S (k + 1) := S_le dG (by omega) hy
      have hamk : dG.a m ∈ dG.S (k + 1) := S_le dG hkm (dG.a_mem m)
      rw [e1, ih _ (pow_mem (conj_mem' dG _ hamk _) v) _ (conj_mem' dG _ hyk _),
        hpow _ (conj_mem' dG _ hamk _), phi_conj_gen dG dH h (by omega) hmn, ihm y hy,
        phi_step dG dH hmn hv hy, conj_pow']
      group
  have hsig1 := hsig (k + 1) le_rfl hk
  have hsigp : ∀ e : ℕ, ∀ z ∈ dG.S (k + 1),
      phi dG dH ((dG.a k ^ e)⁻¹ * z * dG.a k ^ e) = (dH.a k ^ e)⁻¹ * phi dG dH z * dH.a k ^ e := by
    intro e
    induction e with
    | zero => intro z hz; simp
    | succ e ihe =>
      intro z hz
      have : (dG.a k ^ (e + 1))⁻¹ * z * dG.a k ^ (e + 1) =
          (dG.a k)⁻¹ * ((dG.a k ^ e)⁻¹ * z * dG.a k ^ e) * dG.a k := by
        rw [pow_succ]; group
      rw [this, hsig1 _ (conj_mem' dG _ hz _), ihe z hz, pow_succ]
      group
  intro x hx x' hx'
  obtain ⟨v, hv, y, hy, rfl⟩ := decomp dG hk x hx
  obtain ⟨v', hv', y', hy', rfl⟩ := decomp dG hk x' hx'
  have hw : (dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y' ∈ dG.S (k + 1) :=
    mul_mem (conj_mem' dG _ hy _) hy'
  have hphiw : phi dG dH ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y') =
      (dH.a k ^ v')⁻¹ * phi dG dH y * dH.a k ^ v' * phi dG dH y' := by
    rw [ih _ (conj_mem' dG _ hy _) _ hy', hsigp v' y hy]
  have e1 : dG.a k ^ v * y * (dG.a k ^ v' * y') =
      dG.a k ^ (v + v') * ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y') := by
    rw [pow_add]; group
  have key : phi dG dH (dG.a k ^ (v + v') * ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y')) =
      dH.a k ^ (v + v') * phi dG dH ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y') := by
    by_cases hlt : v + v' < p
    · exact phi_step dG dH hk hlt hw
    · have e2 : dG.a k ^ (v + v') * ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y') =
          dG.a k ^ (v + v' - p) * (dG.a k ^ p * ((dG.a k ^ v')⁻¹ * y * dG.a k ^ v' * y')) := by
        rw [← mul_assoc (dG.a k ^ (v + v' - p)), ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [e2, phi_step dG dH hk (by omega) (mul_mem (dG.pow_mem k) hw),
        ih _ (dG.pow_mem k) _ hw, phi_code_pow dG dH h hk, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (by omega)]
  rw [e1, key, hphiw, phi_step dG dH hk hv hy, phi_step dG dH hk hv' hy', pow_add]
  group

end RigidHelpers

/-- Pc data with equal codes come from isomorphic groups. -/
theorem rigid [Fact p.Prime] [Finite G] [Finite H] (dG : PCData p n G) (dH : PCData p n H)
    (h : code dG = code dH) : Nonempty (G ≃* H) := by
  have h0 := down_ind (P := fun k => ∀ x ∈ dG.S k, ∀ x' ∈ dG.S k,
      phi dG dH (x * x') = phi dG dH x * phi dG dH x') 0 n (hom_base dG dH)
    (fun _ _ hm ih => hom_step dG dH h hm ih) 0 le_rfl (Nat.zero_le n)
  have hmul : ∀ x y : G, phi dG dH (x * y) = phi dG dH x * phi dG dH y := fun x y =>
    h0 x (by rw [dG.S_zero]; exact Subgroup.mem_top x) y (by rw [dG.S_zero]; exact Subgroup.mem_top y)
  have hbij : Function.Bijective (phi dG dH) :=
    (nf_bijective dH).comp (Equiv.ofBijective _ (nf_bijective dG)).symm.bijective
  exact ⟨MulEquiv.ofBijective (⟨phi dG dH, hmul⟩ : G →ₙ* H) hbij⟩


/-! ## M4: counting -/

theorem choose_arith (n : ℕ) : 6 * (n.choose 2 + n.choose 3) + n = n ^ 3 := by
  have h2 : ∀ m : ℕ, 2 * m.choose 2 + m = m ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      nlinarith
  induction n with
  | zero => simp
  | succ m ih =>
    have := h2 m
    rw [Nat.choose_succ_succ m 2, Nat.choose_succ_succ m 1, Nat.choose_one_right]
    nlinarith

theorem code_mem_T [Fact p.Prime] [Finite G] (d : PCData p n G) : code d ∈ T p n := by
  have hnorm : ∀ k (g x : G), x ∈ d.S k → g * x * g⁻¹ ∈ d.S k := by
    intro k g x hx
    have h1 := d.central k g x hx
    have h2 := d.S_anti k h1
    have := (d.S k).mul_mem h2 hx
    simpa [mul_assoc] using this
  have hco : ∀ (x : G) (k : ℕ), k + 1 ≤ n → x ∈ d.S (k + 1) →
      ∀ t : Fin n, t.val ≤ k → coord d x t = 0 := by
    intro x k hk hx t ht
    have h := (mem_S_iff d hk (coord d x)).1 (by
      have : nf d (coord d x) = x := (Equiv.ofBijective _ (nf_bijective d)).apply_symm_apply x
      rw [this]; exact hx)
    exact h t (by omega)
  refine ⟨?_, ?_⟩
  · intro i t ht
    exact hco _ i (by omega) (d.pow_mem i) t (by omega)
  · intro i j t h
    show (if i < j then coord d ((d.a j)⁻¹ * ((d.a i)⁻¹ * d.a j * d.a i)) else 0) t = 0
    by_cases hij : i < j
    · rw [if_pos hij]
      have ht : t.val ≤ j.val := by
        rcases h with h | h
        · exact absurd hij h
        · exact h
      apply hco _ j (by omega) _ t ht
      have hz := d.central j (d.a i)⁻¹ (d.a j) (d.a_mem j)
      have hy := hnorm (j + 1) (d.a j)⁻¹ _ hz
      have : (d.a j)⁻¹ * ((d.a i)⁻¹ * d.a j * (d.a i)⁻¹⁻¹ * (d.a j)⁻¹) * (d.a j)⁻¹⁻¹
          = (d.a j)⁻¹ * ((d.a i)⁻¹ * d.a j * d.a i) := by group
      rw [this] at hy
      exact hy
    · rw [if_neg hij]; rfl

theorem sum_range_choose_two (m : ℕ) : ∑ i ∈ Finset.range m, i = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ m 1, Nat.choose_one_right]; ring

theorem sum_range_choose_three (m : ℕ) : ∑ i ∈ Finset.range m, i.choose 2 = m.choose 3 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ m 2]; ring

theorem card_lt_fin (m : ℕ) (j : Fin m) : ∑ i : Fin m, (if i < j then 1 else 0 : ℕ) = j.val := by
  rw [Finset.sum_boole]
  have : (Finset.univ.filter (fun i : Fin m => i < j)) = Finset.Iio j := by
    ext x; simp
  simp [this]

theorem card_pairs (m : ℕ) :
    Fintype.card {x : Fin m × Fin m // x.1 < x.2} = m.choose 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
  simp only [card_lt_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) m, sum_range_choose_two]

theorem card_triples (m : ℕ) :
    Fintype.card {x : Fin m × Fin m × Fin m // x.1 < x.2.1 ∧ x.2.1 < x.2.2} = m.choose 3 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have key : ∀ t : Fin m, ∑ i : Fin m, ∑ j : Fin m,
      (if i < j ∧ j < t then 1 else 0 : ℕ) = t.val.choose 2 := by
    intro t
    rw [Finset.sum_comm]
    have : ∀ j : Fin m, ∑ i : Fin m, (if i < j ∧ j < t then 1 else 0 : ℕ)
        = if j < t then j.val else 0 := by
      intro j
      by_cases hj : j < t
      · simp only [hj, and_true, if_true]; exact card_lt_fin m j
      · simp [hj]
    simp only [this]
    simp only [Fin.lt_def]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < t.val then j else 0) m]
    rw [← sum_range_choose_two, ← Finset.sum_filter]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by omega, h⟩
  simp only [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl (fun i _ => Finset.sum_comm)).trans (Finset.sum_comm.trans ?_)
  simp only [key]
  rw [Fin.sum_univ_eq_sum_range (fun i => i.choose 2) m, sum_range_choose_three]

theorem T_ncard [Fact p.Prime] : (T p n).ncard = p ^ (n.choose 2 + n.choose 3) := by
  let Φ : T p n → (({x : Fin n × Fin n // x.1 < x.2}) → Fin p) ×
      (({x : Fin n × Fin n × Fin n // x.1 < x.2.1 ∧ x.2.1 < x.2.2}) → Fin p) :=
    fun c => (fun a => c.1.1 a.1.1 a.1.2, fun b => c.1.2 b.1.1 b.1.2.1 b.1.2.2)
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro c c' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      apply Subtype.ext
      apply Prod.ext
      · funext i t
        by_cases hit : i < t
        · exact congrFun h1 ⟨(i, t), hit⟩
        · rw [c.2.1 i t (by simpa [not_lt] using hit), c'.2.1 i t (by simpa [not_lt] using hit)]
      · funext i j t
        by_cases hb : i < j ∧ j < t
        · exact congrFun h2 ⟨(i, j, t), hb⟩
        · have : ¬ i < j ∨ t.val ≤ j.val := by
            by_cases hij : i < j
            · right; have := not_and.1 hb hij; simpa [not_lt] using this
            · left; exact hij
          rw [c.2.2 i j t this, c'.2.2 i j t this]
    · rintro ⟨f, g⟩
      refine ⟨⟨(fun i t => if h : i < t then f ⟨(i, t), h⟩ else 0,
        fun i j t => if h : i < j ∧ j < t then g ⟨(i, j, t), h⟩ else 0), ?_, ?_⟩, ?_⟩
      · intro i t ht
        have : ¬ i < t := by simpa [not_lt] using ht
        simp [this]
      · intro i j t h
        have : ¬ (i < j ∧ j < t) := by
          rintro ⟨h1, h2⟩
          rcases h with h | h
          · exact h h1
          · exact absurd h2 (by simpa [not_lt] using h)
        simp [this]
      · apply Prod.ext
        · funext ⟨⟨i, t⟩, h⟩; simp [Φ, h]
        · funext ⟨⟨i, j, t⟩, h⟩; simp [Φ, h]
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective Φ hΦ)]
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, card_pairs, card_triples, pow_add]

end OMA.PC

namespace OMA.PC

open CategoryTheory

/-- The number of groups of order `p^n` is at most the number of codes. -/
theorem g_le (p n : ℕ) [Fact p.Prime] :
    Erdos1160.g (p ^ n) ≤ p ^ (n.choose 2 + n.choose 3) := by
  classical
  rw [← T_ncard (p := p) (n := n)]
  unfold Erdos1160.g
  let f : Quotient (isIsomorphicSetoid FiniteGrp.{0}) → Code p n := fun c =>
    if h : Nat.card c.out = p ^ n then code (exists_pcData h).some else 0
  -- an isomorphism in `FiniteGrp` gives equal cardinalities
  have card_eq : ∀ {X Y : FiniteGrp.{0}}, Nonempty (X ≅ Y) → Nat.card X = Nat.card Y := by
    rintro X Y ⟨e⟩
    exact Nat.card_congr ((forget FiniteGrp).mapIso e).toEquiv
  have out_card : ∀ G : FiniteGrp.{0}, Nat.card G = p ^ n →
      Nat.card (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G).out = p ^ n := by
    intro G hG
    rw [← hG]
    exact card_eq (Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G)
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_
  · rintro _ ⟨G, hG, rfl⟩
    simp only [f, dif_pos (out_card G hG)]
    exact code_mem_T _
  · rintro _ ⟨G₁, hG₁, rfl⟩ _ ⟨G₂, hG₂, rfl⟩ hf
    simp only [f, dif_pos (out_card G₁ hG₁), dif_pos (out_card G₂ hG₂)] at hf
    obtain ⟨e⟩ := rigid _ _ hf
    rw [← Quotient.out_eq (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G₁),
      ← Quotient.out_eq (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G₂)]
    exact Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso e)⟩

end OMA.PC
namespace Erdos1160R2H4R1H3

open CategoryTheory Erdos1160

/-! ## Section 1: Finite isomorphism-class cardinality helpers -/

private def classes (n : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = n}

private lemma mk_eq_of_mulEquiv {G H : FiniteGrp.{0}} (e : G ≃* H) :
    Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G =
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) H :=
  Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
    (MulEquiv.toGrpIso (X := G.toGrp) (Y := H.toGrp) e)⟩

private lemma mulEquiv_of_mk_eq {G H : FiniteGrp.{0}}
    (h : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G =
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) H) :
    Nonempty (G ≃* H) := by
  obtain ⟨v⟩ := Quotient.exact h
  exact ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso v)⟩

private lemma classes_finite (n : ℕ) : (classes n).Finite := by
  classical
  change Finite ↥(classes n)
  let rep (i : classes n) : FiniteGrp.{0} := i.property.choose
  have rep_spec (i : classes n) :
      Nat.card (rep i) = n ∧
        Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (rep i) = i.val :=
    i.property.choose_spec
  let _ (i : classes n) : Fintype (rep i) := Fintype.ofFinite _
  let e (i : classes n) : rep i ≃ Fin n :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, (rep_spec i).1])
  let tbl (i : classes n) (a b : Fin n) := e i ((e i).symm a * (e i).symm b)
  apply Finite.of_injective tbl
  intro i j h
  let u := (e i).trans (e j).symm
  have hequiv : rep i ≃* rep j :=
    { toEquiv := u
      map_mul' := fun x y => by
        apply (e j).injective
        have hh := congrFun (congrFun h (e i x)) (e i y)
        simpa [tbl, u] using hh }
  apply Subtype.ext
  rw [← (rep_spec i).2, ← (rep_spec j).2]
  exact mk_eq_of_mulEquiv hequiv

private lemma g_le_of_surj {n : ℕ} {α : Type*} [Finite α] (f : α → FiniteGrp.{0})
    (hsurj : ∀ G : FiniteGrp.{0}, Nat.card G = n → ∃ a : α, Nonempty (G ≃* f a)) :
    g n ≤ Nat.card α := by
  classical
  change (classes n).ncard ≤ Nat.card α
  rw [← Nat.card_coe_set_eq]
  have hpick : ∀ c : classes n, ∃ a : α, Nonempty (c.property.choose ≃* f a) :=
    fun c => hsurj c.property.choose c.property.choose_spec.1
  let toA : classes n → α := fun c => (hpick c).choose
  refine Nat.card_le_card_of_injective toA fun c₁ c₂ h => ?_
  obtain ⟨e₁⟩ := (hpick c₁).choose_spec
  obtain ⟨e₂⟩ := (hpick c₂).choose_spec
  apply Subtype.ext
  rw [← c₁.property.choose_spec.2, ← c₂.property.choose_spec.2,
    mk_eq_of_mulEquiv e₁, mk_eq_of_mulEquiv e₂]
  exact congrArg (fun a => Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (f a)) h

private lemma le_g_of_inj {n : ℕ} {α : Type*} [Fintype α] (f : α → FiniteGrp.{0})
    (hcard : ∀ a : α, Nat.card (f a) = n)
    (hinj : ∀ a b : α, Nonempty (f a ≃* f b) → a = b) :
    Fintype.card α ≤ g n := by
  change Fintype.card α ≤ (classes n).ncard
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  have : Finite ↥(classes n) := (classes_finite n).to_subtype
  let emb : α → classes n := fun a =>
    ⟨Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (f a), f a, hcard a, rfl⟩
  refine Nat.card_le_card_of_injective emb fun a b h => hinj a b ?_
  exact mulEquiv_of_mk_eq (congrArg Subtype.val h)

/-! ## Section 2: Semidirect product `ZMod p ⋊_φ P` -/

private structure SDP (p : ℕ) (P : Type) [Group P] (φ : P →* (ZMod p)ˣ) where
  x : ZMod p
  h : P

private lemma SDP.ext {p : ℕ} {P : Type} [Group P] {φ : P →* (ZMod p)ˣ}
    {a b : SDP p P φ} (hx : a.x = b.x) (hh : a.h = b.h) : a = b := by
  cases a; cases b; cases hx; cases hh; rfl

private instance instGroupSDP {p : ℕ} {P : Type} [Group P] {φ : P →* (ZMod p)ˣ} :
    Group (SDP p P φ) where
  one := ⟨0, 1⟩
  mul a b := ⟨a.x + (φ a.h : ZMod p) * b.x, a.h * b.h⟩
  inv a := ⟨-((φ a.h⁻¹ : ZMod p) * a.x), a.h⁻¹⟩
  mul_assoc a b c := by
    apply SDP.ext
    · change a.x + (φ a.h : ZMod p) * b.x + (φ (a.h * b.h) : ZMod p) * c.x =
        a.x + (φ a.h : ZMod p) * (b.x + (φ b.h : ZMod p) * c.x)
      rw [map_mul, Units.val_mul]
      ring
    · exact mul_assoc a.h b.h c.h
  one_mul a := by
    apply SDP.ext
    · change (0 : ZMod p) + (φ 1 : ZMod p) * a.x = a.x
      rw [map_one, Units.val_one, one_mul, zero_add]
    · exact one_mul a.h
  mul_one a := by
    apply SDP.ext
    · change a.x + (φ a.h : ZMod p) * 0 = a.x
      rw [mul_zero, add_zero]
    · exact mul_one a.h
  inv_mul_cancel a := by
    apply SDP.ext
    · change -((φ a.h⁻¹ : ZMod p) * a.x) + (φ a.h⁻¹ : ZMod p) * a.x = 0
      ring
    · exact inv_mul_cancel a.h

private lemma sdp_equiv_prod (p : ℕ) (P : Type) [Group P] (φ : P →* (ZMod p)ˣ) :
    Nonempty (SDP p P φ ≃ ZMod p × P) :=
  ⟨{ toFun := fun s => (s.x, s.h)
     invFun := fun q => ⟨q.1, q.2⟩
     left_inv := fun ⟨_, _⟩ => rfl
     right_inv := fun ⟨_, _⟩ => rfl }⟩

private instance instFiniteSDP (p : ℕ) [NeZero p] (P : Type) [Group P] [Finite P]
    (φ : P →* (ZMod p)ˣ) : Finite (SDP p P φ) :=
  Finite.of_equiv (ZMod p × P) (sdp_equiv_prod p P φ).some.symm

private lemma card_SDP (p : ℕ) [NeZero p] (P : Type) [Group P] [Finite P]
    (φ : P →* (ZMod p)ˣ) : Nat.card (SDP p P φ) = p * Nat.card P := by
  rw [Nat.card_congr (sdp_equiv_prod p P φ).some, Nat.card_prod, Nat.card_zmod]

private def sdpCongrRight {p : ℕ} {P Q : Type} [Group P] [Group Q]
    (φ : P →* (ZMod p)ˣ) (ψ : P ≃* Q) :
    SDP p P φ ≃* SDP p Q (φ.comp ψ.symm.toMonoidHom) where
  toFun s := ⟨s.x, ψ s.h⟩
  invFun s := ⟨s.x, ψ.symm s.h⟩
  left_inv s := by apply SDP.ext <;> simp
  right_inv s := by apply SDP.ext <;> simp
  map_mul' a b := by
    apply SDP.ext
    · change a.x + (φ a.h : ZMod p) * b.x =
        a.x + (φ (ψ.symm (ψ a.h)) : ZMod p) * b.x
      simp
    · exact map_mul ψ a.h b.h

/-! ## Section 3: Sylow splitting for `|G| = 2 ^ a * p` with `2 ^ a < p` -/

private lemma exists_sdp_of_two_pow_mul_prime {a p : ℕ} [hp : Fact p.Prime]
    (hodd : Odd p) (hlt : 2 ^ a < p) (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ a * p) :
    ∃ (P : FiniteGrp.{0}) (φ : P →* (ZMod p)ˣ),
      Nat.card P = 2 ^ a ∧ Nonempty (G ≃* SDP p P φ) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hodd
    exact (Nat.not_odd_iff_even.mpr even_two) hodd
  have hcop : Nat.Coprime p (2 ^ a) :=
    (hp.out.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)).pow_right a
  let N : Sylow p G := default
  have hfac_p : (Nat.card G).factorization p = 1 := by
    rw [hG, Nat.factorization_mul (by positivity) hp.out.ne_zero,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      hp.out.factorization_self, Nat.prime_two.factorization, Finsupp.single_apply]
    simp [Ne.symm hp2]
  have hNcard : Nat.card N = p := by
    rw [N.card_eq_multiplicity, hfac_p, pow_one]
  have hNidx : N.index = 2 ^ a := by
    have hmul := Subgroup.index_mul_card (N : Subgroup G)
    change N.index * Nat.card N = Nat.card G at hmul
    rw [hNcard, hG] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos hmul
  have hsylow_card : Nat.card (Sylow p G) = 1 := by
    have hdvd : Nat.card (Sylow p G) ∣ 2 ^ a := hNidx ▸ N.card_dvd_index
    have hle : Nat.card (Sylow p G) ≤ 2 ^ a := Nat.le_of_dvd (by positivity) hdvd
    have hmod : Nat.card (Sylow p G) ≡ 1 [MOD p] := _root_.card_sylow_modEq_one p G
    rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_le_of_lt hle hlt),
      Nat.mod_eq_of_lt hp.out.one_lt] at hmod
    exact hmod
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hsylow_card).1
  have hNnorm : (N : Subgroup G).Normal := N.normal_of_subsingleton
  let P : Sylow 2 G := default
  have hfac_2 : (Nat.card G).factorization 2 = a := by
    rw [hG, Nat.factorization_mul (by positivity) hp.out.ne_zero,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      Nat.prime_two.factorization_self, hp.out.factorization, Finsupp.single_apply]
    simp [hp2]
  have hPcard : Nat.card P = 2 ^ a := by
    rw [P.card_eq_multiplicity, hfac_2]
  have hinf : (N : Subgroup G) ⊓ (P : Subgroup G) = ⊥ := by
    have hd1 : Nat.card ((N : Subgroup G) ⊓ (P : Subgroup G) : Subgroup G) ∣ p := by
      have h := Subgroup.card_dvd_of_le
        (show (N : Subgroup G) ⊓ (P : Subgroup G) ≤ N from inf_le_left)
      rwa [hNcard] at h
    have hd2 : Nat.card ((N : Subgroup G) ⊓ (P : Subgroup G) : Subgroup G) ∣ 2 ^ a := by
      have h := Subgroup.card_dvd_of_le
        (show (N : Subgroup G) ⊓ (P : Subgroup G) ≤ P from inf_le_right)
      rwa [hPcard] at h
    have h1 : Nat.card ((N : Subgroup G) ⊓ (P : Subgroup G) : Subgroup G) = 1 :=
      Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
    exact (Subgroup.card_eq_one.mp h1)
  -- Pick generator g₀ of N of order p
  obtain ⟨⟨g₀, hg₀⟩, hord_sub⟩ := exists_prime_orderOf_dvd_card' p (by rw [hNcard])
  have hord : orderOf g₀ = p := by rwa [Subgroup.orderOf_mk] at hord_sub
  have hg₀_pow_p : g₀ ^ p = 1 := by rw [← hord]; exact pow_orderOf_eq_one g₀
  have hpow_mod : ∀ k : ℕ, g₀ ^ k = g₀ ^ (k : ZMod p).val := by
    intro k
    rw [ZMod.val_natCast, ← hord, pow_mod_orderOf]
  let powN : ZMod p → N := fun k => ⟨g₀ ^ k.val, Subgroup.pow_mem _ hg₀ k.val⟩
  have hpowN_inj : Function.Injective powN := by
    intro k₁ k₂ h
    have heq : g₀ ^ k₁.val = g₀ ^ k₂.val := congrArg Subtype.val h
    have h1 : k₁.val < p := ZMod.val_lt k₁
    have h2 : k₂.val < p := ZMod.val_lt k₂
    apply ZMod.val_injective p
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have hsub : g₀ ^ (k₂.val - k₁.val) = 1 := by
        have hmul : g₀ ^ (k₂.val - k₁.val) * g₀ ^ k₁.val = g₀ ^ k₁.val := by
          rw [← pow_add, Nat.sub_add_cancel hlt'.le, ← heq]
        exact mul_right_cancel (hmul.trans (one_mul _).symm)
      have hdvd : p ∣ k₂.val - k₁.val := by
        have h := orderOf_dvd_of_pow_eq_one hsub; rwa [hord] at h
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hsub : g₀ ^ (k₁.val - k₂.val) = 1 := by
        have hmul : g₀ ^ (k₁.val - k₂.val) * g₀ ^ k₂.val = g₀ ^ k₂.val := by
          rw [← pow_add, Nat.sub_add_cancel hgt'.le, heq]
        exact mul_right_cancel (hmul.trans (one_mul _).symm)
      have hdvd : p ∣ k₁.val - k₂.val := by
        have h := orderOf_dvd_of_pow_eq_one hsub; rwa [hord] at h
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  have hpowN_bij : Function.Bijective powN := by
    have : Fintype N := Fintype.ofFinite N
    refine (Fintype.bijective_iff_injective_and_card powN).mpr ⟨hpowN_inj, ?_⟩
    rw [ZMod.card, ← Nat.card_eq_fintype_card]
    exact hNcard.symm
  have hpow_inj : ∀ k₁ k₂ : ZMod p, g₀ ^ k₁.val = g₀ ^ k₂.val → k₁ = k₂ :=
    fun k₁ k₂ h => hpowN_inj (Subtype.ext h)
  have hpow_add : ∀ k₁ k₂ : ZMod p, g₀ ^ (k₁ + k₂).val = g₀ ^ k₁.val * g₀ ^ k₂.val := by
    intro k₁ k₂
    rw [← pow_add, hpow_mod (k₁.val + k₂.val), Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  have hpow_mul : ∀ k₁ k₂ : ZMod p, g₀ ^ (k₁ * k₂).val = (g₀ ^ k₁.val) ^ k₂.val := by
    intro k₁ k₂
    rw [← pow_mul, hpow_mod (k₁.val * k₂.val), Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  -- Define conjugation character c : P → ZMod p
  let c : P → ZMod p := fun h =>
    (hpowN_bij.2 ⟨h.1 * g₀ * h.1⁻¹, hNnorm.conj_mem g₀ hg₀ h.1⟩).choose
  have hc_spec : ∀ h : P, g₀ ^ (c h).val = h.1 * g₀ * h.1⁻¹ := fun h =>
    congrArg Subtype.val (hpowN_bij.2 ⟨h.1 * g₀ * h.1⁻¹, hNnorm.conj_mem g₀ hg₀ h.1⟩).choose_spec
  have hc_ne : ∀ h : P, c h ≠ 0 := by
    intro h h0
    have h1 := hc_spec h
    rw [h0, ZMod.val_zero, pow_zero] at h1
    have hg1 : g₀ = 1 := by
      have := congrArg (fun x => h.1⁻¹ * x * h.1) h1.symm
      simpa [mul_assoc] using this
    rw [hg1, orderOf_one] at hord
    exact hp.out.ne_one hord.symm
  have hc_one : c 1 = 1 := by
    apply hpow_inj
    rw [hc_spec 1, Subgroup.coe_one, one_mul, inv_one, mul_one, ZMod.val_one, pow_one]
  have hconj_pow : ∀ (u v : G) (n : ℕ), (u * v * u⁻¹) ^ n = u * v ^ n * u⁻¹ := by
    intro u v n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, pow_succ]; group
  have hc_mul : ∀ h₁ h₂ : P, c (h₁ * h₂) = c h₁ * c h₂ := by
    intro h₁ h₂
    apply hpow_inj
    rw [hc_spec (h₁ * h₂), hpow_mul, hc_spec h₁, Subgroup.coe_mul, mul_inv_rev,
      hconj_pow, hc_spec h₂]
    group
  let φ : FiniteGrp.of P →* (ZMod p)ˣ :=
    { toFun := fun h => Units.mk0 (c h) (hc_ne h)
      map_one' := Units.ext hc_one
      map_mul' := fun h₁ h₂ => Units.ext (hc_mul h₁ h₂) }
  let toG : SDP p (FiniteGrp.of P) φ →* G :=
    { toFun := fun s => g₀ ^ s.x.val * s.h.1
      map_one' := by change g₀ ^ (0 : ZMod p).val * (1 : G) = 1; simp
      map_mul' := fun a b => by
        change g₀ ^ (a.x + c a.h * b.x).val * (a.h.1 * b.h.1) =
          (g₀ ^ a.x.val * a.h.1) * (g₀ ^ b.x.val * b.h.1)
        rw [hpow_add, hpow_mul, hc_spec a.h, hconj_pow]
        group }
  have htoG_inj : Function.Injective toG := by
    intro a b hab
    change g₀ ^ a.x.val * a.h.1 = g₀ ^ b.x.val * b.h.1 at hab
    have hmem : (g₀ ^ b.x.val)⁻¹ * g₀ ^ a.x.val ∈ (N : Subgroup G) ⊓ (P : Subgroup G) := by
      refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ hg₀ _))
        (Subgroup.pow_mem _ hg₀ _), ?_⟩
      have heq : (g₀ ^ b.x.val)⁻¹ * g₀ ^ a.x.val = b.h.1 * a.h.1⁻¹ := by
        calc (g₀ ^ b.x.val)⁻¹ * g₀ ^ a.x.val
            = (g₀ ^ b.x.val)⁻¹ * (g₀ ^ a.x.val * a.h.1) * a.h.1⁻¹ := by group
          _ = (g₀ ^ b.x.val)⁻¹ * (g₀ ^ b.x.val * b.h.1) * a.h.1⁻¹ := by rw [hab]
          _ = b.h.1 * a.h.1⁻¹ := by group
      rw [heq]
      exact Subgroup.mul_mem _ b.h.2 (Subgroup.inv_mem _ a.h.2)
    rw [hinf, Subgroup.mem_bot] at hmem
    have hgx : g₀ ^ a.x.val = g₀ ^ b.x.val := by
      have := congrArg (fun x => g₀ ^ b.x.val * x) hmem
      simpa [mul_assoc] using this
    have hx : a.x = b.x := hpow_inj a.x b.x hgx
    have hh : a.h = b.h := by
      apply Subtype.ext
      rw [hx] at hab
      exact mul_left_cancel hab
    exact SDP.ext hx hh
  have htoG_bij : Function.Bijective toG := by
    have : Fintype (SDP p (FiniteGrp.of P) φ) := Fintype.ofFinite _
    have : Fintype G := Fintype.ofFinite _
    refine (Fintype.bijective_iff_injective_and_card toG).mpr ⟨htoG_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_SDP, hG]
    change p * Nat.card P = 2 ^ a * p
    rw [hPcard, mul_comm]
  exact ⟨FiniteGrp.of P, φ, hPcard, ⟨(MulEquiv.ofBijective toG htoG_bij).symm⟩⟩

/-! ## Section 4: Bound `|Hom(P, (ZMod p)ˣ)| ≤ 2 ^ a` and `g (2 ^ a * p) ≤ 2 ^ a * g (2 ^ a)` -/

private lemma card_sq_eq_one_zmod_units (p : ℕ) [Fact p.Prime] :
    Nat.card {u : (ZMod p)ˣ // u ^ 2 = 1} ≤ 2 := by
  let f : {u : (ZMod p)ˣ // u ^ 2 = 1} → Bool := fun u => decide (u.1 = 1)
  have hpm : ∀ w : (ZMod p)ˣ, w ^ 2 = 1 → w = 1 ∨ w = -1 := by
    intro w hw
    have hzw : (w : ZMod p) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hw, Units.val_one]
    rcases sq_eq_one_iff.mp hzw with h1 | h1
    · exact Or.inl (Units.ext h1)
    · exact Or.inr (Units.ext (by simpa using h1))
  have hinj : Function.Injective f := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ heq
    apply Subtype.ext
    rcases hpm u hu with rfl | rfl <;> rcases hpm v hv with rfl | rfl
    · rfl
    · simp [f] at heq; exact heq.symm
    · simp [f] at heq; exact heq
    · rfl
  calc Nat.card {u : (ZMod p)ˣ // u ^ 2 = 1}
      ≤ Nat.card Bool := Nat.card_le_card_of_injective f hinj
    _ = 2 := by simp

private lemma card_hom_zmod_units_le (p : ℕ) [Fact p.Prime] :
    ∀ (a : ℕ) (P : Type) [Group P] [Finite P],
      Nat.card P = 2 ^ a → Nat.card (P →* (ZMod p)ˣ) ≤ 2 ^ a := by
  classical
  intro a
  induction a with
  | zero =>
    intro P _ _ hP
    rw [pow_zero] at hP ⊢
    have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hP).1
    have : Subsingleton (P →* (ZMod p)ˣ) :=
      ⟨fun f g => MonoidHom.ext fun x => by rw [Subsingleton.elim x 1, map_one, map_one]⟩
    exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
  | succ a ih =>
    intro P _ _ hP
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk0, hk⟩ := IsPGroup.card_center_eq_prime_pow hP (Nat.succ_pos a)
    have hdvd : 2 ∣ Nat.card (Subgroup.center P) := by
      rw [hk]; exact dvd_pow_self 2 hk0.ne'
    obtain ⟨⟨z, hzc⟩, hz⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
    rw [Subgroup.orderOf_mk] at hz
    let Z : Subgroup P := Subgroup.zpowers z
    have hZc : Z ≤ Subgroup.center P := Subgroup.zpowers_le.2 hzc
    have : Z.Normal := ⟨fun x hx g => by
      rw [Subgroup.mem_center_iff.1 (hZc hx) g, mul_inv_cancel_right]; exact hx⟩
    have hZcard : Nat.card Z = 2 := by rw [Nat.card_zpowers, hz]
    have hQ : Nat.card (P ⧸ Z) = 2 ^ a := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [hP, hZcard, pow_succ] at h
      exact (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h).symm
    have hz2 : z ^ 2 = 1 := hz ▸ pow_orderOf_eq_one z
    let U := {u : (ZMod p)ˣ // u ^ 2 = 1}
    let ev : (P →* (ZMod p)ˣ) → U :=
      fun φ => ⟨φ z, by rw [← map_pow, hz2, map_one]⟩
    have : Finite (P →* (ZMod p)ˣ) :=
      Finite.of_injective (fun φ : P →* (ZMod p)ˣ => (φ : P → (ZMod p)ˣ)) DFunLike.coe_injective
    have : Fintype U := Fintype.ofFinite U
    have hfiber : ∀ u : U, Nat.card {φ : P →* (ZMod p)ˣ // ev φ = u} ≤ 2 ^ a := by
      intro u
      by_cases hne : Nonempty {φ : P →* (ZMod p)ˣ // ev φ = u}
      · obtain ⟨⟨φ₀, hφ₀⟩⟩ := hne
        let toQ : {φ : P →* (ZMod p)ˣ // ev φ = u} → (P ⧸ Z →* (ZMod p)ˣ) := fun ⟨φ, hφ⟩ =>
          QuotientGroup.lift Z (φ₀⁻¹ * φ) fun x hx => by
            obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
            have hzeq : φ z = φ₀ z := by
              have h1 := congrArg Subtype.val hφ
              have h2 := congrArg Subtype.val hφ₀
              exact h1.trans h2.symm
            simp [MonoidHom.mul_apply, MonoidHom.inv_apply, map_zpow, hzeq]
        have : Finite (P ⧸ Z →* (ZMod p)ˣ) :=
          Finite.of_injective (fun ψ : P ⧸ Z →* (ZMod p)ˣ => (ψ : P ⧸ Z → (ZMod p)ˣ))
            DFunLike.coe_injective
        have hinj : Function.Injective toQ := by
          intro ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ heq
          apply Subtype.ext
          apply MonoidHom.ext
          intro x
          have hx := DFunLike.congr_fun heq (QuotientGroup.mk x)
          simp only [toQ, QuotientGroup.lift_mk, MonoidHom.mul_apply, MonoidHom.inv_apply] at hx
          exact mul_left_cancel hx
        exact (Nat.card_le_card_of_injective toQ hinj).trans (ih (P ⧸ Z) hQ)
      · have : IsEmpty {φ : P →* (ZMod p)ˣ // ev φ = u} := not_nonempty_iff.mp hne
        simp
    calc Nat.card (P →* (ZMod p)ˣ)
        = Nat.card ((u : U) × {φ : P →* (ZMod p)ˣ // ev φ = u}) :=
            (Nat.card_congr (Equiv.sigmaFiberEquiv ev)).symm
      _ = ∑ u : U, Nat.card {φ : P →* (ZMod p)ˣ // ev φ = u} := Nat.card_sigma
      _ ≤ ∑ _u : U, 2 ^ a := Finset.sum_le_sum fun u _ => hfiber u
      _ = Nat.card U * 2 ^ a := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
            Nat.card_eq_fintype_card]
      _ ≤ 2 * 2 ^ a := Nat.mul_le_mul_right _ (card_sq_eq_one_zmod_units p)
      _ = 2 ^ (a + 1) := by ring

private lemma g_two_pow_mul_prime_le (a p : ℕ) [hp : Fact p.Prime]
    (hodd : Odd p) (hlt : 2 ^ a < p) :
    g (2 ^ a * p) ≤ 2 ^ a * g (2 ^ a) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite ↥(classes (2 ^ a)) := (classes_finite (2 ^ a)).to_subtype
  have : Fintype ↥(classes (2 ^ a)) := Fintype.ofFinite _
  let rep (x : classes (2 ^ a)) : FiniteGrp.{0} := x.property.choose
  have (x : classes (2 ^ a)) : Finite (rep x →* (ZMod p)ˣ) :=
    Finite.of_injective (fun φ : rep x →* (ZMod p)ˣ => (φ : rep x → (ZMod p)ˣ))
      DFunLike.coe_injective
  let idx := (x : classes (2 ^ a)) × (rep x →* (ZMod p)ˣ)
  let mkG : idx → FiniteGrp.{0} := fun ⟨x, φ⟩ => FiniteGrp.of (SDP p (rep x) φ)
  have hle : g (2 ^ a * p) ≤ Nat.card idx := by
    refine g_le_of_surj mkG fun G hG => ?_
    obtain ⟨P, φ, hPcard, ⟨e⟩⟩ := exists_sdp_of_two_pow_mul_prime hodd hlt G hG
    let x : classes (2 ^ a) :=
      ⟨Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) P, P, hPcard, rfl⟩
    obtain ⟨ψ⟩ := mulEquiv_of_mk_eq x.property.choose_spec.2.symm
    exact ⟨⟨x, φ.comp ψ.symm.toMonoidHom⟩, ⟨e.trans (sdpCongrRight φ ψ)⟩⟩
  calc g (2 ^ a * p)
      ≤ Nat.card idx := hle
    _ = ∑ x : classes (2 ^ a), Nat.card (rep x →* (ZMod p)ˣ) := Nat.card_sigma
    _ ≤ ∑ _x : classes (2 ^ a), 2 ^ a :=
          Finset.sum_le_sum fun x _ => card_hom_zmod_units_le p a (rep x) x.property.choose_spec.1
    _ = Fintype.card (classes (2 ^ a)) * 2 ^ a := by simp
    _ = 2 ^ a * g (2 ^ a) := by
          rw [mul_comm, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
          rfl

/-! ## Section 5: Asymptotic cases `a ≥ 4` and `a = 3, m ≥ 8` -/

private lemma pc_two_pow (a : ℕ) : g (2 ^ a) ^ 6 * 2 ^ a ≤ 2 ^ (a ^ 3) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := OMA.PC.g_le 2 a
  calc g (2 ^ a) ^ 6 * 2 ^ a
      ≤ (2 ^ (a.choose 2 + a.choose 3)) ^ 6 * 2 ^ a :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 6)
    _ = 2 ^ (a ^ 3) := by
        rw [← pow_mul, ← pow_add, mul_comm, OMA.PC.choose_arith]

private lemma large_case {a p m : ℕ} [Fact p.Prime] (hodd : Odd p) (hlt : 2 ^ a < p)
    (ha : 4 ≤ a) (hhi : 2 ^ a * p < 2 ^ m) : g (2 ^ a * p) ≤ g (2 ^ m) := by
  have h2am : 2 * a + 1 ≤ m := by
    have hlt2 : 2 ^ (2 * a) < 2 ^ m := by
      calc 2 ^ (2 * a) = 2 ^ a * 2 ^ a := by rw [two_mul, pow_add]
        _ < 2 ^ a * p := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
        _ < 2 ^ m := hhi
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2
  have hm3 : 3 ≤ m := by omega
  have hexp : 9 * a ^ 3 + 45 * a + 24 * m ^ 2 ≤ 4 * m ^ 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 4 := ⟨a - 4, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, m = 2 * (k + 4) + 1 + d := ⟨m - (2 * (k + 4) + 1), by omega⟩
    nlinarith [sq_nonneg k, sq_nonneg d]
  have hsplit := g_two_pow_mul_prime_le a p hodd hlt
  have hpc := pc_two_pow a
  have hhig := Erdos1160Growth.SharpFamily.higman_lower_all m hm3
  have h54 : g (2 ^ a * p) ^ 54 * (2 ^ (9 * a) * 2 ^ (24 * m ^ 2)) ≤
      g (2 ^ m) ^ 54 * (2 ^ (9 * a) * 2 ^ (24 * m ^ 2)) := by
    calc g (2 ^ a * p) ^ 54 * (2 ^ (9 * a) * 2 ^ (24 * m ^ 2))
        ≤ (2 ^ a * g (2 ^ a)) ^ 54 * (2 ^ (9 * a) * 2 ^ (24 * m ^ 2)) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsplit 54)
      _ = 2 ^ (54 * a) * (g (2 ^ a) ^ 6 * 2 ^ a) ^ 9 * 2 ^ (24 * m ^ 2) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
      _ ≤ 2 ^ (54 * a) * (2 ^ (a ^ 3)) ^ 9 * 2 ^ (24 * m ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpc 9))
      _ = 2 ^ (9 * a ^ 3 + 54 * a + 24 * m ^ 2) := by
            rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (4 * m ^ 3 + 9 * a) :=
            Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ (2 * m ^ 3)) ^ 2 * 2 ^ (9 * a) := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ (g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2)) ^ 2 * 2 ^ (9 * a) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hhig 2)
      _ = g (2 ^ m) ^ 54 * (2 ^ (9 * a) * 2 ^ (24 * m ^ 2)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]; ring
  have h54' := Nat.le_of_mul_le_mul_right h54 (by positivity)
  exact (Nat.pow_le_pow_iff_left (by decide : 54 ≠ 0)).mp h54'

private lemma case_a3_ge8 {p m : ℕ} [Fact p.Prime] (hodd : Odd p) (hlt : 8 < p)
    (hm : 8 ≤ m) : g (8 * p) ≤ g (2 ^ m) := by
  have hg8 : g 8 ≤ 16 := by
    have h := pc_two_pow 3
    have h6 : g 8 ^ 6 ≤ 16 ^ 6 := by
      have : g 8 ^ 6 * 8 ≤ 16 ^ 6 * 8 := by simpa using h
      exact Nat.le_of_mul_le_mul_right this (by decide)
    exact (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp h6
  have h8p : g (8 * p) ≤ 2 ^ 7 := by
    have h := g_two_pow_mul_prime_le 3 p hodd (by simpa using hlt)
    have : 2 ^ 3 = 8 := by decide
    rw [this] at h
    omega
  have hexp : 189 + 12 * m ^ 2 ≤ 2 * m ^ 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
    nlinarith [sq_nonneg k]
  have hhig := Erdos1160Growth.SharpFamily.higman_lower_all m (by omega)
  have h27 : g (8 * p) ^ 27 * 2 ^ (12 * m ^ 2) ≤ g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := by
    calc g (8 * p) ^ 27 * 2 ^ (12 * m ^ 2)
        ≤ (2 ^ 7) ^ 27 * 2 ^ (12 * m ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h8p 27)
      _ = 2 ^ (189 + 12 * m ^ 2) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (2 * m ^ 3) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := hhig
  exact (Nat.pow_le_pow_iff_left (by decide : 27 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_right h27 (by positivity))

/-! ## Section 6: Torsion-count lower bounds on `g (2 ^ m)` -/

private noncomputable def torsionCount (G : Type*) [Group G] (k : ℕ) : ℕ :=
  Nat.card {x : G // x ^ k = 1}

private lemma torsionCount_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (k : ℕ) :
    torsionCount G k = torsionCount H k := by
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ => ⟨e x, by rw [← map_pow, hx, map_one]⟩
      invFun := fun ⟨y, hy⟩ => ⟨e.symm y, by rw [← map_pow, hy, map_one]⟩
      left_inv := fun ⟨x, _⟩ => by simp
      right_inv := fun ⟨y, _⟩ => by simp }

private lemma torsionCount_prod (G H : Type*) [Group G] [Group H] (k : ℕ) :
    torsionCount (G × H) k = torsionCount G k * torsionCount H k := by
  unfold torsionCount
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun ⟨⟨x, y⟩, hxy⟩ =>
        have hp : (x ^ k, y ^ k) = (1, 1) := hxy
        (⟨x, (Prod.mk.inj hp).1⟩, ⟨y, (Prod.mk.inj hp).2⟩)
      invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => ⟨(x, y), Prod.ext hx hy⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }

private lemma torsionCount_zmod_two_pow (e j : ℕ) :
    torsionCount (Multiplicative (ZMod (2 ^ e))) (2 ^ j) = 2 ^ min e j := by
  have : NeZero (2 ^ e) := ⟨by positivity⟩
  unfold torsionCount
  let d := min e j
  let s := e - d
  have hds : d + s = e := by dsimp [d, s]; omega
  let emb : Fin (2 ^ d) → {x : Multiplicative (ZMod (2 ^ e)) // x ^ (2 ^ j) = 1} :=
    fun t => ⟨Multiplicative.ofAdd ((t.val * 2 ^ s : ℕ) : ZMod (2 ^ e)), by
      change (2 ^ j) • ((t.val * 2 ^ s : ℕ) : ZMod (2 ^ e)) = 0
      rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      have hle : e ≤ j + s := by dsimp [d, s]; omega
      refine ⟨t.val * 2 ^ (j + s - e), ?_⟩
      calc 2 ^ j * (t.val * 2 ^ s) = t.val * (2 ^ j * 2 ^ s) := by ring
        _ = t.val * 2 ^ (j + s) := by rw [← pow_add]
        _ = t.val * (2 ^ e * 2 ^ (j + s - e)) := by rw [← pow_add, Nat.add_sub_cancel' hle]
        _ = 2 ^ e * (t.val * 2 ^ (j + s - e)) := by ring⟩
  have hbij : Function.Bijective emb := by
    constructor
    · intro t₁ t₂ h
      have hv : ((t₁.val * 2 ^ s : ℕ) : ZMod (2 ^ e)) = ((t₂.val * 2 ^ s : ℕ) : ZMod (2 ^ e)) :=
        congrArg (fun q => Multiplicative.toAdd q.1) h
      have hlt1 : t₁.val * 2 ^ s < 2 ^ e := by
        rw [← hds, pow_add]; exact Nat.mul_lt_mul_of_pos_right t₁.isLt (by positivity)
      have hlt2 : t₂.val * 2 ^ s < 2 ^ e := by
        rw [← hds, pow_add]; exact Nat.mul_lt_mul_of_pos_right t₂.isLt (by positivity)
      have heq := congrArg ZMod.val hv
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at heq
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by positivity) heq)
    · intro ⟨x, hx⟩
      let a : ZMod (2 ^ e) := Multiplicative.toAdd x
      have ha : 2 ^ e ∣ 2 ^ j * a.val := by
        have h0 : (2 ^ j) • a = 0 := hx
        rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val a, ← Nat.cast_mul,
          ZMod.natCast_eq_zero_iff] at h0
        exact h0
      have hsdvd : 2 ^ s ∣ a.val := by
        by_cases hle : e ≤ j
        · have : s = 0 := by dsimp [d, s]; omega
          simp [this]
        · have hej : 2 ^ j * 2 ^ s = 2 ^ e := by
            rw [← pow_add]; congr 1; dsimp [d, s]; omega
          have ha' : 2 ^ j * 2 ^ s ∣ 2 ^ j * a.val := hej.symm ▸ ha
          exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp ha'
      obtain ⟨q, hq⟩ := hsdvd
      have hqlt : q < 2 ^ d := by
        have hlt := ZMod.val_lt a
        rw [hq, ← hds, pow_add, mul_comm (2 ^ d)] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      refine ⟨⟨q, hqlt⟩, Subtype.ext ?_⟩
      change Multiplicative.ofAdd ((q * 2 ^ s : ℕ) : ZMod (2 ^ e)) = x
      rw [mul_comm, ← hq, ZMod.natCast_zmod_val]
      rfl
  rw [← Nat.card_congr (Equiv.ofBijective emb hbij), Nat.card_fin]

/-! Dihedral group `D_{2n}` realized on `ZMod n × ZMod 2`. -/

private lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod4_cases (b : ZMod 4) : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private structure DihGrp (n : ℕ) where
  r : ZMod n
  f : ZMod 2

private lemma DihGrp.ext {n : ℕ} {a b : DihGrp n} (hr : a.r = b.r) (hf : a.f = b.f) :
    a = b := by
  cases a; cases b; cases hr; cases hf; rfl

private instance instGroupDihGrp (n : ℕ) : Group (DihGrp n) where
  one := ⟨0, 0⟩
  mul a b := ⟨a.r + if a.f = 0 then b.r else -b.r, a.f + b.f⟩
  inv a := ⟨if a.f = 0 then -a.r else a.r, a.f⟩
  mul_assoc a b c := by
    apply DihGrp.ext
    · rcases a with ⟨ra, fa⟩; rcases b with ⟨rb, fb⟩; rcases c with ⟨rc, fc⟩
      change (ra + if fa = 0 then rb else -rb) +
          (if fa + fb = 0 then rc else -rc) =
        ra + if fa = 0 then (rb + if fb = 0 then rc else -rc)
          else -(rb + if fb = 0 then rc else -rc)
      rcases zmod2_cases fa with rfl | rfl <;> rcases zmod2_cases fb with rfl | rfl <;>
        simp [show (1 : ZMod 2) + 1 = 0 by decide] <;> ring
    · exact add_assoc a.f b.f c.f
  one_mul a := by
    apply DihGrp.ext
    · change (0 : ZMod n) + (if (0 : ZMod 2) = 0 then a.r else -a.r) = a.r
      simp
    · exact zero_add a.f
  mul_one a := by
    apply DihGrp.ext
    · rcases a with ⟨ra, fa⟩
      change ra + (if fa = 0 then 0 else -(0 : ZMod n)) = ra
      rcases zmod2_cases fa with rfl | rfl <;> simp
    · exact add_zero a.f
  inv_mul_cancel a := by
    apply DihGrp.ext
    · rcases a with ⟨ra, fa⟩
      change (if fa = 0 then -ra else ra) + (if fa = 0 then ra else -ra) = 0
      rcases zmod2_cases fa with rfl | rfl <;> simp
    · rcases a with ⟨ra, fa⟩
      change fa + fa = 0
      rcases zmod2_cases fa with rfl | rfl <;> decide

private def dihEquivProd (n : ℕ) : DihGrp n ≃ ZMod n × ZMod 2 where
  toFun s := (s.r, s.f)
  invFun q := ⟨q.1, q.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private instance instFintypeDihGrp (n : ℕ) [NeZero n] : Fintype (DihGrp n) :=
  Fintype.ofEquiv (ZMod n × ZMod 2) (dihEquivProd n).symm

private lemma card_dihGrp (n : ℕ) [NeZero n] : Nat.card (DihGrp n) = 2 * n := by
  rw [Nat.card_congr (dihEquivProd n), Nat.card_prod, Nat.card_zmod, Nat.card_zmod, mul_comm]

private lemma dih_rot_pow {n : ℕ} (a : ZMod n) (k : ℕ) :
    (⟨a, 0⟩ : DihGrp n) ^ k = ⟨k • a, 0⟩ := by
  induction k with
  | zero => apply DihGrp.ext <;> simp; rfl; rfl
  | succ k ih =>
    rw [pow_succ, ih]
    apply DihGrp.ext
    · change k • a + (if (0 : ZMod 2) = 0 then a else -a) = (k + 1) • a
      simp only [↓reduceIte, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    · change (0 : ZMod 2) + 0 = 0; decide

private lemma dih_refl_sq {n : ℕ} (a : ZMod n) : (⟨a, 1⟩ : DihGrp n) ^ 2 = 1 := by
  rw [sq]
  apply DihGrp.ext
  · change a + (if (1 : ZMod 2) = 0 then a else -a) = 0; simp
  · change (1 : ZMod 2) + 1 = 0; decide

private lemma torsionCount_dih_two_pow (r j : ℕ) (hj : 1 ≤ j) :
    torsionCount (DihGrp (2 ^ r)) (2 ^ j) = 2 ^ min r j + 2 ^ r := by
  have : NeZero (2 ^ r) := ⟨by positivity⟩
  unfold torsionCount
  let e : {s : DihGrp (2 ^ r) // s ^ (2 ^ j) = 1} ≃
      {x : Multiplicative (ZMod (2 ^ r)) // x ^ (2 ^ j) = 1} ⊕ ZMod (2 ^ r) :=
    { toFun := fun ⟨⟨a, f⟩, h⟩ =>
        if hf : f = 0 then
          Sum.inl ⟨Multiplicative.ofAdd a, by
            subst hf
            rw [dih_rot_pow] at h
            exact congrArg DihGrp.r h⟩
        else
          Sum.inr a
      invFun := fun s => match s with
        | Sum.inl ⟨x, hx⟩ => ⟨⟨Multiplicative.toAdd x, 0⟩, by
            rw [dih_rot_pow]
            apply DihGrp.ext
            · exact hx
            · rfl⟩
        | Sum.inr a => ⟨⟨a, 1⟩, by
            have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hj]
            rw [hpow, pow_mul, dih_refl_sq, one_pow]⟩
      left_inv := fun ⟨⟨a, f⟩, h⟩ => by
        fin_cases f
        · simp; rfl
        · simp; rfl
      right_inv := fun s => by
        cases s with
        | inl x => simp
        | inr a => simp }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_zmod]
  exact congrArg (· + 2 ^ r) (torsionCount_zmod_two_pow r j)

private def abGrp : List ℕ → FiniteGrp.{0}
  | [] => FiniteGrp.of PUnit
  | e :: es => FiniteGrp.of (Multiplicative (ZMod (2 ^ e)) × abGrp es)

private lemma card_abGrp (L : List ℕ) : Nat.card (abGrp L) = 2 ^ L.sum := by
  induction L with
  | nil => change Nat.card PUnit = 1; simp
  | cons e es ih =>
    have : NeZero (2 ^ e) := ⟨by positivity⟩
    change Nat.card (Multiplicative (ZMod (2 ^ e)) × abGrp es) = 2 ^ (e + es.sum)
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, ih, pow_add]

private lemma torsionCount_abGrp (L : List ℕ) (j : ℕ) :
    torsionCount (abGrp L) (2 ^ j) = 2 ^ (L.map (fun e => min e j)).sum := by
  induction L with
  | nil =>
    change Nat.card {x : PUnit // x ^ (2 ^ j) = 1} = 1
    exact Nat.card_unique
  | cons e es ih =>
    change torsionCount (Multiplicative (ZMod (2 ^ e)) × abGrp es) (2 ^ j) =
      2 ^ (min e j + (es.map (fun t => min t j)).sum)
    rw [torsionCount_prod, torsionCount_zmod_two_pow, ih, pow_add]

private lemma two_le_g_two_pow (m : ℕ) (hm : 3 ≤ m) : 2 ≤ g (2 ^ m) := by
  let f : Fin 2 → FiniteGrp.{0}
    | 0 => abGrp [m]
    | 1 => abGrp [m - 1, 1]
  have hcard : ∀ i : Fin 2, Nat.card (f i) = 2 ^ m := fun i => by
    fin_cases i
    · simp [f, card_abGrp]
    · simp [f, card_abGrp]; omega
  have hinj : ∀ i j : Fin 2, Nonempty (f i ≃* f j) → i = j := fun i j ⟨e⟩ => by
    have ht := torsionCount_congr e (2 ^ 1)
    fin_cases i <;> fin_cases j
    · rfl
    · simp only [f, torsionCount_abGrp, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero] at ht
      have := (Nat.pow_right_injective (by decide : 2 ≤ 2)) ht
      omega
    · simp only [f, torsionCount_abGrp, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero] at ht
      have := (Nat.pow_right_injective (by decide : 2 ≤ 2)) ht
      omega
    · rfl
  simpa using le_g_of_inj f hcard hinj

private lemma eight_le_g_two_pow (m : ℕ) (hm : 5 ≤ m) : 8 ≤ g (2 ^ m) := by
  have : NeZero (2 ^ (m - 1)) := ⟨by positivity⟩
  let f : Fin 8 → FiniteGrp.{0}
    | 0 => abGrp [m]
    | 1 => abGrp [m - 1, 1]
    | 2 => abGrp [m - 2, 2]
    | 3 => abGrp [m - 2, 1, 1]
    | 4 => abGrp [m - 3, 2, 1]
    | 5 => abGrp [m - 3, 1, 1, 1]
    | 6 => abGrp [m - 4, 1, 1, 1, 1]
    | 7 => FiniteGrp.of (DihGrp (2 ^ (m - 1)))
  have hcard : ∀ i : Fin 8, Nat.card (f i) = 2 ^ m := fun i => by
    fin_cases i
    · simp [f, card_abGrp]
    · simp [f, card_abGrp]; omega
    · simp [f, card_abGrp]; omega
    · simp [f, card_abGrp]; omega
    · simp [f, card_abGrp]; omega
    · simp [f, card_abGrp]; omega
    · simp [f, card_abGrp]; omega
    · change Nat.card (DihGrp (2 ^ (m - 1))) = 2 ^ m
      rw [card_dihGrp, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have ht2 : ∀ i : Fin 8, torsionCount (f i) (2 ^ 1) =
      match i with
      | 0 => 2 | 1 => 4 | 2 => 4 | 3 => 8 | 4 => 8 | 5 => 16 | 6 => 32
      | 7 => 2 + 2 ^ (m - 1) := fun i => by
    fin_cases i
    · dsimp only [f]; rw [torsionCount_abGrp]; simp [show min m 1 = 1 by omega]
    · dsimp only [f]; rw [torsionCount_abGrp]; simp [show min (m - 1) 1 = 1 by omega]
    · dsimp only [f]; rw [torsionCount_abGrp]; simp [show min (m - 2) 1 = 1 by omega]
    · dsimp only [f]; rw [torsionCount_abGrp]; simp [show min (m - 2) 1 = 1 by omega]
    · dsimp only [f]; rw [torsionCount_abGrp]; simp [show min (m - 3) 1 = 1 by omega]
    · dsimp only [f]; rw [torsionCount_abGrp]; simp [show min (m - 3) 1 = 1 by omega]
    · dsimp only [f]; rw [torsionCount_abGrp]; simp [show min (m - 4) 1 = 1 by omega]
    · dsimp only [f]
      exact (torsionCount_dih_two_pow (m - 1) 1 le_rfl).trans
        (by rw [show min (m - 1) 1 = 1 by omega]; rfl)
  have ht4_12 : torsionCount (f 1) (2 ^ 2) ≠ torsionCount (f 2) (2 ^ 2) := by
    dsimp only [f]
    rw [torsionCount_abGrp, torsionCount_abGrp]
    simp [show min (m - 1) 2 = 2 by omega, show min (m - 2) 2 = 2 by omega]
  have ht4_34 : torsionCount (f 3) (2 ^ 2) ≠ torsionCount (f 4) (2 ^ 2) := by
    dsimp only [f]
    rw [torsionCount_abGrp, torsionCount_abGrp]
    simp [show min (m - 2) 2 = 2 by omega, show min (m - 3) 2 = 2 by omega]
  have hdih_ne : 2 + 2 ^ (m - 1) ∉ ({2, 4, 8, 16, 32} : Finset ℕ) := by
    by_cases hm5 : m = 5
    · subst hm5; decide
    · have hge32 : 32 ≤ 2 ^ (m - 1) := by
        have : 2 ^ 5 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      simp; omega
  have hinj : ∀ i j : Fin 8, Nonempty (f i ≃* f j) → i = j := fun i j ⟨e⟩ => by
    have h2 := torsionCount_congr e (2 ^ 1)
    have h4 := torsionCount_congr e (2 ^ 2)
    rw [ht2 i, ht2 j] at h2
    fin_cases i <;> fin_cases j <;> simp at h2 ⊢
    all_goals first
      | rfl
      | omega
      | exact absurd h4 ht4_12
      | exact absurd h4.symm ht4_12
      | exact absurd h4 ht4_34
      | exact absurd h4.symm ht4_34
      | (exfalso; exact hdih_ne (by simp [← h2]))
  simpa using le_g_of_inj f hcard hinj

private inductive Wit128Spec where
  | ab (L : List ℕ)
  | abDih (r : ℕ) (L : List ℕ)
  | d8d16

private def wit128List : List Wit128Spec :=
  [ .ab [7], .ab [6, 1], .ab [5, 2], .ab [5, 1, 1], .ab [4, 3],
    .ab [4, 2, 1], .ab [4, 1, 1, 1], .ab [3, 3, 1], .ab [3, 2, 2],
    .ab [3, 2, 1, 1], .ab [3, 1, 1, 1, 1], .ab [2, 2, 2, 1],
    .ab [2, 2, 1, 1, 1], .ab [2, 1, 1, 1, 1, 1], .ab [1, 1, 1, 1, 1, 1, 1],
    .abDih 6 [], .abDih 5 [1], .abDih 4 [2], .abDih 4 [1, 1],
    .abDih 3 [3], .abDih 3 [2, 1], .abDih 3 [1, 1, 1],
    .abDih 2 [4], .abDih 2 [3, 1], .abDih 2 [2, 2], .abDih 2 [2, 1, 1],
    .abDih 2 [1, 1, 1, 1],
    .d8d16 ]

private def wit128Grp : Wit128Spec → FiniteGrp.{0}
  | .ab L => abGrp L
  | .abDih r L =>
    have : NeZero (2 ^ r) := ⟨by positivity⟩
    FiniteGrp.of (abGrp L × DihGrp (2 ^ r))
  | .d8d16 =>
    have : NeZero (2 ^ 2) := ⟨by decide⟩
    have : NeZero (2 ^ 3) := ⟨by decide⟩
    FiniteGrp.of (DihGrp (2 ^ 2) × DihGrp (2 ^ 3))

private def wit128Sum : Wit128Spec → ℕ
  | .ab L => L.sum
  | .abDih r L => L.sum + (r + 1)
  | .d8d16 => 7

private def wit128TC (w : Wit128Spec) (j : ℕ) : ℕ :=
  match w with
  | .ab L => 2 ^ (L.map (fun e => min e j)).sum
  | .abDih r L => 2 ^ (L.map (fun e => min e j)).sum * (2 ^ min r j + 2 ^ r)
  | .d8d16 => (2 ^ min 2 j + 2 ^ 2) * (2 ^ min 3 j + 2 ^ 3)

private def wit128Prof (w : Wit128Spec) : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7].map (wit128TC w)

private lemma card_wit128Grp (w : Wit128Spec) :
    Nat.card (wit128Grp w) = 2 ^ wit128Sum w := by
  cases w with
  | ab L => exact card_abGrp L
  | abDih r L =>
    have : NeZero (2 ^ r) := ⟨by positivity⟩
    change Nat.card (abGrp L × DihGrp (2 ^ r)) = 2 ^ (L.sum + (r + 1))
    rw [Nat.card_prod, card_abGrp, card_dihGrp, pow_add, pow_succ']
  | d8d16 =>
    have : NeZero (2 ^ 2) := ⟨by decide⟩
    have : NeZero (2 ^ 3) := ⟨by decide⟩
    change Nat.card (DihGrp (2 ^ 2) × DihGrp (2 ^ 3)) = 2 ^ 7
    rw [Nat.card_prod, card_dihGrp, card_dihGrp]; decide

private lemma torsionCount_wit128Grp (w : Wit128Spec) {j : ℕ} (hj : 1 ≤ j) :
    torsionCount (wit128Grp w) (2 ^ j) = wit128TC w j := by
  cases w with
  | ab L => exact torsionCount_abGrp L j
  | abDih r L =>
    change torsionCount (abGrp L × DihGrp (2 ^ r)) (2 ^ j) = _
    rw [torsionCount_prod, torsionCount_abGrp, torsionCount_dih_two_pow r j hj]
    rfl
  | d8d16 =>
    change torsionCount (DihGrp (2 ^ 2) × DihGrp (2 ^ 3)) (2 ^ j) = _
    rw [torsionCount_prod, torsionCount_dih_two_pow 2 j hj, torsionCount_dih_two_pow 3 j hj]
    rfl

private lemma twentyeight_le_g_128 : 28 ≤ g 128 := by
  have hlen : wit128List.length = 28 := by decide
  have hsums : ∀ i : Fin wit128List.length, wit128Sum (wit128List.get i) = 7 := by decide
  have hnodup : (wit128List.map wit128Prof).Nodup := by decide
  let f : Fin wit128List.length → FiniteGrp.{0} := fun i => wit128Grp (wit128List.get i)
  have hcard : ∀ i, Nat.card (f i) = 128 := fun i => by
    simp only [f, card_wit128Grp, hsums i]; decide
  have hinj : ∀ i j, Nonempty (f i ≃* f j) → i = j := fun i j ⟨e⟩ => by
    have hprof : wit128Prof (wit128List.get i) = wit128Prof (wit128List.get j) := by
      simp only [wit128Prof, List.map_cons, List.map_nil]
      have htc : ∀ k : ℕ, 1 ≤ k →
          wit128TC (wit128List.get i) k = wit128TC (wit128List.get j) k := fun k hk => by
        rw [← torsionCount_wit128Grp _ hk, ← torsionCount_wit128Grp _ hk]
        exact torsionCount_congr e (2 ^ k)
      simp only [htc 1 (by decide), htc 2 (by decide), htc 3 (by decide), htc 4 (by decide),
        htc 5 (by decide), htc 6 (by decide), htc 7 (by decide)]
    have hget : (wit128List.map wit128Prof).get ⟨i.val, by simp⟩ =
        (wit128List.map wit128Prof).get ⟨j.val, by simp⟩ := by
      simpa using hprof
    have := (List.nodup_iff_injective_get.mp hnodup) hget
    exact Fin.ext (congrArg Fin.val this)
  have h := le_g_of_inj f hcard hinj
  simpa [hlen] using h

/-! ## Section 7: Classification of groups of order 8 and `g (8 * p) ≤ 28` for `p ∈ {11, 13}` -/

private structure Q8Grp where
  r : ZMod 4
  f : ZMod 2

private lemma Q8Grp.ext {a b : Q8Grp} (hr : a.r = b.r) (hf : a.f = b.f) : a = b := by
  cases a; cases b; cases hr; cases hf; rfl

private instance instGroupQ8Grp : Group Q8Grp where
  one := ⟨0, 0⟩
  mul a b := ⟨a.r + (if a.f = 0 then b.r else -b.r) +
      (if a.f = 1 ∧ b.f = 1 then 2 else 0), a.f + b.f⟩
  inv a := ⟨if a.f = 0 then -a.r else a.r + 2, a.f⟩
  mul_assoc a b c := by
    apply Q8Grp.ext
    · rcases a with ⟨ra, fa⟩; rcases b with ⟨rb, fb⟩; rcases c with ⟨rc, fc⟩
      change (ra + (if fa = 0 then rb else -rb) + (if fa = 1 ∧ fb = 1 then 2 else 0)) +
          (if fa + fb = 0 then rc else -rc) +
          (if fa + fb = 1 ∧ fc = 1 then 2 else 0) =
        ra + (if fa = 0 then rb + (if fb = 0 then rc else -rc) + (if fb = 1 ∧ fc = 1 then 2 else 0)
              else -(rb + (if fb = 0 then rc else -rc) + (if fb = 1 ∧ fc = 1 then 2 else 0))) +
          (if fa = 1 ∧ fb + fc = 1 then 2 else 0)
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h2n : -(2 : ZMod 4) = 2 := by decide
      rcases zmod2_cases fa with rfl | rfl <;> rcases zmod2_cases fb with rfl | rfl <;>
        rcases zmod2_cases fc with rfl | rfl <;> simp [h11, h2n] <;> ring
    · exact add_assoc a.f b.f c.f
  one_mul a := by
    apply Q8Grp.ext
    · change (0 : ZMod 4) + (if (0 : ZMod 2) = 0 then a.r else -a.r) +
          (if (0 : ZMod 2) = 1 ∧ a.f = 1 then 2 else 0) = a.r
      simp
    · exact zero_add a.f
  mul_one a := by
    apply Q8Grp.ext
    · rcases a with ⟨ra, fa⟩
      change ra + (if fa = 0 then 0 else -(0 : ZMod 4)) +
          (if fa = 1 ∧ (0 : ZMod 2) = 1 then 2 else 0) = ra
      rcases zmod2_cases fa with rfl | rfl <;> simp
    · exact add_zero a.f
  inv_mul_cancel a := by
    apply Q8Grp.ext
    · rcases a with ⟨ra, fa⟩
      change (if fa = 0 then -ra else ra + 2) + (if fa = 0 then ra else -ra) +
          (if fa = 1 ∧ fa = 1 then 2 else 0) = 0
      rcases zmod2_cases fa with rfl | rfl
      · simp
      · simp only [one_ne_zero, ↓reduceIte, and_self]
        have h4 : (2 : ZMod 4) + 2 = 0 := by decide
        calc ra + 2 + -ra + 2 = 2 + 2 := by ring
          _ = 0 := h4
    · rcases a with ⟨ra, fa⟩
      change fa + fa = 0
      rcases zmod2_cases fa with rfl | rfl <;> decide

private def q8EquivProd : Q8Grp ≃ ZMod 4 × ZMod 2 where
  toFun s := (s.r, s.f)
  invFun q := ⟨q.1, q.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private instance instFintypeQ8Grp : Fintype Q8Grp :=
  Fintype.ofEquiv (ZMod 4 × ZMod 2) q8EquivProd.symm

private lemma card_q8Grp : Nat.card Q8Grp = 8 := by
  rw [Nat.card_congr q8EquivProd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

private lemma inv_mul_mem_of_index_two {P : Type*} [Group P] [Finite P]
    (R : Subgroup P) (hidx : R.index = 2) {a b : P} (ha : a ∉ R) (hb : b ∉ R) :
    a⁻¹ * b ∈ R := by
  classical
  have : Fintype (P ⧸ R) := Fintype.ofFinite _
  have hcard : Fintype.card (P ⧸ R) = 2 := by
    rw [← Nat.card_eq_fintype_card]; exact hidx
  have ha' : (QuotientGroup.mk a : P ⧸ R) ≠ QuotientGroup.mk 1 := by
    intro h; exact ha (by simpa [QuotientGroup.eq] using h)
  have hb' : (QuotientGroup.mk b : P ⧸ R) ≠ QuotientGroup.mk 1 := by
    intro h; exact hb (by simpa [QuotientGroup.eq] using h)
  have hab : (QuotientGroup.mk a : P ⧸ R) = QuotientGroup.mk b := by
    by_contra hne
    have h3 : ({QuotientGroup.mk 1, QuotientGroup.mk a, QuotientGroup.mk b} :
        Finset (P ⧸ R)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [ha'.symm, hb'.symm]
    have hle := Finset.card_le_univ
      ({QuotientGroup.mk 1, QuotientGroup.mk a, QuotientGroup.mk b} : Finset (P ⧸ R))
    omega
  exact QuotientGroup.eq.mp hab

private lemma pow_zmod2_add {P : Type*} [Group P] {x : P} (hx : x * x = 1) (u v : ZMod 2) :
    x ^ (u + v).val = x ^ u.val * x ^ v.val := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl
  · simp
  · simp
  · simp
  · rw [h11, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, hx]

private lemma pow_zmod4_add {P : Type*} [Group P] {x : P} (hx : x ^ 4 = 1) (u v : ZMod 4) :
    x ^ (u + v).val = x ^ u.val * x ^ v.val := by
  rw [← pow_add, ZMod.val_add]
  have hmod : ∀ n : ℕ, x ^ (n % 4) = x ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, hx, one_pow, one_mul]
  exact hmod _

private lemma classify_order_8 (P : Type) [Group P] [Finite P] (hP : Nat.card P = 8) :
    Nonempty (P ≃* Multiplicative (ZMod 8)) ∨
    Nonempty (P ≃* Multiplicative (ZMod 4 × ZMod 2)) ∨
    Nonempty (P ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) ∨
    Nonempty (P ≃* DihGrp 4) ∨
    Nonempty (P ≃* Q8Grp) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  have hPf : Fintype.card P = 8 := by rwa [← Nat.card_eq_fintype_card]
  by_cases h8 : ∃ x : P, orderOf x = 8
  · obtain ⟨x, hx⟩ := h8
    left
    have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
    let f : Multiplicative (ZMod 8) →* P :=
      { toFun := fun k => x ^ (Multiplicative.toAdd k).val
        map_one' := by change x ^ (0 : ZMod 8).val = 1; simp
        map_mul' := fun a b => by
          change x ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
            x ^ (Multiplicative.toAdd a).val * x ^ (Multiplicative.toAdd b).val
          rw [← pow_add, ZMod.val_add]
          conv_rhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd a).val +
            (Multiplicative.toAdd b).val) 8, pow_add, pow_mul, hx8, one_pow, one_mul] }
    have hinj : Function.Injective f := by
      refine (injective_iff_map_eq_one f).mpr fun k hk => ?_
      have hk' : x ^ (Multiplicative.toAdd k).val = 1 := hk
      have hdvd : 8 ∣ (Multiplicative.toAdd k).val := by
        have h := orderOf_dvd_of_pow_eq_one hk'; rwa [hx] at h
      have hlt : (Multiplicative.toAdd k).val < 8 := ZMod.val_lt _
      have hz : (Multiplicative.toAdd k).val = 0 := by
        rcases eq_or_ne (Multiplicative.toAdd k).val 0 with h0 | hne
        · exact h0
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd; omega
      exact Multiplicative.toAdd.injective (ZMod.val_injective 8 hz)
    have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card, hPf]⟩
    exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
  · by_cases h2 : ∀ x : P, x ^ 2 = 1
    · right; right; left
      have hsq : ∀ x : P, x * x = 1 := fun x => by simpa [sq] using h2 x
      have hinv : ∀ x : P, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (hsq x)
      have hcomm : ∀ x y : P, x * y = y * x := fun x y => by
        rw [← hinv (x * y), mul_inv_rev, hinv, hinv]
      have hex1 : ∃ a : P, a ∉ ({1} : Finset P) := by
        by_contra hall; push Not at hall
        have := Finset.card_le_card (show Finset.univ ⊆ ({1} : Finset P) from fun x _ => hall x)
        simp [hPf] at this
      obtain ⟨a, ha⟩ := hex1
      have ha1 : a ≠ 1 := by simpa using ha
      have hex2 : ∃ b : P, b ∉ ({1, a} : Finset P) := by
        by_contra hall; push Not at hall
        have hle := Finset.card_le_card
          (show Finset.univ ⊆ ({1, a} : Finset P) from fun x _ => hall x)
        have h2c : ({1, a} : Finset P).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_univ, hPf] at hle; omega
      obtain ⟨b, hb⟩ := hex2
      have hex3 : ∃ c : P, c ∉ ({1, a, b, a * b} : Finset P) := by
        by_contra hall; push Not at hall
        have hle := Finset.card_le_card
          (show Finset.univ ⊆ ({1, a, b, a * b} : Finset P) from fun x _ => hall x)
        have h4c : ({1, a, b, a * b} : Finset P).card ≤ 4 := by
          calc ({1, a, b, a * b} : Finset P).card
              ≤ ({a, b, a * b} : Finset P).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({b, a * b} : Finset P).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
            _ ≤ 2 + 1 + 1 := by have := Finset.card_le_two (a := b) (b := a * b); omega
        rw [Finset.card_univ, hPf] at hle; omega
      obtain ⟨c, hc⟩ := hex3
      let f : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* P :=
        { toFun := fun q =>
            let t := Multiplicative.toAdd q
            a ^ t.1.val * b ^ t.2.1.val * c ^ t.2.2.val
          map_one' := by
            change a ^ (0 : ZMod 2).val * b ^ (0 : ZMod 2).val * c ^ (0 : ZMod 2).val = 1
            simp
          map_mul' := fun q₁ q₂ => by
            let i₁ := (Multiplicative.toAdd q₁).1
            let j₁ := (Multiplicative.toAdd q₁).2.1
            let k₁ := (Multiplicative.toAdd q₁).2.2
            let i₂ := (Multiplicative.toAdd q₂).1
            let j₂ := (Multiplicative.toAdd q₂).2.1
            let k₂ := (Multiplicative.toAdd q₂).2.2
            change a ^ (i₁ + i₂).val * b ^ (j₁ + j₂).val * c ^ (k₁ + k₂).val =
              (a ^ i₁.val * b ^ j₁.val * c ^ k₁.val) * (a ^ i₂.val * b ^ j₂.val * c ^ k₂.val)
            rw [pow_zmod2_add (hsq a), pow_zmod2_add (hsq b), pow_zmod2_add (hsq c)]
            have c1 : a ^ i₂.val * b ^ j₁.val = b ^ j₁.val * a ^ i₂.val := hcomm _ _
            have c2 : a ^ i₂.val * c ^ k₁.val = c ^ k₁.val * a ^ i₂.val := hcomm _ _
            have c3 : b ^ j₂.val * c ^ k₁.val = c ^ k₁.val * b ^ j₂.val := hcomm _ _
            calc a ^ i₁.val * a ^ i₂.val * (b ^ j₁.val * b ^ j₂.val) * (c ^ k₁.val * c ^ k₂.val)
                = a ^ i₁.val * (a ^ i₂.val * b ^ j₁.val) * b ^ j₂.val * c ^ k₁.val * c ^ k₂.val := by
                    simp only [mul_assoc]
              _ = a ^ i₁.val * b ^ j₁.val * a ^ i₂.val * (b ^ j₂.val * c ^ k₁.val) * c ^ k₂.val := by
                    rw [c1]; simp only [mul_assoc]
              _ = a ^ i₁.val * b ^ j₁.val * (a ^ i₂.val * c ^ k₁.val) * b ^ j₂.val * c ^ k₂.val := by
                    rw [c3]; simp only [mul_assoc]
              _ = (a ^ i₁.val * b ^ j₁.val * c ^ k₁.val) *
                    (a ^ i₂.val * b ^ j₂.val * c ^ k₂.val) := by
                    rw [c2]; simp only [mul_assoc] }
      have hinj : Function.Injective f := by
        refine (injective_iff_map_eq_one f).mpr fun q hq => ?_
        have hq' : ∀ i j k : ZMod 2, a ^ i.val * b ^ j.val * c ^ k.val = 1 →
            (i, j, k) = (0, 0, 0) := by
          intro i j k heq
          have heq_mul : ∀ u v : P, u * v = 1 → v = u := fun u v huv => by
            rw [← hinv u]; exact inv_eq_of_mul_eq_one_right huv |>.symm
          rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
            rcases zmod2_cases k with rfl | rfl
          · rfl
          · simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul] at heq
            exact absurd heq (fun h => hc (by simp [h]))
          · simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul, mul_one] at heq
            exact absurd heq (fun h => hb (by simp [h]))
          · simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul] at heq
            exact absurd (heq_mul b c heq) (fun h => hc (by simp [h]))
          · simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, mul_one] at heq
            exact absurd heq ha1
          · simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, mul_one] at heq
            exact absurd (heq_mul a c heq) (fun h => hc (by simp [h]))
          · simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, mul_one] at heq
            exact absurd (heq_mul a b heq) (fun h => hb (by simp [h]))
          · simp only [ZMod.val_one, pow_one] at heq
            exact absurd (heq_mul (a * b) c heq) (fun h => hc (by simp [h]))
        exact Multiplicative.toAdd.injective (hq' _ _ _ hq)
      have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, by rw [Fintype.card_congr Multiplicative.toAdd]; simp [hPf]⟩
      exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
    · push Not at h2
      obtain ⟨x, hx2⟩ := h2
      have hord_dvd : orderOf x ∣ 8 := hP ▸ orderOf_dvd_natCard x
      have hxord : orderOf x = 4 := by
        have hne8 : orderOf x ≠ 8 := fun h => h8 ⟨x, h⟩
        have hne1 : orderOf x ≠ 1 := fun h => hx2 (by rw [orderOf_eq_one_iff.mp h, one_pow])
        have hne2 : orderOf x ≠ 2 := fun h => hx2 (h ▸ pow_orderOf_eq_one x)
        have hpos : 0 < orderOf x := orderOf_pos x
        have hle : orderOf x ≤ 8 := Nat.le_of_dvd (by decide) hord_dvd
        interval_cases h : orderOf x <;> simp_all
      have hx4 : x ^ 4 = 1 := hxord ▸ pow_orderOf_eq_one x
      let R : Subgroup P := Subgroup.zpowers x
      have hRcard : Nat.card R = 4 := by rw [Nat.card_zpowers, hxord]
      have hRidx : R.index = 2 := by
        have h := Subgroup.index_mul_card R
        change R.index * Nat.card R = Nat.card P at h
        rw [hRcard, hP] at h; omega
      have hRmem : ∀ g ∈ R, g = 1 ∨ g = x ∨ g = x ^ 2 ∨ g = x ^ 3 := by
        intro g hg
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        have hm : x ^ k = x ^ (k % 4).toNat := by
          have hk := Int.mul_ediv_add_emod k 4
          have hnn : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
          calc x ^ k = x ^ (4 * (k / 4) + k % 4) := by rw [hk]
            _ = (x ^ (4 : ℤ)) ^ (k / 4) * x ^ (k % 4) := by rw [zpow_add, zpow_mul]
            _ = x ^ (k % 4) := by
                have : x ^ (4 : ℤ) = 1 := by exact_mod_cast hx4
                rw [this, one_zpow, one_mul]
            _ = x ^ (k % 4).toNat := by
                conv_lhs => rw [← Int.toNat_of_nonneg hnn]
                exact zpow_natCast x _
        have hlt : (k % 4).toNat < 4 := by
          have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 4)
          omega
        rw [hm]
        interval_cases (k % 4).toNat <;> simp
      have hex_y : ∃ y : P, y ∉ R := by
        by_contra hall; push Not at hall
        have : R = ⊤ := by ext g; exact ⟨fun _ => Subgroup.mem_top g, fun _ => hall g⟩
        rw [this, Subgroup.card_top, hP] at hRcard; omega
      obtain ⟨y, hy⟩ := hex_y
      have hy_inv : y⁻¹ ∉ R := fun h => hy (by simpa using Subgroup.inv_mem R h)
      have hy2_mem : y ^ 2 ∈ R := by
        have := inv_mul_mem_of_index_two R hRidx hy_inv hy
        simpa [sq] using this
      have ord_eq_8_of_pow4_ne : ∀ (u : P), u ^ 4 ≠ 1 → orderOf u = 8 := by
        intro u hu4
        have hdvd : orderOf u ∣ 8 := hP ▸ orderOf_dvd_natCard u
        have hle : orderOf u ≤ 8 := Nat.le_of_dvd (by decide) hdvd
        have hpos : 0 < orderOf u := orderOf_pos u
        have hpow_o := pow_orderOf_eq_one u
        interval_cases ho : orderOf u
        · rw [pow_one] at hpow_o; exact absurd (by rw [hpow_o, one_pow]) hu4
        · exact absurd (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hpow_o, one_pow]) hu4
        · exact absurd hdvd (by decide)
        · exact absurd hpow_o hu4
        · exact absurd hdvd (by decide)
        · exact absurd hdvd (by decide)
        · exact absurd hdvd (by decide)
        · rfl
      have hy2_cases : y ^ 2 = 1 ∨ y ^ 2 = x ^ 2 := by
        rcases hRmem _ hy2_mem with h | h | h | h
        · exact Or.inl h
        · exfalso; apply h8
          refine ⟨y, ord_eq_8_of_pow4_ne y ?_⟩
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h]; exact hx2
        · exact Or.inr h
        · exfalso; apply h8
          refine ⟨y, ord_eq_8_of_pow4_ne y ?_⟩
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h, ← pow_mul]
          have : x ^ 6 = x ^ 2 := by
            rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, hx4, one_mul]
          rw [this]; exact hx2
      have hconj_mem : y * x * y⁻¹ ∈ R := by
        have hyx : y * x ∉ R := fun h =>
          hy (by simpa [mul_assoc] using Subgroup.mul_mem R h (Subgroup.inv_mem R (Subgroup.mem_zpowers x)))
        have hyx_inv : (y * x)⁻¹ ∉ R := fun h => hyx (by simpa using Subgroup.inv_mem R h)
        have := inv_mul_mem_of_index_two R hRidx hyx_inv hy_inv
        simpa [mul_assoc] using this
      have hconj_ord : orderOf (y * x * y⁻¹) = 4 := by
        rw [show y * x * y⁻¹ = (MulAut.conj y) x from rfl, MulEquiv.orderOf_eq, hxord]
      have hconj_cases : y * x * y⁻¹ = x ∨ y * x * y⁻¹ = x ^ 3 := by
        rcases hRmem _ hconj_mem with h | h | h | h
        · rw [h, orderOf_one] at hconj_ord; omega
        · exact Or.inl h
        · exfalso
          have : (y * x * y⁻¹) ^ 2 = 1 := by rw [h, ← pow_mul]; exact hx4
          have := orderOf_dvd_of_pow_eq_one this
          rw [hconj_ord] at this; omega
        · exact Or.inr h
      have hpow4_inj : ∀ i : ZMod 4, x ^ i.val = 1 → i = 0 := fun i hi => by
        have hdvd := orderOf_dvd_of_pow_eq_one hi
        rw [hxord] at hdvd
        have hlt := ZMod.val_lt i
        apply ZMod.val_injective 4
        rcases eq_or_ne i.val 0 with h0 | hne
        · exact h0
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd; omega
      have hxy_inj : ∀ (w : P) (_ : w ∉ R) (i : ZMod 4) (j : ZMod 2),
          x ^ i.val * w ^ j.val = 1 → i = 0 ∧ j = 0 := by
        intro w hw i j hij
        rcases zmod2_cases j with rfl | rfl
        · simp only [ZMod.val_zero, pow_zero, mul_one] at hij
          exact ⟨hpow4_inj i hij, rfl⟩
        · exfalso
          simp only [ZMod.val_one, pow_one] at hij
          have : w = (x ^ i.val)⁻¹ := eq_inv_of_mul_eq_one_right hij
          rw [this] at hw
          exact hw (Subgroup.inv_mem R (Subgroup.pow_mem R (Subgroup.mem_zpowers x) _))
      -- Helper for C_4 × C_2 given commuting y' ∉ R with y'^2 = 1
      have mkC4C2 : ∀ (w : P), w ∉ R → w * x = x * w → w * w = 1 →
          Nonempty (P ≃* Multiplicative (ZMod 4 × ZMod 2)) := by
        intro w hw hwx hw2
        have hwxp : ∀ k : ℕ, w * x ^ k = x ^ k * w := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hwx, ← mul_assoc]
        let f : Multiplicative (ZMod 4 × ZMod 2) →* P :=
          { toFun := fun q => x ^ (Multiplicative.toAdd q).1.val * w ^ (Multiplicative.toAdd q).2.val
            map_one' := by change x ^ (0 : ZMod 4).val * w ^ (0 : ZMod 2).val = 1; simp
            map_mul' := fun q₁ q₂ => by
              let i₁ := (Multiplicative.toAdd q₁).1
              let j₁ := (Multiplicative.toAdd q₁).2
              let i₂ := (Multiplicative.toAdd q₂).1
              let j₂ := (Multiplicative.toAdd q₂).2
              change x ^ (i₁ + i₂).val * w ^ (j₁ + j₂).val =
                (x ^ i₁.val * w ^ j₁.val) * (x ^ i₂.val * w ^ j₂.val)
              rw [pow_zmod4_add hx4, pow_zmod2_add hw2]
              rcases zmod2_cases j₁ with hj₁ | hj₁
              · rw [hj₁]; simp [mul_assoc]
              · rw [hj₁]; simp only [ZMod.val_one, pow_one, mul_assoc]
                rw [← mul_assoc w (x ^ i₂.val), hwxp, mul_assoc] }
        have hinj : Function.Injective f := (injective_iff_map_eq_one f).mpr fun q hq => by
          have ⟨h1, h2⟩ := hxy_inj w hw _ _ hq
          exact Multiplicative.toAdd.injective (Prod.ext h1 h2)
        have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
          ⟨hinj, by rw [Fintype.card_congr Multiplicative.toAdd]; simp [hPf]⟩
        exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
      rcases hconj_cases with hcomm_y | hinv_y
      · right; left
        have hyx : y * x = x * y := by
          have := congrArg (· * y) hcomm_y; simpa [mul_assoc] using this
        rcases hy2_cases with hy1 | hyx2
        · exact mkC4C2 y hy hyx (by simpa [sq] using hy1)
        · let w := x⁻¹ * y
          have hw : w ∉ R := fun h => by
            have := Subgroup.mul_mem R (Subgroup.mem_zpowers x) h
            simp [w] at this; exact hy this
          have hwx : w * x = x * w := by
            dsimp [w]; rw [mul_assoc, hyx, ← mul_assoc, inv_mul_cancel, one_mul,
              ← mul_assoc, mul_inv_cancel, one_mul]
          have hw2 : w * w = 1 := by
            have hyxi : y * x⁻¹ = x⁻¹ * y := by
              calc y * x⁻¹ = x⁻¹ * (x * y) * x⁻¹ := by group
                _ = x⁻¹ * (y * x) * x⁻¹ := by rw [← hyx]
                _ = x⁻¹ * y := by group
            calc (x⁻¹ * y) * (x⁻¹ * y) = x⁻¹ * (y * x⁻¹) * y := by group
              _ = x⁻¹ * (x⁻¹ * y) * y := by rw [hyxi]
              _ = (x ^ 2)⁻¹ * y ^ 2 := by rw [sq, sq, mul_inv_rev]; group
              _ = 1 := by rw [hyx2, inv_mul_cancel]
          exact mkC4C2 w hw hwx hw2
      · have hyx : y * x = x ^ 3 * y := by
          have := congrArg (· * y) hinv_y; simpa [mul_assoc] using this
        have hpow_neg : ∀ i : ZMod 4, y * x ^ i.val = x ^ (-i).val * y := by
          intro i
          have hv1 : (1 : ZMod 4).val = 1 := by decide
          have hv2 : (2 : ZMod 4).val = 2 := by decide
          have hv3 : (3 : ZMod 4).val = 3 := by decide
          have hn1 : (-(1 : ZMod 4)).val = 3 := by decide
          have hn2 : (-(2 : ZMod 4)).val = 2 := by decide
          have hn3 : (-(3 : ZMod 4)).val = 1 := by decide
          have hyx2' : y * x ^ 2 = x ^ 2 * y := calc
            y * x ^ 2 = (y * x) * x := by rw [sq, ← mul_assoc]
            _ = (x ^ 3 * y) * x := congrArg (· * x) hyx
            _ = x ^ 3 * (y * x) := mul_assoc _ _ _
            _ = x ^ 3 * (x ^ 3 * y) := congrArg (x ^ 3 * ·) hyx
            _ = x ^ 6 * y := by rw [← mul_assoc, ← pow_add]
            _ = x ^ 2 * y := by rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, hx4, one_mul]
          rcases zmod4_cases i with rfl | rfl | rfl | rfl
          · simp
          · rw [hv1, hn1, pow_one]; exact hyx
          · rw [hv2, hn2]; exact hyx2'
          · rw [hv3, hn3, pow_one]
            calc y * x ^ 3 = (y * x ^ 2) * x := by
                  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, ← mul_assoc]
              _ = (x ^ 2 * y) * x := congrArg (· * x) hyx2'
              _ = x ^ 2 * (y * x) := mul_assoc _ _ _
              _ = x ^ 2 * (x ^ 3 * y) := congrArg (x ^ 2 * ·) hyx
              _ = x ^ 5 * y := by rw [← mul_assoc, ← pow_add]
              _ = x * y := by
                  rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, hx4, one_mul, pow_one]
        rcases hy2_cases with hy1 | hyx2
        · right; right; right; left
          let f : DihGrp 4 →* P :=
            { toFun := fun s => x ^ s.r.val * y ^ s.f.val
              map_one' := by change x ^ (0 : ZMod 4).val * y ^ (0 : ZMod 2).val = 1; simp
              map_mul' := fun ⟨ra, fa⟩ ⟨rb, fb⟩ => by
                change x ^ (ra + if fa = 0 then rb else -rb).val * y ^ (fa + fb).val =
                  (x ^ ra.val * y ^ fa.val) * (x ^ rb.val * y ^ fb.val)
                rw [pow_zmod4_add hx4, pow_zmod2_add (by simpa [sq] using hy1)]
                rcases zmod2_cases fa with rfl | rfl
                · simp [mul_assoc]
                · simp only [one_ne_zero, ↓reduceIte, ZMod.val_one, pow_one, mul_assoc]
                  rw [← mul_assoc y (x ^ rb.val), hpow_neg, mul_assoc] }
          have hinj : Function.Injective f := (injective_iff_map_eq_one f).mpr fun ⟨r, s⟩ h => by
            have ⟨h1, h2⟩ := hxy_inj y hy r s h; exact DihGrp.ext h1 h2
          have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
            ⟨hinj, by rw [← Nat.card_eq_fintype_card, card_dihGrp, hPf]⟩
          exact ⟨(MulEquiv.ofBijective f hbij).symm⟩
        · right; right; right; right
          let f : Q8Grp →* P :=
            { toFun := fun s => x ^ s.r.val * y ^ s.f.val
              map_one' := by change x ^ (0 : ZMod 4).val * y ^ (0 : ZMod 2).val = 1; simp
              map_mul' := fun ⟨ra, fa⟩ ⟨rb, fb⟩ => by
                change x ^ (ra + (if fa = 0 then rb else -rb) +
                    (if fa = 1 ∧ fb = 1 then 2 else 0)).val * y ^ (fa + fb).val =
                  (x ^ ra.val * y ^ fa.val) * (x ^ rb.val * y ^ fb.val)
                rw [pow_zmod4_add hx4, pow_zmod4_add hx4]
                rcases zmod2_cases fa with rfl | rfl <;> rcases zmod2_cases fb with rfl | rfl
                · simp
                · simp [mul_assoc]
                · simp only [one_ne_zero, ↓reduceIte, zero_ne_one, and_false, add_zero,
                    ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, mul_one]
                  rw [mul_assoc, ← hpow_neg, ← mul_assoc]
                · have h11 : ((1 : ZMod 2) + 1).val = 0 := by decide
                  have h2v : (2 : ZMod 4).val = 2 := by decide
                  simp only [one_ne_zero, ↓reduceIte, and_self, ZMod.val_one, pow_one,
                    h11, h2v, pow_zero, mul_one]
                  calc x ^ ra.val * x ^ (-rb).val * x ^ 2
                      = x ^ ra.val * (x ^ (-rb).val * y) * y := by
                          rw [← hyx2, sq]; simp only [mul_assoc]
                    _ = x ^ ra.val * (y * x ^ rb.val) * y := by rw [hpow_neg]
                    _ = x ^ ra.val * y * (x ^ rb.val * y) := by simp only [mul_assoc] }
          have hinj : Function.Injective f := (injective_iff_map_eq_one f).mpr fun ⟨r, s⟩ h => by
            have ⟨h1, h2⟩ := hxy_inj y hy r s h; exact Q8Grp.ext h1 h2
          have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
            ⟨hinj, by rw [← Nat.card_eq_fintype_card, card_q8Grp, hPf]⟩
          exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

private lemma card_hom_dih4_le (p : ℕ) [Fact p.Prime] :
    Nat.card (DihGrp 4 →* (ZMod p)ˣ) ≤ 4 := by
  let U := {u : (ZMod p)ˣ // u ^ 2 = 1}
  let r₀ : DihGrp 4 := ⟨1, 0⟩
  let s₀ : DihGrp 4 := ⟨0, 1⟩
  have hrel : s₀ * r₀ = r₀ ^ 3 * s₀ := by
    apply DihGrp.ext <;> decide
  have hs2 : s₀ ^ 2 = 1 := dih_refl_sq 0
  let toU : (DihGrp 4 →* (ZMod p)ˣ) → U × U := fun φ =>
    (⟨φ r₀, by
        have h := congrArg φ hrel
        rw [map_mul, map_mul, map_pow] at h
        have hc : φ s₀ * φ r₀ = φ r₀ * φ s₀ := mul_comm _ _
        rw [hc] at h
        have h1 : φ r₀ = φ r₀ ^ 3 := mul_right_cancel h
        have h2 : φ r₀ * 1 = φ r₀ * φ r₀ ^ 2 := by simpa [pow_succ'] using h1
        exact (mul_left_cancel h2).symm⟩,
     ⟨φ s₀, by rw [← map_pow, hs2, map_one]⟩)
  have hinj : Function.Injective toU := by
    intro φ₁ φ₂ h
    have hr : φ₁ r₀ = φ₂ r₀ := congrArg (fun q => q.1.1) h
    have hs : φ₁ s₀ = φ₂ s₀ := congrArg (fun q => q.2.1) h
    ext ⟨a, b⟩
    have hgen : (⟨a, b⟩ : DihGrp 4) = r₀ ^ a.val * s₀ ^ b.val := by
      fin_cases a <;> fin_cases b <;> apply DihGrp.ext <;> decide
    rw [hgen, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hr, hs]
  calc Nat.card (DihGrp 4 →* (ZMod p)ˣ)
      ≤ Nat.card (U × U) := Nat.card_le_card_of_injective toU hinj
    _ = Nat.card U * Nat.card U := Nat.card_prod _ _
    _ ≤ 2 * 2 := Nat.mul_le_mul (card_sq_eq_one_zmod_units p) (card_sq_eq_one_zmod_units p)

private lemma card_hom_q8_le (p : ℕ) [Fact p.Prime] :
    Nat.card (Q8Grp →* (ZMod p)ˣ) ≤ 4 := by
  let U := {u : (ZMod p)ˣ // u ^ 2 = 1}
  let r₀ : Q8Grp := ⟨1, 0⟩
  let s₀ : Q8Grp := ⟨0, 1⟩
  have hrel : s₀ * r₀ = r₀ ^ 3 * s₀ := by
    apply Q8Grp.ext <;> decide
  have hs2 : s₀ ^ 2 = r₀ ^ 2 := by
    apply Q8Grp.ext <;> decide
  have hr_sq : ∀ φ : Q8Grp →* (ZMod p)ˣ, φ r₀ ^ 2 = 1 := fun φ => by
    have h := congrArg φ hrel
    rw [map_mul, map_mul, map_pow] at h
    rw [mul_comm (φ s₀) (φ r₀)] at h
    have h1 : φ r₀ = φ r₀ ^ 3 := mul_right_cancel h
    have h2 : φ r₀ * 1 = φ r₀ * φ r₀ ^ 2 := by simpa [pow_succ'] using h1
    exact (mul_left_cancel h2).symm
  let toU : (Q8Grp →* (ZMod p)ˣ) → U × U := fun φ =>
    (⟨φ r₀, hr_sq φ⟩,
     ⟨φ s₀, by rw [← map_pow, hs2, map_pow, hr_sq φ]⟩)
  have hinj : Function.Injective toU := by
    intro φ₁ φ₂ h
    have hr : φ₁ r₀ = φ₂ r₀ := congrArg (fun q => q.1.1) h
    have hs : φ₁ s₀ = φ₂ s₀ := congrArg (fun q => q.2.1) h
    ext ⟨a, b⟩
    have hgen : (⟨a, b⟩ : Q8Grp) = r₀ ^ a.val * s₀ ^ b.val := by
      fin_cases a <;> fin_cases b <;> apply Q8Grp.ext <;> decide
    rw [hgen, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hr, hs]
  calc Nat.card (Q8Grp →* (ZMod p)ˣ)
      ≤ Nat.card (U × U) := Nat.card_le_card_of_injective toU hinj
    _ = Nat.card U * Nat.card U := Nat.card_prod _ _
    _ ≤ 2 * 2 := Nat.mul_le_mul (card_sq_eq_one_zmod_units p) (card_sq_eq_one_zmod_units p)

private lemma card_hom_c8_le_of_roots {p : ℕ} [Fact p.Prime]
    (hroots : Fintype.card {u : (ZMod p)ˣ // u ^ 8 = 1} ≤ 4) :
    Nat.card (Multiplicative (ZMod 8) →* (ZMod p)ˣ) ≤ 4 := by
  let g₁ : Multiplicative (ZMod 8) := Multiplicative.ofAdd 1
  have hg8 : g₁ ^ 8 = 1 := by
    change (8 : ℕ) • (1 : ZMod 8) = 0; decide
  let ev : (Multiplicative (ZMod 8) →* (ZMod p)ˣ) → {u : (ZMod p)ˣ // u ^ 8 = 1} :=
    fun φ => ⟨φ g₁, by rw [← map_pow, hg8, map_one]⟩
  have hinj : Function.Injective ev := by
    intro φ₁ φ₂ h
    have hg : φ₁ g₁ = φ₂ g₁ := congrArg Subtype.val h
    apply MonoidHom.ext
    intro k
    have hk : k = g₁ ^ (Multiplicative.toAdd k).val := by
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd k = (Multiplicative.toAdd k).val • (1 : ZMod 8)
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [hk, map_pow, map_pow, hg]
  calc Nat.card (Multiplicative (ZMod 8) →* (ZMod p)ˣ)
      ≤ Nat.card {u : (ZMod p)ˣ // u ^ 8 = 1} := Nat.card_le_card_of_injective ev hinj
    _ = Fintype.card {u : (ZMod p)ˣ // u ^ 8 = 1} := Nat.card_eq_fintype_card
    _ ≤ 4 := hroots

private lemma g_eight_mul_prime_le {p : ℕ} [hp : Fact p.Prime] (hodd : Odd p) (hlt : 8 < p)
    (hroots : Fintype.card {u : (ZMod p)ˣ // u ^ 8 = 1} ≤ 4) :
    g (8 * p) ≤ 28 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let P0 := Multiplicative (ZMod 8)
  let P1 := Multiplicative (ZMod 4 × ZMod 2)
  let P2 := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)
  let P3 := DihGrp 4
  let P4 := Q8Grp
  have : Finite (P0 →* (ZMod p)ˣ) :=
    Finite.of_injective (fun φ : P0 →* (ZMod p)ˣ => (φ : P0 → (ZMod p)ˣ)) DFunLike.coe_injective
  have : Finite (P1 →* (ZMod p)ˣ) :=
    Finite.of_injective (fun φ : P1 →* (ZMod p)ˣ => (φ : P1 → (ZMod p)ˣ)) DFunLike.coe_injective
  have : Finite (P2 →* (ZMod p)ˣ) :=
    Finite.of_injective (fun φ : P2 →* (ZMod p)ˣ => (φ : P2 → (ZMod p)ˣ)) DFunLike.coe_injective
  have : Finite (P3 →* (ZMod p)ˣ) :=
    Finite.of_injective (fun φ : P3 →* (ZMod p)ˣ => (φ : P3 → (ZMod p)ˣ)) DFunLike.coe_injective
  have : Finite (P4 →* (ZMod p)ˣ) :=
    Finite.of_injective (fun φ : P4 →* (ZMod p)ˣ => (φ : P4 → (ZMod p)ˣ)) DFunLike.coe_injective
  let idx := (P0 →* (ZMod p)ˣ) ⊕ (P1 →* (ZMod p)ˣ) ⊕ (P2 →* (ZMod p)ˣ) ⊕
      (P3 →* (ZMod p)ˣ) ⊕ (P4 →* (ZMod p)ˣ)
  let f : idx → FiniteGrp.{0}
    | .inl φ => FiniteGrp.of (SDP p P0 φ)
    | .inr (.inl φ) => FiniteGrp.of (SDP p P1 φ)
    | .inr (.inr (.inl φ)) => FiniteGrp.of (SDP p P2 φ)
    | .inr (.inr (.inr (.inl φ))) => FiniteGrp.of (SDP p P3 φ)
    | .inr (.inr (.inr (.inr φ))) => FiniteGrp.of (SDP p P4 φ)
  have hle : g (8 * p) ≤ Nat.card idx := by
    refine g_le_of_surj f fun G hG => ?_
    obtain ⟨P, φ, hPcard, ⟨e⟩⟩ :=
      exists_sdp_of_two_pow_mul_prime (a := 3) hodd (by simpa using hlt) G (by simpa using hG)
    rcases classify_order_8 P (by simpa using hPcard) with h | h | h | h | h
    · obtain ⟨ψ⟩ := h
      exact ⟨.inl (φ.comp ψ.symm.toMonoidHom), ⟨e.trans (sdpCongrRight φ ψ)⟩⟩
    · obtain ⟨ψ⟩ := h
      exact ⟨.inr (.inl (φ.comp ψ.symm.toMonoidHom)), ⟨e.trans (sdpCongrRight φ ψ)⟩⟩
    · obtain ⟨ψ⟩ := h
      exact ⟨.inr (.inr (.inl (φ.comp ψ.symm.toMonoidHom))), ⟨e.trans (sdpCongrRight φ ψ)⟩⟩
    · obtain ⟨ψ⟩ := h
      exact ⟨.inr (.inr (.inr (.inl (φ.comp ψ.symm.toMonoidHom)))),
        ⟨e.trans (sdpCongrRight φ ψ)⟩⟩
    · obtain ⟨ψ⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (φ.comp ψ.symm.toMonoidHom)))),
        ⟨e.trans (sdpCongrRight φ ψ)⟩⟩
  have h1 : Nat.card (P1 →* (ZMod p)ˣ) ≤ 8 :=
    card_hom_zmod_units_le p 3 P1 (by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
      decide)
  have h2 : Nat.card (P2 →* (ZMod p)ˣ) ≤ 8 :=
    card_hom_zmod_units_le p 3 P2 (by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
      decide)
  calc g (8 * p)
      ≤ Nat.card idx := hle
    _ = Nat.card (P0 →* (ZMod p)ˣ) + (Nat.card (P1 →* (ZMod p)ˣ) +
          (Nat.card (P2 →* (ZMod p)ˣ) + (Nat.card (P3 →* (ZMod p)ˣ) +
          Nat.card (P4 →* (ZMod p)ˣ)))) := by
            simp only [idx, Nat.card_sum]
    _ ≤ 4 + (8 + (8 + (4 + 4))) :=
          Nat.add_le_add (card_hom_c8_le_of_roots hroots)
            (Nat.add_le_add h1
              (Nat.add_le_add h2
                (Nat.add_le_add (card_hom_dih4_le p) (card_hom_q8_le p))))

private lemma roots8_11 : Fintype.card {u : (ZMod 11)ˣ // u ^ 8 = 1} ≤ 4 := by decide

private lemma roots8_13 : Fintype.card {u : (ZMod 13)ˣ // u ^ 8 = 1} ≤ 4 := by decide

/-! ## Section 8: Main theorem -/

theorem main_proof : OMA.R_Erdos1160_erdos_1160_R2_H4_R1.H3 := by
  intro a p m ha hp hodd hlt hm hlo hhi
  have : Fact p.Prime := ⟨hp⟩
  by_cases ha4 : 4 ≤ a
  · exact large_case hodd hlt ha4 hhi
  · have h2am : 2 * a + 1 ≤ m := by
      have hlt2 : 2 ^ (2 * a) < 2 ^ m := by
        calc 2 ^ (2 * a) = 2 ^ a * 2 ^ a := by rw [two_mul, pow_add]
          _ < 2 ^ a * p := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
          _ < 2 ^ m := hhi
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2
    interval_cases a
    · -- a = 1, m ≥ 3
      have hg2 : g 2 ≤ 1 := by
        have h := pc_two_pow 1
        simpa using h
      have hle := g_two_pow_mul_prime_le 1 p hodd hlt
      exact (hle.trans (by simp; omega)).trans (two_le_g_two_pow m hm)
    · -- a = 2, m ≥ 5
      have hg4 : g 4 ≤ 2 := by
        have h := pc_two_pow 2
        have h6 : g 4 ^ 6 ≤ 2 ^ 6 :=
          Nat.le_of_mul_le_mul_right (by simpa using h) (by decide)
        exact (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp h6
      have hle := g_two_pow_mul_prime_le 2 p hodd hlt
      exact (hle.trans (by simp; omega)).trans (eight_le_g_two_pow m (by omega))
    · -- a = 3, m ≥ 7
      by_cases hm8 : 8 ≤ m
      · exact case_a3_ge8 hodd (by simpa using hlt) hm8
      · have hm7 : m = 7 := by omega
        subst hm7
        simp only [show (2 : ℕ) ^ 3 = 8 by decide, show (2 : ℕ) ^ 7 = 128 by decide,
          show (2 : ℕ) ^ (7 - 1) = 64 by decide] at hlo hhi hlt ⊢
        have hp_lo : 9 ≤ p := by omega
        have hp_hi : p ≤ 15 := by omega
        have hp_cases : p = 11 ∨ p = 13 := by
          interval_cases p <;>
            first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp (by decide)
        rcases hp_cases with rfl | rfl
        · exact (g_eight_mul_prime_le hodd hlt roots8_11).trans twentyeight_le_g_128
        · exact (g_eight_mul_prime_le hodd hlt roots8_13).trans twentyeight_le_g_128

end Erdos1160R2H4R1H3

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R2_H4_R1.H3 :=
  Erdos1160R2H4R1H3.main_proof
