import OMAReductions.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1_H3_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Equiv
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Proof of `Erdos1160.erdos_1160.R2.H4.R1.H2.R1.H3.R1.H1`

For every `189 ≤ a`, odd prime `p` with `2 ^ a ≤ p ^ 3` and `p ^ 2 < 2 ^ a`, and `3 ≤ m` with
`2 ^ (m - 1) < 2 ^ a * p < 2 ^ m`, proves `Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m)`.

## Credits for reused self-contained sections
* Higman lower bound `Erdos1160Growth.SharpFamily.higman_lower_all`: adapted from merged
  `proofs/Erdos1160.erdos_1160.variants.sum.R3.H2.R2.H3.lean`.
* PC-presentation upper bound `OMA.PC.g_le`: @gertjanvdgoot, adapted from merged
  `proofs/Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H4.lean`.
* Burnside's `p^a q^b` solvability theorem `OMA.BurnsidePaQb` / `OMA.TwoPrimeSolvability`:
  adapted from merged `proofs/Erdos1160.erdos_1160.variants.sum.R2.H2.R1.H3.R1.H2.R3.H1.lean`
  (@alexbesp18, adapting @DPS0340 PR #86808, Copyright 2026 Guillaume Baud and the Left to Solve
  contributors, Apache-2.0).
* Base argument and group-counting bound `g_two_pow_mul_prime_le_of_le`: adapted from merged
  `proofs/Erdos1160.erdos_1160.R2.H4.R1.H2.R1.H1.lean`.
* Cube-regime extension (`4 * a + 1 ≤ 3 * m`, `189 ≤ a`): @wojcik-kacper.

## Outline of new section `Erdos1160R2H4R1H2H1`
1. By Burnside's `p^a q^b` theorem, every group `G` of order `2 ^ a * p` is solvable.
2. Let `O` be a normal `2`-subgroup of `G` of maximum cardinality `2 ^ b` (`b ≤ a`), contained in a
   fixed Sylow `2`-subgroup `P` of order `2 ^ a`. Then `Gbar = G ⧸ O` has no nontrivial normal
   `2`-subgroup. A minimal normal subgroup `Mbar` of `Gbar` is abelian of order `p`.
3. By Schur–Zassenhaus on `C_Gbar(Mbar)`, any nontrivial `2`-part yields a normal `2`-subgroup of
   `Gbar`, so `C_Gbar(Mbar) = Mbar`. Conjugation embeds `Gbar ⧸ Mbar` into `MulAut Mbar ↪ (ZMod p)ˣ`,
   which is cyclic.
4. Pulling back gives `O ◁ K ◁ G` with `|K| = 2 ^ b * p`, `K = O * ⟨t⟩` (`orderOf t = p`), and
   cyclic `P / O = ⟨xO⟩ ≅ C_{2^(a-b)}`.
5. Every element of `G` has unique normal form `y * t ^ i` (`y ∈ P`, `i : Fin p`). Up to
   isomorphism, `G` is determined by the class of `P`, a homomorphism
   `φ : P →* Multiplicative (ZMod (2 ^ (a - b)))` with kernel `O`, `conj(t)|_O ∈ MulAut O`,
   `x ∈ P`, and `x⁻¹ * t * x ∈ O × Fin p`. This holds uniformly for all `0 ≤ b ≤ a`.
6. Counting via `≤ k` PC generators gives `g (2 ^ a * p) ≤ (a + 1) * 2 ^ (a ^ 2 + 3 * a) * g (2 ^ a)`.
7. For `2 ^ a ≤ p ^ 3`, we have `4 * a + 1 ≤ 3 * m`, and `p ^ 2 < 2 ^ a` gives `p ≤ 2 ^ a`.
   Combining `OMA.PC.g_le` with `higman_lower_all` reduces the target to
   `9 * a ^ 3 + 54 * a ^ 2 + 207 * a + 24 * m ^ 2 ≤ 4 * m ^ 3`, which holds for all `a ≥ 189`.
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

noncomputable section ReusedBurnside

open scoped MonoidAlgebra
open Module Representation

namespace OMA.BurnsidePaQb

/-!
Section 1: In a finite nonabelian simple group whose order has at most two distinct prime
divisors, there exists a non-identity element whose conjugacy class has prime-power size `p^r`
with `r ≥ 1`.
-/

lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

lemma not_card_prime_pow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k : ℕ) (hp : p.Prime)
    (hcard : Nat.card S = p ^ k) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p S := IsPGroup.of_card hcard
  have hbot_lt : ⊥ < Subgroup.center S := hP.bot_lt_center
  have htop : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
      hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  have hb : b ∈ Subgroup.center S := htop ▸ Subgroup.mem_top b
  exact Subgroup.mem_center_iff.mp hb a

lemma exists_conjClass_prime_pow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (h2p : ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
      p ∣ Nat.card S → q ∣ Nat.card S → r ∣ Nat.card S → p = q ∨ p = r ∨ q = r) :
    ∃ (p r : ℕ) (g₀ : S), p.Prime ∧ 1 ≤ r ∧ g₀ ≠ 1 ∧
      Nat.card {x : S // ∃ s : S, s * g₀ * s⁻¹ = x} = p ^ r := by
  classical
  have hgt1 : 1 < Nat.card S := Finite.one_lt_card
  let p := (Nat.card S).minFac
  have hp : p.Prime := Nat.minFac_prime hgt1.ne'
  have hp_dvd : p ∣ Nat.card S := Nat.minFac_dvd _
  let a := (Nat.card S).factorization p
  have hpa_dvd : p ^ a ∣ Nat.card S := Nat.ordProj_dvd _ _
  obtain ⟨m, hm_mul⟩ := hpa_dvd
  have hm0 : 0 < m := by
    have hpos : 0 < Nat.card S := by omega
    rw [hm_mul] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  have hm_gt1 : 1 < m := by
    by_contra hle1
    have hm1 : m = 1 := by omega
    rw [hm1, mul_one] at hm_mul
    exact not_card_prime_pow hnc p a hp hm_mul
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime hm_gt1.ne'
  have hq_dvd_m : q ∣ m := Nat.minFac_dvd m
  have hq_dvd_S : q ∣ Nat.card S := hm_mul.symm ▸ dvd_mul_of_dvd_right hq_dvd_m _
  have hm_eq_div : m = Nat.card S / p ^ a := by
    rw [hm_mul, Nat.mul_div_cancel_left m (Nat.pow_pos hp.pos)]
  have hnot_p_m : ¬ p ∣ m := by
    rw [hm_eq_div]
    exact Nat.not_dvd_ordCompl hp (by omega)
  have hqp_ne : q ≠ p := fun h => hnot_p_m (h ▸ hq_dvd_m)
  -- Every prime factor of `m` is `q`
  have hm_pow_q : ∃ b : ℕ, 1 ≤ b ∧ m = q ^ b := by
    let b := m.factorization q
    have hqb_dvd : q ^ b ∣ m := Nat.ordProj_dvd m q
    obtain ⟨u, hu_mul⟩ := hqb_dvd
    have hu0 : 0 < u := Nat.pos_of_mul_pos_left (hu_mul ▸ hm0)
    have hu_eq1 : u = 1 := by
      by_contra hu_ne1
      have hu_gt1 : 1 < u := by omega
      let r := u.minFac
      have hr : r.Prime := Nat.minFac_prime hu_gt1.ne'
      have hr_dvd_u : r ∣ u := Nat.minFac_dvd u
      have hr_dvd_m : r ∣ m := hu_mul.symm ▸ dvd_mul_of_dvd_right hr_dvd_u _
      have hr_dvd_S : r ∣ Nat.card S := hm_mul.symm ▸ dvd_mul_of_dvd_right hr_dvd_m _
      have hu_eq_div : u = m / q ^ b := by
        rw [hu_mul, Nat.mul_div_cancel_left u (Nat.pow_pos hq.pos)]
      have hnot_q_u : ¬ q ∣ u := by
        rw [hu_eq_div]
        exact Nat.not_dvd_ordCompl hq (by omega)
      rcases h2p p q r hp hq hr hp_dvd hq_dvd_S hr_dvd_S with hpq | hpr | hqr
      · exact hqp_ne hpq.symm
      · exact hnot_p_m (hpr ▸ hr_dvd_m)
      · exact hnot_q_u (hqr ▸ hr_dvd_u)
    rw [hu_eq1, mul_one] at hu_mul
    have hb_ge1 : 1 ≤ b := by
      by_contra hb0; have hbz : b = 0 := by omega
      rw [hbz, pow_zero] at hu_mul; omega
    exact ⟨b, hb_ge1, hu_mul⟩
  obtain ⟨b, hb_ge1, hm_eq⟩ := hm_pow_q
  have hS_card : Nat.card S = p ^ a * q ^ b := hm_mul.trans (by rw [hm_eq])
  have : Fact q.Prime := ⟨hq⟩
  let Q : Sylow q S := Classical.arbitrary (Sylow q S)
  have hnot_q_pa : ¬ q ∣ p ^ a := fun hqp =>
    hqp_ne ((hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hqp)).resolve_left hq.ne_one)
  have hQ_card : Nat.card Q = q ^ b := by
    rw [Q.card_eq_multiplicity, hS_card,
      Nat.factorization_mul (pow_pos hp.pos a).ne' (pow_pos hq.pos b).ne',
      Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot_q_pa,
      hq.factorization_pow, zero_add, Finsupp.single_eq_same]
  have hQ_gt1 : 1 < Nat.card Q.toSubgroup := by
    rw [show Nat.card Q.toSubgroup = q ^ b from hQ_card]
    calc 1 < q ^ 1 := by rw [pow_one]; exact hq.one_lt
      _ ≤ q ^ b := Nat.pow_le_pow_right hq.pos hb_ge1
  have : Nontrivial Q.toSubgroup := Finite.one_lt_card_iff_nontrivial.mp hQ_gt1
  have hZ_gt : ⊥ < Subgroup.center Q.toSubgroup := Q.isPGroup'.bot_lt_center
  obtain ⟨gQ, hgQ_mem, hgQ_ne1⟩ : ∃ gQ : Q.toSubgroup, gQ ∈ Subgroup.center Q.toSubgroup ∧ gQ ≠ 1 := by
    by_contra! hall
    exact hZ_gt.ne' (eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (hall x hx))
  let g₀ : S := gQ.1
  have hg₀_ne1 : g₀ ≠ 1 := fun h => hgQ_ne1 (Subtype.ext h)
  let C_g := Subgroup.centralizer ({g₀} : Set S)
  have hQ_le_Cg : Q.toSubgroup ≤ C_g := by
    intro x hx
    refine Subgroup.mem_centralizer_iff.mpr fun y hy => ?_
    rw [Set.mem_singleton_iff.mp hy]
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hgQ_mem ⟨x, hx⟩).symm
  let Cls := {x : S // ∃ s : S, s * g₀ * s⁻¹ = x}
  let φ_orb : S ⧸ C_g → Cls :=
    Quotient.lift (fun s => ⟨s * g₀ * s⁻¹, ⟨s, rfl⟩⟩) (by
      intro s₁ s₂ hrel
      have hmem : s₁⁻¹ * s₂ ∈ C_g := QuotientGroup.leftRel_apply.mp hrel
      have hcomm : g₀ * (s₁⁻¹ * s₂) = (s₁⁻¹ * s₂) * g₀ :=
        Subgroup.mem_centralizer_iff.mp hmem g₀ rfl
      apply Subtype.ext; dsimp
      calc s₁ * g₀ * s₁⁻¹ = s₁ * ((s₁⁻¹ * s₂) * g₀ * (s₂⁻¹ * s₁)) * s₁⁻¹ := by
            have h1 : (s₁⁻¹ * s₂) * g₀ * (s₂⁻¹ * s₁) = g₀ := by
              calc (s₁⁻¹ * s₂) * g₀ * (s₂⁻¹ * s₁) = g₀ * (s₁⁻¹ * s₂) * (s₂⁻¹ * s₁) := by rw [← hcomm]
                _ = g₀ := by group
            rw [h1]
        _ = s₂ * g₀ * s₂⁻¹ := by group)
  have hφ_bij : Function.Bijective φ_orb := by
    refine ⟨?_, fun ⟨x, s, hs⟩ => ⟨QuotientGroup.mk s, Subtype.ext hs⟩⟩
    intro q₁ q₂ hq12
    obtain ⟨s₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨s₂, rfl⟩ := Quotient.exists_rep q₂
    have heq : s₁ * g₀ * s₁⁻¹ = s₂ * g₀ * s₂⁻¹ := congrArg Subtype.val hq12
    apply QuotientGroup.eq.mpr
    refine Subgroup.mem_centralizer_iff.mpr fun y hy => ?_
    rw [Set.mem_singleton_iff.mp hy]
    calc g₀ * (s₁⁻¹ * s₂) = s₁⁻¹ * (s₁ * g₀ * s₁⁻¹) * s₂ := by group
      _ = s₁⁻¹ * (s₂ * g₀ * s₂⁻¹) * s₂ := by rw [heq]
      _ = (s₁⁻¹ * s₂) * g₀ := by group
  have hCls_card : Nat.card Cls = C_g.index :=
    (Nat.card_congr (Equiv.ofBijective φ_orb hφ_bij)).symm.trans C_g.index_eq_card.symm
  have hqb_dvd_Cg : q ^ b ∣ Nat.card C_g := by
    have hd := Subgroup.card_dvd_of_le hQ_le_Cg
    rwa [show Nat.card Q.toSubgroup = q ^ b from hQ_card] at hd
  obtain ⟨k_c, hCg_eq⟩ := hqb_dvd_Cg
  have hmul_Cg := C_g.index_mul_card
  rw [← hCls_card, hCg_eq, hS_card] at hmul_Cg
  have hCls_dvd_pa : Nat.card Cls ∣ p ^ a := ⟨k_c, by
    have h1 : (Nat.card Cls * k_c) * q ^ b = p ^ a * q ^ b := by linarith
    exact (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hq.pos) h1).symm⟩
  obtain ⟨r, _, hCls_pr⟩ := (Nat.dvd_prime_pow hp).mp hCls_dvd_pa
  have hr_ge1 : 1 ≤ r := by
    by_contra hr0
    have hrz : r = 0 := by omega
    rw [hrz, pow_zero] at hCls_pr
    have hidx1 : C_g.index = 1 := hCls_card.symm.trans hCls_pr
    have hCg_top : C_g = ⊤ := Subgroup.index_eq_one.mp hidx1
    have hg0_Z : g₀ ∈ Subgroup.center S := by
      refine Subgroup.mem_center_iff.mpr fun s => ?_
      have hs_mem : s ∈ C_g := hCg_top ▸ Subgroup.mem_top s
      exact (Subgroup.mem_centralizer_iff.mp hs_mem g₀ rfl).symm
    have hZ_bot : Subgroup.center S = ⊥ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance with hb | ht
      · exact hb
      · exfalso; apply hnc; refine ⟨⟨fun x y => ?_⟩⟩
        exact Subgroup.mem_center_iff.mp (ht ▸ Subgroup.mem_top y) x
    rw [hZ_bot, Subgroup.mem_bot] at hg0_Z
    exact hg₀_ne1 hg0_Z
  exact ⟨p, r, g₀, hp, hr_ge1, hg₀_ne1, hCls_pr⟩

/-!
Section 2: Direct-sum / complement trace & intertwining helpers, and cyclic restriction
showing `σ.character g = ∑ i, ζ i` with `ζ i ^ N = 1` and rigidity `∀ i, ζ i = α → σ g = α • id`.
-/

lemma subsingleton_of_finrank_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (h : Module.finrank ℂ V = 0) : Subsingleton V :=
  (Module.finrank_zero_iff (R := ℂ) (M := V)).mp h

lemma trace_eq_zero_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Subsingleton V] (f : V →ₗ[ℂ] V) : LinearMap.trace ℂ V f = 0 := by
  have hf : f = 0 := Subsingleton.elim f 0
  rw [hf, map_zero]

lemma subrep_prod_equiv {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {W₁ W₂ : Subrepresentation ρ} (hc : IsCompl W₁ W₂) :
    Nonempty ((W₁.toRepresentation.prod W₂.toRepresentation).Equiv ρ) := by
  have hc_sub : IsCompl W₁.toSubmodule W₂.toSubmodule :=
    IsCompl.mk
      (by rw [disjoint_iff, ← Subrepresentation.toSubmodule_inf, hc.disjoint.eq_bot]; rfl)
      (by rw [codisjoint_iff, ← Subrepresentation.toSubmodule_sup, hc.codisjoint.eq_top]; rfl)
  let e : (W₁.toSubmodule × W₂.toSubmodule) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl _ _ hc_sub
  refine ⟨Representation.Equiv.mk e (fun g => ?_)⟩
  apply LinearMap.ext
  rintro ⟨u₁, u₂⟩
  change (W₁.toRepresentation g u₁ : V) + (W₂.toRepresentation g u₂ : V) = ρ g (u₁.1 + u₂.1)
  rw [map_add]
  rfl

lemma char_prod_eq {G V₁ V₂ : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) (g : G) :
    (ρ₁.prod ρ₂).character g = ρ₁.character g + ρ₂.character g := by
  unfold Representation.character
  exact LinearMap.trace_prodMap' (ρ₁ g) (ρ₂ g)

lemma subrep_isCompl_char_add {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V} {W₁ W₂ : Subrepresentation ρ}
    (hc : IsCompl W₁ W₂) (g : G) :
    ρ.character g = W₁.toRepresentation.character g + W₂.toRepresentation.character g := by
  obtain ⟨φ⟩ := subrep_prod_equiv hc
  rw [← Representation.char_iso φ, char_prod_eq]

lemma subrep_isCompl_finrank_add {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V} {W₁ W₂ : Subrepresentation ρ}
    (hc : IsCompl W₁ W₂) :
    Module.finrank ℂ V = Module.finrank ℂ W₁.toSubmodule + Module.finrank ℂ W₂.toSubmodule := by
  obtain ⟨φ⟩ := subrep_prod_equiv hc
  rw [← φ.toLinearEquiv.finrank_eq, Module.finrank_prod]

lemma char_sum_roots_of_comm {H : Type*} [CommGroup H] [Finite H]
    (n : ℕ) :
    ∀ (W : Type*) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (τ : Representation ℂ H W), Module.finrank ℂ W = n →
      ∀ (h₀ : H) (N : ℕ), h₀ ^ N = 1 →
        ∃ ζ : Fin n → ℂ, (∀ i, ζ i ^ N = 1) ∧
          τ.character h₀ = ∑ i, ζ i ∧
          (∀ α : ℂ, (∀ i, ζ i = α) → τ h₀ = α • LinearMap.id) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ τ hdim h₀ N hh₀N
    by_cases hn0 : n = 0
    · subst hn0
      have : Subsingleton W := subsingleton_of_finrank_eq_zero hdim
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_, fun α _ => ?_⟩
      · simp [Representation.character, trace_eq_zero_of_subsingleton]
      · ext x; exact Subsingleton.elim _ _
    · have hn_pos : 0 < Module.finrank ℂ W := by omega
      have : Nontrivial W := Module.nontrivial_of_finrank_pos hn_pos
      by_cases hirr : IsIrreducible τ
      · have : IsIrreducible τ := hirr
        have hdim1 : Module.finrank ℂ W = 1 :=
          IsIrreducible.finrank_eq_one_of_isMulCommutative τ
        have hn1 : n = 1 := hdim.symm.trans hdim1
        subst hn1
        let f_h0 : IntertwiningMap τ τ :=
          (τ h₀).intertwiningMap_of_isIntertwiningMap τ τ (fun h v => by
            change (τ h₀ * τ h) v = (τ h * τ h₀) v
            rw [← map_mul, ← map_mul, mul_comm])
        obtain ⟨ζ₀, hζ₀⟩ :=
          (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := τ)).2 f_h0
        have hτ_eq : τ h₀ = ζ₀ • LinearMap.id := by
          ext v
          have hv := congrArg (fun φ : IntertwiningMap τ τ => φ v) hζ₀.symm
          simpa [f_h0, Algebra.algebraMap_eq_smul_one] using hv
        obtain ⟨v₀, hv₀⟩ := exists_ne (0 : W)
        have hζN : ζ₀ ^ N = 1 := by
          have hpow : ∀ k : ℕ, (τ h₀ ^ k) v₀ = (ζ₀ ^ k) • v₀ := by
            intro k; induction k with
            | zero => simp
            | succ k hk =>
              rw [pow_succ', Module.End.mul_apply, hk, hτ_eq, LinearMap.smul_apply,
                LinearMap.id_apply, smul_smul, ← pow_succ']
          have h1 := hpow N
          rw [← map_pow, hh₀N, map_one, Module.End.one_apply] at h1
          have hsub : (ζ₀ ^ N - 1) • v₀ = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)
        refine ⟨fun _ => ζ₀, fun _ => hζN, ?_, fun α hα => ?_⟩
        · rw [Representation.character, hτ_eq, LinearMap.map_smul, LinearMap.trace_id,
            hdim1, Nat.cast_one, smul_eq_mul, mul_one, Fin.sum_univ_one]
        · have h0 := hα 0; dsimp at h0; rw [hτ_eq, h0]
      · have hnot_simple : ¬ IsSimpleOrder (Subrepresentation τ) := hirr
        rw [isSimpleOrder_iff] at hnot_simple
        have hbot_ne_top : (⊥ : Subrepresentation τ) ≠ ⊤ := by
          intro hbt
          obtain ⟨v, hv⟩ := exists_ne (0 : W)
          have hmem : v ∈ (⊤ : Subrepresentation τ) := trivial
          rw [← hbt] at hmem
          exact hv hmem
        have hex_sub : ∃ W₁ : Subrepresentation τ, W₁ ≠ ⊥ ∧ W₁ ≠ ⊤ := by
          by_contra! hall
          exact hnot_simple ⟨⟨⟨⊥, ⊤, hbot_ne_top⟩⟩, fun a => by
            by_cases hb : a = ⊥
            · exact Or.inl hb
            · exact Or.inr (hall a hb)⟩
        obtain ⟨W₁, hW₁_ne_bot, hW₁_ne_top⟩ := hex_sub
        have : NeZero (Nat.card H : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
        obtain ⟨W₂, hc⟩ := ComplementedLattice.exists_isCompl W₁
        have hsum_dim := subrep_isCompl_finrank_add hc
        let d₁ := Module.finrank ℂ W₁.toSubmodule
        let d₂ := Module.finrank ℂ W₂.toSubmodule
        have hd1_pos : 0 < d₁ := by
          by_contra hd10
          have hsub1 : Subsingleton W₁.toSubmodule := subsingleton_of_finrank_eq_zero (by omega)
          apply hW₁_ne_bot
          ext x
          constructor
          · intro hx
            have heq : (⟨x, hx⟩ : W₁.toSubmodule) = 0 := Subsingleton.elim _ _
            exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val heq)
          · intro hx; rw [(Submodule.mem_bot ℂ).mp hx]; exact W₁.toSubmodule.zero_mem
        have hd2_pos : 0 < d₂ := by
          by_contra hd20
          have hsub2 : Subsingleton W₂.toSubmodule := subsingleton_of_finrank_eq_zero (by omega)
          have hW2_bot : W₂ = ⊥ := by
            ext x; constructor
            · intro hx
              have heq : (⟨x, hx⟩ : W₂.toSubmodule) = 0 := Subsingleton.elim _ _
              exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val heq)
            · intro hx; rw [(Submodule.mem_bot ℂ).mp hx]; exact W₂.toSubmodule.zero_mem
          have hsup := hc.codisjoint.eq_top
          rw [hW2_bot, sup_bot_eq] at hsup
          exact hW₁_ne_top hsup
        have hd1_lt : d₁ < n := by omega
        have hd2_lt : d₂ < n := by omega
        obtain ⟨ζ₁, hζ₁N, hchar₁, hrig₁⟩ :=
          ih d₁ hd1_lt W₁.toSubmodule W₁.toRepresentation rfl h₀ N hh₀N
        obtain ⟨ζ₂, hζ₂N, hchar₂, hrig₂⟩ :=
          ih d₂ hd2_lt W₂.toSubmodule W₂.toRepresentation rfl h₀ N hh₀N
        have hdn : d₁ + d₂ = n := hsum_dim.symm.trans hdim
        let eFin : Fin n ≃ Fin d₁ ⊕ Fin d₂ := (finCongr hdn.symm).trans finSumFinEquiv.symm
        refine ⟨fun i => Sum.elim ζ₁ ζ₂ (eFin i), ?_, ?_, ?_⟩
        · intro i
          dsimp
          cases eFin i with
          | inl i₁ => exact hζ₁N i₁
          | inr i₂ => exact hζ₂N i₂
        · rw [subrep_isCompl_char_add hc h₀, hchar₁, hchar₂]
          have hsum_elim : (∑ x : Fin d₁ ⊕ Fin d₂, Sum.elim ζ₁ ζ₂ x) =
              (∑ i₁ : Fin d₁, ζ₁ i₁) + ∑ i₂ : Fin d₂, ζ₂ i₂ := Fintype.sum_sum_type _
          rw [← hsum_elim]
          exact (Equiv.sum_comp eFin (Sum.elim ζ₁ ζ₂)).symm
        · intro α hα
          have hα₁ : ∀ i₁, ζ₁ i₁ = α := fun i₁ => by
            have := hα (eFin.symm (Sum.inl i₁))
            simpa using this
          have hα₂ : ∀ i₂, ζ₂ i₂ = α := fun i₂ => by
            have := hα (eFin.symm (Sum.inr i₂))
            simpa using this
          have hr₁ := hrig₁ α hα₁
          have hr₂ := hrig₂ α hα₂
          ext v
          have hsup_top : W₁.toSubmodule ⊔ W₂.toSubmodule = ⊤ := by
            rw [← Subrepresentation.toSubmodule_sup, hc.codisjoint.eq_top]; rfl
          have hv_mem : v ∈ W₁.toSubmodule ⊔ W₂.toSubmodule := hsup_top ▸ Submodule.mem_top
          obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hv_mem
          have hu1_eq : τ h₀ u₁ = α • u₁ :=
            congrArg Subtype.val (LinearMap.congr_fun hr₁ ⟨u₁, hu₁⟩)
          have hu2_eq : τ h₀ u₂ = α • u₂ :=
            congrArg Subtype.val (LinearMap.congr_fun hr₂ ⟨u₂, hu₂⟩)
          rw [map_add, hu1_eq, hu2_eq, LinearMap.smul_apply, LinearMap.id_apply, smul_add]

lemma rep_char_roots_of_unity {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G V) (g : G) :
    ∃ ζ : Fin (Module.finrank ℂ V) → ℂ,
      (∀ i, ζ i ^ Fintype.card G = 1) ∧
      σ.character g = ∑ i, ζ i ∧
      (∀ α : ℂ, (∀ i, ζ i = α) → σ g = α • LinearMap.id) := by
  let H := Subgroup.zpowers g
  let _ : CommGroup H :=
    { H.toGroup with
      mul_comm := fun a b => by
        obtain ⟨na, hna⟩ := Subgroup.mem_zpowers_iff.mp a.2
        obtain ⟨nb, hnb⟩ := Subgroup.mem_zpowers_iff.mp b.2
        apply Subtype.ext; simp only [Subgroup.coe_mul]
        rw [← hna, ← hnb, ← zpow_add, add_comm, zpow_add] }
  let τ : Representation ℂ H V := σ.comp H.subtype
  let h₀ : H := ⟨g, Subgroup.mem_zpowers g⟩
  have hh₀N : h₀ ^ Fintype.card G = 1 := Subtype.ext (pow_card_eq_one (x := g))
  obtain ⟨ζ, hζN, hchar, hrig⟩ := char_sum_roots_of_comm (Module.finrank ℂ V) V τ rfl h₀ (Fintype.card G) hh₀N
  exact ⟨ζ, hζN, hchar, hrig⟩

lemma isIntegral_root_of_unity {z : ℂ} {N : ℕ} (hN : 0 < N) (hz : z ^ N = 1) :
    IsIntegral ℤ z := by
  refine ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 hN.ne', ?_⟩
  simp [hz]

lemma isIntegral_character {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G V) (g : G) : IsIntegral ℤ (σ.character g) := by
  obtain ⟨ζ, hζN, hchar, _⟩ := rep_char_roots_of_unity σ g
  rw [hchar]
  exact (integralClosure ℤ ℂ).sum_mem fun i _ =>
    isIntegral_root_of_unity Fintype.card_pos (hζN i)

/-!
Section 3: Kronecker's theorem + `Complex.normSq` rigidity: if `α = (∑ ζ_i) / d` (`d ≥ 1`) is
an algebraic integer with `ζ_i ^ N = 1`, then either `∑ ζ_i = 0` or `∀ i, ζ_i = α`.
-/

lemma norm_eq_one_of_pow_eq_one {z : ℂ} {N : ℕ} (hN : 0 < N) (hz : z ^ N = 1) : ‖z‖ = 1 := by
  have h1 : ‖z‖ ^ N = 1 := by rw [← norm_pow, hz, norm_one]
  have hnn : 0 ≤ ‖z‖ := norm_nonneg z
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖z‖ ^ N < 1 ^ N := pow_lt_pow_left₀ hlt hnn hN.ne'
    rw [one_pow] at this; linarith
  · have : 1 ^ N < ‖z‖ ^ N := pow_lt_pow_left₀ hgt zero_le_one hN.ne'
    rw [one_pow] at this; linarith

lemma sum_roots_div_eq_zero_or_all_eq {d N : ℕ} (hd : 1 ≤ d) (hN : 0 < N)
    (ζ : Fin d → ℂ) (hζ : ∀ i, ζ i ^ N = 1)
    (hint : IsIntegral ℤ ((∑ i, ζ i) / (d : ℂ))) :
    (∑ i, ζ i) = 0 ∨ ∃ α : ℂ, ∀ i, ζ i = α := by
  classical
  by_cases hsum0 : ∑ i, ζ i = 0
  · exact Or.inl hsum0
  · right
    let α : ℂ := (∑ i, ζ i) / (d : ℂ)
    have hd_ne0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hα_ne0 : α ≠ 0 := div_ne_zero hsum0 hd_ne0
    let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range ζ)
    have hζ_alg : ∀ i : Fin d, IsIntegral ℚ (ζ i) := fun i =>
      IsIntegral.tower_top (R := ℤ) (isIntegral_root_of_unity hN (hζ i))
    have : FiniteDimensional ℚ K := by
      let S_fin : Finset ℂ := Finset.univ.image ζ
      have hrange_eq : Set.range ζ = (S_fin : Set ℂ) := by
        ext x; simp [S_fin]
      change FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range ζ))
      rw [hrange_eq]
      exact IntermediateField.finiteDimensional_adjoin fun z hz => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        exact hζ_alg i
    have : NumberField K := {}
    let ζK : Fin d → K := fun i => ⟨ζ i, IntermediateField.subset_adjoin ℚ (Set.range ζ) ⟨i, rfl⟩⟩
    let αK : K := (∑ i, ζK i) / (d : K)
    have hval_α : (αK : ℂ) = α := by
      dsimp [αK, α, ζK]
      push_cast
      rfl
    have hαK_ne0 : αK ≠ 0 := fun h => hα_ne0 (by rw [← hval_α, h]; rfl)
    have hint_K : IsIntegral ℤ αK := by
      obtain ⟨P, hP_monic, hP_eval⟩ := hint
      refine ⟨P, hP_monic, ?_⟩
      apply Subtype.ext
      let φK : K →+* ℂ := K.val.toRingHom
      change φK (Polynomial.eval₂ (algebraMap ℤ K) αK P) = 0
      have hhom : φK.comp (algebraMap ℤ K) = algebraMap ℤ ℂ :=
        RingHom.eq_intCast' _
      have hmap : φK (Polynomial.eval₂ (algebraMap ℤ K) αK P) =
          Polynomial.eval₂ (algebraMap ℤ ℂ) (φK αK) P := by
        rw [← hhom]
        exact Polynomial.hom_eval₂ P (algebraMap ℤ K) φK αK
      have hφK_α : φK αK = α := hval_α
      rw [hmap, hφK_α]
      exact hP_eval
    have hconj_le1 : ∀ φ : K →+* ℂ, ‖φ αK‖ ≤ 1 := by
      intro φ
      have hφ_α : φ αK = (∑ i, φ (ζK i)) / (d : ℂ) := by
        simp [αK, map_div₀, map_sum, map_natCast]
      rw [hφ_α, norm_div, Complex.norm_natCast]
      have hsum_le : ‖∑ i, φ (ζK i)‖ ≤ d := by
        calc ‖∑ i, φ (ζK i)‖ ≤ ∑ i : Fin d, ‖φ (ζK i)‖ := norm_sum_le _ _
          _ = ∑ _i : Fin d, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hp1 : (φ (ζK i)) ^ N = 1 := by
                rw [← map_pow]
                have hK1 : ζK i ^ N = 1 := Subtype.ext (by simp [ζK, hζ i])
                rw [hK1, map_one]
              exact norm_eq_one_of_pow_eq_one hN hp1
          _ = d := by simp
      exact (div_le_one (by positivity : (0 : ℝ) < d)).mpr hsum_le
    obtain ⟨m, hm_pos, hαK_pow⟩ :=
      NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hαK_ne0 hint_K hconj_le1
    have hα_pow : α ^ m = 1 := by
      have := congrArg (K.val : K → ℂ) hαK_pow
      simpa [hval_α] using this
    have hα_norm1 : ‖α‖ = 1 := norm_eq_one_of_pow_eq_one hm_pos hα_pow
    have hα_sq1 : Complex.normSq α = 1 := by
      rw [Complex.normSq_eq_norm_sq, hα_norm1, one_pow]
    have hζ_sq1 : ∀ i, Complex.normSq (ζ i) = 1 := fun i => by
      rw [Complex.normSq_eq_norm_sq, norm_eq_one_of_pow_eq_one hN (hζ i), one_pow]
    have hsum_eq : ∑ i, ζ i = (d : ℂ) * α := by
      dsimp [α]; rw [mul_div_cancel₀ _ hd_ne0]
    have hsum_re : (∑ i, (ζ i).re) = (d : ℝ) * α.re := by
      have := congrArg Complex.re hsum_eq
      simpa [Complex.re_sum] using this
    have hsum_im : (∑ i, (ζ i).im) = (d : ℝ) * α.im := by
      have := congrArg Complex.im hsum_eq
      simpa [Complex.im_sum] using this
    have hα_re_im : α.re * α.re + α.im * α.im = 1 := by
      simpa [Complex.normSq_apply] using hα_sq1
    refine ⟨α, fun i₀ => ?_⟩
    have hterm_nn : ∀ i : Fin d, 0 ≤ Complex.normSq (ζ i - α) := fun i => Complex.normSq_nonneg _
    have hsum_sq_zero : ∑ i : Fin d, Complex.normSq (ζ i - α) = 0 := by
      have hexpand : ∀ i : Fin d, Complex.normSq (ζ i - α) =
          Complex.normSq (ζ i) + Complex.normSq α - 2 * ((ζ i).re * α.re + (ζ i).im * α.im) := by
        intro i; simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
      simp_rw [hexpand, hζ_sq1, hα_sq1]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hconst : ∑ _i : Fin d, (1 : ℝ) = (d : ℝ) := by simp
      rw [hconst, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        hsum_re, hsum_im]
      calc (d : ℝ) + d - 2 * ((d : ℝ) * α.re * α.re + (d : ℝ) * α.im * α.im)
          = 2 * (d : ℝ) * (1 - (α.re * α.re + α.im * α.im)) := by ring
        _ = 0 := by rw [hα_re_im, sub_self, mul_zero]
    have hi0_zero : Complex.normSq (ζ i₀ - α) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm_nn i).mp hsum_sq_zero i₀ (Finset.mem_univ i₀)
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hi0_zero)

/-!
Section 4: Burnside's character lemma for a simple group `S`: if `|Cls(g₀)| = p^r` (`g₀ ≠ 1`)
and `σ` is an irreducible representation of `S` with `¬ p ∣ finrank ℂ V` and `σ.character g₀ ≠ 0`,
then `σ` is trivial.
-/

lemma isTrivial_of_coprime_conjClass {S V : Type*} [Group S] [Fintype S] [IsSimpleGroup S]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hnc : ¬ IsMulCommutative S) {g₀ : S} (hg₀_ne1 : g₀ ≠ 1) {p r : ℕ} (hp : p.Prime)
    (hCls_card : Nat.card {x : S // ∃ s : S, s * g₀ * s⁻¹ = x} = p ^ r)
    (σ : Representation ℂ S V) [IsIrreducible σ]
    (hnot_dvd : ¬ p ∣ Module.finrank ℂ V) (hchar_ne0 : σ.character g₀ ≠ 0) :
    ∀ s : S, σ s = LinearMap.id := by
  classical
  let Cls := {x : S // ∃ s : S, s * g₀ * s⁻¹ = x}
  let _ : Fintype Cls := Fintype.ofFinite Cls
  have hCls_fin : Fintype.card Cls = p ^ r := by rw [← Nat.card_eq_fintype_card, hCls_card]
  let d := Module.finrank ℂ V
  have hd_pos : 0 < d := by
    by_contra hd0
    have : Subsingleton V := subsingleton_of_finrank_eq_zero (by omega)
    rw [Representation.character, trace_eq_zero_of_subsingleton] at hchar_ne0
    exact hchar_ne0 rfl
  let z_map : V →ₗ[ℂ] V := ∑ x : Cls, σ x.1
  have hz_comm : ∀ (s : S) (v : V), z_map (σ s v) = σ s (z_map v) := by
    intro s v
    simp only [z_map, LinearMap.sum_apply, map_sum]
    let conjS : Cls ≃ Cls :=
      { toFun := fun x =>
          ⟨s * x.1 * s⁻¹, by obtain ⟨u, hu⟩ := x.2; exact ⟨s * u, by rw [← hu]; group⟩⟩
        invFun := fun x =>
          ⟨s⁻¹ * x.1 * s, by obtain ⟨u, hu⟩ := x.2; exact ⟨s⁻¹ * u, by rw [← hu]; group⟩⟩
        left_inv := fun x => by apply Subtype.ext; dsimp; group
        right_inv := fun x => by apply Subtype.ext; dsimp; group }
    conv_lhs => rw [← Equiv.sum_comp conjS]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [conjS]
    have hmul : s * x.1 * s⁻¹ * s = s * x.1 := by group
    change (σ (s * x.1 * s⁻¹) * σ s) v = (σ s * σ x.1) v
    rw [← map_mul, ← map_mul, hmul]
  let z_int : IntertwiningMap σ σ := z_map.intertwiningMap_of_isIntertwiningMap σ σ hz_comm
  obtain ⟨ω, hω_eq⟩ :=
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := σ)).2 z_int
  have hz_scalar : z_map = ω • LinearMap.id := by
    ext v
    have hv := congrArg (fun φ : IntertwiningMap σ σ => φ v) hω_eq.symm
    simpa [z_int, Algebra.algebraMap_eq_smul_one] using hv
  have hω_int : IsIntegral ℤ ω := by
    let S_img : Finset (V →ₗ[ℂ] V) := Finset.univ.image (fun s : S => σ s)
    let N_sub : Submodule ℤ (V →ₗ[ℂ] V) := Submodule.span ℤ (S_img : Set (V →ₗ[ℂ] V))
    have hN_fg : N_sub.FG := ⟨S_img, rfl⟩
    have hN_ne_bot : N_sub ≠ ⊥ := by
      intro hbot
      have hid_mem : (LinearMap.id : V →ₗ[ℂ] V) ∈ N_sub := by
        have h1 : σ 1 = LinearMap.id := map_one σ
        rw [← h1]
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩))
      rw [hbot, Submodule.mem_bot] at hid_mem
      have : Nontrivial V := Module.nontrivial_of_finrank_pos hd_pos
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact hv (by simpa using congrArg (fun f : V →ₗ[ℂ] V => f v) hid_mem)
    refine isIntegral_of_smul_mem_submodule N_sub hN_ne_bot hN_fg ω (fun n hn => ?_)
    refine Submodule.span_induction (p := fun n _ => ω • n ∈ N_sub)
      (fun f hf => ?_) (by simp) (fun a b _ _ ha hb => by rw [smul_add]; exact N_sub.add_mem ha hb)
      (fun k a _ ha => by rw [smul_comm]; exact N_sub.smul_mem k ha) hn
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hf
    have hsmul_eq : ω • σ s = ∑ x : Cls, σ (x.1 * s) := by
      ext v
      simp only [LinearMap.smul_apply, LinearMap.sum_apply]
      have h1 := congrArg (fun f : V →ₗ[ℂ] V => f (σ s v)) hz_scalar.symm
      simp only [z_map, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun x _ => ?_
      change (σ x.1 * σ s) v = σ (x.1 * s) v
      rw [map_mul]
    rw [hsmul_eq]
    exact N_sub.sum_mem fun x _ =>
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x.1 * s, Finset.mem_univ _, rfl⟩))
  have htrace_eq : ((p ^ r : ℕ) : ℂ) * σ.character g₀ = (d : ℂ) * ω := by
    have ht := congrArg (LinearMap.trace ℂ V) hz_scalar
    rw [LinearMap.map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm ω (d : ℂ)] at ht
    rw [← ht]
    dsimp [z_map]
    rw [map_sum]
    have hchar_const : ∀ x : Cls, LinearMap.trace ℂ V (σ x.1) = σ.character g₀ := by
      rintro ⟨x, s, rfl⟩
      exact σ.char_conj g₀ s
    simp_rw [hchar_const, Finset.sum_const, Finset.card_univ, hCls_fin, nsmul_eq_mul]
  have hcop : Nat.Coprime (p ^ r) d :=
    (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left r
  have hbez : ((Nat.gcd (p ^ r) d : ℕ) : ℤ) =
      (p ^ r : ℤ) * Nat.gcdA (p ^ r) d + (d : ℤ) * Nat.gcdB (p ^ r) d :=
    Nat.gcd_eq_gcd_ab (p ^ r) d
  rw [hcop, Nat.cast_one] at hbez
  have hbez_C : (1 : ℂ) = ((p ^ r : ℕ) : ℂ) * (Nat.gcdA (p ^ r) d : ℂ) +
      (d : ℂ) * (Nat.gcdB (p ^ r) d : ℂ) := by
    exact_mod_cast hbez
  have hd_ne0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hdiv_eq : σ.character g₀ / (d : ℂ) =
      (Nat.gcdA (p ^ r) d : ℂ) * ω + (Nat.gcdB (p ^ r) d : ℂ) * σ.character g₀ := by
    apply mul_left_cancel₀ hd_ne0
    rw [mul_div_cancel₀ _ hd_ne0]
    calc σ.character g₀ = 1 * σ.character g₀ := (one_mul _).symm
      _ = (((p ^ r : ℕ) : ℂ) * (Nat.gcdA (p ^ r) d : ℂ) +
            (d : ℂ) * (Nat.gcdB (p ^ r) d : ℂ)) * σ.character g₀ := by rw [← hbez_C]
      _ = (Nat.gcdA (p ^ r) d : ℂ) * (((p ^ r : ℕ) : ℂ) * σ.character g₀) +
            (d : ℂ) * ((Nat.gcdB (p ^ r) d : ℂ) * σ.character g₀) := by ring
      _ = (d : ℂ) * ((Nat.gcdA (p ^ r) d : ℂ) * ω +
            (Nat.gcdB (p ^ r) d : ℂ) * σ.character g₀) := by rw [htrace_eq]; ring
  have hdiv_int : IsIntegral ℤ (σ.character g₀ / (d : ℂ)) := by
    rw [hdiv_eq]
    exact IsIntegral.add
      (IsIntegral.mul (isIntegral_intCast (Nat.gcdA (p ^ r) d)) hω_int)
      (IsIntegral.mul (isIntegral_intCast (Nat.gcdB (p ^ r) d)) (isIntegral_character σ g₀))
  obtain ⟨ζ, hζN, hchar_ζ, hrig⟩ := rep_char_roots_of_unity σ g₀
  rw [hchar_ζ] at hdiv_int hchar_ne0
  obtain ⟨α, hα_all⟩ :=
    (sum_roots_div_eq_zero_or_all_eq hd_pos Fintype.card_pos ζ hζN hdiv_int).resolve_left hchar_ne0
  have hg₀_scalar : σ g₀ = α • LinearMap.id := hrig α hα_all
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hd_pos
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let K_sc : Subgroup S :=
    { carrier := {s : S | ∃ c : ℂ, σ s = c • LinearMap.id}
      one_mem' := ⟨1, by ext v; simp⟩
      mul_mem' := fun {a b} ⟨ca, hca⟩ ⟨cb, hcb⟩ =>
        ⟨ca * cb, by
          ext v
          rw [map_mul, Module.End.mul_apply, hcb, hca, LinearMap.smul_apply, LinearMap.id_apply,
            LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, mul_smul]⟩
      inv_mem' := fun {a} ⟨ca, hca⟩ => by
        have hca_ne0 : ca ≠ 0 := by
          intro h0; rw [h0, zero_smul] at hca
          have h1 : σ a (σ a⁻¹ v₀) = v₀ := σ.self_inv_apply a v₀
          rw [hca] at h1; simp at h1; exact hv₀ h1.symm
        refine ⟨ca⁻¹, ?_⟩
        ext v
        apply (σ.apply_bijective a).1
        rw [σ.self_inv_apply, hca]
        simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
          mul_inv_cancel₀ hca_ne0, one_smul] }
  have hK_sc_norm : K_sc.Normal :=
    ⟨fun s ⟨c, hc⟩ t => ⟨c, by
      ext v
      have h1 : σ (t * s * t⁻¹) v = σ t (σ s (σ t⁻¹ v)) := by
        simp only [map_mul, Module.End.mul_apply]
      rw [h1, hc, LinearMap.smul_apply, LinearMap.id_apply, map_smul, σ.self_inv_apply]
      rfl⟩⟩
  have hK_sc_ne_bot : K_sc ≠ ⊥ := by
    intro hbot
    have hg0_mem : g₀ ∈ K_sc := ⟨α, hg₀_scalar⟩
    rw [hbot, Subgroup.mem_bot] at hg0_mem
    exact hg₀_ne1 hg0_mem
  have hK_sc_top : K_sc = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K_sc hK_sc_norm).resolve_left hK_sc_ne_bot
  have hscalar_unique : ∀ {c₁ c₂ : ℂ}, c₁ • (LinearMap.id : V →ₗ[ℂ] V) = c₂ • LinearMap.id → c₁ = c₂ := by
    intro c₁ c₂ h
    have hv := congrArg (fun f : V →ₗ[ℂ] V => f v₀) h
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at hv
    have hsub : (c₁ - c₂) • v₀ = 0 := by rw [sub_smul, hv, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)
  let χ_hom : S →* ℂˣ :=
    { toFun := fun s =>
        let c := (hK_sc_top ▸ Subgroup.mem_top s : s ∈ K_sc).choose
        let hc : σ s = c • LinearMap.id := (hK_sc_top ▸ Subgroup.mem_top s : s ∈ K_sc).choose_spec
        let cinv := (hK_sc_top ▸ Subgroup.mem_top s⁻¹ : s⁻¹ ∈ K_sc).choose
        let hcinv : σ s⁻¹ = cinv • LinearMap.id := (hK_sc_top ▸ Subgroup.mem_top s⁻¹ : s⁻¹ ∈ K_sc).choose_spec
        ⟨c, cinv, hscalar_unique (by
            ext v
            have h1 := σ.self_inv_apply s v
            rw [hc, hcinv, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smul_apply,
              LinearMap.id_apply, smul_smul] at h1
            simp only [LinearMap.smul_apply, LinearMap.id_apply, one_smul]
            exact h1),
          hscalar_unique (by
            ext v
            have h1 := σ.inv_self_apply s v
            rw [hc, hcinv, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smul_apply,
              LinearMap.id_apply, smul_smul] at h1
            simp only [LinearMap.smul_apply, LinearMap.id_apply, one_smul]
            exact h1)⟩
      map_one' := by
        ext; dsimp
        exact hscalar_unique (by
          rw [← (hK_sc_top ▸ Subgroup.mem_top (1 : S) : (1 : S) ∈ K_sc).choose_spec, map_one, one_smul]
          rfl)
      map_mul' := fun a b => by
        ext; dsimp
        exact hscalar_unique (by
          have ha := (hK_sc_top ▸ Subgroup.mem_top a : a ∈ K_sc).choose_spec
          have hb := (hK_sc_top ▸ Subgroup.mem_top b : b ∈ K_sc).choose_spec
          have hab := (hK_sc_top ▸ Subgroup.mem_top (a * b) : a * b ∈ K_sc).choose_spec
          ext v
          have h := congrArg (fun f : V →ₗ[ℂ] V => f v) (hab.symm.trans (map_mul σ a b))
          rw [Module.End.mul_apply, ha, hb] at h
          simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul] at h ⊢
          exact h) }
  have hker_ne_bot : χ_hom.ker ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective χ_hom := (MonoidHom.ker_eq_bot_iff χ_hom).mp hbot
    apply hnc
    refine ⟨⟨fun a b => hinj ?_⟩⟩
    rw [map_mul, map_mul, mul_comm]
  have hker_top : χ_hom.ker = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal χ_hom.ker inferInstance).resolve_left hker_ne_bot
  intro s
  have hs1 : χ_hom s = 1 := MonoidHom.mem_ker.mp (hker_top ▸ Subgroup.mem_top s)
  have hc1 : (hK_sc_top ▸ Subgroup.mem_top s : s ∈ K_sc).choose = 1 := congrArg Units.val hs1
  rw [(hK_sc_top ▸ Subgroup.mem_top s : s ∈ K_sc).choose_spec, hc1, one_smul]

/-!
Section 5: Regular representation decomposition into irreducibles, character at `g₀ ≠ 1` is `0`,
and impossibility of `-(1 : ℂ) / p` being integral over `ℤ`.
-/

lemma list_map_sum_eq_fin_sum {α M : Type*} [AddCommMonoid M] (L : List α) (f : α → M) :
    (L.map f).sum = ∑ i : Fin L.length, f (L.get i) := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ (fun i : Fin (tl.length + 1) => f ((hd :: tl).get i))).symm

lemma not_isIntegral_neg_inv_prime {p : ℕ} (hp : p.Prime) :
    ¬ IsIntegral ℤ (-(1 : ℂ) / (p : ℂ)) := by
  rintro ⟨P, hP_monic, hP_eval⟩
  let m := P.natDegree
  have hp_ne0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  change Polynomial.aeval (-(1 : ℂ) / (p : ℂ)) P = 0 at hP_eval
  by_cases hm0 : m = 0
  · have hP1 : P = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hm0]
      have hc0 : P.coeff 0 = 1 := by
        have hlc : P.coeff m = 1 := hP_monic.leadingCoeff
        rwa [hm0] at hlc
      rw [hc0]; simp
    rw [hP1] at hP_eval
    simp at hP_eval
  · have hmul0 : (p : ℂ) ^ m * Polynomial.aeval (-(1 : ℂ) / (p : ℂ)) P = 0 := by
      rw [hP_eval, mul_zero]
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum] at hmul0
    have hterm_eq : ∀ i ∈ Finset.range (m + 1),
        (p : ℂ) ^ m * (Polynomial.coeff P i • (-(1 : ℂ) / (p : ℂ)) ^ i) =
          ((Polynomial.coeff P i * (-1 : ℤ) ^ i * (p : ℤ) ^ (m - i) : ℤ) : ℂ) := by
      intro i hi
      have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsplit : (p : ℂ) ^ m = (p : ℂ) ^ (m - i) * (p : ℂ) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [zsmul_eq_mul, div_pow, hsplit]
      have hpi_ne : (p : ℂ) ^ i ≠ 0 := pow_ne_zero i hp_ne0
      push_cast
      field_simp [hpi_ne]
    rw [Finset.sum_congr rfl hterm_eq] at hmul0
    rw [← Int.cast_sum] at hmul0
    have hsum_Z : (∑ i ∈ Finset.range (m + 1),
        Polynomial.coeff P i * (-1 : ℤ) ^ i * (p : ℤ) ^ (m - i)) = 0 :=
      Int.cast_eq_zero.mp hmul0
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
      show Polynomial.coeff P m = 1 from hP_monic.leadingCoeff, one_mul] at hsum_Z
    have hp_dvd_sum : (p : ℤ) ∣ ∑ i ∈ Finset.range m,
        Polynomial.coeff P i * (-1 : ℤ) ^ i * (p : ℤ) ^ (m - i) := by
      refine Finset.dvd_sum fun i hi => ?_
      have hlt : i < m := Finset.mem_range.mp hi
      exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) _
    have hp_dvd_neg1 : (p : ℤ) ∣ (-1 : ℤ) ^ m := by
      obtain ⟨k_z, hkz⟩ := hp_dvd_sum
      refine ⟨-k_z, ?_⟩
      linarith
    have hp_dvd_1 : (p : ℤ) ∣ 1 := by
      have hsq : ((-1 : ℤ) ^ m) * ((-1 : ℤ) ^ m) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [← hsq]
      exact dvd_mul_of_dvd_left hp_dvd_neg1 _
    have hp_dvd_nat : p ∣ 1 := Int.ofNat_dvd.mp hp_dvd_1
    exact hp.not_dvd_one hp_dvd_nat

/-- Left regular representation of `S` on `S → ℂ`. -/
def regRep (S : Type*) [Group S] : Representation ℂ S (S → ℂ) where
  toFun s :=
    { toFun := fun f t => f (s⁻¹ * t)
      map_add' := fun f₁ f₂ => by ext t; simp
      map_smul' := fun c f => by ext t; simp }
  map_one' := by ext f t; simp
  map_mul' a b := by ext f t; simp [mul_assoc]

lemma regRep_char_of_ne_one {S : Type*} [Group S] [Fintype S] {g₀ : S} (hg₀ : g₀ ≠ 1) :
    (regRep S).character g₀ = 0 := by
  classical
  unfold Representation.character
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ S)]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  change (Pi.single t (1 : ℂ) : S → ℂ) (g₀⁻¹ * t) = 0
  have hne : g₀⁻¹ * t ≠ t := by
    intro h
    have h1 : g₀⁻¹ = 1 := mul_right_cancel (h.trans (one_mul t).symm)
    exact hg₀ (inv_eq_one.mp h1)
  exact Pi.single_eq_of_ne hne 1

/-- Frobenius reciprocity / Yoneda `IntertwiningMap (regRep S) σ ≃ₗ[ℂ] V`. -/
def regRepIntertwiningEquiv {S V : Type*} [Group S] [Fintype S] [DecidableEq S]
    [AddCommMonoid V] [Module ℂ V] (σ : Representation ℂ S V) :
    IntertwiningMap (regRep S) σ ≃ₗ[ℂ] V where
  toFun φ := φ (Pi.single 1 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    { toFun := fun f => ∑ s : S, f s • σ s v
      map_add' := fun f₁ f₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum, mul_smul]
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro f
        change (∑ s : S, f (g⁻¹ * s) • σ s v) = σ g (∑ s : S, f s • σ s v)
        rw [map_sum]
        let mulG : S ≃ S := Equiv.mulLeft g
        rw [← Equiv.sum_comp mulG]
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp [mulG]
        rw [inv_mul_cancel_left, map_smul]
        change f s • (σ (g * s)) v = f s • (σ g * σ s) v
        rw [map_mul] }
  left_inv φ := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    change (∑ s : S, f s • σ s (φ (Pi.single 1 1))) = φ f
    have hf_decomp : f = ∑ s : S, f s • (regRep S s (Pi.single 1 1)) := by
      ext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change f t = ∑ s : S, f s * ((Pi.single (1 : S) (1 : ℂ) : S → ℂ) (s⁻¹ * t))
      rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hst
        have hne1 : s⁻¹ * t ≠ 1 := fun h => hst (inv_mul_eq_one.mp h)
        rw [Pi.single_eq_of_ne hne1, mul_zero]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    conv_rhs => rw [hf_decomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, IntertwiningMap.isIntertwining]
  right_inv v := by
    dsimp
    rw [Finset.sum_eq_single 1]
    · simp
    · intro s _ hs1; rw [Pi.single_eq_of_ne hs1, zero_smul]
    · intro h1; exact absurd (Finset.mem_univ 1) h1

lemma finrank_zero_of_subsingleton' {M : Type*} [AddCommMonoid M] [Module ℂ M] [Subsingleton M] :
    Module.finrank ℂ M = 0 := by
  let e : M ≃ₗ[ℂ] (Fin 0 → ℂ) :=
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => 0
      map_add' := fun _ _ => by ext i; exact i.elim0
      map_smul' := fun _ _ => by ext i; exact i.elim0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => by ext i; exact i.elim0 }
  rw [e.finrank_eq, Module.finrank_fin_fun]

lemma finrank_prod_intertwining {G W₁ W₂ V : Type*} [Group G]
    [AddCommMonoid W₁] [Module ℂ W₁] [Module.Finite ℂ W₁]
    [AddCommMonoid W₂] [Module ℂ W₂] [Module.Finite ℂ W₂]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ₁ : Representation ℂ G W₁) (ρ₂ : Representation ℂ G W₂) (σ : Representation ℂ G V) :
    Module.finrank ℂ (IntertwiningMap ρ₁ σ × IntertwiningMap ρ₂ σ) =
      Module.finrank ℂ (IntertwiningMap ρ₁ σ) + Module.finrank ℂ (IntertwiningMap ρ₂ σ) := by
  -- Note `W₁ →ₗ[ℂ] V` and `W₂ →ₗ[ℂ] V` are finite-dimensional `ℂ`-vector spaces (`AddCommGroup` from `V`)!
  let f₁ : IntertwiningMap ρ₁ σ →ₗ[ℂ] (W₁ →ₗ[ℂ] V) :=
    { toFun := IntertwiningMap.toLinearMap, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let f₂ : IntertwiningMap ρ₂ σ →ₗ[ℂ] (W₂ →ₗ[ℂ] V) :=
    { toFun := IntertwiningMap.toLinearMap, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let e₁ : IntertwiningMap ρ₁ σ ≃ₗ[ℂ] LinearMap.range f₁ :=
    LinearEquiv.ofInjective f₁ (IntertwiningMap.toLinearMap_injective ρ₁ σ)
  let e₂ : IntertwiningMap ρ₂ σ ≃ₗ[ℂ] LinearMap.range f₂ :=
    LinearEquiv.ofInjective f₂ (IntertwiningMap.toLinearMap_injective ρ₂ σ)
  let eProd : (IntertwiningMap ρ₁ σ × IntertwiningMap ρ₂ σ) ≃ₗ[ℂ]
      (LinearMap.range f₁ × LinearMap.range f₂) := e₁.prodCongr e₂
  -- Embed `W₁ →ₗ[ℂ] V` into `Fin n₁ → V` using a finite generating family of `W₁`!
  obtain ⟨s₁, hs₁⟩ := ‹Module.Finite ℂ W₁›
  let ev₁ : (W₁ →ₗ[ℂ] V) →ₗ[ℂ] (s₁ → V) :=
    { toFun := fun g x => g x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hev₁ : Function.Injective ev₁ := by
    intro g₁ g₂ h
    apply LinearMap.ext; intro w
    have hw : w ∈ Submodule.span ℂ (s₁ : Set W₁) := hs₁ ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun w _ => g₁ w = g₂ w)
      (fun x hx => congrFun h ⟨x, hx⟩) (by simp)
      (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb])
      (fun c a _ ha => by rw [map_smul, map_smul, ha]) hw
  let _ : FiniteDimensional ℂ (W₁ →ₗ[ℂ] V) := FiniteDimensional.of_injective ev₁ hev₁
  obtain ⟨s₂, hs₂⟩ := ‹Module.Finite ℂ W₂›
  let ev₂ : (W₂ →ₗ[ℂ] V) →ₗ[ℂ] (s₂ → V) :=
    { toFun := fun g x => g x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hev₂ : Function.Injective ev₂ := by
    intro g₁ g₂ h
    apply LinearMap.ext; intro w
    have hw : w ∈ Submodule.span ℂ (s₂ : Set W₂) := hs₂ ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun w _ => g₁ w = g₂ w)
      (fun x hx => congrFun h ⟨x, hx⟩) (by simp)
      (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb])
      (fun c a _ ha => by rw [map_smul, map_smul, ha]) hw
  let _ : FiniteDimensional ℂ (W₂ →ₗ[ℂ] V) := FiniteDimensional.of_injective ev₂ hev₂
  rw [eProd.finrank_eq, Module.finrank_prod, ← e₁.finrank_eq, ← e₂.finrank_eq]

lemma intertwining_prod_left_equiv {G V₁ V₂ W : Type*} [Group G]
    [AddCommMonoid V₁] [Module ℂ V₁] [AddCommMonoid V₂] [Module ℂ V₂]
    [AddCommMonoid W] [Module ℂ W]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) (σ : Representation ℂ G W) :
    Nonempty (IntertwiningMap (ρ₁.prod ρ₂) σ ≃ₗ[ℂ] IntertwiningMap ρ₁ σ × IntertwiningMap ρ₂ σ) := by
  refine ⟨{
    toFun := fun φ =>
      ( { toFun := fun v₁ => φ (v₁, 0)
          map_add' := fun a b => by
            have h : (a + b, (0 : V₂)) = (a, 0) + (b, 0) := by simp
            rw [h, map_add]
          map_smul' := fun c a => by
            have h : (c • a, (0 : V₂)) = c • (a, (0 : V₂)) := by simp
            dsimp; rw [h, map_smul]
          isIntertwining' := fun g => by
            apply LinearMap.ext; intro v₁
            simpa [Representation.prod] using LinearMap.congr_fun (φ.isIntertwining' g) (v₁, (0 : V₂)) },
        { toFun := fun v₂ => φ (0, v₂)
          map_add' := fun a b => by
            have h : ((0 : V₁), a + b) = (0, a) + (0, b) := by simp
            rw [h, map_add]
          map_smul' := fun c a => by
            have h : ((0 : V₁), c • a) = c • ((0 : V₁), a) := by simp
            dsimp; rw [h, map_smul]
          isIntertwining' := fun g => by
            apply LinearMap.ext; intro v₂
            simpa [Representation.prod] using LinearMap.congr_fun (φ.isIntertwining' g) ((0 : V₁), v₂) } )
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun p =>
      { toFun := fun x => p.1 x.1 + p.2 x.2
        map_add' := fun x y => by simp [add_add_add_comm]
        map_smul' := fun c x => by simp [smul_add]
        isIntertwining' := fun g => by
          apply LinearMap.ext; rintro ⟨x₁, x₂⟩
          change p.1 (ρ₁ g x₁) + p.2 (ρ₂ g x₂) = σ g (p.1 x₁ + p.2 x₂)
          have h1 : p.1 (ρ₁ g x₁) = σ g (p.1 x₁) := LinearMap.congr_fun (p.1.isIntertwining' g) x₁
          have h2 : p.2 (ρ₂ g x₂) = σ g (p.2 x₂) := LinearMap.congr_fun (p.2.isIntertwining' g) x₂
          rw [h1, h2, map_add] }
    left_inv := fun φ => by
      apply IntertwiningMap.ext; apply LinearMap.ext; rintro ⟨v₁, v₂⟩
      change φ (v₁, 0) + φ (0, v₂) = φ (v₁, v₂)
      have hsplit : (v₁, v₂) = (v₁, (0 : V₂)) + ((0 : V₁), v₂) := by simp
      conv_rhs => rw [hsplit, map_add]
    right_inv := fun ⟨p₁, p₂⟩ => by
      apply Prod.ext
      · apply IntertwiningMap.ext; apply LinearMap.ext; intro v₁; simp
      · apply IntertwiningMap.ext; apply LinearMap.ext; intro v₂; simp }⟩

def intertwining_congr_left {G V₁ V₂ W : Type*} [Group G]
    [AddCommMonoid V₁] [Module ℂ V₁] [AddCommMonoid V₂] [Module ℂ V₂]
    [AddCommMonoid W] [Module ℂ W]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂}
    (e : ρ₁.Equiv ρ₂) (σ : Representation ℂ G W) :
    IntertwiningMap ρ₁ σ ≃ₗ[ℂ] IntertwiningMap ρ₂ σ where
  toFun φ :=
    { toFun := fun v₂ => φ (e.symm v₂)
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro v₂; dsimp
        have h1 : e.symm (ρ₂ g v₂) = ρ₁ g (e.symm v₂) :=
          LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' g) v₂
        have h2 : φ (ρ₁ g (e.symm v₂)) = σ g (φ (e.symm v₂)) :=
          LinearMap.congr_fun (φ.isIntertwining' g) (e.symm v₂)
        rw [h1, h2] }
  map_add' _ _ := rfl
  map_smul' := fun _ _ => rfl
  invFun ψ :=
    { toFun := fun v₁ => ψ (e v₁)
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro v₁; dsimp
        have h1 : e (ρ₁ g v₁) = ρ₂ g (e v₁) :=
          LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v₁
        have h2 : ψ (ρ₂ g (e v₁)) = σ g (ψ (e v₁)) :=
          LinearMap.congr_fun (ψ.isIntertwining' g) (e v₁)
        rw [h1, h2] }
  left_inv φ := by apply IntertwiningMap.ext; apply LinearMap.ext; intro v₁; simp
  right_inv ψ := by apply IntertwiningMap.ext; apply LinearMap.ext; intro v₂; simp

lemma decompose_into_irreducibles {S : Type*} [Group S] [Fintype S] (n : ℕ) :
    ∀ (W : Subrepresentation (regRep S)), Module.finrank ℂ W.toSubmodule = n →
      ∃ L : List { U : Subrepresentation (regRep S) // IsIrreducible U.toRepresentation },
        (∀ g : S, W.toRepresentation.character g =
          (L.map fun U => U.1.toRepresentation.character g).sum) ∧
        (∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
          (σ : Representation ℂ S V),
          Module.finrank ℂ (IntertwiningMap W.toRepresentation σ) =
            (L.map fun U => Module.finrank ℂ (IntertwiningMap U.1.toRepresentation σ)).sum) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hdim
    by_cases hn0 : n = 0
    · subst hn0
      have : Subsingleton W.toSubmodule := subsingleton_of_finrank_eq_zero hdim
      refine ⟨[], fun g => ?_, fun V _ _ _ σ => ?_⟩
      · simp [Representation.character, trace_eq_zero_of_subsingleton]
      · have : Subsingleton (IntertwiningMap W.toRepresentation σ) :=
          ⟨fun f₁ f₂ => by
            apply IntertwiningMap.ext; apply LinearMap.ext; intro x
            rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
        simp [finrank_zero_of_subsingleton']
    · have hn_pos : 0 < Module.finrank ℂ W.toSubmodule := by omega
      have : Nontrivial W.toSubmodule := Module.nontrivial_of_finrank_pos hn_pos
      by_cases hirr : IsIrreducible W.toRepresentation
      · refine ⟨[⟨W, hirr⟩], fun g => by simp, fun V _ _ _ σ => by simp⟩
      · have hnot_simple : ¬ IsSimpleOrder (Subrepresentation W.toRepresentation) := hirr
        rw [isSimpleOrder_iff] at hnot_simple
        have hbot_ne_top : (⊥ : Subrepresentation W.toRepresentation) ≠ ⊤ := by
          intro hbt
          obtain ⟨v, hv⟩ := exists_ne (0 : W.toSubmodule)
          have hmem : v ∈ (⊤ : Subrepresentation W.toRepresentation) := trivial
          rw [← hbt] at hmem; exact hv hmem
        have hex_sub : ∃ A₁ : Subrepresentation W.toRepresentation, A₁ ≠ ⊥ ∧ A₁ ≠ ⊤ := by
          by_contra! hall
          exact hnot_simple ⟨⟨⟨⊥, ⊤, hbot_ne_top⟩⟩, fun a => by
            by_cases hb : a = ⊥
            · exact Or.inl hb
            · exact Or.inr (hall a hb)⟩
        obtain ⟨A₁, hA₁_ne_bot, hA₁_ne_top⟩ := hex_sub
        have : NeZero (Nat.card S : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
        obtain ⟨A₂, hc⟩ := ComplementedLattice.exists_isCompl A₁
        let liftSub (A : Subrepresentation W.toRepresentation) : Subrepresentation (regRep S) :=
          { toSubmodule := A.toSubmodule.map W.toSubmodule.subtype
            apply_mem_toSubmodule := fun g v hv => by
              obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
              exact ⟨W.toRepresentation g u, A.apply_mem_toSubmodule g hu, rfl⟩ }
        have hlift_equiv : ∀ A : Subrepresentation W.toRepresentation,
            Nonempty (A.toRepresentation.Equiv (liftSub A).toRepresentation) := by
          intro A
          let leq : A.toSubmodule ≃ₗ[ℂ] (liftSub A).toSubmodule :=
            A.toSubmodule.equivMapOfInjective W.toSubmodule.subtype Subtype.val_injective
          refine ⟨Representation.Equiv.mk leq (fun g => ?_)⟩
          apply LinearMap.ext; intro u; rfl
        let U₁ := liftSub A₁
        let U₂ := liftSub A₂
        obtain ⟨e₁⟩ := hlift_equiv A₁
        obtain ⟨e₂⟩ := hlift_equiv A₂
        have hd1_eq : Module.finrank ℂ U₁.toSubmodule = Module.finrank ℂ A₁.toSubmodule :=
          e₁.toLinearEquiv.symm.finrank_eq
        have hd2_eq : Module.finrank ℂ U₂.toSubmodule = Module.finrank ℂ A₂.toSubmodule :=
          e₂.toLinearEquiv.symm.finrank_eq
        have hsum_dim := subrep_isCompl_finrank_add hc
        have hd1_pos : 0 < Module.finrank ℂ A₁.toSubmodule := by
          by_contra hd0
          have hsub : Subsingleton A₁.toSubmodule := subsingleton_of_finrank_eq_zero (by omega)
          apply hA₁_ne_bot; ext x; constructor
          · intro hx; exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : A₁.toSubmodule) 0))
          · intro hx; rw [(Submodule.mem_bot ℂ).mp hx]; exact A₁.toSubmodule.zero_mem
        have hd2_pos : 0 < Module.finrank ℂ A₂.toSubmodule := by
          by_contra hd0
          have hsub : Subsingleton A₂.toSubmodule := subsingleton_of_finrank_eq_zero (by omega)
          have hA2_bot : A₂ = ⊥ := by
            ext x; constructor
            · intro hx; exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : A₂.toSubmodule) 0))
            · intro hx; rw [(Submodule.mem_bot ℂ).mp hx]; exact A₂.toSubmodule.zero_mem
          have hsup := hc.codisjoint.eq_top
          rw [hA2_bot, sup_bot_eq] at hsup
          exact hA₁_ne_top hsup
        obtain ⟨L₁, hchar₁, hint₁⟩ := ih (Module.finrank ℂ U₁.toSubmodule) (by omega) U₁ rfl
        obtain ⟨L₂, hchar₂, hint₂⟩ := ih (Module.finrank ℂ U₂.toSubmodule) (by omega) U₂ rfl
        refine ⟨L₁ ++ L₂, fun g => ?_, fun V _ _ _ σ => ?_⟩
        · rw [List.map_append, List.sum_append, ← hchar₁ g, ← hchar₂ g,
            subrep_isCompl_char_add hc g]
          congr 1
          · unfold Representation.character
            let b := Module.finBasis ℂ U₁.toSubmodule
            let b' := b.map e₁.toLinearEquiv.symm
            rw [LinearMap.trace_eq_matrix_trace ℂ b', LinearMap.trace_eq_matrix_trace ℂ b]
            congr 1; ext i j
            simp only [LinearMap.toMatrix_apply, b', Module.Basis.map_apply, Module.Basis.map_repr,
              LinearEquiv.symm_symm, LinearEquiv.trans_apply]
            have h1 : e₁ (A₁.toRepresentation g (e₁.symm (b j))) =
                U₁.toRepresentation g (e₁ (e₁.symm (b j))) :=
              LinearMap.congr_fun (e₁.toIntertwiningMap.isIntertwining' g) (e₁.symm (b j))
            change (b.repr (e₁ (A₁.toRepresentation g (e₁.symm (b j))))) i =
              (b.repr (U₁.toRepresentation g (b j))) i
            rw [h1]
            have h2 : e₁ (e₁.symm (b j)) = b j := e₁.toLinearEquiv.apply_symm_apply _
            rw [h2]
          · unfold Representation.character
            let b := Module.finBasis ℂ U₂.toSubmodule
            let b' := b.map e₂.toLinearEquiv.symm
            rw [LinearMap.trace_eq_matrix_trace ℂ b', LinearMap.trace_eq_matrix_trace ℂ b]
            congr 1; ext i j
            simp only [LinearMap.toMatrix_apply, b', Module.Basis.map_apply, Module.Basis.map_repr,
              LinearEquiv.symm_symm, LinearEquiv.trans_apply]
            have h1 : e₂ (A₂.toRepresentation g (e₂.symm (b j))) =
                U₂.toRepresentation g (e₂ (e₂.symm (b j))) :=
              LinearMap.congr_fun (e₂.toIntertwiningMap.isIntertwining' g) (e₂.symm (b j))
            change (b.repr (e₂ (A₂.toRepresentation g (e₂.symm (b j))))) i =
              (b.repr (U₂.toRepresentation g (b j))) i
            rw [h1]
            have h2 : e₂ (e₂.symm (b j)) = b j := e₂.toLinearEquiv.apply_symm_apply _
            rw [h2]
        · obtain ⟨eW⟩ := subrep_prod_equiv hc
          obtain ⟨eProd⟩ := intertwining_prod_left_equiv A₁.toRepresentation A₂.toRepresentation σ
          have hfrW : Module.finrank ℂ (IntertwiningMap W.toRepresentation σ) =
              Module.finrank ℂ (IntertwiningMap A₁.toRepresentation σ) +
              Module.finrank ℂ (IntertwiningMap A₂.toRepresentation σ) := by
            rw [← (intertwining_congr_left eW σ).finrank_eq, eProd.finrank_eq,
              finrank_prod_intertwining A₁.toRepresentation A₂.toRepresentation σ]
          rw [List.map_append, List.sum_append, ← hint₁ V σ, ← hint₂ V σ, hfrW,
            (intertwining_congr_left e₁ σ).finrank_eq, (intertwining_congr_left e₂ σ).finrank_eq]

/-- **Burnside's $p^a q^b$ Theorem for nonabelian simple groups**: no finite nonabelian simple
group has at most two distinct prime divisors. -/
theorem no_simple_two_primes (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (h2p : ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
      p ∣ Nat.card S → q ∣ Nat.card S → r ∣ Nat.card S → p = q ∨ p = r ∨ q = r) :
    False := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  obtain ⟨p, r, g₀, hp, _hr_ge1, hg₀_ne1, hCls_pr⟩ := exists_conjClass_prime_pow hnc h2p
  let topSub : Subrepresentation (regRep S) := ⊤
  let eTop : topSub.toRepresentation.Equiv (regRep S) :=
    Representation.Equiv.mk Submodule.topEquiv (fun _ => by apply LinearMap.ext; intro _; rfl)
  obtain ⟨L, hL_char, hL_int⟩ :=
    decompose_into_irreducibles (Module.finrank ℂ topSub.toSubmodule) topSub rfl
  let IrrSub := { U : Subrepresentation (regRep S) // IsIrreducible U.toRepresentation }
  let rel : Setoid IrrSub :=
    { r := fun U₁ U₂ => Nonempty (U₁.1.toRepresentation.Equiv U₂.1.toRepresentation)
      iseqv :=
        { refl := fun U => ⟨Representation.Equiv.mk (LinearEquiv.refl ℂ _) (fun _ => rfl)⟩
          symm := fun ⟨e⟩ => ⟨e.symm⟩
          trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ } }
  let oneFn : S → ℂ := fun _ => 1
  have honeFn_ne0 : oneFn ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  let W_triv : Subrepresentation (regRep S) :=
    { toSubmodule := Submodule.span ℂ ({oneFn} : Set (S → ℂ))
      apply_mem_toSubmodule := fun g v hv => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
        have hfix : regRep S g (c • oneFn) = c • oneFn := by ext t; simp [regRep, oneFn]
        rw [hfix]; exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩ }
  have hW_triv_dim1 : Module.finrank ℂ W_triv.toSubmodule = 1 :=
    finrank_span_singleton honeFn_ne0
  have hW_triv_irr : IsIrreducible W_triv.toRepresentation := by
    change IsSimpleOrder (Subrepresentation W_triv.toRepresentation)
    rw [isSimpleOrder_iff]
    refine ⟨⟨⟨⊥, ⊤, ?_⟩⟩, fun A => ?_⟩
    · intro hbt
      have hm : (⟨oneFn, Submodule.mem_span_singleton_self oneFn⟩ : W_triv.toSubmodule) ∈
          (⊤ : Subrepresentation W_triv.toRepresentation) := trivial
      rw [← hbt] at hm
      exact honeFn_ne0 (congrArg Subtype.val hm)
    · by_cases hd0 : Module.finrank ℂ A.toSubmodule = 0
      · left
        have hsub : Subsingleton A.toSubmodule := subsingleton_of_finrank_eq_zero hd0
        ext x; constructor
        · intro hx; exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : A.toSubmodule) 0))
        · intro hx; rw [(Submodule.mem_bot ℂ).mp hx]; exact A.toSubmodule.zero_mem
      · right
        have hle : Module.finrank ℂ A.toSubmodule ≤ Module.finrank ℂ W_triv.toSubmodule :=
          Submodule.finrank_le A.toSubmodule
        have hd1 : Module.finrank ℂ A.toSubmodule = 1 := by omega
        have htop_sub : A.toSubmodule = ⊤ :=
          Submodule.eq_top_of_finrank_eq (hd1.trans hW_triv_dim1.symm)
        ext x; constructor
        · intro _; trivial
        · intro _; exact htop_sub.symm ▸ Submodule.mem_top
  have hW_triv_id : ∀ s : S, W_triv.toRepresentation s = LinearMap.id := by
    intro s
    apply LinearMap.ext
    rintro ⟨v, hv⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    apply Subtype.ext; ext t; simp [Subrepresentation.toRepresentation, regRep, oneFn]
  have hW_triv_char : ∀ s : S, W_triv.toRepresentation.character s = 1 := by
    intro s
    rw [Representation.character, hW_triv_id s, LinearMap.trace_id, hW_triv_dim1, Nat.cast_one]
  let U₀ : IrrSub := ⟨W_triv, hW_triv_irr⟩
  let c₀ : Quotient rel := Quotient.mk rel U₀
  let clsOf (i : Fin L.length) : Quotient rel := Quotient.mk rel (L.get i)
  have hfiber_card : ∀ U : IrrSub,
      (Finset.univ.filter fun i : Fin L.length => clsOf i = Quotient.mk rel U).card =
        Module.finrank ℂ U.1.toSubmodule := by
    intro U
    have : IsIrreducible U.1.toRepresentation := U.2
    have hint_eq := hL_int U.1.toSubmodule U.1.toRepresentation
    have hlhs : Module.finrank ℂ (IntertwiningMap topSub.toRepresentation U.1.toRepresentation) =
        Module.finrank ℂ U.1.toSubmodule := by
      rw [(intertwining_congr_left eTop U.1.toRepresentation).finrank_eq,
        (regRepIntertwiningEquiv U.1.toRepresentation).finrank_eq]
    rw [hlhs, list_map_sum_eq_fin_sum] at hint_eq
    rw [hint_eq]
    have hterm_01 : ∀ i : Fin L.length,
        Module.finrank ℂ (IntertwiningMap (L.get i).1.toRepresentation U.1.toRepresentation) =
          if clsOf i = Quotient.mk rel U then 1 else 0 := by
      intro i
      have : IsIrreducible (L.get i).1.toRepresentation := (L.get i).2
      by_cases heq : clsOf i = Quotient.mk rel U
      · rw [if_pos heq]
        obtain ⟨e_iU⟩ : Nonempty ((L.get i).1.toRepresentation.Equiv U.1.toRepresentation) :=
          Quotient.exact heq
        rw [(intertwining_congr_left e_iU U.1.toRepresentation).finrank_eq,
          IsIrreducible.finrank_intertwiningMap_self]
      · rw [if_neg heq]
        have : IsEmpty ((L.get i).1.toRepresentation.Equiv U.1.toRepresentation) :=
          ⟨fun e => heq (Quotient.sound ⟨e⟩)⟩
        exact finrank_zero_of_subsingleton'
    simp_rw [hterm_01]
    simp [Finset.sum_boole]
  let S_cls : Finset (Quotient rel) := Finset.univ.image clsOf
  have hc₀_mem : c₀ ∈ S_cls := by
    have hcard1 : (Finset.univ.filter fun i : Fin L.length => clsOf i = c₀).card = 1 :=
      (hfiber_card U₀).trans hW_triv_dim1
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i => clsOf i = c₀).card)
    exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, (Finset.mem_filter.mp hi₀).2⟩
  have hsum_zero : ∑ c ∈ S_cls,
      (Module.finrank ℂ (Quotient.out c).1.toSubmodule : ℂ) *
        (Quotient.out c).1.toRepresentation.character g₀ = 0 := by
    have h0 : topSub.toRepresentation.character g₀ = 0 :=
      (congrFun (Representation.char_iso eTop) g₀).trans (regRep_char_of_ne_one hg₀_ne1)
    rw [hL_char g₀, list_map_sum_eq_fin_sum] at h0
    rw [← Finset.sum_fiberwise_of_maps_to (g := clsOf)
      (fun i _ => Finset.mem_image_of_mem clsOf (Finset.mem_univ i))] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun c _ => ?_
    let U_c : IrrSub := Quotient.out c
    have hU_c_eq : Quotient.mk rel U_c = c := Quotient.out_eq c
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i => clsOf i = c),
        (L.get i).1.toRepresentation.character g₀ =
          ∑ _i ∈ Finset.univ.filter (fun i => clsOf i = c),
            U_c.1.toRepresentation.character g₀ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have heq_c : clsOf i = Quotient.mk rel U_c := (Finset.mem_filter.mp hi).2.trans hU_c_eq.symm
      obtain ⟨e_i⟩ := Quotient.exact heq_c
      exact congrFun (Representation.char_iso e_i) g₀
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard_c : (Finset.univ.filter fun i => clsOf i = c).card =
        Module.finrank ℂ U_c.1.toSubmodule := by
      conv_lhs => rw [← hU_c_eq]
      exact hfiber_card U_c
    rw [hcard_c]
  rw [← Finset.add_sum_erase S_cls _ hc₀_mem] at hsum_zero
  have hc₀_term : (Module.finrank ℂ (Quotient.out c₀).1.toSubmodule : ℂ) *
      (Quotient.out c₀).1.toRepresentation.character g₀ = 1 := by
    obtain ⟨e₀⟩ : Nonempty ((Quotient.out c₀).1.toRepresentation.Equiv U₀.1.toRepresentation) :=
      Quotient.exact (Quotient.out_eq c₀)
    have hdim_eq : Module.finrank ℂ (Quotient.out c₀).1.toSubmodule = 1 :=
      e₀.toLinearEquiv.finrank_eq.trans hW_triv_dim1
    have hch_eq : (Quotient.out c₀).1.toRepresentation.character g₀ = 1 :=
      (congrFun (Representation.char_iso e₀) g₀).trans (hW_triv_char g₀)
    rw [hdim_eq, hch_eq, Nat.cast_one, mul_one]
  rw [hc₀_term] at hsum_zero
  by_cases hex : ∃ c ∈ S_cls.erase c₀,
      (Quotient.out c).1.toRepresentation.character g₀ ≠ 0 ∧
      ¬ (p ∣ Module.finrank ℂ (Quotient.out c).1.toSubmodule)
  · obtain ⟨c, hc_mem, hch_ne0, hnot_dvd⟩ := hex
    have hc_ne_c0 : c ≠ c₀ := (Finset.mem_erase.mp hc_mem).1
    let U_c : IrrSub := Quotient.out c
    have : IsIrreducible U_c.1.toRepresentation := U_c.2
    have htriv_all : ∀ s : S, U_c.1.toRepresentation s = LinearMap.id :=
      isTrivial_of_coprime_conjClass hnc hg₀_ne1 hp hCls_pr U_c.1.toRepresentation hnot_dvd hch_ne0
    have hdim_Uc : Module.finrank ℂ U_c.1.toSubmodule = 1 := by
      have hnot_sub : ¬ Subsingleton U_c.1.toSubmodule := by
        intro hsub
        rw [Representation.character, trace_eq_zero_of_subsingleton] at hch_ne0
        exact hch_ne0 rfl
      have : Nontrivial U_c.1.toSubmodule := not_subsingleton_iff_nontrivial.mp hnot_sub
      obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U_c.1.toSubmodule)
      let L_u : Subrepresentation U_c.1.toRepresentation :=
        { toSubmodule := Submodule.span ℂ ({u₀} : Set U_c.1.toSubmodule)
          apply_mem_toSubmodule := fun g v hv => by rw [htriv_all g]; exact hv }
      have hLu_ne_bot : L_u ≠ ⊥ := by
        intro hb
        have hm : u₀ ∈ L_u := Submodule.mem_span_singleton_self u₀
        rw [hb] at hm
        exact hu₀ hm
      have hLu_top : L_u = ⊤ := (eq_bot_or_eq_top L_u).resolve_left hLu_ne_bot
      have hsub_top : Submodule.span ℂ ({u₀} : Set U_c.1.toSubmodule) = ⊤ :=
        congrArg Subrepresentation.toSubmodule hLu_top
      rw [← finrank_top ℂ U_c.1.toSubmodule, ← hsub_top, finrank_span_singleton hu₀]
    let linEq : U_c.1.toSubmodule ≃ₗ[ℂ] U₀.1.toSubmodule :=
      LinearEquiv.ofFinrankEq U_c.1.toSubmodule U₀.1.toSubmodule (hdim_Uc.trans hW_triv_dim1.symm)
    have heq_rep : Nonempty (U_c.1.toRepresentation.Equiv U₀.1.toRepresentation) :=
      ⟨Representation.Equiv.mk linEq (fun s => by
        apply LinearMap.ext; intro v
        dsimp
        rw [htriv_all s, hW_triv_id s]; rfl)⟩
    have hc_eq : c = c₀ := (Quotient.out_eq c).symm.trans (Quotient.sound heq_rep)
    exact hc_ne_c0 hc_eq
  · have hall : ∀ c : {x // x ∈ S_cls.erase c₀},
        ∃ z_c : ℂ, IsIntegral ℤ z_c ∧
          (Module.finrank ℂ (Quotient.out c.1).1.toSubmodule : ℂ) *
            (Quotient.out c.1).1.toRepresentation.character g₀ = (p : ℂ) * z_c := by
      intro ⟨c, hc⟩
      by_cases hch0 : (Quotient.out c).1.toRepresentation.character g₀ = 0
      · exact ⟨0, isIntegral_zero, by rw [hch0, mul_zero, mul_zero]⟩
      · have hdvd_p : p ∣ Module.finrank ℂ (Quotient.out c).1.toSubmodule := by
          by_contra hnd
          exact hex ⟨c, hc, hch0, hnd⟩
        obtain ⟨k_d, hkd⟩ := hdvd_p
        refine ⟨(k_d : ℂ) * (Quotient.out c).1.toRepresentation.character g₀,
          IsIntegral.mul (isIntegral_intCast (k_d : ℤ)) (isIntegral_character _ g₀), ?_⟩
        rw [hkd, Nat.cast_mul, mul_assoc]
    choose z_fn hz_int hz_eq using hall
    have hsum_p : ∑ c ∈ S_cls.erase c₀,
        (Module.finrank ℂ (Quotient.out c).1.toSubmodule : ℂ) *
          (Quotient.out c).1.toRepresentation.character g₀ =
        (p : ℂ) * ∑ c : {x // x ∈ S_cls.erase c₀}, z_fn c := by
      rw [← Finset.sum_attach (S_cls.erase c₀), Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => hz_eq c
    rw [hsum_p] at hsum_zero
    have hp_ne0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hneg_inv : -(1 : ℂ) / (p : ℂ) = ∑ c : {x // x ∈ S_cls.erase c₀}, z_fn c := by
      apply mul_left_cancel₀ hp_ne0
      rw [mul_div_cancel₀ _ hp_ne0]
      exact add_eq_zero_iff_neg_eq.mp hsum_zero
    have hint_sum : IsIntegral ℤ (∑ c : {x // x ∈ S_cls.erase c₀}, z_fn c) :=
      (integralClosure ℤ ℂ).sum_mem fun c _ => hz_int c
    rw [← hneg_inv] at hint_sum
    exact not_isIntegral_neg_inv_prime hp hint_sum

end OMA.BurnsidePaQb

namespace OMA.TwoPrimeSolvability

universe u

/-- Induct on group order using the simple-group form of Burnside's theorem. -/
theorem solvable_of_two_prime_divisors
    (simpleObstruction : ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S],
      ¬ IsMulCommutative S →
      (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
        p ∣ Nat.card S → q ∣ Nat.card S → r ∣ Nat.card S →
        p = q ∨ p = r ∨ q = r) → False)
    (G : Type u) [Group G] [Finite G]
    (support : ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
      p ∣ Nat.card G → q ∣ Nat.card G → r ∣ Nat.card G →
      p = q ∨ p = r ∨ q = r) : Group.IsSolvable G := by
  classical
  let claim (n : ℕ) : Prop :=
    ∀ (K : Type u) [Group K] [Finite K], Nat.card K = n →
      (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
        p ∣ n → q ∣ n → r ∣ n → p = q ∨ p = r ∨ q = r) → Group.IsSolvable K
  have step (n : ℕ) : claim n := by
    induction n using Nat.strong_induction_on with
    | h n below =>
      intro K _ _ hK hn
      by_cases htriv : Subsingleton K
      · letI := htriv
        exact Group.isSolvable_of_comm fun _ _ => Subsingleton.elim _ _
      · letI : Nontrivial K := not_subsingleton_iff_nontrivial.mp htriv
        by_cases hsimple : IsSimpleGroup K
        · letI := hsimple
          by_cases hcomm : IsMulCommutative K
          · exact Group.isSolvable_of_comm (isMulCommutative_iff.mp hcomm)
          · exact (simpleObstruction K hcomm (by simpa only [hK] using hn)).elim
        · have hex : ∃ S : Subgroup K, S.Normal ∧ S ≠ ⊥ ∧ S ≠ ⊤ := by
            by_contra hnone
            apply hsimple
            refine { toNontrivial := inferInstance, eq_bot_or_eq_top_of_normal := ?_ }
            intro S hnormal
            by_cases hbot : S = ⊥
            · exact Or.inl hbot
            · exact Or.inr (by by_contra htop; exact hnone ⟨S, hnormal, hbot, htop⟩)
          obtain ⟨S, hnormal, hbot, htop⟩ := hex
          letI := hnormal
          have hS : 1 < Nat.card S := S.one_lt_card_iff_ne_bot.mpr hbot
          have hQ : 1 < Nat.card (K ⧸ S) := S.one_lt_index_of_ne_top htop
          have hmul : n = Nat.card (K ⧸ S) * Nat.card S :=
            hK.symm.trans S.card_eq_card_quotient_mul_card_subgroup
          have hSlt : Nat.card S < n := by
            rw [hmul]
            simpa only [one_mul] using mul_lt_mul_of_pos_right hQ (Nat.card_pos (α := S))
          have hQlt : Nat.card (K ⧸ S) < n := by
            rw [hmul]
            simpa only [mul_one] using
              mul_lt_mul_of_pos_left hS (Nat.card_pos (α := K ⧸ S))
          have hSd : Nat.card S ∣ n := ⟨_, hmul.trans (mul_comm _ _)⟩
          have hQd : Nat.card (K ⧸ S) ∣ n := ⟨_, hmul⟩
          have inheritedSupport {d : ℕ} (hd : d ∣ n) (p q r : ℕ)
              (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
              (dp : p ∣ d) (dq : q ∣ d) (dr : r ∣ d) :
              p = q ∨ p = r ∨ q = r :=
            hn p q r hp hq hr (dp.trans hd) (dq.trans hd) (dr.trans hd)
          exact (Group.isSolvable_iff_subgroup_quotient S).2
            ⟨below _ hSlt S rfl (inheritedSupport hSd),
              below _ hQlt (K ⧸ S) rfl (inheritedSupport hQd)⟩
  exact step _ G rfl support

theorem solvable_of_primeFactors_card_le_two
    (simpleObstruction : ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S],
      ¬ IsMulCommutative S →
      (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
        p ∣ Nat.card S → q ∣ Nat.card S → r ∣ Nat.card S →
        p = q ∨ p = r ∨ q = r) → False)
    (G : Type u) [Group G] [Finite G]
    (support : (Nat.card G).primeFactors.card ≤ 2) : Group.IsSolvable G := by
  refine solvable_of_two_prime_divisors simpleObstruction G ?_
  intro p q r hp hq hr dp dq dr
  by_contra! h
  obtain ⟨hpq, hpr, hqr⟩ := h
  have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hpm := Nat.mem_primeFactors.mpr ⟨hp, dp, hn⟩
  have hqm := Nat.mem_primeFactors.mpr ⟨hq, dq, hn⟩
  have hrm := Nat.mem_primeFactors.mpr ⟨hr, dr, hn⟩
  have hsub : ({p, q, r} : Finset ℕ) ⊆ (Nat.card G).primeFactors := by
    simp [Finset.insert_subset_iff, hpm, hqm, hrm]
  have hcard := Finset.card_le_card hsub
  have hthree : ({p, q, r} : Finset ℕ).card = 3 := by simp [hpq, hpr, hqr]
  rw [hthree] at hcard
  exact (by decide : ¬ 3 ≤ 2) (hcard.trans support)

end OMA.TwoPrimeSolvability
end ReusedBurnside

namespace Erdos1160R2H4R1H2H1

open CategoryTheory Erdos1160

private theorem solvable_of_two_pow_mul_prime {G : Type*} [Group G] [Finite G]
    {a p : ℕ} (hp : p.Prime) (hG : Nat.card G = 2 ^ a * p) :
    Group.IsSolvable G := by
  have hsub : (Nat.card G).primeFactors ⊆ {2, p} := by
    intro q hq
    rw [hG] at hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ 2 ^ a * p := Nat.dvd_of_mem_primeFactors hq
    rcases hqp.dvd_mul.mp hqd with h2 | hpr
    · have hq2 : q ∣ 2 := hqp.dvd_of_dvd_pow h2
      simp [(Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hq2]
    · simp [(Nat.prime_dvd_prime_iff_eq hqp hp).mp hpr]
  have hcard : (Nat.card G).primeFactors.card ≤ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_le_two)
  exact OMA.TwoPrimeSolvability.solvable_of_primeFactors_card_le_two
    OMA.BurnsidePaQb.no_simple_two_primes G hcard

private theorem normal_map_subtype_of_char {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (K : Subgroup N) [hK : K.Characteristic] : (K.map N.subtype).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨x, hx, rfl⟩ g
  let φ : MulAut N := MulAut.conjNormal g
  have hmem : φ x ∈ K := by
    have hfix := (Subgroup.characteristic_iff_map_eq (H := K)).mp hK φ
    rw [← hfix]
    exact ⟨x, hx, rfl⟩
  exact ⟨φ x, hmem, rfl⟩

private theorem exists_minimal_normal_abelian {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N ∧
      (∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N) := by
  classical
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun N : Subgroup G => (N : Set G)) SetLike.coe_injective
  have wf : WellFounded ((· < ·) : Subgroup G → Subgroup G → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨N, ⟨hNn, hNne⟩, hmin⟩ := wf.has_min {N : Subgroup G | N.Normal ∧ N ≠ ⊥}
    ⟨⊤, inferInstance, top_ne_bot⟩
  have hmin' : ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N := by
    intro K hKn hKN
    by_cases hKbot : K = ⊥
    · exact Or.inl hKbot
    · right
      by_contra hne
      exact hmin K ⟨hKn, hKbot⟩ (lt_of_le_of_ne hKN hne)
  have : N.Normal := hNn
  let D : Subgroup G := (commutator N).map N.subtype
  have hDn : D.Normal := normal_map_subtype_of_char N (commutator N)
  have hDle : D ≤ N := Subgroup.map_subtype_le _
  have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNne
  have hDlt : commutator N < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial N
  have hDneN : D ≠ N := by
    intro heq
    apply hDlt.ne
    apply Subgroup.map_injective N.subtype_injective
    change D = Subgroup.map N.subtype ⊤
    rw [heq, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hDbot : D = ⊥ := (hmin' D hDn hDle).resolve_right hDneN
  have hcbot : commutator N = ⊥ :=
    Subgroup.map_injective N.subtype_injective (by rw [Subgroup.map_bot]; exact hDbot)
  have hcomm : IsMulCommutative N := by
    refine ⟨⟨fun a b => ?_⟩⟩
    have hmem : a * b * a⁻¹ * b⁻¹ ∈ commutator N :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [hcbot, Subgroup.mem_bot] at hmem
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = b * a := by rw [hmem, one_mul]
  exact ⟨N, hNn, hNne, hcomm, hmin'⟩

private theorem exists_max_normal_two_subgroup (G : Type*) [Group G] [Finite G] :
    ∃ O : Subgroup G, O.Normal ∧ IsPGroup 2 O ∧
      ∀ N : Subgroup G, N.Normal → IsPGroup 2 N → Nat.card N ≤ Nat.card O := by
  classical
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun N : Subgroup G => (N : Set G)) SetLike.coe_injective
  letI : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) := Finset.univ.filter fun N => N.Normal ∧ IsPGroup 2 N
  have hbot : (⊥ : Subgroup G) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨inferInstance, IsPGroup.of_bot⟩
  obtain ⟨O, hOS, hOmax⟩ := Finset.exists_max_image S (fun N : Subgroup G => Nat.card N) ⟨⊥, hbot⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hOS
  refine ⟨O, hOS.1, hOS.2, fun N hNn hNp => ?_⟩
  exact hOmax N (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hNn, hNp⟩)

private theorem normal_isPGroup_le_sylow {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (O : Subgroup G) (hOn : O.Normal) (hOp : IsPGroup p O) (P : Sylow p G) :
    O ≤ P.toSubgroup := by
  obtain ⟨P', hOP'⟩ := hOp.exists_le_sylow
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P' P
  intro x hx
  have hconj : g⁻¹ * x * g ∈ O := by
    simpa [inv_inv] using hOn.conj_mem x hx g⁻¹
  have hmem : g⁻¹ * x * g ∈ P'.toSubgroup := hOP' hconj
  show x ∈ (g • P' : Sylow p G).toSubgroup
  rw [Sylow.smul_def]
  exact ⟨g⁻¹ * x * g, hmem, by change g * (g⁻¹ * x * g) * g⁻¹ = x; group⟩

private theorem card_comap_mk' {G : Type*} [Group G] [Finite G] (O : Subgroup G) [O.Normal]
    (H : Subgroup (G ⧸ O)) :
    Nat.card (H.comap (QuotientGroup.mk' O)) = Nat.card H * Nat.card O := by
  let K := H.comap (QuotientGroup.mk' O)
  let f : K →* G ⧸ O := (QuotientGroup.mk' O).comp K.subtype
  have hO : O ≤ K := by
    rw [← QuotientGroup.ker_mk' O]
    exact Subgroup.ker_le_comap _ _
  have hfk : f.ker = O.subgroupOf K := by
    ext ⟨x, hx⟩
    simp [f, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
  have hfr : f.range = H := by
    ext y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective O y
    simp only [f, MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype, Subtype.exists]
    constructor
    · rintro ⟨x, hxK, hxeq⟩; rwa [← hxeq]
    · intro hg; exact ⟨g, hg, rfl⟩
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, hfr, hfk,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hO).toEquiv] at h1
  exact h1

private theorem mulAut_prime_embed_zmod_units {M : Type*} [Group M] [Finite M]
    {p : ℕ} [hp : Fact p.Prime] (hM : Nat.card M = p) :
    ∃ ι : MulAut M →* (ZMod p)ˣ, Function.Injective ι := by
  classical
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hcyc : IsCyclic M := isCyclic_of_prime_card hM
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hord : orderOf g = p := by
    rw [← hM]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  have hgp : g ^ p = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
  have hex : ∀ α : MulAut M, ∃ k : ℕ, k < p ∧ g ^ k = α g := by
    intro α
    obtain ⟨z, hz⟩ := hg (α g)
    refine ⟨(z % (p : ℤ)).toNat, ?_, ?_⟩
    · have hm := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hp.out.pos)
      have h0 := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hp.out.ne_zero)
      omega
    · have h0 := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hp.out.ne_zero)
      have hz_eq : ((z % (p : ℤ)).toNat : ℤ) = z % (p : ℤ) := Int.toNat_of_nonneg h0
      rw [← zpow_natCast, hz_eq, ← hord, zpow_mod_orderOf]
      exact hz
  let kfun (α : MulAut M) : ℕ := (hex α).choose
  have hklt (α : MulAut M) : kfun α < p := (hex α).choose_spec.1
  have hkeq (α : MulAut M) : g ^ kfun α = α g := (hex α).choose_spec.2
  have hkne0 (α : MulAut M) : (kfun α : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ kfun α := (ZMod.natCast_eq_zero_iff (kfun α) p).mp h0
    have hk0 : kfun α = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (hklt α)
    have hα1 : α g = 1 := by rw [← hkeq α, hk0, pow_zero]
    have hg1 : g = 1 := α.injective (hα1.trans (map_one α).symm)
    rw [hg1, orderOf_one] at hord
    exact hp.out.ne_one hord.symm
  have hmod_eq : ∀ {m n : ℕ}, g ^ m = g ^ n → (m : ZMod p) = (n : ZMod p) := by
    intro m n hmn
    rw [ZMod.natCast_eq_natCast_iff]
    rw [← hord]
    exact (pow_eq_pow_iff_modEq).mp hmn
  let ι : MulAut M →* (ZMod p)ˣ :=
    { toFun := fun α => Units.mk0 (kfun α : ZMod p) (hkne0 α)
      map_one' := by
        apply Units.ext
        change (kfun 1 : ZMod p) = 1
        rw [← Nat.cast_one]
        exact hmod_eq (by rw [hkeq 1, pow_one]; rfl)
      map_mul' := fun α β => by
        apply Units.ext
        change (kfun (α * β) : ZMod p) = (kfun α : ZMod p) * (kfun β : ZMod p)
        rw [← Nat.cast_mul]
        apply hmod_eq
        rw [hkeq (α * β), pow_mul, hkeq α, ← map_pow, hkeq β]
        rfl }
  refine ⟨ι, fun α β h => ?_⟩
  have hcast : (kfun α : ZMod p) = (kfun β : ZMod p) := congrArg Units.val h
  have hmod : kfun α ≡ kfun β [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hkeq' : kfun α = kfun β := by
    have := hmod.eq_of_lt_of_lt (hklt α) (hklt β)
    exact this
  have hgf : α g = β g := by rw [← hkeq α, ← hkeq β, hkeq']
  ext x
  obtain ⟨z, rfl⟩ := hg x
  rw [map_zpow, map_zpow, hgf]

private theorem cyclic_mulEquiv_zmod {R : Type*} [Group R] [Finite R] [hcyc : IsCyclic R]
    {n : ℕ} (hn : Nat.card R = n) :
    Nonempty (R ≃* Multiplicative (ZMod n)) := by
  have hnpos : 0 < n := hn ▸ Nat.card_pos
  haveI : NeZero n := ⟨hnpos.ne'⟩
  obtain ⟨r, hr⟩ := hcyc.exists_generator
  have hord : orderOf r = n := by rw [← hn]; exact orderOf_eq_card_of_forall_mem_zpowers hr
  have hrn : r ^ n = 1 := by rw [← hord]; exact pow_orderOf_eq_one r
  let f : Multiplicative (ZMod n) →* R :=
    { toFun := fun k => r ^ (Multiplicative.toAdd k).val
      map_one' := by simp
      map_mul' := fun x y => by
        change r ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
          r ^ (Multiplicative.toAdd x).val * r ^ (Multiplicative.toAdd y).val
        rw [← pow_add, ZMod.val_add]
        have hdiv := (Nat.div_add_mod ((Multiplicative.toAdd x).val +
          (Multiplicative.toAdd y).val) n).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul, hrn, one_pow, one_mul] }
  have hinj : Function.Injective f := by
    intro x y hxy
    have hmod : (Multiplicative.toAdd x).val ≡ (Multiplicative.toAdd y).val [MOD n] := by
      have h0 : (Multiplicative.toAdd x).val ≡ (Multiplicative.toAdd y).val [MOD orderOf r] :=
        pow_eq_pow_iff_modEq.mp hxy
      rwa [hord] at h0
    have hval : (Multiplicative.toAdd x).val = (Multiplicative.toAdd y).val :=
      hmod.eq_of_lt_of_lt (ZMod.val_lt _) (ZMod.val_lt _)
    exact Multiplicative.toAdd.injective (ZMod.val_injective n hval)
  have hbij : Function.Bijective f :=
    hinj.bijective_of_nat_card_le (by
      rw [hn, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

/-- Every group `G` of order `2 ^ a * p` (`p` odd prime) admits a structural tuple
`(O, K, t, φ, x)` over any given Sylow `2`-subgroup `P`. -/
private theorem structure_of_two_pow_mul_prime {G : Type*} [Group G] [Finite G]
    {a p : ℕ} [hp : Fact p.Prime] (hodd : Odd p) (hG : Nat.card G = 2 ^ a * p)
    (P : Sylow 2 G) :
    ∃ (b : ℕ) (hb : b ≤ a) (O K : Subgroup G) (_ : O.Normal) (_ : K.Normal)
      (hOP : O ≤ P.toSubgroup) (_ : O ≤ K),
      Nat.card O = 2 ^ b ∧ Nat.card K = 2 ^ b * p ∧
      (∃ t : G, t ∈ K ∧ orderOf t = p) ∧
      (∃ φ : P.toSubgroup →* Multiplicative (ZMod (2 ^ (a - b))),
        φ.ker = O.subgroupOf P.toSubgroup) ∧
      (∃ x : P.toSubgroup, ∀ y : P.toSubgroup, ∃ (k : ℕ) (o : O),
        y.1 = x.1 ^ k * o.1) := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Group.IsSolvable G := solvable_of_two_pow_mul_prime hp.out hG
  have hcop_p2 : p.Coprime 2 := by
    refine (Nat.coprime_primes hp.out Nat.prime_two).mpr ?_
    rintro rfl
    exact Nat.not_odd_iff_even.mpr even_two hodd
  have hPcard : Nat.card P.toSubgroup = 2 ^ a := by
    have hndvd : ¬ 2 ∣ p := fun hd =>
      Nat.prime_two.ne_one (Nat.dvd_one.mp (hcop_p2.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl))
    have hfac : (Nat.card G).factorization 2 = a := by
      rw [hG, Nat.factorization_mul (by positivity) hp.out.ne_zero, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
    rw [show Nat.card P.toSubgroup = Nat.card P from rfl, P.card_eq_multiplicity, hfac]
  obtain ⟨O, hOn, hOp, hOmax⟩ := exists_max_normal_two_subgroup G
  haveI : O.Normal := hOn
  obtain ⟨b, hOcard⟩ := hOp.exists_card_eq
  have hOP : O ≤ P.toSubgroup := normal_isPGroup_le_sylow O hOn hOp P
  have hb : b ≤ a := by
    have hd : 2 ^ b ∣ 2 ^ a := by
      rw [← hOcard, ← hPcard]
      exact Subgroup.card_dvd_of_le hOP
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hd
  let Gbar := G ⧸ O
  have hGbar_card : Nat.card Gbar = 2 ^ (a - b) * p := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup O
    rw [hG, hOcard] at h1
    have h2 : 2 ^ a * p = (2 ^ (a - b) * p) * 2 ^ b := by
      calc 2 ^ a * p = (2 ^ (a - b) * 2 ^ b) * p := by rw [← pow_add, Nat.sub_add_cancel hb]
        _ = (2 ^ (a - b) * p) * 2 ^ b := by ring
    rw [h2] at h1
    exact (Nat.eq_of_mul_eq_mul_right (by positivity) h1).symm
  have hno2 : ∀ Nbar : Subgroup Gbar, Nbar.Normal → IsPGroup 2 Nbar → Nbar = ⊥ := by
    intro Nbar hNn hNp
    obtain ⟨c, hNc⟩ := hNp.exists_card_eq
    let N := Nbar.comap (QuotientGroup.mk' O)
    have hNcard : Nat.card N = 2 ^ (c + b) := by
      rw [card_comap_mk' O Nbar, hNc, hOcard, ← pow_add]
    have hle : Nat.card N ≤ Nat.card O := hOmax N inferInstance (IsPGroup.of_card hNcard)
    rw [hNcard, hOcard] at hle
    have hcb : c + b ≤ b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
    have hc0 : c = 0 := by omega
    rw [hc0, pow_zero] at hNc
    exact Subgroup.card_eq_one.mp hNc
  haveI : Nontrivial Gbar := by
    rw [← Finite.one_lt_card_iff_nontrivial, hGbar_card]
    have h1 : 1 ≤ 2 ^ (a - b) := Nat.one_le_two_pow
    have h2 : 1 < p := hp.out.one_lt
    nlinarith
  obtain ⟨Mbar, hMn, hMne, hMcomm, hMmin⟩ := exists_minimal_normal_abelian (G := Gbar)
  haveI : Mbar.Normal := hMn
  haveI : IsMulCommutative Mbar := hMcomm
  have hMgt1 : 1 < Nat.card Mbar := (Subgroup.one_lt_card_iff_ne_bot Mbar).mpr hMne
  let q := (Nat.card Mbar).minFac
  have hqprime : q.Prime := Nat.minFac_prime hMgt1.ne'
  haveI : Fact q.Prime := ⟨hqprime⟩
  obtain ⟨Sq⟩ : Nonempty (Sylow q Mbar) := inferInstance
  haveI : Sq.toSubgroup.Normal := inferInstance
  haveI : Sq.toSubgroup.Characteristic := Sq.characteristic_of_normal inferInstance
  have hSq_map_n : (Sq.toSubgroup.map Mbar.subtype).Normal :=
    normal_map_subtype_of_char Mbar Sq.toSubgroup
  have hSq_ne : Sq.toSubgroup.map Mbar.subtype ≠ ⊥ := by
    intro hb0
    apply Sq.ne_bot_of_dvd_card (Nat.minFac_dvd (Nat.card Mbar))
    exact Subgroup.map_injective Mbar.subtype_injective (by rw [Subgroup.map_bot]; exact hb0)
  have hSq_eq : Sq.toSubgroup.map Mbar.subtype = Mbar :=
    (hMmin _ hSq_map_n (Subgroup.map_subtype_le _)).resolve_left hSq_ne
  have hMisQ : IsPGroup q Mbar := by
    have hStop : Sq.toSubgroup = ⊤ :=
      Subgroup.map_injective Mbar.subtype_injective
        (by rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]; exact hSq_eq)
    intro x
    obtain ⟨k, hk⟩ := Sq.2 ⟨x, hStop ▸ Subgroup.mem_top x⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  have hqdvd : q ∣ 2 ^ (a - b) * p :=
    (Nat.minFac_dvd _).trans (hGbar_card ▸ Subgroup.card_subgroup_dvd_card Mbar)
  have hqp : q = p := by
    rcases hqprime.dvd_mul.mp hqdvd with hq2 | hqpr
    · have hqeq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hqprime Nat.prime_two).mp
        (hqprime.dvd_of_dvd_pow hq2)
      rw [hqeq2] at hMisQ
      exact absurd (hno2 Mbar hMn hMisQ) hMne
    · exact (Nat.prime_dvd_prime_iff_eq hqprime hp.out).mp hqpr
  have hMisP : IsPGroup p Mbar := hqp ▸ hMisQ
  obtain ⟨rM, hrM⟩ := hMisP.exists_card_eq
  have hMcard : Nat.card Mbar = p := by
    have hd : p ^ rM ∣ 2 ^ (a - b) * p :=
      hrM ▸ hGbar_card ▸ Subgroup.card_subgroup_dvd_card Mbar
    have hcop_pow : (p ^ rM).Coprime (2 ^ (a - b)) := (hcop_p2.pow_left rM).pow_right (a - b)
    have hdp : p ^ rM ∣ p := hcop_pow.dvd_of_dvd_mul_left hd
    have hr1 : 1 ≤ rM := by
      by_contra h0
      have hr0 : rM = 0 := by omega
      rw [hr0, pow_zero] at hrM
      omega
    have hrle : rM ≤ 1 := by
      simpa using (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp (by simpa using hdp)
    rw [hrM, show rM = 1 by omega, pow_one]
  -- Centralizer of Mbar equals Mbar
  let C : Subgroup Gbar := Subgroup.centralizer (Mbar : Set Gbar)
  have hCn : C.Normal := by
    refine ⟨fun c hc g => Subgroup.mem_centralizer_iff.mpr fun m hm => ?_⟩
    have hm' : g⁻¹ * m * g ∈ Mbar := by
      have h0 := hMn.conj_mem m hm g⁻¹
      rwa [inv_inv] at h0
    have hcomm : (g⁻¹ * m * g) * c = c * (g⁻¹ * m * g) :=
      Subgroup.mem_centralizer_iff.mp hc (g⁻¹ * m * g) hm'
    calc m * (g * c * g⁻¹) = g * ((g⁻¹ * m * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * m * g)) * g⁻¹ := by rw [hcomm]
      _ = (g * c * g⁻¹) * m := by group
  have hMleC : Mbar ≤ C := fun m hm n hn =>
    congrArg Subtype.val (hMcomm.is_comm.comm ⟨n, hn⟩ ⟨m, hm⟩)
  have hCeqM : C = Mbar := by
    let M0 : Subgroup C := Mbar.subgroupOf C
    haveI : M0.Normal := Subgroup.normal_subgroupOf
    have hM0card : Nat.card M0 = p :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hMleC).toEquiv).trans hMcard
    have hCmul : M0.index * p = Nat.card C := by
      simpa [hM0card] using Subgroup.index_mul_card M0
    have hCdvd : Nat.card C ∣ 2 ^ (a - b) * p :=
      hGbar_card ▸ Subgroup.card_subgroup_dvd_card C
    have hidx_dvd : M0.index ∣ 2 ^ (a - b) := by
      rw [← hCmul] at hCdvd
      exact (Nat.mul_dvd_mul_iff_right hp.out.pos).mp hCdvd
    obtain ⟨c2, _, hc2⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hidx_dvd
    have hcop_M0 : (Nat.card M0).Coprime M0.index := by
      rw [hM0card, hc2]
      exact hcop_p2.pow_right c2
    obtain ⟨Q0, hQ0⟩ := Subgroup.exists_right_complement'_of_coprime hcop_M0
    have hQ0card : Nat.card Q0 = 2 ^ c2 := by
      have hmul := hQ0.card_mul_card
      rw [hM0card, ← hCmul, mul_comm M0.index p] at hmul
      rw [← hc2]
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos hmul
    have hQ0p : IsPGroup 2 Q0 := IsPGroup.of_card hQ0card
    have hQ0n : Q0.Normal := by
      refine ⟨fun q hq g => ?_⟩
      have hmem_top : g ∈ M0 ⊔ Q0 := hQ0.sup_eq_top ▸ Subgroup.mem_top g
      obtain ⟨m, hm, q', hq', rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hmem_top
      have hm_comm : ∀ z : C, m * z = z * m := fun z =>
        Subtype.ext (Subgroup.mem_centralizer_iff.mp z.2 m.1 (Subgroup.mem_subgroupOf.mp hm))
      have hconj : (m * q') * q * (m * q')⁻¹ = q' * q * q'⁻¹ := by
        calc (m * q') * q * (m * q')⁻¹ = m * (q' * q * q'⁻¹) * m⁻¹ := by group
          _ = (q' * q * q'⁻¹) * m * m⁻¹ := by rw [hm_comm]
          _ = q' * q * q'⁻¹ := by group
      rw [hconj]
      exact Q0.mul_mem (Q0.mul_mem hq' hq) (Q0.inv_mem hq')
    haveI : Q0.Normal := hQ0n
    have hQ0char : Q0.Characteristic := by
      refine (Subgroup.characteristic_iff_map_eq (H := Q0)).mpr fun α => ?_
      have hle : Q0.map α.toMonoidHom ≤ Q0 := by
        rintro _ ⟨q, hq, rfl⟩
        obtain ⟨k, hk⟩ := hQ0p ⟨q, hq⟩
        have hqpow : (α q) ^ (2 ^ k) = 1 := by
          rw [← map_pow, show q ^ 2 ^ k = 1 from congrArg Subtype.val hk, map_one]
        have hbar : (QuotientGroup.mk (α q) : C ⧸ Q0) ^ (2 ^ k) = 1 := by
          rw [← QuotientGroup.mk_pow, hqpow, QuotientGroup.mk_one]
        have hqcard : Nat.card (C ⧸ Q0) = p := by
          have hm1 := Subgroup.card_eq_card_quotient_mul_card_subgroup Q0
          rw [hQ0card, ← hCmul, hc2, mul_comm (2 ^ c2) p] at hm1
          exact (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos c2) hm1).symm
        have hbarp : (QuotientGroup.mk (α q) : C ⧸ Q0) ^ p = 1 := by
          rw [← hqcard]; exact pow_card_eq_one'
        have hd1 : orderOf (QuotientGroup.mk (α q) : C ⧸ Q0) ∣ 2 ^ k :=
          orderOf_dvd_of_pow_eq_one hbar
        have hd2 : orderOf (QuotientGroup.mk (α q) : C ⧸ Q0) ∣ p :=
          orderOf_dvd_of_pow_eq_one hbarp
        have hord1 : orderOf (QuotientGroup.mk (α q) : C ⧸ Q0) = 1 :=
          Nat.dvd_one.mp ((hcop_p2.pow_right k).gcd_eq_one ▸ Nat.dvd_gcd hd2 hd1)
        exact (QuotientGroup.eq_one_iff (α q)).mp (orderOf_eq_one_iff.mp hord1)
      apply Subgroup.eq_of_le_of_card_ge hle
      rw [Nat.card_congr (Subgroup.equivMapOfInjective Q0 α.toMonoidHom α.injective).toEquiv]
    haveI : C.Normal := hCn
    haveI : Q0.Characteristic := hQ0char
    let Q := Q0.map C.subtype
    have hQn : Q.Normal := normal_map_subtype_of_char C Q0
    have hQcard : Nat.card Q = 2 ^ c2 := by
      rw [← hQ0card]
      exact (Nat.card_congr (Subgroup.equivMapOfInjective Q0 C.subtype Subtype.coe_injective).toEquiv).symm
    have hQbot : Q = ⊥ := hno2 Q hQn (IsPGroup.of_card hQcard)
    have hQ1 : 2 ^ c2 = 1 := by rw [← hQcard, hQbot, Subgroup.card_bot]
    have hCcard : Nat.card C = p := by rw [← hCmul, hc2, hQ1, one_mul]
    exact (Subgroup.eq_of_le_of_card_ge hMleC (by rw [hCcard, hMcard])).symm
  -- Embed Gbar / Mbar into (ZMod p)ˣ
  obtain ⟨ι, hι_inj⟩ := mulAut_prime_embed_zmod_units hMcard
  let conjM : Gbar →* MulAut Mbar :=
    { toFun := fun g => MulAut.conjNormal g
      map_one' := by ext ⟨m, hm⟩; simp [MulAut.conjNormal]
      map_mul' := fun g₁ g₂ => by
        ext ⟨m, hm⟩
        change g₁ * g₂ * m * (g₁ * g₂)⁻¹ = g₁ * (g₂ * m * g₂⁻¹) * g₁⁻¹
        group }
  let χ : Gbar →* (ZMod p)ˣ := ι.comp conjM
  have hχ_ker : χ.ker = Mbar := by
    ext g
    simp only [MonoidHom.mem_ker, χ, MonoidHom.comp_apply]
    constructor
    · intro hg
      have hc1 : conjM g = 1 := hι_inj (hg.trans (map_one ι).symm)
      rw [← hCeqM]
      intro m hm
      have := congrArg Subtype.val (DFunLike.congr_fun hc1 ⟨m, hm⟩)
      change g * m * g⁻¹ = m at this
      calc m * g = (g * m * g⁻¹) * g := by rw [this]
        _ = g * m := by group
    · intro hg
      have hcg : conjM g = 1 := by
        ext ⟨m, hm⟩
        change g * m * g⁻¹ = m
        have := (hMleC hg) m hm
        calc g * m * g⁻¹ = (m * g) * g⁻¹ := by rw [this]
          _ = m := by group
      rw [hcg, map_one]
  -- Pull back Mbar to K ◁ G
  let K : Subgroup G := Mbar.comap (QuotientGroup.mk' O)
  have hKn : K.Normal := inferInstance
  have hOK : O ≤ K := by
    rw [← QuotientGroup.ker_mk' O]
    exact Subgroup.ker_le_comap _ _
  have hKcard : Nat.card K = 2 ^ b * p := by
    rw [card_comap_mk' O Mbar, hMcard, hOcard, mul_comm]
  have ht_ex : ∃ t : G, t ∈ K ∧ orderOf t = p := by
    have hd : p ∣ Nat.card K := by rw [hKcard]; exact dvd_mul_left p _
    obtain ⟨⟨t, htK⟩, htord⟩ := exists_prime_orderOf_dvd_card' p hd
    rw [Subgroup.orderOf_mk] at htord
    exact ⟨t, htK, htord⟩
  -- Restrict χ to P : kernel is O.subgroupOf P, image is cyclic of order 2^(a-b)
  let π : P.toSubgroup →* (ZMod p)ˣ := χ.comp ((QuotientGroup.mk' O).comp P.toSubgroup.subtype)
  have hπ_ker : π.ker = O.subgroupOf P.toSubgroup := by
    ext ⟨y, hyP⟩
    simp only [MonoidHom.mem_ker, π, MonoidHom.comp_apply, Subgroup.coe_subtype,
      Subgroup.mem_subgroupOf]
    constructor
    · intro hy
      have hyM : QuotientGroup.mk' O y ∈ Mbar := by rwa [← hχ_ker]
      have hyK : y ∈ K := hyM
      have hO_le_inf : O ≤ P.toSubgroup ⊓ K := le_inf hOP hOK
      have hd1 : Nat.card (P.toSubgroup ⊓ K : Subgroup G) ∣ 2 ^ a :=
        hPcard ▸ Subgroup.card_dvd_of_le inf_le_left
      have hd2 : Nat.card (P.toSubgroup ⊓ K : Subgroup G) ∣ 2 ^ b * p :=
        hKcard ▸ Subgroup.card_dvd_of_le inf_le_right
      obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd1
      rw [hc] at hd2
      have hcop_cp : (2 ^ c).Coprime p := hcop_p2.symm.pow_left c
      have hcb : 2 ^ c ∣ 2 ^ b := hcop_cp.dvd_of_dvd_mul_right hd2
      have hle : Nat.card (P.toSubgroup ⊓ K : Subgroup G) ≤ Nat.card O := by
        rw [hc, hOcard]; exact Nat.le_of_dvd (by positivity) hcb
      have heq : O = P.toSubgroup ⊓ K := Subgroup.eq_of_le_of_card_ge hO_le_inf hle
      exact heq ▸ ⟨hyP, hyK⟩
    · intro hyO
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).mpr hyO, map_one]
  have hrange_card : Nat.card π.range = 2 ^ (a - b) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
    rw [hPcard, Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv, hπ_ker,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hOP).toEquiv, hOcard] at h1
    have h2 : 2 ^ a = 2 ^ (a - b) * 2 ^ b := by rw [← pow_add, Nat.sub_add_cancel hb]
    rw [h2] at h1
    exact (Nat.eq_of_mul_eq_mul_right (by positivity) h1).symm
  haveI : IsCyclic π.range := inferInstance
  obtain ⟨eR⟩ := cyclic_mulEquiv_zmod hrange_card
  let φ : P.toSubgroup →* Multiplicative (ZMod (2 ^ (a - b))) := eR.toMonoidHom.comp π.rangeRestrict
  have hφ_ker : φ.ker = O.subgroupOf P.toSubgroup := by
    rw [← hπ_ker]
    ext y
    simp only [MonoidHom.mem_ker, φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    constructor
    · intro hy
      have h1 : π.rangeRestrict y = 1 := eR.injective (hy.trans (map_one eR).symm)
      exact congrArg Subtype.val h1
    · intro hy
      have h1 : π.rangeRestrict y = 1 := Subtype.ext hy
      rw [h1, map_one]
  have hx_ex : ∃ x : P.toSubgroup, ∀ y : P.toSubgroup, ∃ (k : ℕ) (o : O),
      y.1 = x.1 ^ k * o.1 := by
    obtain ⟨r, hr⟩ := (‹IsCyclic π.range›).exists_generator
    obtain ⟨x, hx⟩ := π.rangeRestrict_surjective r
    refine ⟨x, fun y => ?_⟩
    obtain ⟨z, hz⟩ := hr (π.rangeRestrict y)
    let m : ℕ := orderOf r
    have hmpos : 0 < m := orderOf_pos r
    let k : ℕ := (z % (m : ℤ)).toNat
    have h0 := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hmpos.ne')
    have hrk : r ^ k = π.rangeRestrict y := by
      rw [← zpow_natCast, show (k : ℤ) = z % (m : ℤ) from Int.toNat_of_nonneg h0,
        show (m : ℤ) = (orderOf r : ℤ) from rfl, zpow_mod_orderOf]
      exact hz
    have hdiff : (x ^ k)⁻¹ * y ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow]
      have hx' : π x = r.1 := congrArg Subtype.val hx
      have hy' : π y = r.1 ^ k := by simpa using (congrArg Subtype.val hrk).symm
      rw [hx', hy', inv_mul_cancel]
    rw [hπ_ker, Subgroup.mem_subgroupOf] at hdiff
    refine ⟨k, ⟨((x ^ k)⁻¹ * y).1, hdiff⟩, ?_⟩
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Subgroup.coe_pow]
    group
  exact ⟨b, hb, O, K, hOn, hKn, hOP, hOK, hOcard, hKcard, ht_ex, ⟨φ, hφ_ker⟩, hx_ex⟩

private theorem mk_nf_bij {G : Type*} [Group G] [Finite G] {k p : ℕ} [hp : Fact p.Prime]
    (hcop : p.Coprime 2) (H : Subgroup G) (t : G)
    (hHc : Nat.card H = 2 ^ k) (hGc : Nat.card G = 2 ^ k * p) (htord : orderOf t = p) :
    Function.Bijective (fun q : H × Fin p => q.1.1 * t ^ q.2.1) := by
  have hinj : Function.Injective (fun q : H × Fin p => q.1.1 * t ^ q.2.1) := by
    rintro ⟨h₁, i₁⟩ ⟨h₂, i₂⟩ heq
    have hpow_mem : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → j₂ < p →
        ∀ {u₁ u₂ : H}, u₁.1 * t ^ j₁ = u₂.1 * t ^ j₂ → j₁ = j₂ := by
      intro j₁ j₂ hle hlt u₁ u₂ hu
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
      have htc : t ^ c = u₂.1⁻¹ * u₁.1 := by
        rw [add_comm j₁ c, pow_add, ← mul_assoc] at hu
        have h' : u₁.1 = u₂.1 * t ^ c := mul_right_cancel hu
        rw [h']; group
      have hmemH : t ^ c ∈ H := htc ▸ H.mul_mem (H.inv_mem u₂.2) u₁.2
      have hd1 : orderOf (t ^ c) ∣ 2 ^ k := by
        rw [← Subgroup.orderOf_mk (H := H) (t ^ c) hmemH, ← hHc]
        exact orderOf_dvd_natCard _
      have hd2 : orderOf (t ^ c) ∣ p := by
        apply orderOf_dvd_of_pow_eq_one
        rw [← pow_mul, mul_comm, pow_mul, ← htord, pow_orderOf_eq_one, one_pow]
      have h1 : t ^ c = 1 :=
        orderOf_eq_one_iff.mp (Nat.dvd_one.mp ((hcop.pow_right k).gcd_eq_one ▸ Nat.dvd_gcd hd2 hd1))
      have hpc : p ∣ c := htord ▸ orderOf_dvd_of_pow_eq_one h1
      have hc0 : c = 0 := Nat.eq_zero_of_dvd_of_lt hpc (by omega)
      omega
    have hi : i₁.1 = i₂.1 := by
      rcases le_total i₁.1 i₂.1 with h | h
      · exact hpow_mem h i₂.isLt heq
      · exact (hpow_mem h i₁.isLt heq.symm).symm
    have hi' : i₁ = i₂ := Fin.ext hi
    subst hi'
    exact Prod.ext (Subtype.ext (mul_right_cancel heq)) rfl
  refine hinj.bijective_of_nat_card_le ?_
  rw [hGc, Nat.card_prod, hHc, Nat.card_fin]

/-- Reconstruct a group isomorphism from matching structural data over `P₁ ≃* P₂`. -/
private theorem mulEquiv_of_matching_data {G₁ G₂ : Type*} [Group G₁] [Finite G₁]
    [Group G₂] [Finite G₂] {a b p : ℕ} [hp : Fact p.Prime] (hodd : Odd p)
    (hG₁ : Nat.card G₁ = 2 ^ a * p) (hG₂ : Nat.card G₂ = 2 ^ a * p)
    (P₁ : Subgroup G₁) (P₂ : Subgroup G₂)
    (hP₁ : Nat.card P₁ = 2 ^ a) (hP₂ : Nat.card P₂ = 2 ^ a)
    (O₁ K₁ : Subgroup G₁) [hO₁n : O₁.Normal] [hK₁n : K₁.Normal]
    (O₂ K₂ : Subgroup G₂) [hO₂n : O₂.Normal] [hK₂n : K₂.Normal]
    (hO₁P : O₁ ≤ P₁) (hO₂P : O₂ ≤ P₂) (hO₁K : O₁ ≤ K₁) (hO₂K : O₂ ≤ K₂)
    (hO₁c : Nat.card O₁ = 2 ^ b) (hO₂c : Nat.card O₂ = 2 ^ b)
    (hK₁c : Nat.card K₁ = 2 ^ b * p) (hK₂c : Nat.card K₂ = 2 ^ b * p)
    (t₁ : G₁) (ht₁K : t₁ ∈ K₁) (ht₁ord : orderOf t₁ = p)
    (t₂ : G₂) (ht₂K : t₂ ∈ K₂) (ht₂ord : orderOf t₂ = p)
    (ψ : P₁ ≃* P₂)
    (hψO : ∀ y : P₁, y.1 ∈ O₁ ↔ (ψ y).1 ∈ O₂)
    (x₁ : P₁) (x₂ : P₂) (hψx : ψ x₁ = x₂)
    (hxgen : ∀ y : P₁, ∃ (k : ℕ) (o : O₁), y.1 = x₁.1 ^ k * o.1)
    (hα : ∀ o : O₁,
      (ψ ⟨t₁ * o.1 * t₁⁻¹, hO₁P (hO₁n.conj_mem o.1 o.2 t₁)⟩).1 =
        t₂ * (ψ ⟨o.1, hO₁P o.2⟩).1 * t₂⁻¹)
    (o₀ : O₁) (r₀ : Fin p)
    (hxt₁ : x₁.1⁻¹ * t₁ * x₁.1 = o₀.1 * t₁ ^ r₀.1)
    (hxt₂ : x₂.1⁻¹ * t₂ * x₂.1 = (ψ ⟨o₀.1, hO₁P o₀.2⟩).1 * t₂ ^ r₀.1) :
    Nonempty (G₁ ≃* G₂) := by
  have hcop_p2 : p.Coprime 2 := by
    refine (Nat.coprime_primes hp.out Nat.prime_two).mpr ?_
    rintro rfl
    exact Nat.not_odd_iff_even.mpr even_two hodd
  have ht₁p : t₁ ^ p = 1 := by rw [← ht₁ord]; exact pow_orderOf_eq_one t₁
  have ht₂p : t₂ ^ p = 1 := by rw [← ht₂ord]; exact pow_orderOf_eq_one t₂
  let nf₁ : P₁ × Fin p ≃ G₁ :=
    Equiv.ofBijective _ (mk_nf_bij hcop_p2 P₁ t₁ hP₁ hG₁ ht₁ord)
  let nf₂ : P₂ × Fin p ≃ G₂ :=
    Equiv.ofBijective _ (mk_nf_bij hcop_p2 P₂ t₂ hP₂ hG₂ ht₂ord)
  have ht₁K_ord : orderOf (⟨t₁, ht₁K⟩ : K₁) = p := by rwa [Subgroup.orderOf_mk]
  have ht₂K_ord : orderOf (⟨t₂, ht₂K⟩ : K₂) = p := by rwa [Subgroup.orderOf_mk]
  let nfK₁ : O₁.subgroupOf K₁ × Fin p ≃ K₁ :=
    Equiv.ofBijective _ (mk_nf_bij hcop_p2 (O₁.subgroupOf K₁) ⟨t₁, ht₁K⟩
      ((Nat.card_congr (Subgroup.subgroupOfEquivOfLe hO₁K).toEquiv).trans hO₁c) hK₁c ht₁K_ord)
  let nfK₂ : O₂.subgroupOf K₂ × Fin p ≃ K₂ :=
    Equiv.ofBijective _ (mk_nf_bij hcop_p2 (O₂.subgroupOf K₂) ⟨t₂, ht₂K⟩
      ((Nat.card_congr (Subgroup.subgroupOfEquivOfLe hO₂K).toEquiv).trans hO₂c) hK₂c ht₂K_ord)
  -- ψ restricted to O₁ → O₂
  let ψO (o : O₁) : O₂ := ⟨(ψ ⟨o.1, hO₁P o.2⟩).1, (hψO ⟨o.1, hO₁P o.2⟩).mp o.2⟩
  have hα_pow : ∀ (n : ℕ) (o : O₁),
      (ψ ⟨t₁ ^ n * o.1 * (t₁ ^ n)⁻¹, hO₁P (hO₁n.conj_mem o.1 o.2 (t₁ ^ n))⟩).1 =
        t₂ ^ n * (ψ ⟨o.1, hO₁P o.2⟩).1 * (t₂ ^ n)⁻¹ := by
    intro n
    induction n with
    | zero => intro o; simp
    | succ n ih =>
      intro o
      let o' : O₁ := ⟨t₁ ^ n * o.1 * (t₁ ^ n)⁻¹, hO₁n.conj_mem o.1 o.2 (t₁ ^ n)⟩
      have heq : t₁ ^ (n + 1) * o.1 * (t₁ ^ (n + 1))⁻¹ = t₁ * o'.1 * t₁⁻¹ := by
        dsimp [o']; rw [pow_succ']; group
      calc (ψ ⟨t₁ ^ (n + 1) * o.1 * (t₁ ^ (n + 1))⁻¹, _⟩).1
          = (ψ ⟨t₁ * o'.1 * t₁⁻¹, hO₁P (hO₁n.conj_mem o'.1 o'.2 t₁)⟩).1 := by
              congr 2; exact Subtype.ext heq
        _ = t₂ * (ψ ⟨o'.1, hO₁P o'.2⟩).1 * t₂⁻¹ := hα o'
        _ = t₂ * (t₂ ^ n * (ψ ⟨o.1, hO₁P o.2⟩).1 * (t₂ ^ n)⁻¹) * t₂⁻¹ := by rw [ih o]
        _ = t₂ ^ (n + 1) * (ψ ⟨o.1, hO₁P o.2⟩).1 * (t₂ ^ (n + 1))⁻¹ := by rw [pow_succ']; group
  -- Define Ψ : G₁ ≃ G₂ on normal forms
  let Ψe : G₁ ≃ G₂ := nf₁.symm.trans ((Equiv.prodCongr ψ.toEquiv (Equiv.refl _)).trans nf₂)
  have hΨ_nf : ∀ (y : P₁) (i : Fin p), Ψe (y.1 * t₁ ^ i.1) = (ψ y).1 * t₂ ^ i.1 := by
    intro y i
    change nf₂ (ψ (nf₁.symm (nf₁ (y, i))).1, (nf₁.symm (nf₁ (y, i))).2) = _
    rw [nf₁.symm_apply_apply]
    rfl
  have hΨ_nf' : ∀ (y : P₁) (i : ℕ), Ψe (y.1 * t₁ ^ i) = (ψ y).1 * t₂ ^ i := by
    intro y i
    have hm1 : t₁ ^ (i % p) = t₁ ^ i := by
      conv_rhs => rw [← Nat.div_add_mod i p, pow_add, pow_mul, ht₁p, one_pow, one_mul]
    have hm2 : t₂ ^ (i % p) = t₂ ^ i := by
      conv_rhs => rw [← Nat.div_add_mod i p, pow_add, pow_mul, ht₂p, one_pow, one_mul]
    rw [← hm1, ← hm2]
    exact hΨ_nf y ⟨i % p, Nat.mod_lt i hp.out.pos⟩
  have hΨ_mul_K : ∀ (y : P₁) (w : K₁), Ψe (y.1 * w.1) = (ψ y).1 * Ψe w.1 := by
    intro y w
    obtain ⟨⟨⟨⟨o, hoK⟩, hoO⟩, i⟩, hwi⟩ := nfK₁.surjective w
    have hw : w.1 = o * t₁ ^ i.1 := by
      have := congrArg Subtype.val hwi.symm
      exact this
    have h1 : y.1 * w.1 = (y * ⟨o, hO₁P hoO⟩ : P₁).1 * t₁ ^ i.1 := by
      rw [hw]; simp [mul_assoc]
    rw [h1, hΨ_nf, map_mul, Subgroup.coe_mul, mul_assoc, hw,
      show o * t₁ ^ i.1 = (⟨o, hO₁P hoO⟩ : P₁).1 * t₁ ^ i.1 from rfl, hΨ_nf]
  have hΨ_K_mul : ∀ (w₁ w₂ : K₁), Ψe (w₁.1 * w₂.1) = Ψe w₁.1 * Ψe w₂.1 := by
    intro w₁ w₂
    obtain ⟨⟨⟨⟨o₁, _⟩, ho₁⟩, i₁⟩, hw₁⟩ := nfK₁.surjective w₁
    obtain ⟨⟨⟨⟨o₂, _⟩, ho₂⟩, i₂⟩, hw₂⟩ := nfK₁.surjective w₂
    have h1 : w₁.1 = o₁ * t₁ ^ i₁.1 := congrArg Subtype.val hw₁.symm
    have h2 : w₂.1 = o₂ * t₁ ^ i₂.1 := congrArg Subtype.val hw₂.symm
    let o₂' : P₁ := ⟨t₁ ^ i₁.1 * o₂ * (t₁ ^ i₁.1)⁻¹, hO₁P (hO₁n.conj_mem o₂ ho₂ (t₁ ^ i₁.1))⟩
    have hprod : w₁.1 * w₂.1 = (⟨o₁, hO₁P ho₁⟩ * o₂' : P₁).1 * t₁ ^ (i₁.1 + i₂.1) := by
      rw [h1, h2, pow_add]
      change o₁ * t₁ ^ i₁.1 * (o₂ * t₁ ^ i₂.1) =
        o₁ * (t₁ ^ i₁.1 * o₂ * (t₁ ^ i₁.1)⁻¹) * (t₁ ^ i₁.1 * t₁ ^ i₂.1)
      group
    rw [hprod, hΨ_nf', map_mul, Subgroup.coe_mul, hα_pow i₁.1 ⟨o₂, ho₂⟩, pow_add,
      h1, h2,
      show o₁ * t₁ ^ i₁.1 = (⟨o₁, hO₁P ho₁⟩ : P₁).1 * t₁ ^ i₁.1 from rfl,
      show o₂ * t₁ ^ i₂.1 = (⟨o₂, hO₁P ho₂⟩ : P₁).1 * t₁ ^ i₂.1 from rfl,
      hΨ_nf, hΨ_nf]
    group
  have hΨ_K_pow : ∀ (w : K₁) (n : ℕ), Ψe (w.1 ^ n) = (Ψe w.1) ^ n := by
    intro w n
    induction n with
    | zero =>
      simp only [pow_zero]
      simpa using hΨ_nf' 1 0
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih]
      exact hΨ_K_mul ⟨w.1 ^ n, K₁.pow_mem w.2 n⟩ w
  have hΨ_K_inv : ∀ (w : K₁), Ψe (w.1⁻¹) = (Ψe w.1)⁻¹ := by
    intro w
    have h1 : Ψe (w.1⁻¹ * w.1) = Ψe w.1⁻¹ * Ψe w.1 := hΨ_K_mul ⟨w.1⁻¹, K₁.inv_mem w.2⟩ w
    rw [inv_mul_cancel] at h1
    have hone : Ψe 1 = 1 := by simpa using hΨ_nf' 1 0
    rw [hone] at h1
    exact eq_inv_of_mul_eq_one_left h1.symm
  have hΨ_conj_x : ∀ (w : K₁), Ψe (x₁.1⁻¹ * w.1 * x₁.1) = x₂.1⁻¹ * Ψe w.1 * x₂.1 := by
    intro w
    obtain ⟨⟨⟨⟨o, _⟩, ho⟩, i⟩, hwi⟩ := nfK₁.surjective w
    have hw : w.1 = o * t₁ ^ i.1 := congrArg Subtype.val hwi.symm
    have hsplit : x₁.1⁻¹ * w.1 * x₁.1 = (x₁.1⁻¹ * o * x₁.1) * (x₁.1⁻¹ * t₁ * x₁.1) ^ i.1 := by
      have hcp : ∀ n : ℕ, (x₁.1⁻¹ * t₁ * x₁.1) ^ n = x₁.1⁻¹ * t₁ ^ n * x₁.1 := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, ih, pow_succ]; group
      rw [hw, hcp]; group
    have hmo : x₁.1⁻¹ * o * x₁.1 ∈ K₁ := hO₁K (by simpa [inv_inv] using hO₁n.conj_mem o ho x₁.1⁻¹)
    have hmt : x₁.1⁻¹ * t₁ * x₁.1 ∈ K₁ := by simpa [inv_inv] using hK₁n.conj_mem t₁ ht₁K x₁.1⁻¹
    rw [hsplit, hΨ_K_mul ⟨_, hmo⟩ ⟨_, K₁.pow_mem hmt i.1⟩, hΨ_K_pow ⟨_, hmt⟩ i.1]
    have hleft : Ψe (x₁.1⁻¹ * o * x₁.1) = x₂.1⁻¹ * (ψ ⟨o, hO₁P ho⟩).1 * x₂.1 := by
      have h := hΨ_nf' (x₁⁻¹ * ⟨o, hO₁P ho⟩ * x₁) 0
      simp only [pow_zero, mul_one, map_mul, map_inv, hψx, Subgroup.coe_mul,
        InvMemClass.coe_inv] at h
      exact h
    have hright : Ψe (x₁.1⁻¹ * t₁ * x₁.1) = x₂.1⁻¹ * t₂ * x₂.1 := by
      rw [hxt₁, hxt₂]
      exact hΨ_nf ⟨o₀.1, hO₁P o₀.2⟩ r₀
    have hcp2 : (x₂.1⁻¹ * t₂ * x₂.1) ^ i.1 = x₂.1⁻¹ * t₂ ^ i.1 * x₂.1 := by
      induction i.1 with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, pow_succ]; group
    rw [hleft, hright, hcp2, hw,
      show o * t₁ ^ i.1 = (⟨o, hO₁P ho⟩ : P₁).1 * t₁ ^ i.1 from rfl, hΨ_nf]
    group
  have hΨ_conj_xpow : ∀ (k : ℕ) (w : K₁),
      Ψe ((x₁.1 ^ k)⁻¹ * w.1 * x₁.1 ^ k) = (x₂.1 ^ k)⁻¹ * Ψe w.1 * x₂.1 ^ k := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      let w' : K₁ := ⟨(x₁.1 ^ k)⁻¹ * w.1 * x₁.1 ^ k,
        by simpa [inv_inv] using hK₁n.conj_mem w.1 w.2 (x₁.1 ^ k)⁻¹⟩
      have heq : (x₁.1 ^ (k + 1))⁻¹ * w.1 * x₁.1 ^ (k + 1) = x₁.1⁻¹ * w'.1 * x₁.1 := by
        dsimp [w']; rw [pow_succ]; group
      rw [heq, hΨ_conj_x w', ih w, pow_succ]
      group
  have hΨ_conj_P : ∀ (y : P₁) (w : K₁), Ψe (y.1⁻¹ * w.1 * y.1) = (ψ y).1⁻¹ * Ψe w.1 * (ψ y).1 := by
    intro y w
    obtain ⟨k, u, hyu⟩ := hxgen y
    have hy_eq : y = x₁ ^ k * ⟨u.1, hO₁P u.2⟩ := Subtype.ext hyu
    have hψy : (ψ y).1 = x₂.1 ^ k * (ψ ⟨u.1, hO₁P u.2⟩).1 := by
      rw [hy_eq, map_mul, map_pow, hψx]; rfl
    let w' : K₁ := ⟨(x₁.1 ^ k)⁻¹ * w.1 * x₁.1 ^ k,
      by simpa [inv_inv] using hK₁n.conj_mem w.1 w.2 (x₁.1 ^ k)⁻¹⟩
    have heq : y.1⁻¹ * w.1 * y.1 = u.1⁻¹ * w'.1 * u.1 := by
      rw [hyu]; dsimp [w']; group
    have hΨu : Ψe u.1 = (ψ ⟨u.1, hO₁P u.2⟩).1 := by
      simpa using hΨ_nf' ⟨u.1, hO₁P u.2⟩ 0
    rw [heq, hΨ_K_mul ⟨u.1⁻¹ * w'.1, K₁.mul_mem (K₁.inv_mem (hO₁K u.2)) w'.2⟩ ⟨u.1, hO₁K u.2⟩,
      hΨ_K_mul ⟨u.1⁻¹, K₁.inv_mem (hO₁K u.2)⟩ w', hΨ_K_inv ⟨u.1, hO₁K u.2⟩,
      hΨu, hΨ_conj_xpow k w, hψy]
    group
  refine ⟨{ Ψe with map_mul' := fun g₁ g₂ => ?_ }⟩
  obtain ⟨⟨y₁, i₁⟩, rfl⟩ := nf₁.surjective g₁
  obtain ⟨⟨y₂, i₂⟩, rfl⟩ := nf₁.surjective g₂
  change Ψe ((y₁.1 * t₁ ^ i₁.1) * (y₂.1 * t₁ ^ i₂.1)) =
    Ψe (y₁.1 * t₁ ^ i₁.1) * Ψe (y₂.1 * t₁ ^ i₂.1)
  let c : K₁ := ⟨y₂.1⁻¹ * t₁ ^ i₁.1 * y₂.1,
    by simpa [inv_inv] using hK₁n.conj_mem (t₁ ^ i₁.1) (K₁.pow_mem ht₁K i₁.1) y₂.1⁻¹⟩
  have hre : (y₁.1 * t₁ ^ i₁.1) * (y₂.1 * t₁ ^ i₂.1) = (y₁ * y₂ : P₁).1 * (c.1 * t₁ ^ i₂.1) := by
    change y₁.1 * t₁ ^ i₁.1 * (y₂.1 * t₁ ^ i₂.1) =
      y₁.1 * y₂.1 * (y₂.1⁻¹ * t₁ ^ i₁.1 * y₂.1 * t₁ ^ i₂.1)
    group
  have hΨt : ∀ j : Fin p, Ψe (t₁ ^ j.1) = t₂ ^ j.1 := fun j => by
    have := hΨ_nf 1 j; simpa using this
  rw [hre, hΨ_mul_K (y₁ * y₂) ⟨c.1 * t₁ ^ i₂.1, K₁.mul_mem c.2 (K₁.pow_mem ht₁K i₂.1)⟩,
    hΨ_K_mul c ⟨t₁ ^ i₂.1, K₁.pow_mem ht₁K i₂.1⟩,
    hΨ_conj_P y₂ ⟨t₁ ^ i₁.1, K₁.pow_mem ht₁K i₁.1⟩,
    hΨt i₁, hΨt i₂, hΨ_nf y₁ i₁, hΨ_nf y₂ i₂, map_mul, Subgroup.coe_mul]
  group

private theorem card_hom_le_of_two_pow {Q R : Type*} [Group Q] [Finite Q] [Group R] [Finite R]
    {k : ℕ} (hQ : Nat.card Q = 2 ^ k) :
    Nat.card (Q →* R) ≤ (Nat.card R) ^ k := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨d⟩ := OMA.PC.exists_pcData (p := 2) (n := k) hQ
  let ev : (Q →* R) → (Fin k → R) := fun f i => f (d.a i)
  have hinj : Function.Injective ev := by
    intro f₁ f₂ hf
    ext q
    obtain ⟨e, rfl⟩ := (OMA.PC.nf_bijective d).surjective q
    change f₁ (List.ofFn fun i : Fin k => d.a i ^ (e i : ℕ)).prod =
      f₂ (List.ofFn fun i : Fin k => d.a i ^ (e i : ℕ)).prod
    rw [map_list_prod, map_list_prod]
    congr 1
    simp only [List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp_apply, map_pow]
    exact congrArg (· ^ (e i : ℕ)) (congrFun hf i)
  calc Nat.card (Q →* R)
      ≤ Nat.card (Fin k → R) := Nat.card_le_card_of_injective ev hinj
    _ = (Nat.card R) ^ k := by rw [Nat.card_fun, Nat.card_fin]

private theorem card_mulAut_le_of_two_pow {Q : Type*} [Group Q] [Finite Q]
    {k : ℕ} (hQ : Nat.card Q = 2 ^ k) :
    Nat.card (MulAut Q) ≤ 2 ^ (k * k) := by
  have : Finite (Q →* Q) :=
    Finite.of_injective (fun f : Q →* Q => (f : Q → Q)) DFunLike.coe_injective
  have hinj : Function.Injective (fun α : MulAut Q => α.toMonoidHom) :=
    fun α β h => MulEquiv.ext fun x => DFunLike.congr_fun h x
  calc Nat.card (MulAut Q)
      ≤ Nat.card (Q →* Q) := Nat.card_le_card_of_injective _ hinj
    _ ≤ (Nat.card Q) ^ k := card_hom_le_of_two_pow hQ
    _ = (2 ^ k) ^ k := by rw [hQ]
    _ = 2 ^ (k * k) := (pow_mul 2 k k).symm

private theorem classes_finite (n : ℕ) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
  classical
  let S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  let G (c : S) : FiniteGrp.{0} := c.property.choose
  have rep (c : S) : Nat.card (G c) = n ∧ Quotient.mk _ (G c) = c.val := c.property.choose_spec
  let label (c : S) : G c ≃ Fin n := (Finite.equivFin _).trans (finCongr (rep c).1)
  let table (c : S) (x y : Fin n) := label c ((label c).symm x * (label c).symm y)
  have hinj : Function.Injective table := by
    intro c d h
    let e : G c ≃* G d :=
      { (label c).trans (label d).symm with
        map_mul' := fun x y => by
          apply (label d).injective
          simpa [table] using congrFun (congrFun h (label c x)) (label c y) }
    apply Subtype.ext
    rw [← (rep c).2, ← (rep d).2]
    exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) e.toGrpIso⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective table hinj)

/-- Core enumeration bound: for `p ≤ 2 ^ a` an odd prime,
`g (2 ^ a * p) ≤ (a + 1) * 2 ^ (a ^ 2 + 3 * a) * g (2 ^ a)`. -/
theorem g_two_pow_mul_prime_le_of_le {a p : ℕ} [hp : Fact p.Prime] (hodd : Odd p)
    (hp_le : p ≤ 2 ^ a) :
    g (2 ^ a * p) ≤ (a + 1) * 2 ^ (a ^ 2 + 3 * a) * g (2 ^ a) := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * p}
  let S₂ := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {P : FiniteGrp.{0} | Nat.card P = 2 ^ a}
  haveI : Finite S := (classes_finite (2 ^ a * p)).to_subtype
  haveI : Finite S₂ := (classes_finite (2 ^ a)).to_subtype
  letI : Fintype S₂ := Fintype.ofFinite S₂
  let Grep (s : S) : FiniteGrp.{0} := s.property.choose
  have hGrep (s : S) : Nat.card (Grep s) = 2 ^ a * p ∧ Quotient.mk _ (Grep s) = s.val :=
    s.property.choose_spec
  let Prep (c : S₂) : FiniteGrp.{0} := c.property.choose
  have hPrep (c : S₂) : Nat.card (Prep c) = 2 ^ a ∧ Quotient.mk _ (Prep c) = c.val :=
    c.property.choose_spec
  let Phi (c : S₂) (b : Fin (a + 1)) :=
    {φ : Prep c →* Multiplicative (ZMod (2 ^ (a - b.1))) // Nat.card φ.ker = 2 ^ b.1}
  let Code := Σ (c : S₂) (b : Fin (a + 1)) (φ : Phi c b),
    MulAut φ.1.ker × Prep c × φ.1.ker × Fin p
  have : ∀ c b, Finite (Phi c b) := fun c b => by
    have : Finite (Prep c →* Multiplicative (ZMod (2 ^ (a - b.1)))) :=
      Finite.of_injective (fun f => (f : Prep c → _)) DFunLike.coe_injective
    exact Subtype.finite
  haveI : ∀ c b (φ : Phi c b), Finite (MulAut φ.1.ker) := fun c b φ =>
    Finite.of_injective (fun α : MulAut φ.1.ker => (α : φ.1.ker → φ.1.ker)) DFunLike.coe_injective
  haveI : Finite Code := inferInstance
  -- Helper packaging a clean predicate tying s : S to its code
  let Matches (s : S) (cd : Code) : Prop :=
    let ⟨c, b, φ, α, x₀, o₀, r₀⟩ := cd
    ∃ (P O K : Subgroup (Grep s)) (hOn : O.Normal) (_ : K.Normal) (hOP : O ≤ P) (_ : O ≤ K)
      (t : Grep s) (ψ : P ≃* Prep c)
      (hmem : ∀ y : P, y.1 ∈ O ↔ ψ y ∈ φ.1.ker),
      Nat.card P = 2 ^ a ∧ Nat.card O = 2 ^ b.1 ∧ Nat.card K = 2 ^ b.1 * p ∧
      t ∈ K ∧ orderOf t = p ∧
      (∀ y : P, ∃ (k : ℕ) (o : O), y.1 = (ψ.symm x₀).1 ^ k * o.1) ∧
      (∀ o : O,
        ψ ⟨t * o.1 * t⁻¹, hOP (hOn.conj_mem o.1 o.2 t)⟩ =
          (α ⟨ψ ⟨o.1, hOP o.2⟩, (hmem ⟨o.1, hOP o.2⟩).mp o.2⟩).1) ∧
      (ψ.symm x₀).1⁻¹ * t * (ψ.symm x₀).1 = (ψ.symm o₀.1).1 * t ^ r₀.1
  have hex_code : ∀ s : S, ∃ cd : Code, Matches s cd := by
    intro s
    obtain ⟨Psyl⟩ : Nonempty (Sylow 2 (Grep s)) := inferInstance
    obtain ⟨b, hb, O, K, hOn, hKn, hOP, hOK, hOcard, hKcard, ⟨t, htK, htord⟩, ⟨φP, hφP⟩,
      ⟨xP, hxgen⟩⟩ := structure_of_two_pow_mul_prime hodd (hGrep s).1 Psyl
    haveI : O.Normal := hOn
    haveI : K.Normal := hKn
    have hcop_p2 : p.Coprime 2 := by
      refine (Nat.coprime_primes hp.out Nat.prime_two).mpr ?_
      rintro rfl
      exact Nat.not_odd_iff_even.mpr even_two hodd
    have hPcard : Nat.card Psyl.toSubgroup = 2 ^ a := by
      have hndvd : ¬ 2 ∣ p := fun hd =>
        Nat.prime_two.ne_one (Nat.dvd_one.mp (hcop_p2.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl))
      have hfac : (Nat.card (Grep s)).factorization 2 = a := by
        rw [(hGrep s).1, Nat.factorization_mul (by positivity) hp.out.ne_zero, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
      rw [show Nat.card Psyl.toSubgroup = Nat.card Psyl from rfl, Psyl.card_eq_multiplicity, hfac]
    let Pf : FiniteGrp.{0} := FiniteGrp.of Psyl.toSubgroup
    have hPf : Nat.card Pf = 2 ^ a := hPcard
    let c : S₂ := ⟨Quotient.mk _ Pf, Pf, hPf, rfl⟩
    have hiso : Nonempty (Pf ≅ Prep c) :=
      Quotient.exact (hPrep c).2.symm
    let ψ : Psyl.toSubgroup ≃* Prep c :=
      ((inducedFunctor FiniteGrp.toGrp).mapIso hiso.some).groupIsoToMulEquiv
    let bf : Fin (a + 1) := ⟨b, Nat.lt_succ_of_le hb⟩
    let φ0 : Prep c →* Multiplicative (ZMod (2 ^ (a - bf.1))) := φP.comp ψ.symm.toMonoidHom
    have hmem : ∀ y : Psyl.toSubgroup, y.1 ∈ O ↔ ψ y ∈ φ0.ker := by
      intro y
      simp only [MonoidHom.mem_ker, φ0, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply]
      have : y ∈ φP.ker ↔ y.1 ∈ O := by rw [hφP]; rfl
      exact this.symm
    have hφ0card : Nat.card φ0.ker = 2 ^ bf.1 := by
      let eO : O ≃ φ0.ker :=
        { toFun := fun o => ⟨ψ ⟨o.1, hOP o.2⟩, (hmem ⟨o.1, hOP o.2⟩).mp o.2⟩
          invFun := fun z => ⟨(ψ.symm z.1).1, by
            have hz := z.2
            rw [← ψ.apply_symm_apply z.1] at hz
            exact (hmem (ψ.symm z.1)).mpr hz⟩
          left_inv := fun o => Subtype.ext (by simp)
          right_inv := fun z => Subtype.ext (by simp) }
      rw [← Nat.card_congr eO, hOcard]
    let φ : Phi c bf := ⟨φ0, hφ0card⟩
    let conjT : MulAut O :=
      { toFun := fun o => ⟨t * o.1 * t⁻¹, hOn.conj_mem o.1 o.2 t⟩
        invFun := fun o => ⟨t⁻¹ * o.1 * t, by simpa [inv_inv] using hOn.conj_mem o.1 o.2 t⁻¹⟩
        left_inv := fun o => Subtype.ext (by group)
        right_inv := fun o => Subtype.ext (by group)
        map_mul' := fun u v => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
    let eOm : O ≃* φ.1.ker :=
      { toFun := fun o => ⟨ψ ⟨o.1, hOP o.2⟩, (hmem ⟨o.1, hOP o.2⟩).mp o.2⟩
        invFun := fun z => ⟨(ψ.symm z.1).1, by
          have hz := z.2
          rw [← ψ.apply_symm_apply z.1] at hz
          exact (hmem (ψ.symm z.1)).mpr hz⟩
        left_inv := fun o => Subtype.ext (by simp)
        right_inv := fun z => Subtype.ext (by simp)
        map_mul' := fun u v => Subtype.ext (by
          change ψ (⟨u.1, hOP u.2⟩ * ⟨v.1, hOP v.2⟩) = _
          rw [map_mul]; rfl) }
    let α : MulAut φ.1.ker := eOm.symm.trans (conjT.trans eOm)
    let x₀ : Prep c := ψ xP
    -- Write xP⁻¹ * t * xP in K as o₁ * t ^ r₀
    have hxtK : xP.1⁻¹ * t * xP.1 ∈ K := by
      simpa [inv_inv] using hKn.conj_mem t htK xP.1⁻¹
    have htK_ord : orderOf (⟨t, htK⟩ : K) = p := by rwa [Subgroup.orderOf_mk]
    have hnfK_surj : Function.Surjective (fun q : O.subgroupOf K × Fin p =>
        (q.1.1 : K) * (⟨t, htK⟩ : K) ^ q.2.1) :=
      (mk_nf_bij hcop_p2 (O.subgroupOf K) ⟨t, htK⟩
        ((Nat.card_congr (Subgroup.subgroupOfEquivOfLe hOK).toEquiv).trans hOcard)
        hKcard htK_ord).surjective
    obtain ⟨⟨⟨⟨o₁, _⟩, ho₁⟩, r₀⟩, hxt_eq⟩ := hnfK_surj ⟨xP.1⁻¹ * t * xP.1, hxtK⟩
    let o₀ : φ.1.ker := eOm ⟨o₁, ho₁⟩
    refine ⟨⟨c, bf, φ, α, x₀, o₀, r₀⟩, Psyl.toSubgroup, O, K, hOn, hKn, hOP, hOK, t, ψ, hmem,
      hPcard, hOcard, hKcard, htK, htord, ?_, ?_, ?_⟩
    · simpa [x₀] using hxgen
    · intro o
      change ψ ⟨t * o.1 * t⁻¹, hOP (hOn.conj_mem o.1 o.2 t)⟩ =
        (eOm (conjT (eOm.symm (eOm o)))).1
      rw [eOm.symm_apply_apply]
      rfl
    · have h1 : o₁ * t ^ r₀.1 = xP.1⁻¹ * t * xP.1 := by
        simpa using congrArg Subtype.val hxt_eq
      have h2 : (ψ.symm o₀.1).1 = o₁ := by
        change (ψ.symm (ψ ⟨o₁, hOP ho₁⟩)).1 = o₁
        rw [ψ.symm_apply_apply]
      have h3 : (ψ.symm x₀).1 = xP.1 := by
        dsimp [x₀]; rw [ψ.symm_apply_apply]
      rw [h2, h3, h1]
  let enc (s : S) : Code := (hex_code s).choose
  have henc_inj : Function.Injective enc := by
    intro s₁ s₂ heq
    have hm₁ : Matches s₁ (enc s₁) := (hex_code s₁).choose_spec
    have hm₂ : Matches s₂ (enc s₁) := heq ▸ (hex_code s₂).choose_spec
    generalize enc s₁ = cd at hm₁ hm₂
    rcases cd with ⟨c, bf, φ, α, x₀, o₀, r₀⟩
    obtain ⟨P₁, O₁, K₁, hO₁n, hK₁n, hO₁P, hO₁K, t₁, ψ₁, hmem₁,
      hP₁c, hO₁c, hK₁c, ht₁K, ht₁ord, hxgen₁, hα₁, hxt₁⟩ := hm₁
    obtain ⟨P₂, O₂, K₂, hO₂n, hK₂n, hO₂P, hO₂K, t₂, ψ₂, hmem₂,
      hP₂c, hO₂c, hK₂c, ht₂K, ht₂ord, _, hα₂, hxt₂⟩ := hm₂
    haveI : O₁.Normal := hO₁n
    haveI : K₁.Normal := hK₁n
    haveI : O₂.Normal := hO₂n
    haveI : K₂.Normal := hK₂n
    let ψ : P₁ ≃* P₂ := ψ₁.trans ψ₂.symm
    have hψO : ∀ y : P₁, y.1 ∈ O₁ ↔ (ψ y).1 ∈ O₂ := fun y => by
      rw [hmem₁ y, hmem₂ (ψ y)]
      simp [ψ]
    have ho₀_mem₁ : (ψ₁.symm o₀.1).1 ∈ O₁ := by
      have hz := o₀.2
      rw [← ψ₁.apply_symm_apply o₀.1] at hz
      exact (hmem₁ _).mpr hz
    have hψ_o₀ : (ψ ⟨(ψ₁.symm o₀.1).1, hO₁P ho₀_mem₁⟩).1 = (ψ₂.symm o₀.1).1 := by
      have : (⟨(ψ₁.symm o₀.1).1, hO₁P ho₀_mem₁⟩ : P₁) = ψ₁.symm o₀.1 := Subtype.ext rfl
      rw [this]; simp [ψ]
    have hα_match : ∀ o : O₁,
        (ψ ⟨t₁ * o.1 * t₁⁻¹, hO₁P (hO₁n.conj_mem o.1 o.2 t₁)⟩).1 =
          t₂ * (ψ ⟨o.1, hO₁P o.2⟩).1 * t₂⁻¹ := by
      intro o
      let o₂ : O₂ := ⟨(ψ ⟨o.1, hO₁P o.2⟩).1, (hψO ⟨o.1, hO₁P o.2⟩).mp o.2⟩
      have h1 := hα₁ o
      have h2 := hα₂ o₂
      have hsame : (⟨ψ₂ ⟨o₂.1, hO₂P o₂.2⟩, (hmem₂ ⟨o₂.1, hO₂P o₂.2⟩).mp o₂.2⟩ : φ.1.ker) =
          ⟨ψ₁ ⟨o.1, hO₁P o.2⟩, (hmem₁ ⟨o.1, hO₁P o.2⟩).mp o.2⟩ := by
        apply Subtype.ext
        change ψ₂ ⟨o₂.1, hO₂P o₂.2⟩ = ψ₁ ⟨o.1, hO₁P o.2⟩
        have hsub : (⟨o₂.1, hO₂P o₂.2⟩ : P₂) = ψ₂.symm (ψ₁ ⟨o.1, hO₁P o.2⟩) := Subtype.ext rfl
        rw [hsub, ψ₂.apply_symm_apply]
      rw [hsame, ← h1] at h2
      have h3 := congrArg (fun z => (ψ₂.symm z).1) h2.symm
      simpa [ψ, o₂] using h3
    obtain ⟨e⟩ := mulEquiv_of_matching_data hodd (hGrep s₁).1 (hGrep s₂).1
      P₁ P₂ hP₁c hP₂c O₁ K₁ O₂ K₂ hO₁P hO₂P hO₁K hO₂K hO₁c hO₂c hK₁c hK₂c
      t₁ ht₁K ht₁ord t₂ ht₂K ht₂ord ψ hψO (ψ₁.symm x₀) (ψ₂.symm x₀) (by simp [ψ])
      hxgen₁ hα_match ⟨(ψ₁.symm o₀.1).1, ho₀_mem₁⟩ r₀ hxt₁ (by rw [hψ_o₀]; exact hxt₂)
    apply Subtype.ext
    rw [← (hGrep s₁).2, ← (hGrep s₂).2]
    exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) e.toGrpIso⟩
  -- Bound Nat.card Code
  have hCode : Nat.card Code ≤ (a + 1) * 2 ^ (a ^ 2 + 3 * a) * Nat.card S₂ := by
    haveI : ∀ c b, Fintype (Phi c b) := fun c b => Fintype.ofFinite _
    calc Nat.card Code
        = ∑ c : S₂, ∑ b : Fin (a + 1), ∑ φ : Phi c b,
            Nat.card (MulAut φ.1.ker × Prep c × φ.1.ker × Fin p) := by
            simp only [Code, Nat.card_sigma]
      _ ≤ ∑ c : S₂, ∑ b : Fin (a + 1), 2 ^ (a ^ 2 + 3 * a) := by
            refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun b _ => ?_
            have hba : b.1 ≤ a := Nat.lt_succ_iff.mp b.isLt
            have hphi_card : Nat.card (Phi c b) ≤ 2 ^ (a * (a - b.1)) := by
              have : Finite (Prep c →* Multiplicative (ZMod (2 ^ (a - b.1)))) :=
                Finite.of_injective (fun f => (f : Prep c → _)) DFunLike.coe_injective
              have hsub : Nat.card (Phi c b) ≤
                  Nat.card (Prep c →* Multiplicative (ZMod (2 ^ (a - b.1)))) :=
                Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
              haveI : NeZero (2 ^ (a - b.1)) := ⟨by positivity⟩
              calc Nat.card (Phi c b)
                  ≤ (Nat.card (Multiplicative (ZMod (2 ^ (a - b.1))))) ^ a :=
                    hsub.trans (card_hom_le_of_two_pow (hPrep c).1)
                _ = (2 ^ (a - b.1)) ^ a := by
                    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
                _ = 2 ^ (a * (a - b.1)) := by rw [← pow_mul, mul_comm]
            have hterm : ∀ φ : Phi c b,
                Nat.card (MulAut φ.1.ker × Prep c × φ.1.ker × Fin p) ≤
                  2 ^ (b.1 * b.1 + a + b.1 + a) := fun φ => by
              simp only [Nat.card_prod, (hPrep c).1, φ.2, Nat.card_fin]
              have hA : Nat.card (MulAut φ.1.ker) ≤ 2 ^ (b.1 * b.1) :=
                card_mulAut_le_of_two_pow φ.2
              calc Nat.card (MulAut φ.1.ker) * (2 ^ a * (2 ^ b.1 * p))
                  ≤ 2 ^ (b.1 * b.1) * (2 ^ a * (2 ^ b.1 * 2 ^ a)) :=
                    Nat.mul_le_mul hA (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp_le))
                _ = 2 ^ (b.1 * b.1 + a + b.1 + a) := by simp only [pow_add]; ring
            calc ∑ φ : Phi c b, Nat.card (MulAut φ.1.ker × Prep c × φ.1.ker × Fin p)
                ≤ ∑ _ : Phi c b, 2 ^ (b.1 * b.1 + a + b.1 + a) :=
                  Finset.sum_le_sum fun φ _ => hterm φ
              _ = Nat.card (Phi c b) * 2 ^ (b.1 * b.1 + a + b.1 + a) := by
                  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
              _ ≤ 2 ^ (a * (a - b.1)) * 2 ^ (b.1 * b.1 + a + b.1 + a) :=
                  Nat.mul_le_mul_right _ hphi_card
              _ = 2 ^ (a * (a - b.1) + (b.1 * b.1 + a + b.1 + a)) := (pow_add _ _ _).symm
              _ ≤ 2 ^ (a ^ 2 + 3 * a) := by
                  refine Nat.pow_le_pow_right (by decide) ?_
                  have hquad : a * (a - b.1) + b.1 * b.1 ≤ a * a := by
                    zify [hba]; nlinarith
                  rw [sq]; omega
      _ = (a + 1) * 2 ^ (a ^ 2 + 3 * a) * Nat.card S₂ := by
            simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
              ← Nat.card_eq_fintype_card, Nat.card_fin]
            ring
  change S.ncard ≤ (a + 1) * 2 ^ (a ^ 2 + 3 * a) * S₂.ncard
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective enc henc_inj).trans hCode

private theorem pc_two_pow_bound (a : ℕ) : g (2 ^ a) ^ 6 * 2 ^ a ≤ 2 ^ (a ^ 3) := by
  have hexp : (a.choose 2 + a.choose 3) * 6 + a = a ^ 3 := by
    induction a with
    | zero => decide
    | succ k ih =>
      have hc2 : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hc3 : (k + 1).choose 3 = k.choose 3 + k.choose 2 := by
        rw [Nat.choose_succ_succ, add_comm]
      have h2k : k.choose 2 * 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
      have h6 : k.choose 2 * 6 = 3 * (k * (k - 1)) := by omega
      cases k with
      | zero => decide
      | succ j =>
        rw [hc2, hc3]
        have hkj : (j + 1) * ((j + 1) - 1) = (j + 1) * j := rfl
        rw [hkj] at h6
        linarith [show ((j + 1) + 1) ^ 3 = (j + 1) ^ 3 + 3 * ((j + 1) * j) + 6 * (j + 1) + 1 by ring]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Nat.pow_le_pow_left (OMA.PC.g_le 2 a) 6
  rw [← pow_mul] at h
  calc g (2 ^ a) ^ 6 * 2 ^ a
      ≤ 2 ^ ((a.choose 2 + a.choose 3) * 6) * 2 ^ a := Nat.mul_le_mul_right _ h
    _ = 2 ^ ((a.choose 2 + a.choose 3) * 6 + a) := (pow_add _ _ _).symm
    _ = 2 ^ (a ^ 3) := by rw [hexp]

private theorem exp_ineq {a m : ℕ} (ha : 189 ≤ a) (hm : 4 * a + 1 ≤ 3 * m) :
    9 * a ^ 3 + 54 * a ^ 2 + 207 * a + 24 * m ^ 2 ≤ 4 * m ^ 3 := by
  have hmono : 4 * (4 * a + 1) ^ 3 + 648 * m ^ 2 ≤
      108 * m ^ 3 + 72 * (4 * a + 1) ^ 2 := by
    zify
    have hdiff : (108 * (m : ℤ) ^ 3 + 72 * (4 * a + 1) ^ 2) -
        (4 * (4 * a + 1) ^ 3 + 648 * m ^ 2) =
        (3 * (m : ℤ) - (4 * a + 1)) *
          (4 * ((3 * m) ^ 2 + 3 * m * (4 * a + 1) + (4 * a + 1) ^ 2) -
            72 * (3 * m + (4 * a + 1))) := by ring
    have h1 : (0 : ℤ) ≤ 3 * (m : ℤ) - (4 * a + 1) := by omega
    have h2 : (0 : ℤ) ≤ 4 * ((3 * (m : ℤ)) ^ 2 + 3 * m * (4 * a + 1) + (4 * a + 1) ^ 2) -
        72 * (3 * m + (4 * a + 1)) := by nlinarith
    linarith [mul_nonneg h1 h2]
  have hpoly : 27 * (9 * a ^ 3 + 54 * a ^ 2 + 207 * a) + 72 * (4 * a + 1) ^ 2 ≤
      4 * (4 * a + 1) ^ 3 := by
    zify
    have hdiff : 4 * (4 * (a : ℤ) + 1) ^ 3 -
        (27 * (9 * a ^ 3 + 54 * a ^ 2 + 207 * a) + 72 * (4 * a + 1) ^ 2) =
        13 * ((a : ℤ) - 189) ^ 3 + 4953 * ((a : ℤ) - 189) ^ 2 +
          472998 * ((a : ℤ) - 189) + 236938 := by ring
    have h1 : (0 : ℤ) ≤ (a : ℤ) - 189 := by omega
    nlinarith [pow_nonneg h1 2, pow_nonneg h1 3]
  linarith

theorem main_proof : OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1_H3_R1.H1 := by
  intro a p m ha hp hodd hcube hsq hm hlo hhi
  have : Fact p.Prime := ⟨hp⟩
  have hp_le : p ≤ 2 ^ a := le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) p) (le_of_lt hsq)
  have h4a3m : 4 * a + 1 ≤ 3 * m := by
    have hlt : 2 ^ (4 * a) < 2 ^ (3 * m) := by
      calc 2 ^ (4 * a) = (2 ^ a) ^ 3 * 2 ^ a := by rw [← pow_mul, ← pow_add]; congr 1; ring
        _ ≤ (2 ^ a) ^ 3 * p ^ 3 := Nat.mul_le_mul_left _ hcube
        _ = (2 ^ a * p) ^ 3 := (mul_pow _ _ _).symm
        _ < (2 ^ m) ^ 3 := Nat.pow_lt_pow_left hhi (by decide)
        _ = 2 ^ (3 * m) := by rw [← pow_mul, mul_comm]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  have hexp : 9 * a ^ 3 + 54 * a ^ 2 + 207 * a + 24 * m ^ 2 ≤ 4 * m ^ 3 :=
    exp_ineq ha h4a3m
  have hstep1 : g (2 ^ a * p) ≤ 2 ^ (a ^ 2 + 4 * a) * g (2 ^ a) := by
    have ha1 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    calc g (2 ^ a * p)
        ≤ (a + 1) * 2 ^ (a ^ 2 + 3 * a) * g (2 ^ a) :=
          g_two_pow_mul_prime_le_of_le hodd hp_le
      _ ≤ 2 ^ a * 2 ^ (a ^ 2 + 3 * a) * g (2 ^ a) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha1)
      _ = 2 ^ (a ^ 2 + 4 * a) * g (2 ^ a) := by
          rw [← pow_add]; congr 2; ring
  have hpow6 : g (2 ^ a * p) ^ 6 * 2 ^ a ≤ 2 ^ (a ^ 3 + 6 * a ^ 2 + 24 * a) := by
    calc g (2 ^ a * p) ^ 6 * 2 ^ a
        ≤ (2 ^ (a ^ 2 + 4 * a) * g (2 ^ a)) ^ 6 * 2 ^ a :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hstep1 6)
      _ = 2 ^ (6 * (a ^ 2 + 4 * a)) * (g (2 ^ a) ^ 6 * 2 ^ a) := by
          rw [mul_pow, ← pow_mul, mul_comm (a ^ 2 + 4 * a) 6, mul_assoc]
      _ ≤ 2 ^ (6 * (a ^ 2 + 4 * a)) * 2 ^ (a ^ 3) :=
          Nat.mul_le_mul_left _ (pc_two_pow_bound a)
      _ = 2 ^ (a ^ 3 + 6 * a ^ 2 + 24 * a) := by
          rw [← pow_add]; congr 1; ring
  have hpow6' : g (2 ^ a * p) ^ 6 ≤ 2 ^ (a ^ 3 + 6 * a ^ 2 + 23 * a) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos a)
    calc g (2 ^ a * p) ^ 6 * 2 ^ a
        ≤ 2 ^ (a ^ 3 + 6 * a ^ 2 + 24 * a) := hpow6
      _ = 2 ^ (a ^ 3 + 6 * a ^ 2 + 23 * a) * 2 ^ a := by
          rw [← pow_add]; congr 1; ring
  have hpow54 : g (2 ^ a * p) ^ 54 ≤ 2 ^ (9 * a ^ 3 + 54 * a ^ 2 + 207 * a) := by
    have h9 := Nat.pow_le_pow_left hpow6' 9
    rw [← pow_mul, ← pow_mul] at h9
    simpa only [show 6 * 9 = 54 by decide,
      show (a ^ 3 + 6 * a ^ 2 + 23 * a) * 9 = 9 * a ^ 3 + 54 * a ^ 2 + 207 * a by ring] using h9
  have hhig : 2 ^ (4 * m ^ 3) ≤ g (2 ^ m) ^ 54 * 2 ^ (24 * m ^ 2) := by
    have h2 := Nat.pow_le_pow_left (Erdos1160Growth.SharpFamily.higman_lower_all m hm) 2
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h2
    simpa only [show 2 * m ^ 3 * 2 = 4 * m ^ 3 by ring, show 27 * 2 = 54 by decide,
      show 12 * m ^ 2 * 2 = 24 * m ^ 2 by ring] using h2
  have hcmp : g (2 ^ a * p) ^ 54 * 2 ^ (24 * m ^ 2) ≤ g (2 ^ m) ^ 54 * 2 ^ (24 * m ^ 2) := by
    calc g (2 ^ a * p) ^ 54 * 2 ^ (24 * m ^ 2)
        ≤ 2 ^ (9 * a ^ 3 + 54 * a ^ 2 + 207 * a) * 2 ^ (24 * m ^ 2) :=
          Nat.mul_le_mul_right _ hpow54
      _ = 2 ^ (9 * a ^ 3 + 54 * a ^ 2 + 207 * a + 24 * m ^ 2) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (4 * m ^ 3) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ g (2 ^ m) ^ 54 * 2 ^ (24 * m ^ 2) := hhig
  have hcmp' : g (2 ^ a * p) ^ 54 ≤ g (2 ^ m) ^ 54 :=
    Nat.le_of_mul_le_mul_right hcmp (Nat.two_pow_pos _)
  exact (Nat.pow_le_pow_iff_left (by decide : 54 ≠ 0)).mp hcmp'

end Erdos1160R2H4R1H2H1

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1_H3_R1.H1 :=
  Erdos1160R2H4R1H2H1.main_proof
