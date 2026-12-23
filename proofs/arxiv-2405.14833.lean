import OMAStatements.S_arxiv_2405_14833
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Push
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SimpRw
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.FieldTheory.RatFunc.Basic

/- The graded Koszul complex and the registered invariant. -/

/- The signed boundary and its square-zero identity are from the owner's agent u3. -/
namespace LaClairKoszul
open scoped BigOperators
variable {V R : Type*} [Fintype V] [LinearOrder V] [CommRing R]

def sign (S : Finset V) (j : V) : R :=
  (-1 : R) ^ (S.filter (fun v => v < j)).card

def boundary (c : V → R) (z : Finset V → R) (S : Finset V) : R :=
  ∑ j ∈ Finset.univ.filter (fun j => j ∉ S), sign S j * c j * z (insert j S)

lemma sign_square (S : Finset V) (j : V) :
    sign (R := R) S j * sign S j = 1 := by
  unfold sign
  rw [← mul_pow]
  simp

lemma sign_insert (S : Finset V) {i j : V} (hi : i ∉ S) :
    sign (R := R) (insert i S) j = if i < j then -sign S j else sign S j := by
  classical
  by_cases hij : i < j
  · have hn : i ∉ S.filter (fun v => v < j) := by
      simpa only [Finset.mem_filter, not_and] using (fun h : i ∈ S => (hi h).elim)
    simp [sign, Finset.filter_insert, hij, Finset.card_insert_of_notMem hn, pow_succ]
  · simp [sign, Finset.filter_insert, hij]

lemma sign_swap (S : Finset V) {i j : V} (hi : i ∉ S) (hj : j ∉ S)
    (hij : i ≠ j) :
    sign (R := R) S i * sign (insert i S) j +
      sign S j * sign (insert j S) i = 0 := by
  rw [sign_insert S hi, sign_insert S hj]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, not_lt_of_ge h.le, if_true, if_false]
    ring
  · simp only [h, not_lt_of_ge h.le, if_true, if_false]
    ring

lemma boundary_univ (c : V → R) (z : Finset V → R) (S : Finset V) :
    boundary c z S = ∑ j : V, if j ∈ S then 0 else sign S j * c j * z (insert j S) := by
  classical
  simp only [boundary, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ S <;> simp [hj]

lemma boundary_add (c : V → R) (z w : Finset V → R) (S : Finset V) :
    boundary c (fun T => z T + w T) S = boundary c z S + boundary c w S := by
  simp [boundary, mul_add, Finset.sum_add_distrib]

lemma boundary_sub (c : V → R) (z w : Finset V → R) (S : Finset V) :
    boundary c (fun T => z T - w T) S = boundary c z S - boundary c w S := by
  simp [boundary, mul_sub, Finset.sum_sub_distrib]

def pairTerm (c : V → R) (z : Finset V → R) (S : Finset V) (i j : V) : R :=
  if i ∈ S ∨ j ∈ S ∨ i = j then 0 else
    sign S i * c i * sign (insert i S) j * c j * z (insert j (insert i S))

lemma boundary_square_expand (c : V → R) (z : Finset V → R) (S : Finset V) :
    boundary c (boundary c z) S = ∑ i : V, ∑ j : V, pairTerm c z S i j := by
  classical
  simp only [boundary_univ]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp [hi, pairTerm]
  · simp only [hi, if_false, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ S
    · simp [hj, pairTerm]
    · by_cases hij : i = j
      · subst j
        simp [pairTerm]
      · have hji : j ≠ i := Ne.symm hij
        simp [pairTerm, hi, hj, hij, hji, mul_assoc]

lemma pairTerm_swap (c : V → R) (z : Finset V → R) (S : Finset V) (i j : V) :
    pairTerm c z S i j + pairTerm c z S j i = 0 := by
  classical
  by_cases hi : i ∈ S
  · simp [pairTerm, hi]
  by_cases hj : j ∈ S
  · simp [pairTerm, hj]
  by_cases hij : i = j
  · subst j
    simp [pairTerm]
  have hs := sign_swap (R := R) S hi hj hij
  have hji : j ≠ i := Ne.symm hij
  simp only [pairTerm, hi, hj, hij, hji, or_self, if_false]
  rw [Finset.insert_comm j i S]
  linear_combination hs * (c i * c j * z (insert i (insert j S)))

theorem boundary_square (c : V → R) (z : Finset V → R) (S : Finset V) :
    boundary c (boundary c z) S = 0 := by
  classical
  rw [boundary_square_expand]
  rw [← Finset.sum_product']
  apply Finset.sum_ninvolution (fun p : V × V => p.swap)
  · intro p
    exact pairTerm_swap c z S p.1 p.2
  · intro p hp he
    have h : p.1 = p.2 := (congrArg Prod.fst he).symm
    exact hp (by simp [pairTerm, h])
  · intro p
    simp
  · intro p
    exact Prod.swap_swap p

end LaClairKoszul

namespace LaClairPower

open LaClairKoszul
open scoped BigOperators
variable {V R : Type*} [Fintype V] [LinearOrder V] [CommRing R]

abbrev Cube (V R : Type*) := Finset V → R

noncomputable def diff (c : V → R) : Module.End R (Cube V R) where
  toFun := boundary c
  map_add' z w := funext (boundary_add c z w)
  map_smul' a z := by
    ext S
    simp only [boundary, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

lemma diff_square (c : V → R) (z : Cube V R) : diff c (diff c z) = 0 :=
  funext (boundary_square c z)

lemma diff_coeff_add (c e : V → R) (z : Cube V R) :
    diff (c+e) z = diff c z + diff e z := by
  ext S
  simp only [diff, LinearMap.coe_mk, AddHom.coe_mk, boundary, Pi.add_apply,
    mul_add, add_mul, Finset.sum_add_distrib]

lemma diff_coeff_smul (a : R) (c : V → R) (z : Cube V R) :
    diff (a • c) z = a • diff c z := by
  ext S
  change boundary (a • c) z S = a * boundary c z S
  simp only [boundary, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

def unitAt (v : V) (j : V) : R := if j=v then 1 else 0

lemma axis_split (c : V → R) (v : V) (a : R) :
    Function.update c v a = Function.update c v 0 + a • unitAt v := by
  ext j
  by_cases h : j = v
  · subst j
    simp [unitAt]
  · simp [unitAt, h]

lemma diff_at (c : V → R) (v : V) (a : R) (z : Cube V R) :
    diff (Function.update c v a) z =
      diff (Function.update c v 0) z + a • diff (unitAt v) z := by
  rw [axis_split c v a, diff_coeff_add, diff_coeff_smul]

lemma unitAt_apply (v : V) (z : Cube V R) (S : Finset V) :
    diff (unitAt v) z S = if v ∈ S then 0 else sign S v * z (insert v S) := by
  classical
  change boundary (unitAt v) z S = _
  rw [boundary_univ, Finset.sum_eq_single v]
  · simp [unitAt]
  · intro j _ hj
    simp [unitAt, hj]
  · simp

noncomputable def lower (v : V) : Module.End R (Cube V R) where
  toFun z S := if v ∈ S then 0 else z S
  map_add' z w := by ext S; by_cases h : v ∈ S <;> simp [h]
  map_smul' a z := by ext S; by_cases h : v ∈ S <;> simp [h]

noncomputable def upper (v : V) : Module.End R (Cube V R) := LinearMap.id - lower v

lemma lower_upper (v : V) (z : Cube V R) : lower v z + upper v z = z := by
  change lower v z + (z - lower v z) = z
  abel

lemma lower_lower (v : V) (z : Cube V R) : lower v (lower v z) = lower v z := by
  ext S
  by_cases h : v ∈ S <;> simp [lower, h]

lemma lower_upper_zero (v : V) (z : Cube V R) : lower v (upper v z) = 0 := by
  change lower v (z - lower v z) = 0
  rw [map_sub, lower_lower, sub_self]

lemma lower_axis (v : V) (z : Cube V R) :
    lower v (diff (unitAt v) z) = diff (unitAt v) z := by
  ext S
  change (if v ∈ S then 0 else diff (unitAt v) z S) = _
  by_cases h : v ∈ S <;> simp [unitAt_apply, h]

lemma axis_lower (v : V) (z : Cube V R) : diff (unitAt v) (lower v z) = 0 := by
  ext S
  simp [unitAt_apply, lower]

lemma axis_upper (v : V) (z : Cube V R) : diff (unitAt v) (upper v z) = diff (unitAt v) z := by
  change diff (unitAt v) (z - lower v z) = _
  rw [map_sub, axis_lower, sub_zero]

lemma upper_axis (v : V) (z : Cube V R) : upper v (diff (unitAt v) z) = 0 := by
  change diff (unitAt v) z - lower v (diff (unitAt v) z) = 0
  rw [lower_axis, sub_self]

lemma lower_off (c : V → R) (v : V) (z : Cube V R) :
    lower v (diff (Function.update c v 0) z) = diff (Function.update c v 0) (lower v z) := by
  classical
  ext S
  change (if v ∈ S then 0 else boundary (Function.update c v 0) z S) =
    boundary (Function.update c v 0) (lower v z) S
  rw [boundary_univ, boundary_univ]
  by_cases hv : v ∈ S
  · simp [hv, lower]
  · rw [if_neg hv]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = v
    · subst j
      simp
    · simp [lower, hv, Ne.symm hj]

lemma upper_off (c : V → R) (v : V) (z : Cube V R) :
    upper v (diff (Function.update c v 0) z) = diff (Function.update c v 0) (upper v z) := by
  change diff (Function.update c v 0) z - lower v _ = diff _ (z - lower v z)
  rw [map_sub, lower_off]

lemma off_axis (c : V → R) (v : V) (z : Cube V R) :
    diff (Function.update c v 0) (diff (unitAt v) z) +
      diff (unitAt v) (diff (Function.update c v 0) z) = 0 := by
  have h := diff_square (Function.update c v 1) z
  rw [diff_at c v 1, diff_at c v 1, one_smul, one_smul, map_add, map_add,
    diff_square, diff_square, zero_add, add_zero] at h
  exact h

lemma upper_upper (v : V) (z : Cube V R) : upper v (upper v z) = upper v z := by
  change upper v z - lower v (upper v z) = _
  rw [lower_upper_zero, sub_zero]

noncomputable def leftMap (v : V) (b : R) (z : Cube V R) : Cube V R :=
  b • lower v z + upper v z

noncomputable def rightMap (v : V) (a : R) (z : Cube V R) : Cube V R :=
  lower v z + a • upper v z

noncomputable def liftedCycle (v : V) (z s : Cube V R) : Cube V R :=
  diff (unitAt v) s + upper v z

theorem lift_across_product (c : V → R) (v : V) (a b : R) (z s : Cube V R)
    (hz : diff (Function.update c v (a*b)) z = 0)
    (hs : rightMap v a z = diff (Function.update c v b) s) :
    diff (Function.update c v a) (liftedCycle v z s) = 0 ∧
      z = leftMap v b (liftedCycle v z s) +
        diff (Function.update c v (a*b)) (lower v s) := by
  have htop := congrArg (upper v) hz
  rw [diff_at, map_add, map_smul, upper_off, upper_axis, smul_zero, add_zero, map_zero] at htop
  have hside := congrArg (diff (unitAt v)) hs
  rw [rightMap, diff_at, map_add, map_smul, axis_lower, axis_upper, zero_add,
    map_add, map_smul, diff_square, smul_zero, add_zero] at hside
  have hbottom := congrArg (lower v) hs
  rw [rightMap, diff_at, map_add, map_smul, lower_lower, lower_upper_zero, smul_zero,
    add_zero, map_add, map_smul, lower_off, lower_axis] at hbottom
  constructor
  · rw [liftedCycle, diff_at, map_add, htop, add_zero, map_add, diff_square,
      zero_add, axis_upper, hside, off_axis]
  · rw [leftMap, liftedCycle, map_add, map_add, lower_axis, lower_upper_zero,
      add_zero, upper_axis, zero_add, upper_upper, diff_at, axis_lower, smul_zero, add_zero]
    calc z = lower v z + upper v z := (lower_upper v z).symm
         _ = _ := by rw [hbottom]; abel

theorem diff_leftMap (c : V → R) (v : V) (a b : R) (z : Cube V R) :
    diff (Function.update c v (a*b)) (leftMap v b z) =
      leftMap v b (diff (Function.update c v a) z) := by
  rw [diff_at c v (a*b), diff_at c v a]
  simp only [leftMap, map_add, map_smul, axis_lower, axis_upper, smul_zero,
    zero_add, lower_off, lower_axis, upper_off, upper_axis, add_zero, smul_add, smul_smul]
  rw [mul_comm b a]
  abel

theorem diff_rightMap (c : V → R) (v : V) (a b : R) (z : Cube V R) :
    diff (Function.update c v b) (rightMap v a z) =
      rightMap v a (diff (Function.update c v (a*b)) z) := by
  rw [diff_at c v b, diff_at c v (a*b)]
  simp only [rightMap, map_add, map_smul, axis_lower, axis_upper, smul_zero,
    zero_add, lower_off, lower_axis, upper_off, upper_axis, add_zero, smul_add, smul_smul]
  rw [mul_comm b a]
  abel

structure Pieces (R : Type*) [CommRing R] where
  part : ℤ → AddSubgroup R
  one_mem : (1 : R) ∈ part 0
  mul_mem : ∀ {i j : ℤ} {x y : R}, x ∈ part i → y ∈ part j → x*y ∈ part (i+j)

def Chain (P : Pieces R) (w : V → ℤ) (d i : ℤ) (z : Cube V R) : Prop :=
  ∀ S, z S ∈ P.part (d - ∑ j ∈ S, w j) ∧ ((S.card : ℤ) ≠ i → z S = 0)

def ExactIn (P : Pieces R) (w : V → ℤ) (c : V → R) (d i : ℤ) : Prop :=
  ∀ z : Cube V R, Chain P w d i z → diff c z = 0 →
    ∃ s : Cube V R, Chain P w d (i+1) s ∧ diff c s = z

lemma sum_update_off (w : V → ℤ) (v : V) (p : ℤ) (S : Finset V) (hv : v ∉ S) :
    (∑ j ∈ S, Function.update w v p j) = ∑ j ∈ S, w j := by
  apply Finset.sum_congr rfl
  intro j hj
  have hn : j ≠ v := fun he => hv (he ▸ hj)
  simp [hn]

lemma sum_update_on (w : V → ℤ) (v : V) (p : ℤ) (S : Finset V) (hv : v ∈ S) :
    (∑ j ∈ S, Function.update w v p j) = p + ∑ j ∈ S.erase v, w j := by
  simpa only [Function.update_self, sum_update_off w v p (S.erase v)
    (Finset.notMem_erase v S)] using (Finset.add_sum_erase S (Function.update w v p) hv).symm

lemma leftMap_apply (v : V) (b : R) (z : Cube V R) (S : Finset V) :
    leftMap v b z S = if v ∈ S then z S else b*z S := by
  by_cases hv : v ∈ S <;> simp [leftMap, upper, lower, hv, smul_eq_mul]

lemma rightMap_apply (v : V) (a : R) (z : Cube V R) (S : Finset V) :
    rightMap v a z S = if v ∈ S then a*z S else z S := by
  by_cases hv : v ∈ S <;> simp [rightMap, upper, lower, hv, smul_eq_mul]

lemma liftedCycle_apply (v : V) (z s : Cube V R) (S : Finset V) :
    liftedCycle v z s S = if v ∈ S then z S else sign S v * s (insert v S) := by
  by_cases hv : v ∈ S <;> simp [liftedCycle, unitAt_apply, upper, lower, hv]

lemma sign_mem (P : Pieces R) (S : Finset V) (v : V) : sign S v ∈ P.part 0 := by
  unfold sign
  generalize (S.filter (fun j => j < v)).card = m
  induction m with
  | zero => simpa using P.one_mem
  | succ m ih => simpa [pow_succ] using (P.part 0).neg_mem ih

lemma chain_rightMap {P : Pieces R} {w : V → ℤ} {v : V} {p q d i : ℤ}
    {a : R} {z : Cube V R} (ha : a ∈ P.part p)
    (hz : Chain P (Function.update w v (p+q)) d i z) :
    Chain P (Function.update w v q) d i (rightMap v a z) := by
  intro S
  rw [rightMap_apply]
  obtain ⟨hmem, hcard⟩ := hz S
  by_cases hv : v ∈ S
  · rw [if_pos hv, sum_update_on w v q S hv]
    rw [sum_update_on w v (p+q) S hv] at hmem
    constructor
    · convert P.mul_mem ha hmem using 2 <;> ring
    · intro hh
      rw [hcard hh, mul_zero]
  · rw [if_neg hv, sum_update_off w v q S hv]
    rw [sum_update_off w v (p+q) S hv] at hmem
    exact ⟨hmem, hcard⟩

lemma chain_leftMap {P : Pieces R} {w : V → ℤ} {v : V} {p q d i : ℤ}
    {b : R} {z : Cube V R} (hb : b ∈ P.part q)
    (hz : Chain P (Function.update w v p) (d-q) i z) :
    Chain P (Function.update w v (p+q)) d i (leftMap v b z) := by
  intro S
  rw [leftMap_apply]
  obtain ⟨hmem, hcard⟩ := hz S
  by_cases hv : v ∈ S
  · rw [if_pos hv, sum_update_on w v (p+q) S hv]
    rw [sum_update_on w v p S hv] at hmem
    exact ⟨by convert hmem using 2 <;> ring, hcard⟩
  · rw [if_neg hv, sum_update_off w v (p+q) S hv]
    rw [sum_update_off w v p S hv] at hmem
    constructor
    · convert P.mul_mem hb hmem using 2 <;> ring
    · intro hh
      rw [hcard hh, mul_zero]

lemma chain_liftedCycle {P : Pieces R} {w : V → ℤ} {v : V} {p q d i : ℤ}
    {z s : Cube V R} (hz : Chain P (Function.update w v (p+q)) d i z)
    (hs : Chain P (Function.update w v q) d (i+1) s) :
    Chain P (Function.update w v p) (d-q) i (liftedCycle v z s) := by
  intro S
  rw [liftedCycle_apply]
  by_cases hv : v ∈ S
  · rw [if_pos hv, sum_update_on w v p S hv]
    obtain ⟨hmem, hcard⟩ := hz S
    rw [sum_update_on w v (p+q) S hv] at hmem
    exact ⟨by convert hmem using 2 <;> ring, hcard⟩
  · rw [if_neg hv, sum_update_off w v p S hv]
    obtain ⟨hmem, hcard⟩ := hs (insert v S)
    rw [Finset.sum_insert hv, Function.update_self, sum_update_off w v q S hv] at hmem
    constructor
    · convert P.mul_mem (sign_mem P S v) hmem using 2 <;> ring
    · intro hh
      rw [hcard (by rw [Finset.card_insert_of_notMem hv]; push_cast; omega), mul_zero]

lemma chain_lower_change {P : Pieces R} {w : V → ℤ} {v : V} {p q d i : ℤ}
    {s : Cube V R} (hs : Chain P (Function.update w v q) d i s) :
    Chain P (Function.update w v p) d i (lower v s) := by
  intro S
  by_cases hv : v ∈ S
  · simp [lower, hv]
  · simp only [lower, LinearMap.coe_mk, AddHom.coe_mk, if_neg hv, sum_update_off w v p S hv]
    simpa only [sum_update_off w v q S hv] using hs S

lemma chain_add {P : Pieces R} {w : V → ℤ} {d i : ℤ}
    {z s : Cube V R} (hz : Chain P w d i z) (hs : Chain P w d i s) :
    Chain P w d i (z+s) := by
  intro S
  exact ⟨(P.part _).add_mem (hz S).1 (hs S).1, fun h => by simp [(hz S).2 h, (hs S).2 h]⟩

lemma chain_scalar {P : Pieces R} {w : V → ℤ} {d i : ℤ} {f : R} {z : Cube V R}
    (hf : f ∈ P.part 0) (hz : Chain P w d i z) : Chain P w d i (f • z) := by
  intro S
  constructor
  · simpa only [zero_add, Pi.smul_apply, smul_eq_mul] using P.mul_mem hf (hz S).1
  · intro h
    simp [(hz S).2 h, smul_eq_mul]

def FilledBy (P : Pieces R) (w : V → ℤ) (c : V → R) (d i : ℤ) (f : R) : Prop :=
  ∀ z : Cube V R, Chain P w d i z → diff c z = 0 →
    ∃ s : Cube V R, Chain P w d (i+1) s ∧ diff c s = f • z

lemma filled_one (P : Pieces R) (w : V → ℤ) (c : V → R) (d i : ℤ) :
    FilledBy P w c d i 1 ↔ ExactIn P w c d i := by
  simp only [FilledBy, ExactIn, one_smul]

theorem filled_product {P : Pieces R} {c : V → R} {w : V → ℤ} {v : V}
    {a b f : R} {p q d i : ℤ} (ha : a ∈ P.part p) (hb : b ∈ P.part q)
    (hf : f ∈ P.part 0)
    (hsmall : FilledBy P (Function.update w v p) (Function.update c v a) (d-q) i f)
    (hother : ExactIn P (Function.update w v q) (Function.update c v b) d i) :
    FilledBy P (Function.update w v (p+q)) (Function.update c v (a*b)) d i f := by
  intro z hz hcycle
  have hr : diff (Function.update c v b) (rightMap v a z) = 0 := by
    rw [diff_rightMap, hcycle]
    simp [rightMap]
  obtain ⟨s, hs, he⟩ := hother _ (chain_rightMap ha hz) hr
  obtain ⟨hcycle', hdecomp⟩ := lift_across_product c v a b z s hcycle he.symm
  obtain ⟨y, hy, hfill⟩ := hsmall _ (chain_liftedCycle hz hs) hcycle'
  refine ⟨leftMap v b y + f • lower v s,
    chain_add (chain_leftMap hb hy) (chain_scalar hf (chain_lower_change hs)), ?_⟩
  rw [map_add, map_smul, diff_leftMap, hfill]
  calc
    _ = f • (leftMap v b (liftedCycle v z s) +
          diff (Function.update c v (a*b)) (lower v s)) := by
      simp only [leftMap, map_smul, smul_add, smul_smul]
      rw [mul_comm b f]
    _ = _ := congrArg (fun k : Cube V R => f • k) hdecomp.symm

def LimitAt (P : Pieces R) (w : V → ℤ) (c : V → R) (i d : ℤ) (f : R) : Prop :=
  (∀ t : ℤ, d < t → ExactIn P w c t i) ∧ FilledBy P w c d i f

lemma pow_mem_one (P : Pieces R) (x : R) (hx : x ∈ P.part 1) (n : ℕ) :
    x ^ n ∈ P.part (n : ℤ) := by
  induction n with
  | zero => simpa using P.one_mem
  | succ n ih => simpa [pow_succ] using P.mul_mem ih hx

theorem limit_power_one {P : Pieces R} {w : V → ℤ} {c : V → R} {v : V}
    {x f : R} {i d : ℤ} (hx : x ∈ P.part 1) (hf : f ∈ P.part 0)
    (base : LimitAt P (Function.update w v 1) (Function.update c v x) i d f) (k : ℕ) :
    LimitAt P (Function.update w v ((k+1 : ℕ) : ℤ))
      (Function.update c v (x^(k+1))) i (d+k) f := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hweight : ((k+1+1 : ℕ) : ℤ) = 1 + ((k+1 : ℕ) : ℤ) := by omega
    have hcoeff := pow_succ' x (k+1)
    have hpow := pow_mem_one P x hx (k+1)
    rw [hweight, hcoeff]
    constructor
    · intro t ht
      apply (filled_one _ _ _ _ _).mp
      apply filled_product hx hpow P.one_mem
      · exact (filled_one _ _ _ _ _).mpr (base.1 _ (by omega))
      · exact ih.1 _ (by omega)
    · apply filled_product hx hpow hf
      · simpa only [add_sub_cancel_right] using base.2
      · exact ih.1 _ (by omega)

theorem limit_power_subset {P : Pieces R} (x : V → R) (hx : ∀ v, x v ∈ P.part 1)
    {f : R} (hf : f ∈ P.part 0) {i d : ℤ} (base : LimitAt P 1 x i d f)
    (k : ℕ) (s : Finset V) :
    LimitAt P (s.piecewise (fun _ => ((k+1 : ℕ) : ℤ)) 1)
      (s.piecewise (fun v => x v ^ (k+1)) x) i (d + (s.card : ℤ)*k) f := by
  induction s using Finset.induction_on with
  | empty => simpa using base
  | @insert v s hv ih =>
    let w : V → ℤ := s.piecewise (fun _ => ((k+1 : ℕ) : ℤ)) 1
    let c : V → R := s.piecewise (fun j => x j ^ (k+1)) x
    have hw : Function.update w v 1 = w := by
      apply Function.update_eq_self_iff.mpr
      simp [w, Finset.piecewise, hv]
    have hc : Function.update c v (x v) = c := by
      apply Function.update_eq_self_iff.mpr
      simp [c, Finset.piecewise, hv]
    have hbase : LimitAt P (Function.update w v 1) (Function.update c v (x v))
        i (d + (s.card : ℤ)*k) f := by rwa [hw, hc]
    rw [Finset.piecewise_insert, Finset.piecewise_insert, Finset.card_insert_of_notMem hv]
    have h := limit_power_one (hx v) hf hbase k
    convert h using 1 <;> push_cast <;> ring

theorem limit_all_powers {P : Pieces R} (x : V → R) (hx : ∀ v, x v ∈ P.part 1)
    {f : R} (hf : f ∈ P.part 0) {i d : ℤ} (base : LimitAt P 1 x i d f) (k : ℕ) :
    LimitAt P (fun _ => ((k+1 : ℕ) : ℤ)) (fun v => x v ^ (k+1))
      i (d + (Fintype.card V : ℤ)*k) f := by
  simpa using limit_power_subset x hx hf base k Finset.univ

end LaClairPower

namespace LaClairPower

open scoped BigOperators

variable {V R T : Type*} [Fintype V] [LinearOrder V] [CommRing R] [CommRing T]

noncomputable def imagePieces (P : Pieces R) (f : R →+* T) : Pieces T where
  part d := (P.part d).map f.toAddMonoidHom
  one_mem := ⟨1, P.one_mem, map_one f⟩
  mul_mem := by
    rintro i j _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y, P.mul_mem hx hy, map_mul f x y⟩

lemma chain_image_iff (P : Pieces R) (f : R →+* T) (w : V → ℤ) (d i : ℤ)
    (z : Cube V T) :
    Chain (imagePieces P f) w d i z ↔
      ∃ a : Cube V R, Chain P w d i a ∧ (fun S => f (a S)) = z := by
  classical
  constructor
  · intro hz
    have hrep (S : Finset V) : ∃ b ∈ P.part (d - ∑ j ∈ S, w j),
        ((S.card : ℤ) ≠ i → b = 0) ∧ f b = z S := by
      by_cases hi : (S.card : ℤ) = i
      · obtain ⟨b,hb,he⟩ := (hz S).1
        exact ⟨b,hb,fun h => (h hi).elim, he⟩
      · exact ⟨0,(P.part _).zero_mem,fun _ => rfl, by rw [(hz S).2 hi, map_zero]⟩
    choose b hb hc he using hrep
    exact ⟨b,fun S => ⟨hb S, hc S⟩, funext he⟩
  · rintro ⟨a,ha,rfl⟩ S
    exact ⟨⟨a S,(ha S).1,rfl⟩, fun h => by simp [(ha S).2 h]⟩

lemma map_diff (f : R →+* T) (c : V → R) (z : Cube V R) :
    (fun S => f (diff c z S)) = diff (fun v => f (c v)) (fun S => f (z S)) := by
  ext S
  simp [diff, LaClairKoszul.boundary, LaClairKoszul.sign]

variable (V) (K : Type*) [Field K]

noncomputable def polyPart : ℤ → AddSubgroup (MvPolynomial V K)
  | .ofNat d => (MvPolynomial.homogeneousSubmodule V K d).toAddSubgroup
  | .negSucc _ => ⊥

noncomputable def polyPieces : Pieces (MvPolynomial V K) where
  part := polyPart V K
  one_mem := MvPolynomial.isHomogeneous_one V K
  mul_mem := by
    rintro (i|i) (j|j) x y hx hy
    · exact MvPolynomial.IsHomogeneous.mul hx hy
    · have he : y = 0 := hy
      simpa [he] using (polyPart V K ((Int.ofNat i) + (Int.negSucc j))).zero_mem
    · have he : x = 0 := hx
      simpa [he] using (polyPart V K ((Int.negSucc i) + (Int.ofNat j))).zero_mem
    · have he : x = 0 := hx
      simpa [he] using (polyPart V K ((Int.negSucc i) + (Int.negSucc j))).zero_mem

noncomputable def quotientPieces (J : Ideal (MvPolynomial V K)) :
    Pieces (MvPolynomial V K ⧸ J) :=
  imagePieces (polyPieces V K) (Ideal.Quotient.mk J)

lemma quotient_X_mem (J : Ideal (MvPolynomial V K)) (v : V) :
    Ideal.Quotient.mk J (MvPolynomial.X v) ∈ (quotientPieces V K J).part 1 :=
  ⟨_, MvPolynomial.isHomogeneous_X K v, rfl⟩

end LaClairPower

namespace OMA.S_arxiv_2405_14833

open LaClairPower
open scoped BigOperators
variable {n : ℕ} {K : Type} [Field K]

lemma homogeneous_iff_piece (d i : ℕ) (z : Support n → Polynomials K n) :
    IsHomogeneousChain d i z ↔ Chain (polyPieces (Variables n) K) 1 d i z := by
  classical
  constructor
  · intro hz S
    have h := hz S
    simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one] at *
    by_cases hi : S.card = i
    · by_cases hd : i ≤ d
      · rw [if_pos ⟨hi,hd⟩] at h
        refine ⟨?_,fun hn => (hn (by exact_mod_cast hi)).elim⟩
        rw [hi, ← Nat.cast_sub hd]
        exact h
      · rw [if_neg (by simp [hd])] at h
        rw [h]
        exact ⟨(polyPieces _ K |>.part _).zero_mem, fun _ => rfl⟩
    · rw [if_neg (by simp [hi])] at h
      rw [h]
      exact ⟨(polyPieces _ K |>.part _).zero_mem, fun _ => rfl⟩
  · intro h S
    obtain ⟨hs,hc⟩ := h S
    simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
    by_cases hi : S.card = i
    · by_cases hd : i ≤ d
      · rw [if_pos ⟨hi,hd⟩]
        rw [hi, ← Nat.cast_sub hd] at hs
        exact hs
      · rw [if_neg (by simp [hd])]
        have he : (d : ℤ) - S.card = Int.negSucc (i-d-1) := by omega
        rw [he] at hs
        exact hs
    · rw [if_neg (by simp [hi])]
      exact hc (by exact_mod_cast hi)

noncomputable def idealVars (J : Ideal (Polynomials K n)) (v : Variables n) :
    Polynomials K n ⧸ J := Ideal.Quotient.mk J (MvPolynomial.X v)

lemma lift_boundary (J : Ideal (Polynomials K n)) (z : Support n → Polynomials K n) :
    (fun S => Ideal.Quotient.mk J (boundary z S)) =
      diff (idealVars J) (fun S => Ideal.Quotient.mk J (z S)) :=
  map_diff (Ideal.Quotient.mk J) MvPolynomial.X z

lemma lift_cycle_iff (J : Ideal (Polynomials K n)) (z : Support n → Polynomials K n) :
    (∀ S, boundary z S ∈ J) ↔
      diff (idealVars J) (fun S => Ideal.Quotient.mk J (z S)) = 0 := by
  rw [← lift_boundary]
  exact ⟨fun h => funext (fun S => Ideal.Quotient.eq_zero_iff_mem.mpr (h S)),
    fun h S => Ideal.Quotient.eq_zero_iff_mem.mp (congrFun h S)⟩

lemma lift_fill_iff (J : Ideal (Polynomials K n)) (d i : ℕ)
    (z : Support n → Polynomials K n) :
    (∃ w : Support n → Polynomials K n,
        IsHomogeneousChain d i w ∧ ∀ S, z S - boundary w S ∈ J) ↔
      ∃ y : Cube (Variables n) (Polynomials K n ⧸ J),
        Chain (quotientPieces (Variables n) K J) 1 d i y ∧
          diff (idealVars J) y = fun S => Ideal.Quotient.mk J (z S) := by
  constructor
  · rintro ⟨w,hw,h⟩
    refine ⟨_, (chain_image_iff _ _ _ _ _ _).mpr
      ⟨w, (homogeneous_iff_piece d i w).mp hw,rfl⟩, ?_⟩
    rw [← lift_boundary]
    ext S
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr (h S)
    rw [map_sub, sub_eq_zero] at he
    exact he.symm
  · rintro ⟨y,hy,h⟩
    obtain ⟨w, hw, rfl⟩ := (chain_image_iff _ _ _ _ _ _).mp hy
    rw [← lift_boundary] at h
    refine ⟨w, (homogeneous_iff_piece d i w).mpr hw, fun S => ?_⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, sub_eq_zero]
    exact (congrFun h S).symm

theorem hasGradedTor_iff_not_exact (J : Ideal (Polynomials K n)) (d i : ℕ) :
    HasGradedTor J d i ↔ ¬ ExactIn (quotientPieces (Variables n) K J) 1 (idealVars J) d i := by
  classical
  constructor
  · rintro ⟨z,hz,hc,hn⟩ he
    apply hn
    apply (lift_fill_iff J d (i+1) z).mpr
    have hy := (chain_image_iff (polyPieces (Variables n) K) (Ideal.Quotient.mk J)
      1 d i _).mpr ⟨z,(homogeneous_iff_piece d i z).mp hz,rfl⟩
    simpa using he _ hy ((lift_cycle_iff J z).mp hc)
  · contrapose!
    intro hn z hz hc
    obtain ⟨w, hw, rfl⟩ := (chain_image_iff _ _ _ _ _ _).mp hz
    have he : ∃ u, IsHomogeneousChain d (i+1) u ∧ ∀ S, w S - boundary u S ∈ J := by
      by_contra hh
      exact hn ⟨w, (homogeneous_iff_piece d i w).mpr hw, (lift_cycle_iff J w).mpr hc, hh⟩
    simpa using (lift_fill_iff J d (i+1) w).mp he

end OMA.S_arxiv_2405_14833

namespace LaClairStrandExact

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

structure Grading (A : Type*) [AddCommGroup A] where
  level : ℤ → AddSubgroup A
  delta : A →+ A
  degree : ∀ {i : ℤ} {a : A}, a ∈ level i → delta a ∈ level (i-1)
  square : ∀ a, delta (delta a) = 0

def Grading.Fills (E : Grading A) (i : ℤ) (a : A) : Prop :=
  ∃ b ∈ E.level (i+1), E.delta b = a

def Grading.ExactAt (E : Grading A) (i : ℤ) : Prop :=
  ∀ a ∈ E.level i, E.delta a = 0 → E.Fills i a

structure Map (D : Grading A) (E : Grading B) where
  map : A →+ B
  degree : ∀ {i : ℤ} {a : A}, a ∈ D.level i → map a ∈ E.level i
  comm : ∀ a, map (D.delta a) = E.delta (map a)

variable {D : Grading A} {E : Grading B} {F : Grading C}

def Lifts (f : Map D E) (i : ℤ) : Prop :=
  ∀ b ∈ E.level i, E.delta b = 0 →
    ∃ a ∈ D.level i, D.delta a = 0 ∧ f.map a = b

def ReflectsBoundary (f : Map D E) (i : ℤ) : Prop :=
  ∀ a ∈ D.level i, D.delta a = 0 → E.Fills i (f.map a) → D.Fills i a

structure Sequence (f : Map D E) (g : Map E F) : Prop where
  injective : Function.Injective f.map
  composite : ∀ a, g.map (f.map a) = 0
  middle : ∀ {i : ℤ} {b : B}, b ∈ E.level i → g.map b = 0 →
    ∃ a ∈ D.level i, f.map a = b
  surjective : ∀ {i : ℤ} {c : C}, c ∈ F.level i → ∃ b ∈ E.level i, g.map b = c

lemma lifts_of_lifts_mod_boundaries (g : Map E F) (i : ℤ)
    (hs : ∀ c ∈ F.level (i+1), ∃ b ∈ E.level (i+1), g.map b = c)
    (hl : ∀ c ∈ F.level i, F.delta c = 0 →
      ∃ b ∈ E.level i, E.delta b = 0 ∧ F.Fills i (c - g.map b)) :
    Lifts g i := by
  intro c hc hdc
  obtain ⟨b,hb,hdb,y,hy,hey⟩ := hl c hc hdc
  obtain ⟨x,hx,hex⟩ := hs y hy
  have hdx : E.delta x ∈ E.level i := by simpa using E.degree hx
  refine ⟨b+E.delta x, (E.level _).add_mem hb hdx, by simp [hdb,E.square], ?_⟩
  rw [map_add, g.comm, hex, hey]
  abel

theorem lifts_imply_injective {f : Map D E} {g : Map E F} (h : Sequence f g)
    (i : ℤ) (hl : Lifts g (i+1)) : ReflectsBoundary f i := by
  rintro a ha hda ⟨x,hx,hex⟩
  have hz : F.delta (g.map x) = 0 := by rw [← g.comm, hex, h.composite]
  obtain ⟨y,hy,hdy,hey⟩ := hl _ (g.degree hx) hz
  obtain ⟨b,hb,heb⟩ := h.middle ((E.level _).sub_mem hx hy)
    (by rw [map_sub,hey,sub_self])
  refine ⟨b,hb,h.injective ?_⟩
  rw [f.comm,heb,map_sub,hex,hdy,sub_zero]

theorem exact_middle {f : Map D E} {g : Map E F} (h : Sequence f g)
    (i : ℤ) (hd : D.ExactAt i) (hf : F.ExactAt i) : E.ExactAt i := by
  intro b hb hdb
  obtain ⟨t,ht,het⟩ := hf _ (g.degree hb) (by rw [←g.comm,hdb,map_zero])
  obtain ⟨s,hs,hes⟩ := h.surjective ht
  have hds : E.delta s ∈ E.level i := by simpa using E.degree hs
  obtain ⟨a,ha,hea⟩ := h.middle ((E.level _).sub_mem hb hds)
    (by rw [map_sub,g.comm,hes,het,sub_self])
  have hda : D.delta a = 0 := h.injective (by rw [f.comm,hea,map_sub,hdb,E.square,
    sub_zero,map_zero])
  obtain ⟨y,hy,hey⟩ := hd a ha hda
  refine ⟨f.map y+s,(E.level _).add_mem (f.degree hy) hs,?_⟩
  rw [map_add,← f.comm,hey,hea,sub_add_cancel]

theorem lifts_of_exact_left {f : Map D E} {g : Map E F} (h : Sequence f g)
    (i : ℤ) (hd : D.ExactAt (i-1)) : Lifts g i := by
  intro c hc hdc
  obtain ⟨x,hx,hex⟩ := h.surjective hc
  obtain ⟨a,ha,hea⟩ := h.middle (E.degree hx) (by rw [g.comm,hex,hdc])
  have hda : D.delta a = 0 := h.injective (by rw [f.comm,hea,E.square,map_zero])
  obtain ⟨y,hy,hey⟩ := hd a ha hda
  have hy' : y ∈ D.level i := by simpa using hy
  refine ⟨x-f.map y,(E.level _).sub_mem hx (f.degree hy'),?_,?_⟩
  · rw [map_sub,← f.comm,hey,hea,sub_self]
  · rw [map_sub,hex,h.composite,sub_zero]

theorem exact_left_of_injective (f : Map D E) (i : ℤ)
    (hi : ReflectsBoundary f i) (he : E.ExactAt i) : D.ExactAt i := by
  intro a ha hda
  exact hi a ha hda (he _ (f.degree ha) (by rw [← f.comm,hda,map_zero]))

end LaClairStrandExact

namespace LaClairPower

open LaClairKoszul
open scoped BigOperators
variable {V R : Type*} [Fintype V] [LinearOrder V] [CommRing R]

lemma chain_zero (P : Pieces R) (w : V → ℤ) (d i : ℤ) : Chain P w d i (0 : Cube V R) :=
  fun _ => ⟨(P.part _).zero_mem,fun _ => rfl⟩

lemma chain_neg {P : Pieces R} {w : V → ℤ} {d i : ℤ} {z : Cube V R}
    (hz : Chain P w d i z) : Chain P w d i (-z) := by
  intro S
  exact ⟨(P.part _).neg_mem (hz S).1, fun h => by simp [(hz S).2 h]⟩

def chainGroup (P : Pieces R) (w : V → ℤ) (d i : ℤ) : AddSubgroup (Cube V R) where
  carrier := {z | Chain P w d i z}
  zero_mem' := chain_zero P w d i
  add_mem' := chain_add
  neg_mem' := chain_neg

lemma chain_diff {P : Pieces R} {w : V → ℤ} {c : V → R} {d i : ℤ} {z : Cube V R}
    (hc : ∀ v, c v ∈ P.part (w v)) (hz : Chain P w d i z) :
    Chain P w d (i-1) (diff c z) := by
  intro S
  change (∑ j ∈ Finset.univ.filter (fun j => j ∉ S),
      sign S j * c j * z (insert j S)) ∈ _ ∧ _
  constructor
  · apply AddSubgroup.sum_mem
    intro j hj
    have hn : j ∉ S := (Finset.mem_filter.mp hj).2
    have hmem := (hz (insert j S)).1
    rw [Finset.sum_insert hn] at hmem
    convert P.mul_mem (P.mul_mem (sign_mem P S j) (hc j)) hmem using 2 <;> ring
  · intro h
    apply Finset.sum_eq_zero
    intro j hj
    have hn : j ∉ S := (Finset.mem_filter.mp hj).2
    rw [(hz (insert j S)).2 (by rw [Finset.card_insert_of_notMem hn]; push_cast; omega),mul_zero]

noncomputable def koszulGrading (P : Pieces R) (w : V → ℤ) (c : V → R)
    (hc : ∀ v, c v ∈ P.part (w v)) (d : ℤ) :
    LaClairStrandExact.Grading (Cube V R) where
  level := chainGroup P w d
  delta := (diff c).toAddMonoidHom
  degree := chain_diff hc
  square := diff_square c

lemma exactAt_koszul (P : Pieces R) (w : V → ℤ) (c : V → R)
    (hc : ∀ v, c v ∈ P.part (w v)) (d i : ℤ) :
    (koszulGrading P w c hc d).ExactAt i ↔ ExactIn P w c d i := Iff.rfl

end LaClairPower

namespace LaClairStrandExact

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {D : Grading A} {E : Grading B} {F : Grading C}

def Map.comp (g : Map E F) (f : Map D E) : Map D F where
  map := g.map.comp f.map
  degree := fun h => g.degree (f.degree h)
  comm := fun a => (congrArg g.map (f.comm a)).trans (g.comm (f.map a))

def fiber (f : Map D E) : Grading (A × B) where
  level i := (D.level i).prod (E.level (i+1))
  delta :=
    { toFun := fun ⟨a,b⟩ => (D.delta a, f.map a-E.delta b)
      map_zero' := by simp
      map_add' := by rintro ⟨a,b⟩ ⟨c,d⟩; ext <;> simp <;> abel }
  degree := by
    rintro i ⟨a,b⟩ ⟨ha,hb⟩
    constructor
    · exact D.degree ha
    · simpa using (E.level i).sub_mem (f.degree ha) (by simpa using E.degree hb)
  square := by
    rintro ⟨a,b⟩
    change (D.delta (D.delta a), f.map (D.delta a) - E.delta (f.map a - E.delta b)) = 0
    simp [f.comm,D.square,E.square]

def Covered (f : Map D E) (i : ℤ) : Prop :=
  ∀ b ∈ E.level i, E.delta b = 0 →
    ∃ a ∈ D.level i, D.delta a = 0 ∧ ∃ y ∈ E.level (i+1), f.map a - E.delta y = b

lemma covered_of_fiber (f : Map D E) (i : ℤ) (hf : (fiber f).ExactAt i) :
    Covered f (i+1) := by
  intro z hz hdz
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,hab⟩ :=
    hf (0,z) ⟨(D.level i).zero_mem,hz⟩
      (by change (D.delta 0,f.map 0-E.delta z) = 0; simp [hdz])
  exact ⟨a,ha,congrArg Prod.fst hab,b,hb,congrArg Prod.snd hab⟩

lemma fiber_exact_of_covered (f : Map D E) (i : ℤ) (hd : D.ExactAt i)
    (hf : Covered f (i+1)) : (fiber f).ExactAt i := by
  rintro ⟨a,b⟩ ⟨ha,hb⟩ he
  have hda : D.delta a = 0 := congrArg Prod.fst he
  have heb : f.map a - E.delta b = 0 := congrArg Prod.snd he
  obtain ⟨x,hx,hex⟩ := hd a ha hda
  have hy : b-f.map x ∈ E.level (i+1) := (E.level _).sub_mem hb (f.degree hx)
  have hdy : E.delta (b-f.map x) = 0 := by
    rw [map_sub,← f.comm,hex,sub_eq_zero,(sub_eq_zero.mp heb)]
  obtain ⟨t,ht,hdt,y,hy,hey⟩ := hf _ hy hdy
  refine ⟨(x+t,y),⟨(D.level _).add_mem hx ht,hy⟩,?_⟩
  change (D.delta (x+t),f.map (x+t)-E.delta y) = (a,b)
  rw [map_add,map_add,hex,hdt,add_zero,add_sub_assoc,hey]
  simp

lemma covered_comp (g : Map E F) (f : Map D E) (i : ℤ)
    (hg : Covered g i) (hf : Covered f i) : Covered (g.comp f) i := by
  intro z hz hdz
  obtain ⟨u,hu,hdu,t,ht,het⟩ := hg z hz hdz
  obtain ⟨v,hv,hdv,s,hs,hes⟩ := hf u hu hdu
  refine ⟨v,hv,hdv,g.map s+t,(F.level _).add_mem (g.degree hs) ht,?_⟩
  change g.map (f.map v) - F.delta (g.map s + t) = z
  rw [map_add,← g.comm,← sub_sub,← map_sub,hes,het]

theorem contract_cones (g : Map E F) (f : Map D E) (i : ℤ)
    (hd : D.ExactAt i) (hf : (fiber f).ExactAt i) (hg : (fiber g).ExactAt i) :
    (fiber (g.comp f)).ExactAt i :=
  fiber_exact_of_covered _ _ hd
    (covered_comp g f _ (covered_of_fiber g i hg) (covered_of_fiber f i hf))

end LaClairStrandExact

namespace LaClairStrandExact

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable {D : Grading A} {E : Grading B}

theorem exact_of_graded_equiv (f : A → B) (g : B → A)
    (hf : ∀ {i : ℤ} {a}, a ∈ D.level i → f a ∈ E.level i)
    (hg : ∀ {i : ℤ} {b}, b ∈ E.level i → g b ∈ D.level i)
    (hgf : ∀ {i : ℤ} {a}, a ∈ D.level i → g (f a) = a)
    (hfg : ∀ {i : ℤ} {b}, b ∈ E.level i → f (g b) = b)
    (hcomm : ∀ {i : ℤ} {a}, a ∈ D.level i → E.delta (f a) = f (D.delta a))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (i : ℤ) : D.ExactAt i ↔ E.ExactAt i := by
  have hgcomm {j : ℤ} {b} (hb : b ∈ E.level j) : g (E.delta b) = D.delta (g b) := by
    rw [← hgf (D.degree (hg hb)), ← hcomm (hg hb), hfg hb]
  constructor
  · intro hex b hb hdb
    obtain ⟨s,hs,hes⟩ := hex _ (hg hb) (by rw [← hgcomm hb,hdb,hg0])
    exact ⟨f s,hf hs,by rw [hcomm hs,hes,hfg hb]⟩
  · intro hex a ha hda
    obtain ⟨s,hs,hes⟩ := hex _ (hf ha) (by rw [hcomm ha,hda,hf0])
    exact ⟨g s,hg hs,by rw [← hgcomm hs,hes,hgf ha]⟩

end LaClairStrandExact

namespace LaClairFaces

open LaClairPower LaClairKoszul LaClairStrandExact
open scoped BigOperators

variable {V R : Type*} [Fintype V] [LinearOrder V] [CommRing R]

structure Faces (V : Type*) where
  allow : Finset V → Prop
  up : ∀ {S T}, S ⊆ T → allow S → allow T

def faceOf (D : Faces V) (T : Finset V) : Prop := D.allow Tᶜ

def Supported (D : Faces V) (z : Cube V R) : Prop := ∀ S, ¬ D.allow S → z S = 0

def Pure (i : ℤ) (z : Cube V R) : Prop := ∀ S, (S.card : ℤ) ≠ i → z S = 0

noncomputable def mask (D : Faces V) : Module.End R (Cube V R) := by
  classical
  exact
    { toFun := fun z S => if D.allow S then z S else 0
      map_add' := by intro x y; ext S; by_cases h : D.allow S <;> simp [h]
      map_smul' := by intro x y; ext S; by_cases h : D.allow S <;> simp [h] }

lemma mask_on (D : Faces V) (z : Cube V R) {S : Finset V} (h : D.allow S) :
    mask D z S = z S := by classical simp [mask,h]

lemma mask_off (D : Faces V) (z : Cube V R) {S : Finset V} (h : ¬ D.allow S) :
    mask D z S = 0 := by classical simp [mask,h]

lemma mask_supported (D : Faces V) (z : Cube V R) : Supported D (mask D z) :=
  fun _ h => mask_off D z h

lemma mask_pure (D : Faces V) {z : Cube V R} {i : ℤ} (h : Pure i z) :
    Pure i (mask D z) := by
  intro S hn
  by_cases ha : D.allow S
  · exact (mask_on D z ha).trans (h S hn)
  · exact mask_off D z ha

lemma mask_fixed {D : Faces V} {z : Cube V R} (h : Supported D z) : mask D z = z := by
  ext S
  by_cases ha : D.allow S
  · exact mask_on D z ha
  · exact (mask_off D z ha).trans (h S ha).symm

lemma mask_nested {D E : Faces V} (h : ∀ S, D.allow S → E.allow S) (z : Cube V R) :
    mask D (mask E z) = mask D z := by
  ext S
  by_cases ha : D.allow S
  · rw [mask_on _ _ ha, mask_on _ _ ha, mask_on _ _ (h S ha)]
  · rw [mask_off _ _ ha,mask_off _ _ ha]

lemma mask_diff_insert (D : Faces V) (c : V → R) (z : Cube V R) :
    mask D (diff c (mask D z)) = mask D (diff c z) := by
  ext S
  by_cases ha : D.allow S
  · rw [mask_on _ _ ha,mask_on _ _ ha]
    apply Finset.sum_congr rfl
    intro j _
    rw [mask_on _ _ (D.up (Finset.subset_insert _ _) ha)]
  · rw [mask_off _ _ ha,mask_off _ _ ha]

lemma diff_pure (c : V → R) {z : Cube V R} {i : ℤ} (h : Pure i z) :
    Pure (i-1) (diff c z) := by
  intro S hs
  apply Finset.sum_eq_zero
  intro j hj
  have hn : j ∉ S := (Finset.mem_filter.mp hj).2
  rw [h (insert j S) (by rw [Finset.card_insert_of_notMem hn]; push_cast; omega),mul_zero]

def levels (D : Faces V) (R : Type*) [CommRing R] (i : ℤ) :
    AddSubgroup (Cube V R) where
  carrier := {z | Supported D z ∧ Pure i z}
  zero_mem' := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hp⟩ ⟨hy,hq⟩
    exact ⟨fun S h => by simp [hx S h,hy S h], fun S h => by simp [hp S h,hq S h]⟩
  neg_mem' := by
    rintro x ⟨hx,hp⟩
    exact ⟨fun S h => by simp [hx S h], fun S h => by simp [hp S h]⟩

noncomputable def cochains (D : Faces V) (R : Type*) [CommRing R] :
    Grading (Cube V R) where
  level := levels D R
  delta := ((mask D).comp (diff 1)).toAddMonoidHom
  degree := fun h => ⟨mask_supported _ _,mask_pure D (diff_pure 1 h.2)⟩
  square z := by
    change mask D (diff 1 (mask D (diff 1 z))) = 0
    rw [mask_diff_insert,diff_square,map_zero]

noncomputable def restrict {D E : Faces V} (h : ∀ S, E.allow S → D.allow S) :
    Map (cochains D R) (cochains E R) where
  map := (mask E).toAddMonoidHom
  degree := fun hz => ⟨mask_supported _ _,mask_pure _ hz.2⟩
  comm x := (mask_nested h (diff 1 x)).trans (mask_diff_insert E 1 x).symm

section Split

noncomputable def raise (v : V) : Module.End R (Cube V R) where
  toFun z S := if v ∈ S then sign (S.erase v) v * z (S.erase v) else 0
  map_add' z y := by ext S; by_cases h : v ∈ S <;> simp [h,mul_add]
  map_smul' a z := by ext S; by_cases h : v ∈ S <;> simp [h,smul_eq_mul,mul_left_comm]

lemma upper_apply (v : V) (z : Cube V R) (S : Finset V) :
    upper v z S = if v ∈ S then z S else 0 := by
  by_cases h : v ∈ S <;> simp [upper,lower,h]

lemma raise_axis (v : V) (z : Cube V R) : raise v (diff (unitAt v) z) = upper v z := by
  ext S
  rw [upper_apply]
  by_cases h : v ∈ S
  · simp [raise,h,unitAt_apply,Finset.insert_erase h,← mul_assoc,sign_square]
  · simp [raise,h]

lemma axis_raise (v : V) (z : Cube V R) : diff (unitAt v) (raise v z) = lower v z := by
  ext S
  rw [unitAt_apply]
  by_cases h : v ∈ S
  · simp [lower,h]
  · simp [lower,h,raise,Finset.erase_insert h,← mul_assoc,sign_square]

lemma raise_pure (v : V) {z : Cube V R} {i : ℤ} (h : Pure i z) : Pure (i+1) (raise v z) := by
  intro S hs
  by_cases hv : v ∈ S
  · have hc := Finset.card_erase_add_one hv
    have hh : ((S.erase v).card : ℤ) ≠ i := by omega
    simp [raise,hv,h (S.erase v) hh]
  · simp [raise,hv]

end Split
end LaClairFaces

namespace LaClairFaces

open LaClairPower LaClairKoszul LaClairStrandExact
open scoped BigOperators
variable {V R : Type*} [Fintype V] [LinearOrder V] [CommRing R]

def Absent (D : Faces V) (v : V) : Prop := ∀ S, D.allow S → v ∈ S

def delete (P : Faces V) (v : V) : Faces V where
  allow S := v ∈ S ∧ P.allow S
  up h hs := ⟨h hs.1,P.up h hs.2⟩

def link (P : Faces V) (v : V) : Faces V where
  allow S := v ∈ S ∧ P.allow (S.erase v)
  up h hs := ⟨h hs.1,P.up (Finset.erase_subset_erase _ h) hs.2⟩

lemma link_le_delete (P : Faces V) (v : V) (S : Finset V)
    (h : (link P v).allow S) : (delete P v).allow S :=
  ⟨h.1,P.up (Finset.erase_subset _ _) h.2⟩

structure Attachment (P D W : Faces V) (v : V) : Prop where
  absent : Absent D v
  sub : ∀ S, W.allow S → D.allow S
  faces : ∀ S, P.allow S ↔ if v ∈ S then D.allow S else W.allow (insert v S)

lemma deleted_attachment (P : Faces V) (v : V) : Attachment P (delete P v) (link P v) v where
  absent _ h := h.1
  sub := link_le_delete P v
  faces S := by
    by_cases hv : v ∈ S
    · simp [hv,delete]
    · simp [hv,link]

lemma absent_upper {D : Faces V} {v : V} (h : Absent D v)
    {z : Cube V R} (hz : Supported D z) : upper v z = z := by
  ext S
  rw [upper_apply]
  by_cases hv : v ∈ S
  · simp [hv]
  · simp [hv,hz S (fun ha => hv (h S ha))]

lemma absent_raise {D : Faces V} {v : V} (h : Absent D v)
    {z : Cube V R} (hz : Supported D z) : raise v z = 0 := by
  ext S
  have hn : ¬ D.allow (S.erase v) := fun ha => (Finset.notMem_erase _ _) (h _ ha)
  by_cases hv : v ∈ S <;> simp [raise,hv,hz _ hn]

lemma absent_mask_axis {D : Faces V} {v : V} (h : Absent D v) (z : Cube V R) :
    mask D (diff (unitAt v) z) = 0 := by
  ext S
  by_cases ha : D.allow S
  · simp [mask_on _ _ ha,unitAt_apply,h S ha]
  · exact mask_off _ _ ha

lemma support_of_fixed {D : Faces V} {z : Cube V R} (h : mask D z = z) :
    Supported D z := by
  rw [← h]
  exact mask_supported D z

lemma mask_attachment {P D W : Faces V} {v : V} (h : Attachment P D W v)
    (a b : Cube V R) (ha : upper v a = a) :
    mask P (a + diff (unitAt v) b) = mask D a + diff (unitAt v) (mask W b) := by
  classical
  ext S
  by_cases hv : v ∈ S
  · have he := h.faces S
    simp only [hv,if_true] at he
    simp [mask,unitAt_apply,hv,he]
  · have he := h.faces S
    simp only [hv,if_false] at he
    have hza : a S = 0 := by simpa [upper_apply,hv] using (congrFun ha S).symm
    have hn : ¬ D.allow S := fun hh => hv (h.absent S hh)
    by_cases hw : W.allow (insert v S) <;> simp [mask,unitAt_apply,hv,he,hw,hza,hn]

lemma diff_one_split (v : V) (z : Cube V R) :
    diff 1 z = diff (Function.update 1 v 0) z + diff (unitAt v) z := by
  have he : Function.update (1 : V → R) v 1 = 1 := Function.update_eq_self_iff.mpr rfl
  simpa only [he,one_smul] using diff_at (1 : V → R) v 1 z

lemma diff_one_join (v : V) (a b : Cube V R) :
    diff 1 (a + diff (unitAt v) b) = diff (Function.update 1 v 0) a +
      diff (unitAt v) (a - diff (Function.update 1 v 0) b) := by
  have he := off_axis (1 : V → R) v b
  rw [map_add,diff_one_split v a,diff_one_split v (diff (unitAt v) b),diff_square,
    add_zero,map_sub]
  rw [eq_neg_of_add_eq_zero_left he]
  abel

noncomputable def joinPair (v : V) (p : Cube V R × Cube V R) : Cube V R :=
  p.1 + diff (unitAt v) p.2

noncomputable def splitPair (v : V) (z : Cube V R) : Cube V R × Cube V R :=
  (upper v z,raise v z)

lemma join_split (v : V) (z : Cube V R) : joinPair v (splitPair v z) = z := by
  change upper v z + diff (unitAt v) (raise v z) = z
  rw [axis_raise,add_comm,lower_upper]

lemma split_join {P D W : Faces V} {v : V} (h : Attachment P D W v)
    {a b : Cube V R} (ha : Supported D a) (hb : Supported W b) :
    splitPair v (joinPair v (a,b)) = (a,b) := by
  have hw : Absent W v := fun S hs => h.absent S (h.sub S hs)
  change (upper v (a+diff (unitAt v) b), raise v (a+diff (unitAt v) b)) = (a,b)
  rw [map_add,map_add,upper_axis,absent_upper h.absent ha,absent_raise h.absent ha,
    raise_axis,absent_upper hw hb,add_zero,zero_add]

lemma join_degree {P D W : Faces V} {v : V} (h : Attachment P D W v) {i : ℤ}
    {p : Cube V R × Cube V R}
    (hp : p ∈ (fiber (restrict (R := R) h.sub)).level i) :
    joinPair v p ∈ (cochains P R).level i := by
  rcases p with ⟨a,b⟩
  obtain ⟨⟨ha,hpa⟩,⟨hb,hpb⟩⟩ := hp
  constructor
  · apply support_of_fixed
    change mask P (a + diff (unitAt v) b) = a + diff (unitAt v) b
    rw [mask_attachment h a b (absent_upper h.absent ha),mask_fixed ha,mask_fixed hb]
  · have hpur : Pure i (diff (unitAt v) b) := by simpa using diff_pure (unitAt v) hpb
    intro S hs
    change a S + diff (unitAt v) b S = 0
    rw [show a S = 0 from hpa S hs,hpur S hs,add_zero]

lemma split_degree {P D W : Faces V} {v : V} (h : Attachment P D W v) {i : ℤ}
    {z : Cube V R} (hz : z ∈ (cochains P R).level i) :
    splitPair v z ∈ (fiber (restrict (R := R) h.sub)).level i := by
  obtain ⟨hs,hp⟩ := hz
  change (Supported D (upper v z) ∧ Pure i (upper v z)) ∧
    Supported W (raise v z) ∧ Pure (i+1) (raise v z)
  refine ⟨⟨?_,?_⟩,?_,raise_pure v hp⟩
  · intro S hn
    by_cases hv : v ∈ S
    · have he := h.faces S
      simp only [hv,if_true] at he
      simp [upper_apply,hv,hs S (fun hh => hn (he.mp hh))]
    · simp [upper_apply,hv]
  · intro S hh
    by_cases hv : v ∈ S <;> simp [upper_apply,hv,hp S hh]
  · intro S hn
    by_cases hv : v ∈ S
    · have he := h.faces (S.erase v)
      simp only [Finset.notMem_erase,if_false,Finset.insert_erase hv] at he
      simp [raise,hv,hs (S.erase v) (fun hh => hn (he.mp hh))]
    · simp [raise,hv]

lemma join_comm {P D W : Faces V} {v : V} (h : Attachment P D W v) {i : ℤ}
    {p : Cube V R × Cube V R}
    (hp : p ∈ (fiber (restrict (R := R) h.sub)).level i) :
    (cochains P R).delta (joinPair v p) = joinPair v ((fiber (restrict h.sub)).delta p) := by
  rcases p with ⟨a,b⟩
  obtain ⟨⟨ha,_⟩,_⟩ := hp
  have hu := absent_upper h.absent ha
  have hoff : upper v (diff (Function.update 1 v 0) a) =
      diff (Function.update 1 v 0) a := by rw [upper_off,hu]
  have hw : Absent W v := fun S hh => h.absent S (h.sub S hh)
  change mask P (diff 1 (a + diff (unitAt v) b)) = mask D (diff 1 a) +
    diff (unitAt v) (mask W a - mask W (diff 1 b))
  rw [diff_one_join,mask_attachment h _ _ hoff,diff_one_split v a,diff_one_split v b,
    map_add,map_add,absent_mask_axis h.absent,absent_mask_axis hw,add_zero,add_zero,map_sub]

theorem attachment_exact {P D W : Faces V} {v : V} (h : Attachment P D W v) (i : ℤ) :
    (cochains P R).ExactAt i ↔ (fiber (restrict (R := R) h.sub)).ExactAt i := by
  symm
  apply exact_of_graded_equiv (joinPair v) (splitPair v) (join_degree h) (split_degree h)
  · rintro j ⟨a,b⟩ ⟨⟨ha,_⟩,⟨hb,_⟩⟩
    exact split_join h ha hb
  · exact fun _ => join_split v _
  · exact join_comm h
  · simp [joinPair]
  · simp [splitPair]

end LaClairFaces

namespace LaClairStrandExact

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable {D : Grading A} {E : Grading B}

theorem exact_right_of_covered (f : Map D E) (i : ℤ) (hc : Covered f i)
    (hd : D.ExactAt i) : E.ExactAt i := by
  intro b hb hdb
  obtain ⟨a,ha,hda,y,hy,hey⟩ := hc b hb hdb
  obtain ⟨x,hx,hex⟩ := hd a ha hda
  exact ⟨f.map x-y,(E.level _).sub_mem (f.degree hx) hy,
    by rw [map_sub,← f.comm,hex,hey]⟩

theorem exact_source_of_fiber (f : Map D E) (i : ℤ) (hf : (fiber f).ExactAt i)
    (he : E.ExactAt i) : D.ExactAt i := by
  intro a ha hda
  obtain ⟨b,hb,heb⟩ := he _ (f.degree ha) (by rw [← f.comm,hda,map_zero])
  obtain ⟨⟨s,t⟩,⟨hs,_⟩,hst⟩ := hf (a,b) ⟨ha,hb⟩
    (by change (D.delta a,f.map a-E.delta b) = 0; rw [hda,heb,sub_self]; rfl)
  exact ⟨s,hs,congrArg Prod.fst hst⟩

theorem Map.ext_map {f g : Map D E} (h : f.map = g.map) : f = g := by
  cases f
  cases g
  congr

end LaClairStrandExact

namespace LaClairFaces

open LaClairPower LaClairKoszul LaClairStrandExact
open scoped BigOperators
variable {V R : Type*} [Fintype V] [LinearOrder V] [CommRing R]

lemma restrict_comp {D U W : Faces V} (h : ∀ S, U.allow S → D.allow S)
    (g : ∀ S, W.allow S → U.allow S) :
    (restrict (R := R) g).comp (restrict h) = restrict (fun S hx => h S (g S hx)) := by
  apply Map.ext_map
  apply AddMonoidHom.ext
  intro z
  exact mask_nested g z

theorem two_vertex_vanishing {D U W P Q T : Faces V} {u v w : V}
    (hp : Attachment P D U u) (hq : Attachment Q U W v) (ht : Attachment T D W w)
    (i : ℤ) (hd : (cochains D R).ExactAt i)
    (he : (cochains P R).ExactAt i) (hf : (cochains Q R).ExactAt i) :
    (cochains T R).ExactAt i := by
  apply (attachment_exact ht i).mpr
  have hh := contract_cones (restrict hq.sub) (restrict hp.sub) i hd
    ((attachment_exact hp i).mp he) ((attachment_exact hq i).mp hf)
  rwa [restrict_comp] at hh

lemma faces_ext {D E : Faces V} (h : ∀ S, D.allow S ↔ E.allow S) : D = E := by
  cases D with
  | mk d _ =>
    cases E with
    | mk e _ =>
      have he : d=e := funext (fun S => propext (h S))
      cases he
      rfl

def avoid (P : Faces V) (X : Finset V) : Faces V where
  allow S := X ⊆ S ∧ P.allow S
  up h hs := ⟨hs.1.trans h,P.up h hs.2⟩

def linkSet (P : Faces V) (F : Finset V) : Faces V where
  allow S := F ⊆ S ∧ P.allow (S \ F)
  up h hs := ⟨hs.1.trans h,P.up (Finset.sdiff_subset_sdiff h (Finset.Subset.refl _)) hs.2⟩

lemma avoid_empty (P : Faces V) : avoid P ∅ = P :=
  faces_ext (fun S => by simp [avoid])

lemma linkSet_empty (P : Faces V) : linkSet P ∅ = P :=
  faces_ext (fun S => by simp [linkSet])

lemma delete_avoid (P : Faces V) (X : Finset V) (v : V) :
    delete (avoid P X) v = avoid P (insert v X) := by
  apply faces_ext
  intro S
  simp [delete,avoid,Finset.insert_subset_iff,and_assoc]

lemma link_avoid (P : Faces V) (X : Finset V) (v : V) (hv : v ∉ X) :
    link (avoid P X) v = avoid (link P v) X := by
  apply faces_ext
  intro S
  change (v ∈ S ∧ X ⊆ S.erase v ∧ P.allow (S.erase v)) ↔
    X ⊆ S ∧ v ∈ S ∧ P.allow (S.erase v)
  have he : X ⊆ S.erase v ↔ X ⊆ S := by
    refine ⟨fun h => h.trans (Finset.erase_subset _ _),?_⟩
    intro h j hj
    exact Finset.mem_erase.mpr ⟨fun eq => hv (eq ▸ hj),h hj⟩
  rw [he,and_left_comm]

lemma link_linkSet (P : Faces V) (F : Finset V) (v : V) (hv : v ∉ F) :
    linkSet (link P v) F = linkSet P (insert v F) := by
  apply faces_ext
  intro S
  have he : (S \ F).erase v = S \ insert v F := by
    ext j
    simp [and_assoc,and_left_comm,and_comm]
  simp [linkSet,link,hv,he,Finset.insert_subset_iff,and_assoc,and_left_comm,and_comm]

lemma exact_delete (P : Faces V) (v : V) (i : ℤ) (hp : (cochains P R).ExactAt i)
    (hl : (cochains (link P v) R).ExactAt i) : (cochains (delete P v) R).ExactAt i :=
  exact_source_of_fiber _ _ ((attachment_exact (deleted_attachment P v) _).mp hp) hl

theorem link_witness (P : Faces V) (X : Finset V) (i : ℤ)
    (hn : ¬ (cochains (avoid P X) R).ExactAt i) :
    ∃ F ⊆ X, ¬ (cochains (linkSet P F) R).ExactAt i := by
  classical
  induction X using Finset.induction_on generalizing P with
  | empty => exact ⟨∅,Finset.Subset.refl _,by simpa [linkSet_empty,avoid_empty] using hn⟩
  | @insert v X hv ih =>
    by_cases he : (cochains (avoid P X) R).ExactAt i
    · have hh : ¬ (cochains (avoid (link P v) X) R).ExactAt i := by
        intro hl
        rw [← link_avoid P X v hv] at hl
        rw [← delete_avoid] at hn
        exact hn (exact_delete _ _ _ he hl)
      obtain ⟨F,hF,hne⟩ := ih (link P v) hh
      exact ⟨insert v F,Finset.insert_subset_insert _ hF,by
        simpa [link_linkSet P F v (fun h => hv (hF h))] using hne⟩
    · obtain ⟨F,hF,hne⟩ := ih P he
      exact ⟨F,hF.trans (Finset.subset_insert _ _),hne⟩

def Leray (P : Faces V) (R : Type*) [CommRing R] (r : ℤ) : Prop :=
  ∀ (X : Finset V) (h : ℤ), r ≤ h → (cochains (avoid P X) R).ExactAt (Fintype.card V-h-1)

lemma avoid_avoid (P : Faces V) (X Y : Finset V) : avoid (avoid P X) Y = avoid P (X ∪ Y) := by
  apply faces_ext
  intro S
  simp [avoid,Finset.union_subset_iff,and_assoc,and_left_comm]

lemma leray_avoid {P : Faces V} {r : ℤ} (h : Leray P R r) (X : Finset V) :
    Leray (avoid P X) R r := by
  intro Y i hi
  simpa [avoid_avoid] using h (X ∪ Y) i hi

lemma delete_absent (P : Faces V) (v : V) (X : Finset V) (hv : v ∈ X) :
    avoid (link P v) X = avoid (link P v) (X.erase v) := by
  apply faces_ext
  intro S
  change (X ⊆ S ∧ v ∈ S ∧ _) ↔ (X.erase v ⊆ S ∧ v ∈ S ∧ _)
  exact ⟨fun h => ⟨(Finset.erase_subset _ _).trans h.1,h.2⟩,
    fun h => ⟨by simpa [Finset.insert_erase hv] using Finset.insert_subset h.2.1 h.1,h.2⟩⟩

lemma leray_link {P : Faces V} {r : ℤ} (h : Leray P R r) (v : V) :
    Leray (link P v) R r := by
  intro X k hk
  let Y := X.erase v
  have hy : v ∉ Y := Finset.notMem_erase _ _
  have hr : avoid (link P v) X = avoid (link P v) Y := by
    by_cases hv : v ∈ X
    · exact delete_absent P v X hv
    · simp [Y,Finset.erase_eq_of_notMem hv]
  rw [hr,← link_avoid _ _ _ hy]
  let i : ℤ := Fintype.card V - k - 1
  have ha : (cochains (avoid P Y) R).ExactAt (i-1) := by
    convert h Y (k+1) (by omega) using 1 <;> dsimp [i] <;> omega
  have hd : (cochains (delete (avoid P Y) v) R).ExactAt i := by
    simpa [delete_avoid,i] using h (insert v Y) k hk
  have hc := covered_of_fiber _ _ ((attachment_exact (deleted_attachment (avoid P Y) v) _).mp ha)
  have he := exact_right_of_covered _ _ hc (by simpa using hd)
  simpa [i] using he

end LaClairFaces

namespace LaClairFaceRing

open LaClairPower LaClairFaces MvPolynomial
open scoped BigOperators Classical
variable {V K : Type*} [Fintype V] [LinearOrder V] [Field K]

def Good (D : Faces V) (e : V →₀ ℕ) : Prop := faceOf D e.support

lemma good_down (D : Faces V) {a b : V →₀ ℕ} (h : a ≤ b) (hb : Good D b) : Good D a := by
  apply D.up _ hb
  apply compl_le_compl
  intro v hv
  rw [Finsupp.mem_support_iff] at hv ⊢
  exact fun hzero => hv (Nat.eq_zero_of_le_zero ((h v).trans (le_of_eq hzero)))

noncomputable def ideal (D : Faces V) (K : Type*) [Field K] : Ideal (MvPolynomial V K) :=
  Ideal.span ((fun e => monomial e (1 : K)) '' {e | ¬ Good D e})

lemma mem_ideal (D : Faces V) (p : MvPolynomial V K) :
    p ∈ ideal D K ↔ ∀ e, Good D e → p.coeff e = 0 := by
  rw [ideal,mem_ideal_span_monomial_image]
  constructor
  · intro h e he
    by_contra hn
    obtain ⟨b,hb,hbe⟩ := h e (mem_support_iff.mpr hn)
    exact hb (good_down D hbe he)
  · intro h e he
    exact ⟨e, fun hg => (mem_support_iff.mp he) (h e hg), le_rfl⟩

abbrev RingOf (D : Faces V) (K : Type*) [Field K] := MvPolynomial V K ⧸ ideal D K

noncomputable abbrev mk (D : Faces V) : MvPolynomial V K →+* RingOf D K :=
  Ideal.Quotient.mk (ideal D K)

lemma mk_eq (D : Faces V) (p q : MvPolynomial V K) : mk D p = mk D q ↔
    ∀ e, Good D e → p.coeff e = q.coeff e := by
  rw [Ideal.Quotient.eq,mem_ideal]
  simp only [coeff_sub,sub_eq_zero]

noncomputable def coordValue (D : Faces V) (e : V →₀ ℕ) (z : RingOf D K) : K := by
  classical
  exact if Good D e then coeff e (Quotient.out z : MvPolynomial V K) else 0

lemma coord_mk_on (D : Faces V) {e : V →₀ ℕ} (he : Good D e) (p : MvPolynomial V K) :
    coordValue D e (mk D p) = p.coeff e := by
  classical
  have hh := (mk_eq D _ p).mp (Ideal.Quotient.mk_out (mk D p))
  simpa [coordValue,he] using hh e he

lemma coord_value_off (D : Faces V) {e : V →₀ ℕ} (he : ¬ Good D e) (z : RingOf D K) :
    coordValue D e z = 0 := by classical simp [coordValue,he]

noncomputable def coord (D : Faces V) (e : V →₀ ℕ) : RingOf D K →+ K where
  toFun := coordValue D e
  map_zero' := by
    by_cases he : Good D e
    · simpa using coord_mk_on (K := K) D he 0
    · exact coord_value_off D he 0
  map_add' := by
    intro x y
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective y
    change coordValue D e (mk D p + mk D q) = coordValue D e (mk D p) + coordValue D e (mk D q)
    rw [← map_add]
    by_cases he : Good D e
    · simp only [coord_mk_on D he,coeff_add]
    · simp only [coord_value_off D he,add_zero]

lemma coord_on (D : Faces V) {e : V →₀ ℕ} (he : Good D e) (p : MvPolynomial V K) :
    coord D e (mk D p) = p.coeff e := coord_mk_on D he p

lemma coord_off (D : Faces V) {e : V →₀ ℕ} (he : ¬ Good D e) (z : RingOf D K) :
    coord D e z = 0 := coord_value_off D he z

lemma element_ext {D : Faces V} {x y : RingOf D K}
    (h : ∀ e, Good D e → coord D e x = coord D e y) : x = y := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective y
  apply (mk_eq D p q).mpr
  intro e he
  exact (coord_on D he p).symm.trans ((h e he).trans (coord_on D he q))

lemma coord_mono (D : Faces V) (e b : V →₀ ℕ) (s : K) :
    coord D e (mk D (monomial b s)) = if e=b ∧ Good D e then s else 0 := by
  classical
  by_cases he : Good D e
  · simp [coord_on D he,coeff_monomial,he,eq_comm]
  · simp [coord_off D he,he]

lemma mono_off (D : Faces V) {e : V →₀ ℕ} (he : ¬ Good D e) (s : K) :
    mk D (monomial e s) = 0 := by
  apply element_ext
  intro b hb
  have hn : b ≠ e := fun h => he (h ▸ hb)
  simp [coord_mono,hn]

noncomputable def vars (D : Faces V) (v : V) : RingOf D K := mk D (X v)

lemma coord_shift (D : Faces V) {a b : V →₀ ℕ} (h : Good D (b+a))
    (z : RingOf D K) : coord D (b+a) (mk D (monomial b 1) * z) = coord D a z := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  have ha : Good D a := good_down D (le_add_self (b := b) (a := a)) h
  change coord D (b+a) (mk D (monomial b 1) * mk D p) = coord D a (mk D p)
  rw [← map_mul,coord_on D h,coord_on D ha,coeff_monomial_mul,one_mul]

lemma coord_shift_off (D : Faces V) {a b : V →₀ ℕ} (h : ¬ b ≤ a)
    (z : RingOf D K) : coord D a (mk D (monomial b 1) * z) = 0 := by
  classical
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  change coord D a (mk D (monomial b 1) * mk D p) = 0
  rw [← map_mul]
  by_cases he : Good D a
  · rw [coord_on D he,coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨m,n⟩ hmn
    have hs : m+n=a := Finset.mem_antidiagonal.mp hmn
    have hn : b ≠ m := by rintro rfl; exact h (hs ▸ le_add_right le_rfl)
    simp [coeff_monomial,hn]
  · exact coord_off D he _

lemma coord_sign_mul (D : Faces V) (e : V →₀ ℕ) (S : Finset V) (j : V)
    (z : RingOf D K) : coord D e (LaClairKoszul.sign S j * z) =
      LaClairKoszul.sign S j * coord D e z := by
  unfold LaClairKoszul.sign
  generalize (S.filter (fun v => v < j)).card = m
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = coord D e (-((-1 : RingOf D K)^m*z)) := by congr 1; ring
      _ = -((-1 : K)^m*coord D e z) := by rw [map_neg,ih]
      _ = _ := by ring

end LaClairFaceRing

namespace LaClairFine

open LaClairPower LaClairFaces LaClairFaceRing LaClairKoszul MvPolynomial
open scoped BigOperators Classical
variable {V K : Type*} [Fintype V] [LinearOrder V] [Field K]

noncomputable def wedge (q : ℕ) (S : Finset V) : V →₀ ℕ :=
  ∑ v ∈ S, Finsupp.single v q

lemma wedge_apply (q : ℕ) (S : Finset V) (v : V) :
    wedge q S v = if v ∈ S then q else 0 := by
  classical
  simp [wedge,Finsupp.finset_sum_apply,Finsupp.single_apply]

lemma wedge_degree (q : ℕ) (S : Finset V) : (wedge q S).degree = S.card*q := by
  simp [wedge,Finsupp.degree_single]

lemma wedge_insert (q : ℕ) (S : Finset V) (j : V) (hj : j ∉ S) :
    wedge q (insert j S) = Finsupp.single j q + wedge q S := by
  simp [wedge,hj]

lemma budget_iff (a : V →₀ ℕ) (q : ℕ) (S : Finset V) :
    wedge q S ≤ a ↔ ∀ j ∈ S, q ≤ a j := by
  constructor
  · intro h j hj
    simpa [wedge_apply,hj] using h j
  · intro h j
    by_cases hj : j ∈ S <;> simp [wedge_apply,hj,h j]

lemma budget_insert (a : V →₀ ℕ) (q : ℕ) (S : Finset V) (j : V)
    (h : wedge q S ≤ a) : wedge q (insert j S) ≤ a ↔ q ≤ a j := by
  simp only [budget_iff,Finset.forall_mem_insert]
  exact and_iff_left ((budget_iff _ _ _).mp h)

lemma residue_insert (a : V →₀ ℕ) (q : ℕ) (S : Finset V) (j : V) (hj : j ∉ S)
    (h : wedge q (insert j S) ≤ a) :
    a - wedge q S = Finsupp.single j q + (a - wedge q (insert j S)) := by
  ext v
  have hv := h v
  rw [wedge_insert q S j hj] at hv ⊢
  simp only [Finsupp.add_apply,Finsupp.tsub_apply] at hv ⊢
  omega

lemma residue_fails (a : V →₀ ℕ) (q : ℕ) (S : Finset V) (j : V) (hj : j ∉ S)
    (h : wedge q S ≤ a) (hn : ¬ wedge q (insert j S) ≤ a) :
    ¬ Finsupp.single j q ≤ a - wedge q S := by
  intro hh
  have hv := hh j
  simp [Finsupp.tsub_apply,wedge_apply,hj] at hv
  exact hn ((budget_insert _ _ _ _ h).mpr hv)

def Allowed (D : Faces V) (q : ℕ) (a : V →₀ ℕ) (S : Finset V) : Prop :=
  wedge q S ≤ a ∧ Good D (a-wedge q S)

noncomputable def select (D : Faces V) (q : ℕ) (a : V →₀ ℕ) :
    Module.End K (Cube V K) where
  toFun z S := if Allowed D q a S then z S else 0
  map_add' z t := by ext S; by_cases h : Allowed D q a S <;> simp [h]
  map_smul' c z := by ext S; by_cases h : Allowed D q a S <;> simp [h]

noncomputable def read (D : Faces V) (q : ℕ) (a : V →₀ ℕ) :
    Cube V (RingOf D K) →+ Cube V K where
  toFun z S := if wedge q S ≤ a then coord D (a-wedge q S) (z S) else 0
  map_zero' := by ext S; by_cases h : wedge q S ≤ a <;> simp [h]
  map_add' z t := by ext S; by_cases h : wedge q S ≤ a <;> simp [h]

noncomputable def write (D : Faces V) (q : ℕ) (a : V →₀ ℕ) :
    Cube V K →+ Cube V (RingOf D K) where
  toFun z S := if wedge q S ≤ a then mk D (monomial (a-wedge q S) (z S)) else 0
  map_zero' := by ext S; by_cases h : wedge q S ≤ a <;> simp [h]
  map_add' z t := by ext S; by_cases h : wedge q S ≤ a <;> simp [h]

lemma read_write (D : Faces V) (q : ℕ) (a b : V →₀ ℕ) (z : Cube V K) :
    read D q b (write D q a z) = if b=a then select D q a z else 0 := by
  ext S
  by_cases he : b=a
  · subst b
    by_cases h : wedge q S ≤ a <;> simp [read,write,select,Allowed,h,coord_mono]
  · by_cases hb : wedge q S ≤ b
    · by_cases ha : wedge q S ≤ a
      · have hn : b-wedge q S ≠ a-wedge q S := fun hh =>
          he (by simpa [tsub_add_cancel_of_le hb,tsub_add_cancel_of_le ha] using
            congrArg (fun k : V →₀ ℕ => k+wedge q S) hh)
        simp [read,write,he,hb,ha,coord_mono,hn]
      · simp [read,write,he,hb,ha]
    · simp [read,he,hb]

lemma read_fixed (D : Faces V) (q : ℕ) (a : V →₀ ℕ) (z : Cube V (RingOf D K)) :
    select D q a (read D q a z) = read D q a z := by
  ext S
  by_cases h : wedge q S ≤ a
  · by_cases hg : Good D (a-wedge q S) <;> simp [read,select,Allowed,h,hg,coord_off]
  · simp [read,select,Allowed,h]

lemma all_reads_ext (D : Faces V) (q : ℕ) {z t : Cube V (RingOf D K)}
    (h : ∀ a, read D q a z = read D q a t) : z = t := by
  ext S
  apply element_ext
  intro b hb
  have he := congrFun (h (b+wedge q S)) S
  have hle : wedge q S ≤ b+wedge q S := le_add_self
  simpa [read,hle] using he

lemma var_power (D : Faces V) (j : V) (q : ℕ) :
    (vars D j : RingOf D K)^q = mk D (monomial (Finsupp.single j q) 1) := by
  rw [LaClairFaceRing.vars,← map_pow,X_pow_eq_monomial]

lemma read_diff (D : Faces V) (q : ℕ) (a : V →₀ ℕ) (z : Cube V (RingOf D K)) :
    read D q a (diff (fun v => vars D v ^ q) z) =
      select D q a (diff 1 (read D q a z)) := by
  ext S
  by_cases h : wedge q S ≤ a
  · by_cases hg : Good D (a-wedge q S)
    · simp only [read,select,AddMonoidHom.coe_mk,ZeroHom.coe_mk,LinearMap.coe_mk,
        AddHom.coe_mk,Allowed,h,hg,and_self,if_true,diff,boundary,map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hn : j ∉ S := (Finset.mem_filter.mp hj).2
      rw [mul_assoc,coord_sign_mul,var_power]
      simp only [Pi.one_apply,mul_one]
      by_cases ht : wedge q (insert j S) ≤ a
      · have he := residue_insert a q S j hn ht
        rw [he,coord_shift D (he ▸ hg),if_pos ht]
      · rw [coord_shift_off D (residue_fails a q S j hn h ht),if_neg ht]
    · simp [read,select,Allowed,h,hg,coord_off]
  · simp [read,select,Allowed,h]

noncomputable def fineDiff (D : Faces V) (q : ℕ) (a : V →₀ ℕ) :
    Module.End K (Cube V K) :=
  (select D q a).comp ((diff 1).comp (select D q a))

lemma select_select (D : Faces V) (q : ℕ) (a : V →₀ ℕ) (z : Cube V K) :
    select D q a (select D q a z) = select D q a z := by
  ext S
  by_cases h : Allowed D q a S <;> simp [select,h]

theorem write_diff (D : Faces V) (q : ℕ) (a : V →₀ ℕ) (z : Cube V K) :
    diff (fun v => vars D v ^ q) (write D q a z) = write D q a (fineDiff D q a z) := by
  apply all_reads_ext D q
  intro b
  rw [read_diff,read_write,read_write]
  by_cases he : b=a
  · subst b
    simp only [if_true,fineDiff,LinearMap.comp_apply,select_select]
  · simp [he]

theorem fine_square (D : Faces V) (q : ℕ) (a : V →₀ ℕ) (z : Cube V K) :
    fineDiff D q a (fineDiff D q a z) = 0 := by
  have he := diff_square (fun v => vars D v ^ q) (write D q a z)
  rw [write_diff,write_diff] at he
  have hh := congrArg (read D q a) he
  simpa [read_write,fineDiff,select_select] using hh

end LaClairFine

namespace LaClairFine

open LaClairPower LaClairFaces LaClairFaceRing LaClairStrandExact MvPolynomial
open scoped BigOperators Classical
variable {V K : Type*} [Fintype V] [LinearOrder V] [Field K]

lemma select_pure (D : Faces V) (q : ℕ) (a : V →₀ ℕ) {i : ℤ}
    {z : Cube V K} (hz : Pure i z) : Pure i (select D q a z) := by
  intro S hs
  by_cases h : Allowed D q a S <;> simp [select,h,hz S hs]

def fineLevels (D : Faces V) (q : ℕ) (a : V →₀ ℕ) (K : Type*) [Field K]
    (i : ℤ) : AddSubgroup (Cube V K) where
  carrier := {z | select D q a z = z ∧ Pure i z}
  zero_mem' := ⟨map_zero _,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hp⟩ ⟨hy,hq⟩
    exact ⟨by rw [map_add,hx,hy],fun S h => by simp [hp S h,hq S h]⟩
  neg_mem' := by
    rintro x ⟨hx,hp⟩
    exact ⟨by rw [map_neg,hx],fun S h => by simp [hp S h]⟩

noncomputable def fineGrading (D : Faces V) (q : ℕ) (a : V →₀ ℕ) (K : Type*) [Field K] :
    Grading (Cube V K) where
  level := fineLevels D q a K
  delta := (fineDiff D q a).toAddMonoidHom
  degree := fun h => ⟨select_select _ _ _ _,select_pure _ _ _ (diff_pure 1 (select_pure _ _ _ h.2))⟩
  square := fine_square D q a

lemma read_cycle_map (D : Faces V) (q : ℕ) (a : V →₀ ℕ) (z : Cube V (RingOf D K)) :
    read D q a (diff (fun v => LaClairFaceRing.vars D v ^ q) z) =
      (fineGrading D q a K).delta (read D q a z) := by
  rw [read_diff]
  change _ = select D q a (diff 1 (select D q a (read D q a z)))
  rw [read_fixed]

noncomputable def degrees (D : Faces V) (q : ℕ) (z : Cube V (RingOf D K)) : Finset (V →₀ ℕ) :=
  Finset.univ.biUnion fun S => (Quotient.out (z S) : MvPolynomial V K).support.image
    (fun e => e+wedge q S)

lemma read_zero_outside (D : Faces V) (q : ℕ) (a : V →₀ ℕ) (z : Cube V (RingOf D K))
    (ha : a ∉ degrees D q z) : read D q a z = 0 := by
  ext S
  by_cases h : wedge q S ≤ a
  · by_cases hg : Good D (a-wedge q S)
    · have hn : a-wedge q S ∉ (Quotient.out (z S) : MvPolynomial V K).support := by
        intro hh
        exact ha (Finset.mem_biUnion.mpr ⟨S,Finset.mem_univ _,Finset.mem_image.mpr
          ⟨_,hh,tsub_add_cancel_of_le h⟩⟩)
      simp [read,h,coord,coordValue,hg,notMem_support_iff.mp hn]
    · simp [read,h,coord_off D hg]
  · simp [read,h]

theorem decompose (D : Faces V) (q : ℕ) (z : Cube V (RingOf D K)) :
    ∑ a ∈ degrees D q z, write D q a (read D q a z) = z := by
  apply all_reads_ext D q
  intro b
  rw [map_sum]
  simp only [read_write,Finset.sum_ite_eq,read_fixed]
  by_cases hb : b ∈ degrees D q z
  · simp [hb]
  · simp [hb,read_zero_outside D q b z hb]

lemma residue_degree {q : ℕ} {S : Finset V} {a : V →₀ ℕ} (h : wedge q S ≤ a) :
    ((a-wedge q S).degree : ℤ) = (a.degree : ℤ) - ∑ _j ∈ S, (q : ℤ) := by
  have hh := congrArg Finsupp.degree (tsub_add_cancel_of_le h)
  simp only [map_add,wedge_degree] at hh
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact_mod_cast (eq_sub_of_add_eq (by exact_mod_cast hh) :
    ((a-wedge q S).degree : ℤ) = a.degree - (S.card : ℤ)*q)

lemma write_chain (D : Faces V) (q : ℕ) (a : V →₀ ℕ) {i : ℤ} {z : Cube V K}
    (hz : Pure i z) : Chain (quotientPieces V K (ideal D K)) (fun _ => (q : ℤ))
      a.degree i (write D q a z) := by
  intro S
  by_cases h : wedge q S ≤ a
  · simp only [write,AddMonoidHom.coe_mk,ZeroHom.coe_mk,h,if_true]
    rw [← residue_degree h]
    refine ⟨⟨_,isHomogeneous_monomial _ rfl,rfl⟩,fun hn => ?_⟩
    simp [hz S hn]
  · simp [write,h]

lemma coord_degree (D : Faces V) {x : RingOf D K} {k : ℤ}
    (hx : x ∈ (quotientPieces V K (ideal D K)).part k) (b : V →₀ ℕ)
    (h : coord D b x ≠ 0) : (b.degree : ℤ) = k := by
  by_cases hb : Good D b
  · obtain ⟨p,hp,he⟩ := hx
    change mk D p = x at he
    rw [← he,coord_on D hb] at h
    cases k with
    | ofNat n =>
      have hh : p.IsHomogeneous n := hp
      have hn : b.degree = n := by rw [Finsupp.degree_eq_weight_one]; exact hh h
      exact congrArg (fun v : ℕ => (v : ℤ)) hn
    | negSucc n =>
      have hh : p=0 := hp
      exact (h (by simp [hh])).elim
  · exact (h (coord_off D hb x)).elim

lemma read_level {D : Faces V} {q : ℕ} {d i : ℤ} {z : Cube V (RingOf D K)}
    (hz : Chain (quotientPieces V K (ideal D K)) (fun _ => (q : ℤ)) d i z) (a : V →₀ ℕ) :
    read D q a z ∈ (fineGrading D q a K).level i := by
  refine ⟨read_fixed _ _ _ _,?_⟩
  intro S hn
  by_cases h : wedge q S ≤ a <;> simp [read,h,(hz S).2 hn]

lemma read_wrong_degree {D : Faces V} {q : ℕ} {d i : ℤ} {z : Cube V (RingOf D K)}
    (hz : Chain (quotientPieces V K (ideal D K)) (fun _ => (q : ℤ)) d i z) (a : V →₀ ℕ)
    (ha : (a.degree : ℤ) ≠ d) : read D q a z = 0 := by
  ext S
  by_cases h : wedge q S ≤ a
  · simp only [read,AddMonoidHom.coe_mk,ZeroHom.coe_mk,h,if_true,Pi.zero_apply]
    by_contra hn
    have hh := coord_degree D (hz S).1 _ hn
    rw [residue_degree h] at hh
    exact ha (sub_left_inj.mp hh)
  · simp [read,h]

lemma chain_sum {P : Pieces K} {w : V → ℤ} {d i : ℤ} {L : Type*}
    (s : Finset L) (z : L → Cube V K) (hz : ∀ l ∈ s, Chain P w d i (z l)) :
    Chain P w d i (∑ l ∈ s,z l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using chain_zero P w d i
  | insert l s hl ih =>
    rw [Finset.sum_insert hl]
    exact chain_add (hz l (Finset.mem_insert_self _ _))
      (ih (fun j hj => hz j (Finset.mem_insert_of_mem hj)))

theorem exact_iff_fine (D : Faces V) (q : ℕ) (d i : ℤ) :
    ExactIn (quotientPieces V K (ideal D K)) (fun _ => (q : ℤ))
      (fun v => LaClairFaceRing.vars D v ^ q) d i ↔
      ∀ a : V →₀ ℕ, (a.degree : ℤ) = d → (fineGrading D q a K).ExactAt i := by
  constructor
  · rintro he a rfl z ⟨hz,hp⟩ hcycle
    have hc : diff (fun v => LaClairFaceRing.vars D v ^ q) (write D q a z) = 0 := by
      rw [write_diff,show fineDiff D q a z = 0 from hcycle,map_zero]
    obtain ⟨t,ht,het⟩ := he _ (write_chain D q a hp) hc
    refine ⟨read D q a t,read_level ht a,?_⟩
    rw [← read_cycle_map,het,read_write,if_pos rfl,hz]
  · intro he z hz hc
    have hf (a : V →₀ ℕ) : ∃ y : Cube V (RingOf D K),
        Chain (quotientPieces V K (ideal D K)) (fun _ => (q : ℤ)) d (i+1) y ∧
        diff (fun v => LaClairFaceRing.vars D v ^ q) y = write D q a (read D q a z) := by
      by_cases ha : (a.degree : ℤ) = d
      · obtain ⟨b,hb,heb⟩ := he a ha _ (read_level hz a)
          (by rw [← read_cycle_map,hc,map_zero])
        refine ⟨write D q a b,ha ▸ write_chain D q a hb.2,?_⟩
        rw [write_diff,show fineDiff D q a b = _ from heb]
      · exact ⟨0,chain_zero _ _ _ _,by rw [read_wrong_degree hz a ha,map_zero,map_zero]⟩
    choose y hy hey using hf
    refine ⟨∑ a ∈ degrees D q z,y a,?_,?_⟩
    · intro S
      refine ⟨?_,fun h => ?_⟩
      · rw [Finset.sum_apply]
        exact AddSubgroup.sum_mem _ (fun a _ => (hy a S).1)
      · simp [Finset.sum_apply,fun a => (hy a S).2 h]
    · simpa only [map_sum,hey] using decompose D q z

end LaClairFine

namespace LaClairFine

open LaClairPower LaClairFaces LaClairFaceRing LaClairStrandExact
open scoped BigOperators Classical
variable {V K : Type*} [Fintype V] [LinearOrder V] [Field K]

lemma upper_raise (v : V) (z : Cube V K) : upper v (raise v z) = raise v z := by
  ext S
  by_cases hv : v ∈ S <;> simp [upper_apply,raise,hv]

lemma off_raise (v : V) (z : Cube V K) :
    diff (Function.update 1 v 0) (raise v z) +
      raise v (diff (Function.update 1 v 0) z) = 0 := by
  let h := diff (Function.update (1 : V → K) v 0)
  let b := diff (unitAt (R := K) v)
  have he := off_axis (1 : V → K) v (raise v z)
  rw [axis_raise,← lower_off] at he
  have hzero : b (h (raise v z) + raise v (h z)) = 0 := by
    rw [map_add]
    change diff (unitAt v) (diff (Function.update 1 v 0) (raise v z)) +
      diff (unitAt v) (raise v (diff (Function.update 1 v 0) z)) = 0
    rw [axis_raise,add_comm]
    exact he
  have hh := congrArg (raise v) hzero
  change raise v (diff (unitAt v)
    (diff (Function.update 1 v 0) (raise v z)+raise v (diff (Function.update 1 v 0) z))) = _ at hh
  rwa [raise_axis,map_add,upper_off,upper_raise,upper_raise,map_zero] at hh

lemma raise_homotopy (v : V) (z : Cube V K) : diff 1 (raise v z) + raise v (diff 1 z) = z := by
  rw [diff_one_split v (raise v z),diff_one_split v z,map_add,axis_raise,raise_axis]
  have he := off_raise v z
  calc
    _ = (diff (Function.update 1 v 0) (raise v z) + raise v (diff (Function.update 1 v 0) z)) +
      (lower v z + upper v z) := by abel
    _ = z := by rw [he,zero_add,lower_upper]

lemma support_of_surplus (q : ℕ) (a : V →₀ ℕ) (j : V) (hj : q < a j) (S : Finset V) :
    (a-wedge q (S.erase j)).support = (a-wedge q S).support := by
  ext v
  by_cases hv : v=j
  · subst v
    by_cases hh : j ∈ S <;> simp [Finsupp.mem_support_iff,Finsupp.tsub_apply,wedge_apply,hh] <;> omega
  · simp [Finsupp.mem_support_iff,Finsupp.tsub_apply,wedge_apply,hv]

lemma allowed_surplus (D : Faces V) (q : ℕ) (a : V →₀ ℕ) (j : V) (hj : q < a j)
    (S : Finset V) : Allowed D q a (S.erase j) ↔ Allowed D q a S := by
  have hb : wedge q (S.erase j) ≤ a ↔ wedge q S ≤ a := by
    simp only [budget_iff]
    refine ⟨fun h v hv => ?_, fun h v hv => h v (Finset.mem_of_mem_erase hv)⟩
    by_cases he : v=j
    · exact he ▸ hj.le
    · exact h v (Finset.mem_erase.mpr ⟨he,hv⟩)
  simp only [Allowed,Good,hb,support_of_surplus q a j hj S]

lemma select_raise (D : Faces V) (q : ℕ) (a : V →₀ ℕ) (j : V) (hj : q < a j)
    (z : Cube V K) : select D q a (raise j z) = raise j (select D q a z) := by
  ext S
  by_cases hv : j ∈ S <;> by_cases ha : Allowed D q a S <;>
    simp [select,raise,hv,ha,allowed_surplus D q a j hj]

theorem exact_surplus (D : Faces V) (q : ℕ) (a : V →₀ ℕ) (j : V) (hj : q < a j) (i : ℤ) :
    (fineGrading D q a K).ExactAt i := by
  rintro z ⟨hz,hp⟩ hdz
  have hh : select D q a (diff 1 z) = 0 := by
    change select D q a (diff 1 (select D q a z)) = 0 at hdz
    rwa [hz] at hdz
  have hr : select D q a (raise j z) = raise j z := by rw [select_raise D q a j hj,hz]
  refine ⟨raise j z,⟨hr,raise_pure j hp⟩,?_⟩
  change select D q a (diff 1 (select D q a (raise j z))) = z
  rw [hr]
  have he := congrArg (select D q a (K := K)) (raise_homotopy j z)
  rwa [map_add,select_raise D q a j hj,hh,map_zero,add_zero,hz] at he

end LaClairFine

namespace LaClairStrandExact

variable {A : Type*} [AddCommGroup A]

def shift (D : Grading A) (k : ℤ) : Grading A where
  level i := D.level (i+k)
  delta := D.delta
  degree := by
    intro i x hx
    convert D.degree hx using 2 <;> omega
  square := D.square

lemma exact_shift (D : Grading A) (i k : ℤ) : (shift D k).ExactAt i ↔ D.ExactAt (i+k) := by
  simp only [Grading.ExactAt,Grading.Fills,shift]
  rw [show i+1+k=i+k+1 by omega]

end LaClairStrandExact

namespace LaClairFine

open LaClairPower LaClairKoszul LaClairFaces LaClairFaceRing LaClairStrandExact
open scoped BigOperators Classical
variable {V K : Type*} [Fintype V] [LinearOrder V] [Field K]

noncomputable def twist (X S : Finset V) : K := ∏ v ∈ S, sign X v

lemma twist_square (X S : Finset V) : twist (K := K) X S * twist X S = 1 := by
  simp [twist,← Finset.prod_mul_distrib,sign_square]

lemma sign_union (S T : Finset V) (h : Disjoint S T) (v : V) :
    sign (R := K) (S∪T) v = sign S v * sign T v := by
  rw [sign,Finset.filter_union,Finset.card_union_of_disjoint
    (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),pow_add]
  rfl

noncomputable def up (X : Finset V) (z : Cube V K) (S : Finset V) : K :=
  if X ⊆ S then twist X (S \ X) * z (S \ X) else 0

noncomputable def down (X : Finset V) (z : Cube V K) (S : Finset V) : K :=
  if Disjoint S X then twist X S * z (S∪X) else 0

lemma up_down (X : Finset V) {z : Cube V K} (hz : ∀ S, ¬ X ⊆ S → z S = 0) :
    up X (down X z) = z := by
  ext S
  by_cases hs : X ⊆ S
  · simp [up,down,hs,Finset.sdiff_union_of_subset hs,Finset.sdiff_disjoint,← mul_assoc,twist_square]
  · simp [up,hs,hz S hs]

lemma down_up (X : Finset V) {z : Cube V K} (hz : ∀ S, ¬ Disjoint S X → z S = 0) :
    down X (up X z) = z := by
  ext S
  by_cases hs : Disjoint S X
  · simp [up,down,hs,Finset.subset_union_right,Finset.union_sdiff_cancel_right hs,
      ← mul_assoc,twist_square]
  · simp [down,hs,hz S hs]

structure Transport (D P : Faces V) (q : ℕ) (a : V →₀ ℕ) (X : Finset V) : Prop where
  subset : ∀ S, P.allow S → X ⊆ S
  support : ∀ S, Allowed D q a S ↔ Disjoint S X ∧ P.allow (S∪X)

variable {D P : Faces V} {q : ℕ} {a : V →₀ ℕ} {X : Finset V}

lemma zero_disjoint (h : Transport D P q a X) {z : Cube V K} (hz : select D q a z = z) :
    ∀ S, ¬ Disjoint S X → z S = 0 := by
  intro S hn
  have hh := (congrFun hz S).symm
  simpa [select,h.support,hn] using hh

lemma zero_subset (h : Transport D P q a X) {z : Cube V K} (hz : Supported P z) :
    ∀ S, ¬ X ⊆ S → z S = 0 :=
  fun S hn => hz S (fun hp => hn (h.subset S hp))

lemma up_select (h : Transport D P q a X) (z : Cube V K) :
    up X (select D q a z) = mask P (up X z) := by
  ext S
  by_cases hs : X ⊆ S
  · by_cases hp : P.allow S <;>
      simp [up,select,mask,h.support,hs,Finset.sdiff_disjoint,Finset.sdiff_union_of_subset hs,hp]
  · have hn : ¬ P.allow S := fun hp => hs (h.subset S hp)
    simp [up,mask,hs,hn]

lemma down_mask (h : Transport D P q a X) (z : Cube V K) :
    down X (mask P z) = select D q a (down X z) := by
  ext S
  by_cases hs : Disjoint S X <;> by_cases hp : P.allow (S∪X) <;>
    simp [down,select,mask,h.support,hs,hp]

lemma up_level (h : Transport D P q a X) {i : ℤ} {z : Cube V K}
    (hz : z ∈ (fineGrading D q a K).level i) :
    up X z ∈ (shift (cochains P K) X.card).level i := by
  obtain ⟨hs,hp⟩ := hz
  constructor
  · apply support_of_fixed
    rw [← up_select h,hs]
  · intro S hn
    by_cases ht : X ⊆ S
    · have hh := Finset.card_sdiff_add_card_eq_card ht
      have hi : ((S \ X).card : ℤ) ≠ i := by omega
      simp [up,ht,hp _ hi]
    · simp [up,ht]

lemma down_level (h : Transport D P q a X) {i : ℤ} {z : Cube V K}
    (hz : z ∈ (shift (cochains P K) X.card).level i) :
    down X z ∈ (fineGrading D q a K).level i := by
  obtain ⟨hs,hp⟩ := hz
  constructor
  · rw [← down_mask h,mask_fixed hs]
  · intro S hn
    by_cases ht : Disjoint S X
    · have hh := Finset.card_union_of_disjoint ht
      have hi : ((S∪X).card : ℤ) ≠ i+X.card := by omega
      simp [down,ht,hp _ hi]
    · simp [down,ht]

lemma up_diff_at (X T : Finset V) (hT : X ⊆ T) (z : Cube V K)
    (hz : ∀ S, ¬ Disjoint S X → z S = 0) :
    diff 1 (up X z) T = up X (diff 1 z) T := by
  change boundary 1 (up X z) T = _
  rw [up,if_pos hT]
  change _ = twist X (T\X) * boundary 1 z (T\X)
  rw [boundary_univ,boundary_univ,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ T
  · by_cases hx : j ∈ X
    · have hdis : ¬ Disjoint (insert j (T\X)) X := fun hh =>
        Finset.disjoint_left.mp hh (Finset.mem_insert_self _ _) hx
      simp [hj,hx,hz _ hdis]
    · simp [hj,hx]
  · have hnx : j ∉ X := fun hx => hj (hT hx)
    have hs : X ⊆ insert j T := hT.trans (Finset.subset_insert _ _)
    have he : (insert j T) \ X = insert j (T\X) := by
      ext t
      by_cases ht : t = j <;> simp [ht,hnx]
    have hj' : j ∉ T\X := fun hh => hj (Finset.mem_sdiff.mp hh).1
    have hsign : sign (R := K) T j = sign (T\X) j * sign X j := by
      simpa only [Finset.sdiff_union_of_subset hT] using sign_union (K := K) (T\X) X Finset.sdiff_disjoint j
    simp only [hj,hj',if_false,Pi.one_apply,mul_one,up,hs,if_true,he,hsign,twist,Finset.prod_insert hj']
    have hh := sign_square (R := K) X j
    linear_combination (sign (T\X) j * (∏ v ∈ T\X, sign X v) * z (insert j (T\X))) * hh

lemma up_comm (h : Transport D P q a X) {i : ℤ} {z : Cube V K}
    (hz : z ∈ (fineGrading D q a K).level i) :
    (shift (cochains P K) X.card).delta (up X z) = up X ((fineGrading D q a K).delta z) := by
  change mask P (diff 1 (up X z)) = up X (select D q a (diff 1 (select D q a z)))
  rw [hz.1,up_select h]
  ext S
  by_cases hp : P.allow S
  · rw [mask_on _ _ hp,mask_on _ _ hp]
    exact up_diff_at X S (h.subset S hp) z (zero_disjoint h hz.1)
  · rw [mask_off _ _ hp,mask_off _ _ hp]

theorem transported_exact (h : Transport D P q a X) (i : ℤ) :
    (fineGrading D q a K).ExactAt i ↔ (cochains P K).ExactAt (i+X.card) := by
  rw [← exact_shift]
  apply exact_of_graded_equiv (up X) (down X) (up_level h) (down_level h)
  · exact fun hz => down_up X (zero_disjoint h hz.1)
  · exact fun hz => up_down X (zero_subset h hz.1)
  · exact up_comm h
  · ext S
    by_cases hh : X ⊆ S <;> simp [up,hh]
  · ext S
    by_cases hh : Disjoint S X <;> simp [down,hh]

end LaClairFine

namespace LaClairPower

variable {V R : Type*} [Fintype V] [LinearOrder V] [CommRing R]

def RegularityBound (P : Pieces R) (x : V → R) (r : ℤ) : Prop :=
  ∀ d i : ℤ, r+i < d → ExactIn P 1 x d i

end LaClairPower

namespace LaClairFine

open LaClairPower LaClairFaces LaClairFaceRing LaClairStrandExact
open scoped BigOperators Classical
variable {V K : Type*} [Fintype V] [LinearOrder V] [Field K]

lemma ordinary_budget (U S : Finset V) : wedge 1 S ≤ wedge 1 U ↔ S ⊆ U := by
  simp only [budget_iff]
  constructor
  · intro h v hv
    by_contra hn
    simpa [wedge_apply,hn] using h v hv
  · intro h v hv
    simp [wedge_apply,h hv]

lemma ordinary_support (U S : Finset V) :
    (wedge 1 U - wedge 1 S).support = U \ S := by
  ext v
  by_cases hu : v ∈ U <;> by_cases hs : v ∈ S <;>
    simp [Finsupp.mem_support_iff,Finsupp.tsub_apply,wedge_apply,hu,hs]

lemma subset_iff_disjoint_compl (U S : Finset V) : S ⊆ U ↔ Disjoint S Uᶜ := by
  rw [Finset.disjoint_left]
  simp
  rfl

lemma ordinary_transport (D : Faces V) (U : Finset V) :
    Transport D (avoid D Uᶜ) 1 (wedge 1 U) Uᶜ where
  subset _ h := h.1
  support S := by
    have hh : (U\S)ᶜ = S∪Uᶜ := by ext v; simp [or_comm,imp_iff_not_or]
    change (_ ∧ _) ↔ Disjoint S Uᶜ ∧ (Uᶜ ⊆ S∪Uᶜ ∧ D.allow (S∪Uᶜ))
    simp only [ordinary_budget,Good,faceOf,ordinary_support,hh,Finset.subset_union_right,
      true_and,subset_iff_disjoint_compl U S]

lemma eq_wedge_of_small (a : V →₀ ℕ) (h : ∀ v, a v ≤ 1) : a = wedge 1 a.support := by
  ext v
  by_cases hv : a v = 0
  · simp [wedge_apply,Finsupp.mem_support_iff,hv]
  · have he : a v=1 := by have := h v; omega
    simp [wedge_apply,Finsupp.mem_support_iff,he]

theorem hochster_bound (D : Faces V) (r : ℤ) :
    RegularityBound (quotientPieces V K (ideal D K)) (LaClairFaceRing.vars D) r ↔
      Leray D K r := by
  constructor
  · intro h X t ht
    let U := Xᶜ
    let i : ℤ := (U.card : ℤ)-t-1
    have he := h (U.card : ℤ) i (by dsimp [i]; omega)
    have hf := (exact_iff_fine (K := K) D 1 U.card i).mp (by simpa [Pi.one_def] using he)
    have hw := hf (wedge 1 U) (by simp [wedge_degree])
    have hh := (transported_exact (ordinary_transport D U) i).mp hw
    have hc := Finset.card_add_card_compl U
    have hx : Uᶜ = X := compl_compl X
    rw [hx] at hh hc
    convert hh using 1 <;> dsimp [i] <;> omega
  · intro h d i hd
    have he : ExactIn (quotientPieces V K (ideal D K)) (fun _ => ((1 : ℕ) : ℤ))
        (fun v => LaClairFaceRing.vars D v ^ (1 : ℕ)) d i := by
      apply (exact_iff_fine D 1 d i).mpr
      intro a ha
      by_cases hv : ∃ v, 1 < a v
      · obtain ⟨v,hh⟩ := hv
        exact exact_surplus D 1 a v hh i
      · have hs := eq_wedge_of_small a (fun v => le_of_not_gt (fun hh => hv ⟨v,hh⟩))
        let U := a.support
        change a = wedge 1 U at hs
        rw [hs]
        apply (transported_exact (ordinary_transport D U) i).mpr
        have hu : (U.card : ℤ) = d := by simpa [hs,wedge_degree] using ha
        have hc := Finset.card_add_card_compl U
        convert h Uᶜ (d-i-1) (by omega) using 1 <;> omega
    simpa [Pi.one_def] using he

noncomputable def linkExponent (q : ℕ) (F : Finset V) : V →₀ ℕ :=
  wedge q Finset.univ - wedge 1 F

lemma linkExponent_apply (q : ℕ) (F : Finset V) (v : V) :
    linkExponent q F v = if v ∈ F then q-1 else q := by
  by_cases hv : v ∈ F <;> simp [linkExponent,Finsupp.tsub_apply,wedge_apply,hv]

lemma linkExponent_degree (q : ℕ) (hq : 1 ≤ q) (F : Finset V) :
    (linkExponent q F).degree + F.card = Fintype.card V * q := by
  have hh : wedge 1 F ≤ wedge q Finset.univ := by
    intro v
    by_cases hv : v ∈ F <;> simp [wedge_apply,hv,hq]
  have he := congrArg Finsupp.degree (tsub_add_cancel_of_le hh)
  simpa [linkExponent,map_add,wedge_degree] using he

lemma link_budget (q : ℕ) (hq : 2 ≤ q) (F S : Finset V) :
    wedge q S ≤ linkExponent q F ↔ Disjoint S F := by
  rw [budget_iff,Finset.disjoint_left]
  constructor
  · intro h v hv hF
    have hh := h v hv
    rw [linkExponent_apply,if_pos hF] at hh
    omega
  · intro h v hv
    simp [linkExponent_apply,h hv]

lemma link_support (q : ℕ) (hq : 2 ≤ q) (F S : Finset V) (hs : Disjoint S F) :
    (linkExponent q F - wedge q S).support = Sᶜ := by
  ext v
  by_cases hv : v ∈ S
  · simp [Finsupp.mem_support_iff,Finsupp.tsub_apply,linkExponent_apply,wedge_apply,hv,
      Finset.disjoint_left.mp hs hv]
  · by_cases hf : v ∈ F <;>
      simp [Finsupp.mem_support_iff,Finsupp.tsub_apply,linkExponent_apply,wedge_apply,hv,hf] <;> omega

lemma link_transport (D : Faces V) (q : ℕ) (hq : 2 ≤ q) (F : Finset V) :
    Transport D (linkSet D F) q (linkExponent q F) F where
  subset _ h := h.1
  support S := by
    by_cases hs : Disjoint S F
    · simp [Allowed,link_budget q hq,hs,Good,faceOf,link_support q hq F S hs,
        linkSet,Finset.subset_union_right,Finset.union_sdiff_cancel_right hs]
    · simp [Allowed,link_budget q hq,hs]

theorem high_link_class (D : Faces V) (q : ℕ) (hq : 2 ≤ q) (F : Finset V) (j : ℤ)
    (hn : ¬ (cochains (linkSet D F) K).ExactAt j) :
    ¬ ExactIn (quotientPieces V K (ideal D K)) (fun _ => (q : ℤ))
      (fun v => LaClairFaceRing.vars D v ^ q)
      ((Fintype.card V : ℤ)*q-F.card) (j-F.card) := by
  intro he
  have hd := linkExponent_degree q (by omega) F
  have ha : ((linkExponent q F).degree : ℤ) = (Fintype.card V : ℤ)*q-F.card := by
    have hh := congrArg (fun k : ℕ => (k : ℤ)) hd
    push_cast at hh
    omega
  have hf := (exact_iff_fine D q _ _).mp he (linkExponent q F) ha
  apply hn
  simpa using (transported_exact (link_transport D q hq F) _).mp hf

end LaClairFine

/- Squarefree weighted degenerations. -/

namespace LaClairPowerLift

open LaClairPower LaClairFaces LaClairFaceRing LaClairFine MvPolynomial
open scoped BigOperators Classical
variable {V K U : Type*} [Fintype V] [LinearOrder V] [Field K] [CommRing U]

noncomputable def term (x : V → U) (a : V →₀ ℕ) : U := ∏ v, x v ^ a v

lemma term_add (x : V → U) (a b : V →₀ ℕ) : term x (a+b) = term x a * term x b := by
  simp [term,pow_add,Finset.prod_mul_distrib]

lemma term_power (x : V → U) (a : V →₀ ℕ) (m : ℕ) :
    term (fun v => x v ^ m) a = term x a ^ m := by
  simp only [term,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro v _
  rw [← pow_mul,← pow_mul,Nat.mul_comm]

lemma term_smul (x : V → U) (a : V →₀ ℕ) (m : ℕ) :
    term x (m • a) = term (fun v => x v ^ m) a := by
  simp only [term,Finsupp.smul_apply,smul_eq_mul,pow_mul]

lemma eval_term (c : K →+* U) (x : V → U) (a : V →₀ ℕ) (b : K) :
    eval₂Hom c x (monomial a b) = c b * term x a := by
  rw [eval₂Hom_monomial,Finsupp.prod_fintype a _ (fun _ => pow_zero _)]
  rfl

lemma face_mono (D : Faces V) (a : V →₀ ℕ) (b : K) :
    mk D (monomial a b) = mk D (C b) * term (LaClairFaceRing.vars D) a := by
  rw [monomial_eq,Finsupp.prod_fintype a _ (fun _ => pow_zero _),map_mul,map_prod]
  simp [term,LaClairFaceRing.vars,map_pow]

lemma term_degree (P : Pieces U) (x : V → U) (hx : ∀ v, x v ∈ P.part 1) (a : V →₀ ℕ) :
    term x a ∈ P.part (a.degree : ℤ) := by
  have hs (S : Finset V) : ∏ v ∈ S,x v ^ a v ∈ P.part (∑ v ∈ S,(a v : ℤ)) := by
    induction S using Finset.induction_on with
    | empty => simpa using P.one_mem
    | insert v S hv ih =>
      rw [Finset.prod_insert hv,Finset.sum_insert hv]
      exact P.mul_mem (pow_mem_one P _ (hx v) _) ih
  have he : a.degree = ∑ v, a v := Finsupp.degree_eq_sum _
  simpa [term,he] using hs Finset.univ

structure Frame (D : Faces V) (K U : Type*) [Field K] [CommRing U] where
  pieces : Pieces U
  scalar : K →+* U
  point : V → U
  reduce : U →+* RingOf D K
  scalar_degree : ∀ b, scalar b ∈ pieces.part 0
  point_degree : ∀ v, point v ∈ pieces.part 1
  reduce_scalar : ∀ b, reduce (scalar b) = mk D (C b)
  reduce_point : ∀ v, reduce (point v) = LaClairFaceRing.vars D v

variable {D : Faces V}

lemma Frame.reduce_term (A : Frame D K U) (a : V →₀ ℕ) :
    A.reduce (term A.point a) = term (LaClairFaceRing.vars D) a := by
  simp [term,map_prod,map_pow,A.reduce_point]

lemma Frame.reduce_eval (A : Frame D K U) (p : MvPolynomial V K) :
    A.reduce (eval₂Hom A.scalar A.point p) = LaClairFaceRing.mk D p := by
  have he : A.reduce.comp (eval₂Hom A.scalar A.point) = LaClairFaceRing.mk D := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simp [A.reduce_scalar]
    · intro v
      simp [A.reduce_point,LaClairFaceRing.vars]
  exact DFunLike.congr_fun he p

lemma Frame.eval_degree (A : Frame D K U) (p : MvPolynomial V K) {d : ℕ}
    (hp : p.IsHomogeneous d) : eval₂Hom A.scalar A.point p ∈ A.pieces.part d := by
  rw [p.as_sum,map_sum]
  apply AddSubgroup.sum_mem
  intro e he
  rw [eval_term]
  have hh : e.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp he)
  simpa only [zero_add,hh] using
    A.pieces.mul_mem (A.scalar_degree (p.coeff e)) (term_degree _ _ A.point_degree e)

lemma Frame.lift_part (A : Frame D K U) (i : ℤ) {y : RingOf D K}
    (hy : y ∈ (quotientPieces V K (ideal D K)).part i) :
    ∃ x ∈ A.pieces.part i, A.reduce x = y := by
  obtain ⟨p,hp,he⟩ := hy
  refine ⟨eval₂Hom A.scalar A.point p,?_,(A.reduce_eval p).trans he⟩
  cases i with
  | ofNat d => exact A.eval_degree p hp
  | negSucc d =>
    have hz : p=0 := hp
    simp [hz]

lemma Frame.lift_chain (A : Frame D K U) (w : V → ℤ) (d i : ℤ) (y : Cube V (RingOf D K))
    (hy : Chain (quotientPieces V K (ideal D K)) w d i y) :
    ∃ z : Cube V U, Chain A.pieces w d i z ∧ (fun S => A.reduce (z S))=y := by
  have h (S : Finset V) : ∃ b ∈ A.pieces.part (d-∑ v ∈ S,w v),
      ((S.card : ℤ) ≠ i → b=0) ∧ A.reduce b = y S := by
    by_cases hs : (S.card : ℤ) = i
    · obtain ⟨b,hb,he⟩ := A.lift_part _ (hy S).1
      exact ⟨b,hb,fun h => (h hs).elim,he⟩
    · exact ⟨0,(A.pieces.part _).zero_mem,fun _ => rfl,by rw [map_zero,(hy S).2 hs]⟩
  choose z hz hc he using h
  exact ⟨z,fun S => ⟨hz S,hc S⟩,funext he⟩

def NilRelations (A : Frame D K U) (m : ℕ) : Prop :=
  ∀ a : V →₀ ℕ, ¬ Good D a → term A.point a ^ m = 0

lemma nil_of_parameter (A : Frame D K U) (m : ℕ) (t : U) (ht : t^m=0)
    (hker : ∀ b : U, A.reduce b = 0 → ∃ u, b = t*u) : NilRelations A m := by
  intro a ha
  have hzero : A.reduce (term A.point a) = 0 := by
    have he := face_mono (K := K) D a 1
    simp only [C_1,(LaClairFaceRing.mk D).map_one,one_mul] at he
    rw [A.reduce_term,← he,mono_off D ha]
  obtain ⟨b,hb⟩ := hker _ hzero
  rw [hb,mul_pow,ht,zero_mul]

noncomputable def powerLift (A : Frame D K U) (m : ℕ) (hn : NilRelations A m) :
    RingOf D K →+* U :=
  Ideal.Quotient.lift _ (eval₂Hom A.scalar (fun v => A.point v ^ m)) (by
    have hle : ideal D K ≤ RingHom.ker (eval₂Hom A.scalar (fun v => A.point v ^ m)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨a,ha,rfl⟩
      change eval₂Hom A.scalar (fun v => A.point v ^ m) (monomial a 1) = 0
      rw [eval_term,map_one,one_mul,term_power]
      exact hn a ha
    exact fun p hp => hle hp)

lemma powerLift_mono (A : Frame D K U) (m : ℕ) (hn : NilRelations A m) (e : V →₀ ℕ)
    (b : K) : powerLift A m hn (mk D (monomial e b)) =
      A.scalar b * term A.point (m • e) := by
  change eval₂Hom _ _ (monomial e b) = _
  rw [eval_term,term_smul]

lemma powerLift_var (A : Frame D K U) (m : ℕ) (hn : NilRelations A m) (v : V) :
    powerLift A m hn (LaClairFaceRing.vars D v) = A.point v ^ m :=
  MvPolynomial.eval₂Hom_X' _ _ v

end LaClairPowerLift

namespace LaClairPowerLift

open LaClairPower LaClairFaces LaClairFaceRing LaClairFine LaClairStrandExact MvPolynomial
open scoped BigOperators Classical
variable {V K U : Type*} [Fintype V] [LinearOrder V] [Field K] [CommRing U]

noncomputable def exponent (q : ℕ) (e : V →₀ ℕ) := wedge q Finset.univ - e

lemma exponent_apply (q : ℕ) (e : V →₀ ℕ) (v : V) : exponent q e v = q-e v := by
  simp [exponent,wedge_apply,Finsupp.tsub_apply]

lemma box_budget (q : ℕ) (e : V →₀ ℕ) (he : ∀ v, e v < q) (S : Finset V) :
    wedge q S ≤ exponent q e ↔ ∀ v ∈ S, e v=0 := by
  rw [budget_iff]
  constructor
  · intro h v hv
    have hh := h v hv
    rw [exponent_apply] at hh
    have := he v
    omega
  · intro h v hv
    simp [exponent_apply,h v hv]

lemma box_support (q : ℕ) (e : V →₀ ℕ) (he : ∀ v, e v < q) (S : Finset V) :
    (exponent q e-wedge q S).support = Sᶜ := by
  ext v
  have hh := he v
  by_cases hv : v ∈ S <;>
    simp [Finsupp.mem_support_iff,Finsupp.tsub_apply,exponent_apply,wedge_apply,hv] <;> omega

lemma box_allowed (D : Faces V) (q : ℕ) (e : V →₀ ℕ) (he : ∀ v, e v < q) (S : Finset V) :
    Allowed D q (exponent q e) S ↔ (∀ v ∈ S,e v=0) ∧ D.allow S := by
  simp [Allowed,box_budget q e he,Good,faceOf,box_support q e he]

lemma box_select (D : Faces V) (q p : ℕ) (e : V →₀ ℕ)
    (hq : ∀ v, e v < q) (hp : ∀ v, e v < p) :
    select (K := K) D q (exponent q e) = select D p (exponent p e) := by
  apply LinearMap.ext
  intro z
  funext S
  simp [select,box_allowed D q e hq,box_allowed D p e hp]

lemma small_scaled (k q : ℕ) (e : V →₀ ℕ) (he : ∀ v, e v < q) :
    ∀ v, e v < (k+1)*q := by
  intro v
  have hh := he v
  rw [Nat.succ_mul]
  omega

lemma residue_scale (k q : ℕ) (e : V →₀ ℕ) (he : ∀ v, e v < q) (S : Finset V)
    (hS : ∀ v ∈ S, e v=0) :
    k • e + (k+1) • (exponent q e-wedge q S) = exponent ((k+1)*q) e-wedge ((k+1)*q) S := by
  ext v
  simp only [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.tsub_apply,smul_eq_mul,exponent_apply]
  by_cases hv : v ∈ S
  · simp [wedge_apply,hv,hS v hv]
  · have eqn := congrArg (fun t : ℕ => (k+1)*t) (Nat.sub_add_cancel (he v).le)
    have hn := he v
    have hn' := small_scaled k q e he v
    simp only [wedge_apply,hv,if_false,Nat.sub_zero]
    rw [Nat.mul_add,Nat.succ_mul k (e v)] at eqn
    omega

variable {D : Faces V}

noncomputable def liftMonomials (A : Frame D K U) (q : ℕ) (a : V →₀ ℕ) (z : Cube V K)
    (S : Finset V) : U :=
  if wedge q S ≤ a then A.scalar (z S) * term A.point (a-wedge q S) else 0

lemma reduce_monomials (A : Frame D K U) (q : ℕ) (a : V →₀ ℕ) (z : Cube V K) :
    (fun S => A.reduce (liftMonomials A q a z S)) = write D q a z := by
  funext S
  by_cases hh : wedge q S ≤ a <;>
    simp [liftMonomials,write,hh,map_mul,A.reduce_scalar,A.reduce_term,face_mono]

lemma liftMonomials_chain (A : Frame D K U) (q : ℕ) (a : V →₀ ℕ)
    {i : ℤ} {z : Cube V K} (hz : Pure i z) :
    Chain A.pieces (fun _ => (q : ℤ)) a.degree i (liftMonomials A q a z) := by
  intro S
  by_cases hs : wedge q S ≤ a
  · simp only [liftMonomials,hs,if_true]
    rw [← residue_degree hs]
    refine ⟨?_,fun h => by simp [hz S h]⟩
    simpa using A.pieces.mul_mem (A.scalar_degree (z S))
      (term_degree _ _ A.point_degree (a-wedge q S))
  · simp [liftMonomials,hs]

lemma lift_box (A : Frame D K U) (k q : ℕ) (e : V →₀ ℕ) (he : ∀ v, e v < q)
    (hn : NilRelations A (k+1)) (z : Cube V K) :
    liftMonomials A ((k+1)*q) (exponent ((k+1)*q) e) z =
      term A.point (k • e) •
        (fun S => powerLift A (k+1) hn (write D q (exponent q e) z S)) := by
  funext S
  by_cases hs : ∀ v ∈ S, e v=0
  · have hq := (box_budget q e he S).mpr hs
    have hm := (box_budget ((k+1)*q) e (small_scaled k q e he) S).mpr hs
    simp only [liftMonomials,write,hq,hm,if_true,Pi.smul_apply,smul_eq_mul,
      AddMonoidHom.coe_mk,ZeroHom.coe_mk,powerLift_mono]
    rw [← residue_scale k q e he S hs,term_add]
    ring
  · have hq := mt (box_budget q e he S).mp hs
    have hm := mt (box_budget ((k+1)*q) e (small_scaled k q e he) S).mp hs
    simp [liftMonomials,write,hq,hm]

theorem box_cycle (A : Frame D K U) (k q : ℕ) (e : V →₀ ℕ) (he : ∀ v, e v < q)
    (hn : NilRelations A (k+1)) (z : Cube V K)
    (hc : fineDiff D ((k+1)*q) (exponent ((k+1)*q) e) z = 0) :
    diff (fun v => A.point v ^ ((k+1)*q))
      (liftMonomials A ((k+1)*q) (exponent ((k+1)*q) e) z) = 0 := by
  have hsel := box_select (K := K) D q ((k+1)*q) e he (small_scaled k q e he)
  have hl : fineDiff D q (exponent q e) z = 0 := by simpa only [fineDiff,hsel] using hc
  have hh : diff (fun v => LaClairFaceRing.vars D v ^ q) (write D q (exponent q e) z) = 0 := by
    rw [write_diff,hl,map_zero]
  have hmap := map_diff (powerLift A (k+1) hn) (fun v => LaClairFaceRing.vars D v ^ q)
    (write D q (exponent q e) z)
  rw [hh] at hmap
  simp only [Pi.zero_apply,map_zero,map_pow,powerLift_var,← pow_mul] at hmap
  rw [lift_box A k q e he hn,map_smul,← hmap]
  exact smul_zero _

lemma box_degrees (a : V →₀ ℕ) (k q : ℕ) (s : ℕ) (hs : s < q)
    (ha : a.degree+s=Fintype.card V*((k+1)*q)) (hc : ∀ v, a v ≤ (k+1)*q) :
    ∃ e : V →₀ ℕ, (∀ v, e v < q) ∧ exponent ((k+1)*q) e = a := by
  let top := wedge ((k+1)*q) (Finset.univ : Finset V)
  have hle : a ≤ top := by intro v; simpa [top,wedge_apply] using hc v
  let e := top-a
  have hsum : e+a=top := tsub_add_cancel_of_le hle
  have he : e.degree=s := by
    have hh := congrArg Finsupp.degree hsum
    simp only [map_add,top,wedge_degree,Finset.card_univ] at hh
    omega
  refine ⟨e, fun v => (Finsupp.le_degree v e).trans_lt (he ▸ hs), ?_⟩
  change top-e=a
  rw [← hsum,add_tsub_cancel_left]

end LaClairPowerLift

namespace LaClairPowerLift

open LaClairPower LaClairFaces LaClairFaceRing LaClairFine LaClairStrandExact
open scoped BigOperators Classical
variable {V K U : Type*} [Fintype V] [LinearOrder V] [Field K] [CommRing U] {D : Faces V}

lemma reduce_diff (A : Frame D K U) (q : ℕ) (z : Cube V U) :
    (fun S => A.reduce (diff (fun v => A.point v ^ q) z S)) =
      diff (fun v => LaClairFaceRing.vars D v ^ q) (fun S => A.reduce (z S)) := by
  simpa only [map_pow,A.reduce_point] using map_diff A.reduce (fun v => A.point v ^ q) z

theorem lift_fine_cycle (A : Frame D K U) (k q s : ℕ) (hs : s < q)
    (hn : NilRelations A (k+1)) (a : V →₀ ℕ) (ha : a.degree+s=Fintype.card V*((k+1)*q))
    (i : ℤ) (z : Cube V K) (hz : z ∈ (fineGrading D ((k+1)*q) a K).level i)
    (hc : fineDiff D ((k+1)*q) a z = 0) :
    ∃ y : Cube V U, Chain A.pieces (fun _ => (((k+1)*q : ℕ) : ℤ)) a.degree i y ∧
      diff (fun v => A.point v ^ ((k+1)*q)) y = 0 ∧
      (fun S => A.reduce (y S)) = write D ((k+1)*q) a z := by
  let Q := (k+1)*q
  by_cases hh : ∃ v, Q < a v
  · obtain ⟨v,hv⟩ := hh
    obtain ⟨b,hb,heb⟩ := exact_surplus (K := K) D Q a v hv i z hz hc
    let t := liftMonomials A Q a b
    have ht := liftMonomials_chain A Q a hb.2
    have hpow (v : V) : A.point v ^ Q ∈ A.pieces.part (Q : ℤ) :=
      pow_mem_one A.pieces _ (A.point_degree v) Q
    refine ⟨diff (fun v => A.point v ^ Q) t, by simpa only [add_sub_cancel_right] using chain_diff hpow ht,
      diff_square _ _,?_⟩
    change (fun S => A.reduce (diff (fun v => A.point v ^ Q) (liftMonomials A Q a b) S)) = _
    rw [reduce_diff,reduce_monomials,write_diff,show fineDiff D Q a b = z from heb]
  · obtain ⟨e,he,rfl⟩ := box_degrees a k q s hs ha
      (fun v => le_of_not_gt (fun hv => hh ⟨v,hv⟩))
    exact ⟨_,liftMonomials_chain A Q _ hz.2,box_cycle A k q e he hn z hc,
      reduce_monomials A Q _ z⟩

lemma sum_chain {P : Pieces U} {w : V → ℤ} {d i : ℤ} {L : Type*}
    (s : Finset L) (z : L → Cube V U) (h : ∀ j, Chain P w d i (z j)) :
    Chain P w d i (∑ j ∈ s,z j) := by
  intro S
  rw [Finset.sum_apply]
  exact ⟨AddSubgroup.sum_mem _ (fun j _ => (h j S).1),
    fun hn => Finset.sum_eq_zero (fun j _ => (h j S).2 hn)⟩

theorem lift_total_cycle (A : Frame D K U) (k q s : ℕ) (hs : s < q)
    (hn : NilRelations A (k+1)) (i : ℤ) (z : Cube V (RingOf D K))
    (hz : Chain (quotientPieces V K (ideal D K)) (fun _ => (((k+1)*q : ℕ) : ℤ))
      ((Fintype.card V : ℤ)*(((k+1)*q : ℕ) : ℤ)-s) i z)
    (hc : diff (fun v => LaClairFaceRing.vars D v ^ ((k+1)*q)) z = 0) :
    ∃ y : Cube V U, Chain A.pieces (fun _ => (((k+1)*q : ℕ) : ℤ))
        ((Fintype.card V : ℤ)*(((k+1)*q : ℕ) : ℤ)-s) i y ∧
      diff (fun v => A.point v ^ ((k+1)*q)) y = 0 ∧ (fun S => A.reduce (y S))=z := by
  let Q := (k+1)*q
  let d : ℤ := (Fintype.card V : ℤ)*Q-s
  have hf (a : V →₀ ℕ) : ∃ y : Cube V U, Chain A.pieces (fun _ => (Q : ℤ)) d i y ∧
      diff (fun v => A.point v ^ Q) y = 0 ∧
        (fun S => A.reduce (y S)) = write D Q a (read D Q a z) := by
    by_cases ha : (a.degree : ℤ) = d
    · have hh : a.degree+s=Fintype.card V*Q := by
        dsimp [d] at ha
        exact_mod_cast (eq_sub_iff_add_eq.mp ha)
      have hcycle : fineDiff D Q a (read D Q a z) = 0 := by
        change (fineGrading D Q a K).delta (read D Q a z) = 0
        rw [← read_cycle_map,hc,map_zero]
      rw [← ha]
      exact lift_fine_cycle A k q s hs hn a hh i _ (read_level hz a) hcycle
    · refine ⟨0,chain_zero _ _ _ _,map_zero _,?_⟩
      rw [read_wrong_degree hz a ha,map_zero]
      funext S
      exact map_zero _
  choose y hy hcy hey using hf
  let s' := degrees D Q z
  refine ⟨∑ a ∈ s',y a,sum_chain s' y hy,?_,?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero (fun a _ => hcy a)
  · have hh (S : Finset V) : A.reduce ((∑ a ∈ s',y a) S) =
        (∑ a ∈ s',write D Q a (read D Q a z)) S := by
      simp only [Finset.sum_apply,map_sum]
      exact Finset.sum_congr rfl (fun a _ => congrFun (hey a) S)
    exact (funext hh).trans (decompose D Q z)

end LaClairPowerLift

namespace LaClairParameter

open LaClairPower LaClairFaces LaClairFaceRing LaClairPowerLift
open scoped BigOperators Classical
variable {V K A : Type*} [Fintype V] [LinearOrder V] [Field K] [CommRing A] {D : Faces V}

structure Parameter (F : Frame D K A) where
  t : A
  regular : Function.Injective (fun z : A => t*z)
  degree_zero : t ∈ F.pieces.part 0
  divide_degree : ∀ {d : ℤ} {a : A}, t*a ∈ F.pieces.part d → a ∈ F.pieces.part d
  special_zero : F.reduce t = 0
  special_ker : ∀ b, F.reduce b = 0 → ∃ a, b = t*a
  special_degree : ∀ {d : ℤ} {b : A}, b ∈ F.pieces.part d →
    F.reduce b ∈ (quotientPieces V K (LaClairFaceRing.ideal D K)).part d

variable {F : Frame D K A}

noncomputable def powerIdeal (t : A) (j : ℕ) : Ideal A := Ideal.span {t^(j+1)}

abbrev Stage (t : A) (j : ℕ) := A ⧸ powerIdeal t j

noncomputable abbrev project (t : A) (j : ℕ) : A →+* Stage t j := Ideal.Quotient.mk _

lemma project_eq_zero (t : A) (j : ℕ) (a : A) : project t j a = 0 ↔ ∃ u, a=t^(j+1)*u :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

lemma project_eq (t : A) (j : ℕ) (a b : A) :
    project t j a = project t j b ↔ ∃ u, a-b=t^(j+1)*u :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

lemma powerIdeal_le (t : A) (j : ℕ) : powerIdeal t (j+1) ≤ powerIdeal t j := by
  apply Ideal.span_le.mpr
  rintro a (rfl : a = _)
  exact Ideal.mem_span_singleton.mpr ⟨t,pow_succ _ _⟩

noncomputable def lowerStage (t : A) (j : ℕ) : Stage t (j+1) →+* Stage t j :=
  Ideal.Quotient.factor (powerIdeal_le t j)

lemma lower_project (t : A) (j : ℕ) (a : A) :
    lowerStage t j (project t (j+1) a) = project t j a := rfl

lemma push_compatible (t : A) (j : ℕ) {a b : A} (h : project t j a = project t j b) :
    project t (j+1) (t*a) = project t (j+1) (t*b) := by
  obtain ⟨u,hu⟩ := (project_eq t j a b).mp h
  apply (project_eq t (j+1) _ _).mpr
  refine ⟨u,?_⟩
  rw [← mul_sub,hu,pow_succ' t (j+1),mul_assoc]

noncomputable def pushValue (t : A) (j : ℕ) (z : Stage t j) : Stage t (j+1) :=
  project t (j+1) (t*(Quotient.out z : A))

lemma pushValue_project (t : A) (j : ℕ) (a : A) :
    pushValue t j (project t j a) = project t (j+1) (t*a) :=
  push_compatible t j (Ideal.Quotient.mk_out _)

noncomputable def pushStage (t : A) (j : ℕ) : Stage t j →+ Stage t (j+1) where
  toFun := pushValue t j
  map_zero' := by simpa using pushValue_project t j 0
  map_add' := by
    intro a b
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
    change pushValue t j (project t j x + project t j y) = _
    rw [← map_add,pushValue_project,pushValue_project,pushValue_project,mul_add,map_add]

lemma push_project (t : A) (j : ℕ) (a : A) :
    pushStage t j (project t j a) = project t (j+1) (t*a) := pushValue_project t j a

lemma push_injective (H : Parameter F) (j : ℕ) : Function.Injective (pushStage H.t j) := by
  intro a b hab
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [push_project,push_project] at hab
  obtain ⟨u,hu⟩ := (project_eq _ _ _ _).mp hab
  apply (project_eq _ _ _ _).mpr
  refine ⟨u,H.regular ?_⟩
  change H.t*(x-y)=H.t*(H.t^(j+1)*u)
  rw [mul_sub,hu,pow_succ' H.t (j+1),mul_assoc]

lemma push_mul (t : A) (j : ℕ) (b : A) (z : Stage t j) :
    pushStage t j (project t j b * z) = project t (j+1) b * pushStage t j z := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  change pushStage t j (project t j b * project t j a) = _
  rw [← map_mul,push_project,push_project,← map_mul,mul_left_comm]

lemma push_lower (t : A) (j : ℕ) (z : Stage t (j+1)) :
    pushStage t j (lowerStage t j z) = project t (j+1) t * z := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [lower_project,push_project,map_mul]

noncomputable def special (H : Parameter F) (j : ℕ) : Stage H.t j →+* RingOf D K :=
  Ideal.Quotient.lift _ F.reduce (by
    intro b hb
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hb
    rw [hu,map_mul,map_pow,H.special_zero,zero_pow (Nat.succ_ne_zero _),zero_mul])

lemma special_project (H : Parameter F) (j : ℕ) (a : A) :
    special H j (project H.t j a) = F.reduce a := rfl

noncomputable def frame (H : Parameter F) (j : ℕ) : Frame D K (Stage H.t j) where
  pieces := imagePieces F.pieces (project H.t j)
  scalar := (project H.t j).comp F.scalar
  point v := project H.t j (F.point v)
  reduce := special H j
  scalar_degree b := ⟨_,F.scalar_degree b,rfl⟩
  point_degree v := ⟨_,F.point_degree v,rfl⟩
  reduce_scalar b := F.reduce_scalar b
  reduce_point v := F.reduce_point v

lemma special_degree (H : Parameter F) (j : ℕ) {d : ℤ} {b : Stage H.t j}
    (hb : b ∈ (frame H j).pieces.part d) :
    special H j b ∈ (quotientPieces V K (LaClairFaceRing.ideal D K)).part d := by
  obtain ⟨x,hx,rfl⟩ := hb
  exact H.special_degree hx

lemma stage_nil (H : Parameter F) (j m : ℕ) (hj : j+1 ≤ m) : NilRelations (frame H j) m := by
  apply nil_of_parameter _ _ (project H.t j H.t)
  · rw [← map_pow,project_eq_zero]
    exact ⟨H.t^(m-(j+1)),by rw [← pow_add,Nat.add_sub_of_le hj]⟩
  · intro b hb
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨a,ha⟩ := H.special_ker x hb
    exact ⟨project H.t j a,by change project H.t j x = _; rw [ha,map_mul]⟩

lemma special_base_injective (H : Parameter F) : Function.Injective (special H 0) := by
  intro a b hab
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
  have hh : F.reduce (x-y) = 0 := by rw [map_sub,sub_eq_zero]; exact hab
  obtain ⟨s,hs⟩ := H.special_ker _ hh
  exact (project_eq _ _ _ _).mpr ⟨s,by simpa using hs⟩

lemma special_push (H : Parameter F) (j : ℕ) (z : Stage H.t j) :
    special H (j+1) (pushStage H.t j z) = 0 := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [push_project,special_project,map_mul,H.special_zero,zero_mul]

lemma push_degree (H : Parameter F) (j : ℕ) {d : ℤ} {z : Stage H.t j}
    (hz : z ∈ (frame H j).pieces.part d) :
    pushStage H.t j z ∈ (frame H (j+1)).pieces.part d := by
  obtain ⟨x,hx,rfl⟩ := hz
  refine ⟨_,?_,(push_project H.t j x).symm⟩
  simpa using F.pieces.mul_mem H.degree_zero hx

lemma middle_piece (H : Parameter F) (j : ℕ) {d : ℤ} {b : Stage H.t (j+1)}
    (hb : b ∈ (frame H (j+1)).pieces.part d) (hz : special H (j+1) b = 0) :
    ∃ a ∈ (frame H j).pieces.part d, pushStage H.t j a = b := by
  obtain ⟨x,hx,rfl⟩ := hb
  obtain ⟨a,ha⟩ := H.special_ker x hz
  refine ⟨project H.t j a,⟨a,H.divide_degree (ha ▸ hx),rfl⟩,?_⟩
  rw [push_project,← ha]
  rfl

lemma lower_degree (H : Parameter F) (j : ℕ) {d : ℤ} {b : Stage H.t (j+1)}
    (hb : b ∈ (frame H (j+1)).pieces.part d) :
    lowerStage H.t j b ∈ (frame H j).pieces.part d := by
  obtain ⟨x,hx,rfl⟩ := hb
  exact ⟨x,hx,rfl⟩

end LaClairParameter

namespace LaClairParameter

open LaClairPower LaClairFaces LaClairFaceRing LaClairKoszul LaClairPowerLift LaClairStrandExact
open scoped BigOperators Classical
variable {V K A : Type*} [Fintype V] [LinearOrder V] [Field K] [CommRing A] {D : Faces V}
variable {F : Frame D K A}

noncomputable def cubeHom {B C : Type*} [AddCommGroup B] [AddCommGroup C] (f : B →+ C) :
    Cube V B →+ Cube V C where
  toFun z S := f (z S)
  map_zero' := funext (fun _ => map_zero f)
  map_add' z t := funext (fun S => map_add f (z S) (t S))

lemma cubeHom_chain {B C : Type*} [CommRing B] [CommRing C] {P : Pieces B} {Q : Pieces C}
    (f : B →+ C) (hf : ∀ {a} {j : ℤ}, a ∈ P.part j → f a ∈ Q.part j)
    {w : V → ℤ} {d i : ℤ} {z : Cube V B} (hz : Chain P w d i z) :
    Chain Q w d i (cubeHom f z) :=
  fun S => ⟨hf (hz S).1,fun hh => by change f (z S)=0; rw [(hz S).2 hh,map_zero]⟩

noncomputable def stageGr (H : Parameter F) (j q : ℕ) (d : ℤ) :
    Grading (Cube V (Stage H.t j)) :=
  koszulGrading (frame H j).pieces (fun _ => (q : ℤ)) (fun v => (frame H j).point v ^ q)
    (fun v => pow_mem_one _ _ ((frame H j).point_degree v) q) d

noncomputable def specialGr (D : Faces V) (K : Type*) [Field K] (q : ℕ) (d : ℤ) :
    Grading (Cube V (RingOf D K)) :=
  koszulGrading (quotientPieces V K (LaClairFaceRing.ideal D K)) (fun _ => (q : ℤ))
    (fun v => LaClairFaceRing.vars D v ^ q) (fun v => pow_mem_one _ _ (quotient_X_mem V K _ v) q) d

noncomputable def redMap (H : Parameter F) (j q : ℕ) (d : ℤ) :
    Map (stageGr H j q d) (specialGr D K q d) where
  map := cubeHom (special H j).toAddMonoidHom
  degree := cubeHom_chain _ (special_degree H j)
  comm := reduce_diff (frame H j) q

noncomputable def downMap (H : Parameter F) (j q : ℕ) (d : ℤ) :
    Map (stageGr H (j+1) q d) (stageGr H j q d) where
  map := cubeHom (lowerStage H.t j).toAddMonoidHom
  degree := cubeHom_chain _ (lower_degree H j)
  comm z := by
    change (fun S => lowerStage H.t j (diff (fun v => project H.t (j+1) (F.point v) ^ q) z S)) =
      diff (fun v => project H.t j (F.point v) ^ q) (fun S => lowerStage H.t j (z S))
    have h := map_diff (lowerStage H.t j) (fun v => (frame H (j+1)).point v ^ q) z
    simpa only [frame,map_pow,lower_project] using h

lemma push_diff (H : Parameter F) (j q : ℕ) (z : Cube V (Stage H.t j)) :
    cubeHom (pushStage H.t j) (diff (fun v => (frame H j).point v ^ q) z) =
      diff (fun v => (frame H (j+1)).point v ^ q) (cubeHom (pushStage H.t j) z) := by
  funext S
  change pushStage H.t j (∑ v ∈ Finset.univ.filter (fun v => v ∉ S),
    sign S v * (project H.t j (F.point v))^q * z (insert v S)) =
    ∑ v ∈ Finset.univ.filter (fun v => v ∉ S),
      sign S v * (project H.t (j+1) (F.point v))^q * pushStage H.t j (z (insert v S))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro v hv
  simpa only [sign,map_mul,map_pow,map_neg,map_one] using
    push_mul H.t j (sign S v * F.point v ^ q) (z (insert v S))

noncomputable def upMap (H : Parameter F) (j q : ℕ) (d : ℤ) :
    Map (stageGr H j q d) (stageGr H (j+1) q d) where
  map := cubeHom (pushStage H.t j)
  degree := cubeHom_chain _ (push_degree H j)
  comm := push_diff H j q

theorem stage_sequence (H : Parameter F) (j q : ℕ) (d : ℤ) :
    Sequence (upMap H j q d) (redMap H (j+1) q d) where
  injective := fun _ _ hh => funext (fun S => push_injective H j (congrFun hh S))
  composite := fun a => funext (fun S => special_push H j (a S))
  middle := by
    intro i z hz he
    have h (S : Finset V) : ∃ b ∈ (frame H j).pieces.part (d-∑ _v ∈ S,(q : ℤ)),
        pushStage H.t j b = z S :=
      middle_piece H j (hz S).1 (congrFun he S)
    choose b hb hbe using h
    refine ⟨b,fun S => ⟨hb S,fun hn => push_injective H j ?_⟩,funext hbe⟩
    rw [hbe,(hz S).2 hn,map_zero]
  surjective := by
    intro i z hz
    exact (frame H (j+1)).lift_chain _ _ _ z hz

theorem exact_stage (H : Parameter F) (q : ℕ) (d i : ℤ)
    (he : (specialGr D K q d).ExactAt i) (j : ℕ) : (stageGr H j q d).ExactAt i := by
  induction j with
  | zero =>
    intro z hz hcz
    let f := redMap H 0 q d
    obtain ⟨b,hb,heb⟩ := he _ (f.degree hz) (by rw [← f.comm,hcz,map_zero])
    obtain ⟨a,ha,hea⟩ := (frame H 0).lift_chain _ _ _ b hb
    refine ⟨a,ha,funext (fun S => special_base_injective H ?_)⟩
    have hh := f.comm a
    change f.map ((stageGr H 0 q d).delta a) = (specialGr D K q d).delta (f.map a) at hh
    have hy : f.map a=b := hea
    rw [hy,heb] at hh
    exact congrFun hh S
  | succ j ih => exact exact_middle (stage_sequence H j q d) i ih he

theorem stage_reflect (H : Parameter F) (k q s : ℕ) (hs : s < q) (j : ℕ) (hj : j+2 ≤ k+1)
    (i : ℤ) :
    ReflectsBoundary (upMap H j ((k+1)*q) ((Fintype.card V : ℤ)*(((k+1)*q : ℕ) : ℤ)-s)) i := by
  apply lifts_imply_injective (stage_sequence H j _ _) i
  intro z hz hc
  exact lift_total_cycle (frame H (j+1)) k q s hs (stage_nil H (j+1) (k+1) hj) (i+1) z hz hc

lemma pow_parameter_degree (H : Parameter F) (j n : ℕ) :
    (project H.t j H.t)^n ∈ (frame H j).pieces.part 0 := by
  have hh : H.t^n ∈ F.pieces.part 0 := by
    induction n with
    | zero => simpa using F.pieces.one_mem
    | succ n ih => simpa [pow_succ] using F.pieces.mul_mem ih H.degree_zero
  exact ⟨_,hh,map_pow (project H.t j) H.t n⟩

lemma push_lower_power (t : A) (j n : ℕ) (z : Stage t (j+1)) :
    pushStage t j ((project t j t)^n * lowerStage t j z) = (project t (j+1) t)^(n+1)*z := by
  rw [← map_pow,push_mul,push_lower,map_pow,pow_succ,mul_assoc]

theorem detect_multiple (H : Parameter F) (k q s : ℕ) (hs : s < q)
    (j : ℕ) (hj : j ≤ k) (i : ℤ) (z : Cube V (Stage H.t j))
    (hz : z ∈ (stageGr H j ((k+1)*q) ((Fintype.card V : ℤ)*(((k+1)*q : ℕ) : ℤ)-s)).level i)
    (hc : diff (fun v => (frame H j).point v ^ ((k+1)*q)) z = 0)
    (hf : (stageGr H j ((k+1)*q) ((Fintype.card V : ℤ)*(((k+1)*q : ℕ) : ℤ)-s)).Fills i
      ((project H.t j H.t)^j • z)) :
    (specialGr D K ((k+1)*q) ((Fintype.card V : ℤ)*(((k+1)*q : ℕ) : ℤ)-s)).Fills i
      (cubeHom (special H j).toAddMonoidHom z) := by
  let Q := (k+1)*q
  let d : ℤ := (Fintype.card V : ℤ)*Q-s
  induction j with
  | zero =>
    obtain ⟨b,hb,heb⟩ := hf
    let f := redMap H 0 Q d
    refine ⟨f.map b,f.degree hb,?_⟩
    have hh := (f.comm b).symm
    rw [heb,pow_zero,one_smul] at hh
    exact hh
  | succ j ih =>
    let g := downMap H j Q d
    let f := upMap H j Q d
    let y := g.map z
    have hy := g.degree hz
    have hcy : (stageGr H j Q d).delta y = 0 := by
      change (stageGr H j Q d).delta (g.map z) = 0
      rw [← g.comm,show (stageGr H (j+1) Q d).delta z = 0 from hc,map_zero]
    have hy' := chain_scalar (pow_parameter_degree H j j) (show Chain _ _ _ _ y from hy)
    have hcy' : (stageGr H j Q d).delta ((project H.t j H.t)^j • y) = 0 := by
      change diff _ (_ • y) = 0
      rw [map_smul,show diff _ y = 0 from hcy,smul_zero]
    have heq : f.map ((project H.t j H.t)^j • y) = (project H.t (j+1) H.t)^(j+1) • z :=
      funext (fun S => push_lower_power H.t j j (z S))
    have hfill := stage_reflect H k q s hs j (by omega) i _ hy' hcy' (heq ▸ hf)
    have hrec := ih (by omega) y hy hcy hfill
    have he : cubeHom (special H j).toAddMonoidHom y =
        cubeHom (special H (j+1)).toAddMonoidHom z := by
      funext S
      obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (z S)
      change special H j (lowerStage H.t j (z S)) = special H (j+1) (z S)
      rw [← ha,lower_project,special_project,special_project]
    rwa [he] at hrec

end LaClairParameter

namespace LaClairFaces

open LaClairPower LaClairStrandExact
open scoped BigOperators Classical
variable {V K : Type*} [Fintype V] [LinearOrder V] [Field K]

lemma exact_negative (P : Faces V) {i : ℤ} (hi : i < 0) : (cochains P K).ExactAt i := by
  intro z hz _
  have he : z=0 := funext (fun S => hz.2 S (by omega))
  exact ⟨0,((cochains P K).level _).zero_mem,by rw [he,map_zero]⟩

lemma leray_exists (P : Faces V) (K : Type*) [Field K] : ∃ r : ℕ, Leray P K r :=
  ⟨Fintype.card V,fun X k hk => exact_negative (avoid P X) (by omega)⟩

noncomputable def number (P : Faces V) (K : Type*) [Field K] : ℕ :=
  Nat.find (leray_exists P K)

lemma leray_number (P : Faces V) (K : Type*) [Field K] : Leray P K (number P K) :=
  Nat.find_spec (leray_exists P K)

lemma number_le {P : Faces V} {r : ℕ} (h : Leray P K r) : number P K ≤ r :=
  Nat.find_min' (leray_exists P K) h

lemma leray_of_number_le (P : Faces V) {r : ℕ} (h : number P K ≤ r) : Leray P K r :=
  fun X k hk => leray_number P K X k (le_trans (by exact_mod_cast h) hk)

lemma number_link_witness (P : Faces V) (K : Type*) [Field K] (h : 0 < number P K) :
    ∃ F : Finset V, ¬ (cochains (linkSet P F) K).ExactAt (Fintype.card V - (number P K : ℤ)) := by
  have hn : ¬ Leray P K ((number P K-1 : ℕ) : ℤ) := fun hl => by
    have he := number_le hl
    omega
  unfold Leray at hn
  push_neg at hn
  obtain ⟨X,k,hk,hne⟩ := hn
  have hupper : k < number P K := lt_of_not_ge fun hh => hne ((leray_number P K) X k hh)
  obtain ⟨F,_,hf⟩ := link_witness P X _ hne
  exact ⟨F,by convert hf using 2 <;> omega⟩

end LaClairFaces

namespace OMA.S_arxiv_2405_14833

open LaClairPower
open scoped BigOperators Classical
variable {n : ℕ} {K : Type} [Field K]

theorem regularity_le_of_bound (J : Ideal (Polynomials K n)) (r : ℕ)
    (hr : RegularityBound (quotientPieces (Variables n) K J) (idealVars J) r) :
    regularity J ≤ r := by
  apply csSup_le'
  rintro t ⟨i,hi⟩
  by_contra! h
  exact (hasGradedTor_iff_not_exact J (i+t) i).mp hi (hr _ _ (by push_cast; omega))

theorem bound_at_regularity (J : Ideal (Polynomials K n)) (r : ℕ)
    (hr : RegularityBound (quotientPieces (Variables n) K J) (idealVars J) r) :
    RegularityBound (quotientPieces (Variables n) K J) (idealVars J) (regularity J) := by
  intro d i hd
  have hb : BddAbove {t | ∃ k : ℕ, HasGradedTor J (k+t) k} := by
    refine ⟨r,?_⟩
    rintro t ⟨k,hk⟩
    by_contra! hh
    exact (hasGradedTor_iff_not_exact J (k+t) k).mp hk (hr _ _ (by push_cast; omega))
  by_cases hi : i<0
  · intro z hz _
    have he : z=0 := funext (fun S => (hz S).2 (by omega))
    exact ⟨0,chain_zero _ _ _ _,by rw [map_zero,he]⟩
  · let k := i.toNat
    let t := (d-i).toNat
    have hk : (k : ℤ) = i := by dsimp [k]; omega
    have ht : ((k+t : ℕ) : ℤ) = d := by dsimp [k,t]; omega
    by_contra hh
    have hn : HasGradedTor J (k+t) k := (hasGradedTor_iff_not_exact J _ _).mpr (by simpa [ht,hk] using hh)
    have he : t ≤ regularity J := le_csSup hb (show ∃ a : ℕ, HasGradedTor J (a+t) a from ⟨k,hn⟩)
    dsimp [t] at he
    omega

end OMA.S_arxiv_2405_14833

namespace LaClairParameter

open LaClairPower LaClairFaces LaClairFaceRing LaClairFine LaClairPowerLift LaClairStrandExact
open scoped BigOperators Classical
variable {V K A : Type*} [Fintype V] [LinearOrder V] [Field K] [CommRing A] {D : Faces V}
variable {F : Frame D K A}

theorem extremal_survives (H : Parameter F) (T : Finset V) (r : ℕ)
    (hl : Leray D K r) (hn : ¬ (cochains (linkSet D T) K).ExactAt (Fintype.card V - (r : ℤ)))
    (k : ℕ) :
    ¬ FilledBy (frame H k).pieces 1 (frame H k).point (Fintype.card V - (T.card : ℤ))
      (Fintype.card V - (r : ℤ) - T.card) ((project H.t k H.t)^k) := by
  intro hfill
  let s := T.card
  let n := Fintype.card V
  let q := n+2
  let Q := (k+1)*q
  let d : ℤ := (n : ℤ)-s
  let i : ℤ := (n : ℤ)-r-s
  have hs : s < q := by have := Finset.card_le_univ T; dsimp [q,n,s]; omega
  have hq : 2 ≤ Q := by dsimp [Q,q]; rw [Nat.succ_mul]; omega
  have hd : d = r+i := by dsimp [d,i]; omega
  have hbound := (hochster_bound (K := K) D r).mpr hl
  have hlim : LimitAt (frame H k).pieces 1 (frame H k).point i d ((project H.t k H.t)^k) := by
    refine ⟨fun b hb => ?_,hfill⟩
    have he : (specialGr D K 1 b).ExactAt i := by
      change ExactIn _ (fun _ => ((1 : ℕ) : ℤ)) (fun v => LaClairFaceRing.vars D v ^ (1 : ℕ)) b i
      simpa [Pi.one_def] using hbound b i (hd ▸ hb)
    have hh := exact_stage H 1 b i he k
    change ExactIn _ (fun _ => ((1 : ℕ) : ℤ)) (fun v => (frame H k).point v ^ (1 : ℕ)) b i at hh
    simpa [Pi.one_def] using hh
  have hpow := (limit_all_powers (frame H k).point (frame H k).point_degree
    (pow_parameter_degree H k k) hlim (Q-1)).2
  have hQ : Q-1+1=Q := by omega
  have heq : d+(Fintype.card V : ℤ)*(Q-1 : ℕ) = (n : ℤ)*Q-s := by
    dsimp [d,n]
    rw [Nat.cast_sub (by omega : 1≤Q)]
    push_cast
    ring
  rw [hQ,heq] at hpow
  have hbad := high_link_class (K := K) D Q hq T (Fintype.card V-(r : ℤ)) hn
  unfold ExactIn at hbad
  push_neg at hbad
  obtain ⟨z,hz,hc,hnb⟩ := hbad
  obtain ⟨y,hy,hcy,hey⟩ := lift_total_cycle (frame H k) k q s hs (stage_nil H k (k+1) le_rfl)
    i z hz hc
  obtain ⟨w,hw,hew⟩ := hpow y hy hcy
  obtain ⟨b,hb,heb⟩ := detect_multiple H k q s hs k le_rfl i y hy hcy ⟨w,hw,hew⟩
  have hred : cubeHom (special H k).toAddMonoidHom y = z := hey
  rw [hred] at heb
  exact hnb b hb heb

theorem number_le_of_uniform_filling (H : Parameter F) {R : Type*} [CommRing R]
    (P : Pieces R) (x : V → R) (b : ℕ) (hr : RegularityBound P x b)
    (transfer : ∀ d i : ℤ, ExactIn P 1 x d i → ∃ k : ℕ,
      FilledBy (frame H k).pieces 1 (frame H k).point d i ((project H.t k H.t)^k)) :
    number D K ≤ b := by
  by_contra! hh
  obtain ⟨T,hn⟩ := number_link_witness D K (by omega)
  let d : ℤ := Fintype.card V-(T.card : ℤ)
  let i : ℤ := Fintype.card V-(number D K : ℤ)-T.card
  have h := hr d i (by dsimp [d,i]; omega)
  obtain ⟨k,hk⟩ := transfer d i h
  exact extremal_survives H T (number D K) (leray_number D K) hn k hk

end LaClairParameter

namespace LaClairWeights

open LaClairPower LaClairParameter LaClairFaces LaClairPowerLift LaClairKoszul Polynomial
open scoped BigOperators Classical
variable {V K A R : Type*} [Fintype V] [LinearOrder V] [Field K] [CommRing A] [CommRing R]
variable {D : Faces V} {F : Frame D K A} {H : Parameter F} {P : Pieces R} {x : V → R}

structure Rescaling {D : Faces V} {F : Frame D K A} (H : Parameter F)
    (P : Pieces R) (x : V → R) where
  weight : V → ℕ
  embed : A →+* R[X]
  injective : Function.Injective embed
  parameter : embed H.t = X
  points : ∀ v, embed (F.point v) = C (x v) * X ^ weight v
  grades : ∀ {b : A} {d : ℤ}, b ∈ F.pieces.part d → ∀ j, (embed b).coeff j ∈ P.part d
  cover : ∀ d : ℤ, ∃ L : ℕ, ∀ (S : Finset V) {b : R}, b ∈ P.part (d-S.card) →
    ∀ j : ℕ, L ≤ j → ∃ a ∈ F.pieces.part (d-S.card), embed a = monomial j b

noncomputable def encode (G : Rescaling H P x) (z : Cube V A) (S : Finset V) : R[X] :=
  X ^ (∑ v ∈ S,G.weight v) * G.embed (z S)

noncomputable def sample (G : Rescaling H P x) (s : ℕ) : Cube V A →+ Cube V R where
  toFun z S := (encode G z S).coeff s
  map_zero' := by ext S; simp [encode]
  map_add' a b := by ext S; simp [encode,mul_add]

lemma samples_ext (G : Rescaling H P x) {a b : Cube V A}
    (he : ∀ s, sample G s a=sample G s b) : a=b := by
  funext S
  apply G.injective
  ext n
  have hh := congrFun (he (n+∑ v ∈ S,G.weight v)) S
  simpa [sample,encode,coeff_X_pow_mul] using hh

lemma sample_chain (G : Rescaling H P x) (s : ℕ) {d i : ℤ} {z : Cube V A}
    (hz : Chain F.pieces 1 d i z) : Chain P 1 d i (sample G s z) := by
  intro S
  change (X ^ (∑ v ∈ S,G.weight v) * G.embed (z S)).coeff s ∈ _ ∧ _
  rw [coeff_X_pow_mul']
  by_cases hh : (∑ v ∈ S,G.weight v) ≤ s
  · rw [if_pos hh]
    refine ⟨G.grades (hz S).1 _,fun hn => ?_⟩
    change (encode G z S).coeff s = 0
    simp [encode,(hz S).2 hn]
  · rw [if_neg hh]
    exact ⟨(P.part _).zero_mem,fun hn => by simp [sample,encode,(hz S).2 hn]⟩

lemma encode_diff (G : Rescaling H P x) (z : Cube V A) (S : Finset V) :
    encode G (diff F.point z) S = diff (fun v => C (x v)) (encode G z) S := by
  change X ^ _ * G.embed (boundary F.point z S) = boundary (fun v => C (x v)) (encode G z) S
  simp only [boundary,map_sum,Finset.mul_sum,map_mul,sign,map_pow,map_neg,map_one]
  apply Finset.sum_congr rfl
  intro j hj
  have hn : j ∉ S := (Finset.mem_filter.mp hj).2
  rw [G.points,encode,Finset.sum_insert hn,pow_add]
  ring

lemma sample_diff (G : Rescaling H P x) (s : ℕ) (z : Cube V A) :
    sample G s (diff F.point z) = diff x (sample G s z) := by
  funext S
  change (encode G (diff F.point z) S).coeff s = boundary x (sample G s z) S
  rw [encode_diff]
  change (boundary (fun v => C (x v)) (encode G z) S).coeff s = _
  simp only [boundary,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  have hh : sign (R := R[X]) S j * C (x j) = C (sign (R := R) S j * x j) := by simp [sign]
  rw [hh,coeff_C_mul]
  rfl

lemma encode_parameter (G : Rescaling H P x) (k : ℕ) (z : Cube V A) (S : Finset V) :
    encode G (H.t^k • z) S = X^k * encode G z S := by
  simp only [encode,Pi.smul_apply,smul_eq_mul,map_mul,map_pow,G.parameter]
  ring

lemma sample_parameter (G : Rescaling H P x) (k s : ℕ) (z : Cube V A) :
    sample G s (H.t^k • z) = if k ≤ s then sample G (s-k) z else 0 := by
  funext S
  change (encode G (H.t^k • z) S).coeff s = _
  rw [encode_parameter,coeff_X_pow_mul']
  by_cases hs : k ≤ s <;> simp [hs,sample]

def Concentrated (G : Rescaling H P x) (s : ℕ) (u : Cube V R) (a : Cube V A) : Prop :=
  ∀ k, sample G k a = if k=s then u else 0

lemma concentrated_of_encode (G : Rescaling H P x) {s : ℕ} {u : Cube V R} {a : Cube V A}
    (h : ∀ S, encode G a S = monomial s (u S)) : Concentrated G s u a := by
  intro k
  funext S
  change (encode G a S).coeff k = _
  rw [h,coeff_monomial]
  by_cases he : k=s
  · subst k
    simp
  · simp [he,Ne.symm he]

lemma concentrated_diff (G : Rescaling H P x) {s : ℕ} {u : Cube V R} {a : Cube V A}
    (h : Concentrated G s u a) : Concentrated G s (diff x u) (diff F.point a) := by
  intro k
  rw [sample_diff,h k]
  by_cases he : k=s <;> simp [he]

lemma concentrated_parameter (G : Rescaling H P x) (m : ℕ) {s : ℕ} {u : Cube V R}
    {a : Cube V A} (h : Concentrated G s u a) : Concentrated G (s+m) u (H.t^m • a) := by
  intro k
  rw [sample_parameter]
  by_cases hm : m ≤ k
  · rw [if_pos hm,h (k-m)]
    have hh : k-m=s ↔ k=s+m := by omega
    simp only [hh]
  · simp [hm,show k ≠ s+m by omega]

lemma concentrated_zero (G : Rescaling H P x) {s : ℕ} {a : Cube V A}
    (h : Concentrated G s 0 a) : a=0 := by
  apply samples_ext G
  intro k
  simp [h k]

theorem covers_chains (G : Rescaling H P x) (d : ℤ) : ∃ E : ℕ, ∀ {i : ℤ} {z : Cube V R},
    Chain P 1 d i z → ∀ s : ℕ, E ≤ s → ∃ a : Cube V A,
      Chain F.pieces 1 d i a ∧ Concentrated G s z a := by
  obtain ⟨L,hL⟩ := G.cover d
  refine ⟨L+∑ v,G.weight v,?_⟩
  intro i z hz s hs
  have h (S : Finset V) : ∃ a ∈ F.pieces.part (d-S.card), ((S.card : ℤ)≠i → a=0) ∧
      X^(∑ v ∈ S,G.weight v) * G.embed a = monomial s (z S) := by
    by_cases hc : (S.card : ℤ)=i
    · let w := ∑ v ∈ S,G.weight v
      have hw : w ≤ ∑ v,G.weight v := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      have hz' : z S ∈ P.part (d-S.card) := by simpa using (hz S).1
      obtain ⟨a,ha,he⟩ := hL S hz' (s-w) (by omega)
      refine ⟨a,ha,fun hn => (hn hc).elim,?_⟩
      change X^w * G.embed a = _
      rw [he,← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,mul_left_comm,← pow_add]
      congr 2
      omega
    · exact ⟨0,(F.pieces.part _).zero_mem,fun _ => rfl,by simp [(hz S).2 hc]⟩
  choose a ha hc he using h
  exact ⟨a,fun S => ⟨by simpa using ha S,hc S⟩,concentrated_of_encode G he⟩

noncomputable def weights (G : Rescaling H P x) (z : Cube V A) : Finset ℕ :=
  Finset.univ.biUnion (fun S => (encode G z S).support)

lemma sample_outside (G : Rescaling H P x) (s : ℕ) (z : Cube V A) (h : s ∉ weights G z) :
    sample G s z = 0 := by
  funext S
  exact Polynomial.notMem_support_iff.mp (fun hh => h (Finset.mem_biUnion.mpr ⟨S,Finset.mem_univ _,hh⟩))

theorem sum_concentrated (G : Rescaling H P x) (E : ℕ) (z : Cube V A) (y : ℕ → Cube V A)
    (hy : ∀ s, Concentrated G (s+E) (sample G s z) (y s)) :
    ∑ s ∈ weights G z,y s = H.t^E • z := by
  apply samples_ext G
  intro j
  rw [map_sum,sample_parameter]
  simp only [fun s => hy s j]
  by_cases h : E ≤ j
  · simp only [if_pos h]
    have he (s : ℕ) : j=s+E ↔ j-E=s := by omega
    simp only [he,Finset.sum_ite_eq]
    by_cases hs : j-E ∈ weights G z <;> simp [hs,sample_outside]
  · simp [h,show ∀ s : ℕ,j≠s+E by omega]

end LaClairWeights

namespace LaClairWeights

open LaClairPower LaClairParameter LaClairFaces LaClairPowerLift LaClairFine LaClairStrandExact
open scoped BigOperators Classical
variable {V K A R : Type*} [Fintype V] [LinearOrder V] [Field K] [CommRing A] [CommRing R]
variable {D : Faces V} {F : Frame D K A} {H : Parameter F} {P : Pieces R} {x : V → R}

noncomputable abbrev proj (H : Parameter F) (j : ℕ) : Cube V A →+ Cube V (Stage H.t j) :=
  cubeHom (project H.t j).toAddMonoidHom

lemma proj_chain (H : Parameter F) (j : ℕ) {d i : ℤ} {w : V → ℤ} {z : Cube V A}
    (hz : Chain F.pieces w d i z) : Chain (frame H j).pieces w d i (proj H j z) :=
  cubeHom_chain (P := F.pieces) (Q := (frame H j).pieces)
    (project H.t j).toAddMonoidHom (fun ha => ⟨_,ha,rfl⟩) hz

lemma proj_diff (H : Parameter F) (j : ℕ) (z : Cube V A) :
    proj H j (diff F.point z) = diff (frame H j).point (proj H j z) :=
  map_diff (project H.t j) F.point z

lemma proj_smul (H : Parameter F) (j k : ℕ) (z : Cube V A) :
    proj H j (H.t^k • z) = (project H.t j H.t)^k • proj H j z := by
  funext S
  simp [proj,cubeHom,smul_eq_mul]

lemma proj_annuls (H : Parameter F) (j : ℕ) (z : Cube V A) :
    proj H j (H.t^(j+1) • z) = 0 := by
  rw [proj_smul,← map_pow]
  have hh : project H.t j (H.t^(j+1))=0 := (project_eq_zero _ _ _).mpr ⟨1,by simp⟩
  rw [hh,zero_smul]

lemma sample_zero_of_proj (G : Rescaling H P x) (j : ℕ) {z : Cube V A} (hz : proj H j z = 0)
    (s : ℕ) (hs : s ≤ j) : sample G s z = 0 := by
  have h (S : Finset V) : ∃ b, z S=H.t^(j+1)*b :=
    (project_eq_zero _ _ _).mp (congrFun hz S)
  choose b hb using h
  have he : z = H.t^(j+1) • b := funext hb
  rw [he,sample_parameter,if_neg (by omega)]

lemma sample_eq_of_proj (G : Rescaling H P x) (j : ℕ) {z t : Cube V A}
    (hh : proj H j z=proj H j t) (s : ℕ) (hs : s ≤ j) : sample G s z=sample G s t := by
  have he := sample_zero_of_proj G j (z := z-t) (by rw [map_sub,hh,sub_self]) s hs
  rwa [map_sub,sub_eq_zero] at he

theorem uniform_filling (G : Rescaling H P x) (d i : ℤ) (hex : ExactIn P 1 x d i) :
    ∃ E : ℕ, FilledBy (frame H E).pieces 1 (frame H E).point d i ((project H.t E H.t)^E) := by
  obtain ⟨E,hE⟩ := covers_chains G d
  refine ⟨E,?_⟩
  intro zz hzz hcycle
  obtain ⟨z,hz,hrep⟩ := (chain_image_iff F.pieces (project H.t E) 1 d i zz).mp hzz
  change proj H E z = zz at hrep
  have hzd : proj H E (diff F.point z)=0 := by rw [proj_diff,hrep,hcycle]
  have hp (s : ℕ) : ∃ y : Cube V A, Concentrated G (s+E) (sample G s z) y ∧
      ∃ b : Cube V (Stage H.t E), Chain (frame H E).pieces 1 d (i+1) b ∧
        diff (frame H E).point b = proj H E y := by
    by_cases hs : s ≤ E
    · have hc : diff x (sample G s z)=0 := by
        rw [← sample_diff]
        exact sample_zero_of_proj G E hzd s hs
      obtain ⟨w,hw,hew⟩ := hex _ (sample_chain G s hz) hc
      obtain ⟨b,hb,he⟩ := hE hw (s+E) (by omega)
      have hy := concentrated_diff G he
      rw [hew] at hy
      exact ⟨diff F.point b,hy,proj H E b,proj_chain H E hb,(proj_diff H E b).symm⟩
    · obtain ⟨b,_,he⟩ := hE (sample_chain G s hz) (s-1) (by omega)
      have hy := concentrated_parameter G (E+1) he
      rw [show s-1+(E+1)=s+E by omega] at hy
      exact ⟨_,hy,0,chain_zero _ _ _ _,by rw [map_zero,proj_annuls]⟩
  choose y hy b hb heb using hp
  refine ⟨∑ s ∈ weights G z,b s,sum_chain _ b hb,?_⟩
  rw [map_sum]
  calc
    _ = ∑ s ∈ weights G z,proj H E (y s) := Finset.sum_congr rfl (fun s _ => heb s)
    _ = proj H E (∑ s ∈ weights G z,y s) := (map_sum _ _ _).symm
    _ = _ := by rw [sum_concentrated G E z y hy,proj_smul,hrep]

theorem exact_of_stages (G : Rescaling H P x) (d i : ℤ)
    (h : ∀ j : ℕ, ExactIn (frame H j).pieces 1 (frame H j).point d i) : ExactIn P 1 x d i := by
  intro z hz hc
  obtain ⟨E,hE⟩ := covers_chains G d
  obtain ⟨a,ha,he⟩ := hE hz E le_rfl
  have hh := concentrated_diff G he
  rw [hc] at hh
  have had := concentrated_zero G hh
  have hac : diff (frame H E).point (proj H E a)=0 := by rw [← proj_diff,had,map_zero]
  obtain ⟨b,hb,heb⟩ := h E _ (proj_chain H E ha) hac
  obtain ⟨w,hw,hew⟩ := (chain_image_iff F.pieces (project H.t E) 1 d (i+1) b).mp hb
  change proj H E w=b at hew
  have hproj : proj H E (diff F.point w)=proj H E a := by rw [proj_diff,hew,heb]
  refine ⟨sample G E w,sample_chain G E hw,?_⟩
  rw [← sample_diff,sample_eq_of_proj G E hproj E le_rfl,he E,if_pos rfl]

theorem regularity_iff_leray (G : Rescaling H P x) (r : ℕ) :
    RegularityBound P x r ↔ Leray D K r := by
  constructor
  · intro hb
    exact leray_of_number_le D (number_le_of_uniform_filling H P x r hb (uniform_filling G))
  · intro hb d i hi
    have he := (hochster_bound (K := K) D r).mpr hb d i hi
    have hsp : (specialGr D K 1 d).ExactAt i := by
      change ExactIn _ (fun _ => ((1 : ℕ) : ℤ)) (fun v => LaClairFaceRing.vars D v ^ (1 : ℕ)) d i
      simpa [Pi.one_def] using he
    apply exact_of_stages G d i
    intro j
    have hh := exact_stage H 1 d i hsp j
    change ExactIn _ (fun _ => ((1 : ℕ) : ℤ)) (fun v => (frame H j).point v ^ (1 : ℕ)) d i at hh
    simpa [Pi.one_def] using hh

end LaClairWeights

namespace LaClairInitial

open LaClairPower LaClairFaces LaClairFaceRing LaClairPowerLift
open scoped BigOperators Classical Polynomial
variable {V K : Type*} [Fintype V] [LinearOrder V] [Field K]

abbrev P0 (V K : Type*) [Field K] := MvPolynomial V K
abbrev PT (V K : Type*) [Field K] := MvPolynomial V (Polynomial K)
abbrev R0 (J : Ideal (P0 V K)) := P0 V K ⧸ J

noncomputable def constMap (J : Ideal (P0 V K)) : K →+* R0 J :=
  (Ideal.Quotient.mk J).comp MvPolynomial.C

noncomputable def rawVar (J : Ideal (P0 V K)) (v : V) : R0 J :=
  Ideal.Quotient.mk J (MvPolynomial.X v)

noncomputable def cost (w : V → ℕ) (a : V →₀ ℕ) : ℕ := ∑ v,w v*a v

lemma cost_add (w : V → ℕ) (a b : V →₀ ℕ) : cost w (a+b) = cost w a+cost w b := by
  simp [cost,mul_add,Finset.sum_add_distrib]

noncomputable def genericEval (J : Ideal (P0 V K)) (w : V → ℕ) : PT V K →+* Polynomial (R0 J) :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom (constMap J))
    (fun v => Polynomial.C (rawVar J v) * Polynomial.X ^ w v)

noncomputable def atZero : PT V K →+* P0 V K := MvPolynomial.map (Polynomial.evalRingHom 0)

noncomputable def specialEval (D : Faces V) : PT V K →+* RingOf D K :=
  (LaClairFaceRing.mk D).comp atZero

lemma raw_monomial (J : Ideal (P0 V K)) (a : V →₀ ℕ) (k : K) :
    Ideal.Quotient.mk J (MvPolynomial.monomial a k) =
      constMap J k * term (rawVar J) a := by
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype a _ (fun _ => pow_zero _),map_mul,map_prod]
  simp [constMap,rawVar,term,map_pow]

lemma generic_mono (J : Ideal (P0 V K)) (w : V → ℕ) (a : V →₀ ℕ) (b : Polynomial K) :
    genericEval J w (MvPolynomial.monomial a b) =
      b.map (constMap J) * Polynomial.C (term (rawVar J) a) * Polynomial.X ^ cost w a := by
  rw [genericEval,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype a _ (fun _ => pow_zero _)]
  change b.map (constMap J) * (∏ v,(Polynomial.C (rawVar J v)*Polynomial.X^w v)^a v) =
    b.map (constMap J) * Polynomial.C (∏ v,rawVar J v ^ a v) * Polynomial.X^(∑ v,w v*a v)
  have he (v : V) : (Polynomial.C (rawVar J v)*Polynomial.X^w v)^a v =
      Polynomial.C (rawVar J v ^ a v) * Polynomial.X^(w v*a v) := by
    rw [mul_pow (Polynomial.C (rawVar J v)) ((Polynomial.X : Polynomial (R0 J))^w v) (a v),
      map_pow,pow_mul]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,← map_prod,Finset.prod_pow_eq_pow_sum,mul_assoc]

lemma zero_coeff (f : PT V K) (a : V →₀ ℕ) :
    (atZero f).coeff a = (f.coeff a).coeff 0 := by
  simp [atZero,MvPolynomial.coeff_map,Polynomial.coeff_zero_eq_eval_zero]

noncomputable def slice (w : V → ℕ) (s : ℕ) (f : PT V K) : P0 V K :=
  ∑ e ∈ f.support,MvPolynomial.monomial e
    (if cost w e ≤ s then (f.coeff e).coeff (s-cost w e) else 0)

lemma slice_coeff (w : V → ℕ) (s : ℕ) (f : PT V K) (e : V →₀ ℕ) :
    (slice w s f).coeff e = if cost w e ≤ s then (f.coeff e).coeff (s-cost w e) else 0 := by
  classical
  simp only [slice,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases he : e ∈ f.support
  · simp [he]
  · simp [he,MvPolynomial.notMem_support_iff.mp he]

lemma slice_bounded (w : V → ℕ) (s : ℕ) (f : PT V K) {b : V →₀ ℕ}
    (hb : b ∈ (slice w s f).support) : cost w b ≤ s := by
  by_contra hn
  exact (MvPolynomial.mem_support_iff.mp hb) (by simp [slice_coeff,hn])

lemma slice_top (w : V → ℕ) (f : PT V K) (e : V →₀ ℕ) :
    (slice w (cost w e) f).coeff e = (atZero f).coeff e := by
  simp [slice_coeff,zero_coeff]

lemma generic_coeff (J : Ideal (P0 V K)) (w : V → ℕ) (f : PT V K) (s : ℕ) :
    (genericEval J w f).coeff s = Ideal.Quotient.mk J (slice w s f) := by
  conv_lhs => rw [f.as_sum]
  simp only [slice,map_sum,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro e he
  rw [generic_mono,Polynomial.coeff_mul_X_pow',raw_monomial]
  by_cases hw : cost w e ≤ s <;> simp [hw,Polynomial.coeff_mul_C,Polynomial.coeff_map]

noncomputable def homogenize (w : V → ℕ) (s : ℕ) (p : P0 V K) : PT V K :=
  ∑ e ∈ p.support,MvPolynomial.monomial e (Polynomial.monomial (s-cost w e) (p.coeff e))

lemma generic_homogenize (J : Ideal (P0 V K)) (w : V → ℕ) (s : ℕ) (p : P0 V K)
    (h : ∀ e ∈ p.support, cost w e ≤ s) :
    genericEval J w (homogenize w s p) = Polynomial.monomial s (Ideal.Quotient.mk J p) := by
  conv_rhs => rw [p.as_sum]
  simp only [homogenize,map_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [generic_mono,Polynomial.map_monomial,raw_monomial,← Polynomial.C_mul_X_pow_eq_monomial,
    ← Polynomial.C_mul_X_pow_eq_monomial,map_mul]
  have hs := Nat.sub_add_cancel (h e he)
  calc
    _ = Polynomial.C (constMap J (p.coeff e)) * Polynomial.C (term (rawVar J) e) *
        (Polynomial.X ^ (s-cost w e) * Polynomial.X ^ cost w e) := by ring
    _ = _ := by rw [← pow_add,hs]

structure WeightedInitial (J : Ideal (P0 V K)) (D : Faces V) (w : V → ℕ) : Prop where
  leading : ∀ p ∈ J, ∀ e, Good D e → (∀ b ∈ p.support, cost w b ≤ cost w e) → p.coeff e = 0
  lower : ∀ e, ¬ Good D e → ∃ p : P0 V K,
    Ideal.Quotient.mk J p = Ideal.Quotient.mk J (MvPolynomial.monomial e 1) ∧
    ∀ b ∈ p.support, cost w b < cost w e
  homogeneous : ∀ p ∈ J, ∀ d : ℕ, MvPolynomial.homogeneousComponent d p ∈ J

lemma kernel_le {J : Ideal (P0 V K)} {D : Faces V} {w : V → ℕ}
    (h : WeightedInitial J D w) : RingHom.ker (genericEval J w) ≤ RingHom.ker (specialEval (K := K) D) := by
  intro f hf
  change genericEval J w f=0 at hf
  change LaClairFaceRing.mk D (atZero f)=0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (mem_ideal D _).mpr
  intro e he
  have hs := congrArg (fun p : Polynomial (R0 J) => p.coeff (cost w e)) hf
  change (genericEval J w f).coeff (cost w e)=(0 : Polynomial (R0 J)).coeff _ at hs
  rw [generic_coeff,Polynomial.coeff_zero] at hs
  rw [← slice_top w f e]
  exact h.leading _ (Ideal.Quotient.eq_zero_iff_mem.mp hs) e he (fun b hb => slice_bounded w _ f hb)

end LaClairInitial

namespace LaClairInitial

open LaClairPower LaClairFaces LaClairFaceRing LaClairPowerLift
open scoped BigOperators Classical
variable {V K : Type*} [Fintype V] [LinearOrder V] [Field K]
variable {J : Ideal (P0 V K)} {D : Faces V} {w : V → ℕ}

noncomputable def Tvar : PT V K := MvPolynomial.C Polynomial.X

lemma generic_Tvar (J : Ideal (P0 V K)) (w : V → ℕ) :
    genericEval J w Tvar = Polynomial.X := by simp [genericEval,Tvar]

lemma special_Tvar (D : Faces V) : specialEval (K := K) D Tvar=0 := by
  simp [specialEval,atZero,Tvar]

lemma generic_div_nonface (h : WeightedInitial J D w) (a : V →₀ ℕ) (ha : ¬ Good D a) :
    ∃ g : PT V K, genericEval J w (MvPolynomial.monomial a 1) =
      Polynomial.X * genericEval J w g := by
  obtain ⟨p,hp,hl⟩ := h.lower a ha
  have hm : genericEval J w (MvPolynomial.monomial a 1) =
      Polynomial.monomial (cost w a) (Ideal.Quotient.mk J (MvPolynomial.monomial a 1)) := by
    rw [generic_mono,raw_monomial,← Polynomial.C_mul_X_pow_eq_monomial]
    simp
  rw [hm,← hp]
  by_cases hs : cost w a=0
  · have hzero : p=0 := by
      by_contra hn
      obtain ⟨e,he⟩ := MvPolynomial.support_nonempty.mpr hn
      have hh := hl e he
      omega
    exact ⟨0,by simp [hzero]⟩
  · have hle (e : V →₀ ℕ) (he : e ∈ p.support) : cost w e ≤ cost w a-1 := by
      have := hl e he
      omega
    refine ⟨homogenize w (cost w a-1) p,?_⟩
    rw [generic_homogenize _ _ _ _ hle,← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    have hh : (Polynomial.X : Polynomial (R0 J))^cost w a =
        Polynomial.X^(cost w a-1)*Polynomial.X := by
      rw [← pow_succ,show cost w a-1+1=cost w a by omega]
    rw [hh]
    ring

lemma generic_div_mono (h : WeightedInitial J D w) (f : PT V K) (hf : specialEval D f=0)
    (e : V →₀ ℕ) : ∃ g : PT V K, genericEval J w (MvPolynomial.monomial e (f.coeff e)) =
      Polynomial.X * genericEval J w g := by
  by_cases he : Good D e
  · have hspec := (mem_ideal D (atZero f)).mp (Ideal.Quotient.eq_zero_iff_mem.mp hf) e he
    rw [zero_coeff] at hspec
    obtain ⟨b,hb⟩ := Polynomial.X_dvd_iff.mpr hspec
    refine ⟨MvPolynomial.monomial e b,?_⟩
    rw [generic_mono,generic_mono,hb,Polynomial.map_mul,Polynomial.map_X]
    ring
  · obtain ⟨b,hb⟩ := generic_div_nonface h e he
    refine ⟨MvPolynomial.C (f.coeff e) * b,?_⟩
    have hh : MvPolynomial.monomial e (f.coeff e) =
        MvPolynomial.C (f.coeff e) * MvPolynomial.monomial e 1 := by rw [MvPolynomial.C_mul_monomial,mul_one]
    rw [hh,map_mul,map_mul,hb]
    ring

lemma generic_div (h : WeightedInitial J D w) (f : PT V K) (hf : specialEval D f=0) :
    ∃ g : PT V K, genericEval J w f=Polynomial.X * genericEval J w g := by
  choose g hg using generic_div_mono h f hf
  refine ⟨∑ e ∈ f.support,g e,?_⟩
  conv_lhs => rw [f.as_sum,map_sum]
  simp only [map_sum,Finset.mul_sum,hg]

lemma component_defect (h : WeightedInitial J D w) (p : P0 V K) (n : ℕ)
    (hp : Ideal.Quotient.mk J p ∈ (quotientPieces V K J).part n) :
    p-MvPolynomial.homogeneousComponent n p ∈ J := by
  obtain ⟨q,hq,he⟩ := hp
  have hh : p-q∈J := Ideal.Quotient.eq.mp he.symm
  have hd := h.homogeneous (p-q) hh n
  rw [map_sub,MvPolynomial.homogeneousComponent_eq_self hq] at hd
  have hsub := J.sub_mem hh hd
  convert hsub using 1 <;> abel

lemma special_homogeneous (h : WeightedInitial J D w) (f : PT V K) (d : ℤ)
    (hf : ∀ s, (genericEval J w f).coeff s ∈ (quotientPieces V K J).part d) :
    specialEval D f ∈ (quotientPieces V K (LaClairFaceRing.ideal D K)).part d := by
  cases d with
  | ofNat n =>
    refine ⟨MvPolynomial.homogeneousComponent n (atZero f),
      MvPolynomial.homogeneousComponent_isHomogeneous _ _,?_⟩
    apply (mk_eq D _ (atZero f)).mpr
    intro e he
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hd : e.degree=n
    · simp [hd]
    · rw [if_neg hd,← slice_top w f e]
      let p := slice w (cost w e) f
      have hp : Ideal.Quotient.mk J p ∈ (quotientPieces V K J).part (n : ℤ) := by
        rw [← generic_coeff]
        exact hf _
      have hb (b : V →₀ ℕ) (hh : b ∈ (p-MvPolynomial.homogeneousComponent n p).support) :
          cost w b ≤ cost w e := by
        apply slice_bounded w _ f
        by_contra hn
        exact (MvPolynomial.mem_support_iff.mp hh) (by
          have hz : p.coeff b=0 := MvPolynomial.notMem_support_iff.mp hn
          simp [MvPolynomial.coeff_sub,MvPolynomial.coeff_homogeneousComponent,hz])
      have hz := h.leading _ (component_defect h p n hp) e he hb
      simpa [MvPolynomial.coeff_sub,MvPolynomial.coeff_homogeneousComponent,hd,p] using hz.symm
  | negSucc n =>
    refine ⟨0,(polyPart V K (Int.negSucc n)).zero_mem,?_⟩
    change LaClairFaceRing.mk D 0=LaClairFaceRing.mk D (atZero f)
    rw [map_zero,eq_comm,Ideal.Quotient.eq_zero_iff_mem,mem_ideal]
    intro e he
    have hh := hf (cost w e)
    rw [generic_coeff] at hh
    obtain ⟨p,hp,eqn⟩ := hh
    have hp0 : p=0 := hp
    change Ideal.Quotient.mk J p=Ideal.Quotient.mk J _ at eqn
    rw [hp0,map_zero] at eqn
    rw [← slice_top w f e]
    exact h.leading _ (Ideal.Quotient.eq_zero_iff_mem.mp eqn.symm) e he (fun b hb => slice_bounded _ _ _ hb)

end LaClairInitial

namespace LaClairInitial

open LaClairPower LaClairFaces LaClairFaceRing LaClairPowerLift LaClairParameter LaClairWeights
open scoped BigOperators Classical
variable {V K : Type*} [Fintype V] [LinearOrder V] [Field K]
variable {J : Ideal (P0 V K)} {D : Faces V} {w : V → ℕ}

abbrev FamilyRing (J : Ideal (P0 V K)) (w : V → ℕ) := PT V K ⧸ RingHom.ker (genericEval J w)

noncomputable abbrev familyMk (J : Ideal (P0 V K)) (w : V → ℕ) :
    PT V K →+* FamilyRing J w := Ideal.Quotient.mk _

noncomputable def embed (J : Ideal (P0 V K)) (w : V → ℕ) :
    FamilyRing J w →+* Polynomial (R0 J) :=
  Ideal.Quotient.lift _ (genericEval J w) (fun _ hp => hp)

lemma embed_mk (J : Ideal (P0 V K)) (w : V → ℕ) (p : PT V K) :
    embed J w (familyMk J w p) = genericEval J w p := rfl

lemma embed_injective (J : Ideal (P0 V K)) (w : V → ℕ) : Function.Injective (embed J w) := by
  intro a b hab
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective b
  apply Ideal.Quotient.eq.mpr
  change genericEval J w (p-q)=0
  rw [map_sub,sub_eq_zero]
  exact hab

noncomputable def specialize (h : WeightedInitial J D w) : FamilyRing J w →+* RingOf D K :=
  Ideal.Quotient.lift _ (specialEval D) (fun p hp => kernel_le h hp)

lemma specialize_mk (h : WeightedInitial J D w) (f : PT V K) :
    specialize h (familyMk J w f) = specialEval D f := rfl

noncomputable def familyPart (J : Ideal (P0 V K)) (w : V → ℕ) (d : ℤ) :
    AddSubgroup (FamilyRing J w) where
  carrier := {a | ∀ s, (embed J w a).coeff s ∈ (quotientPieces V K J).part d}
  zero_mem' := by intro s; simp
  add_mem' := by
    intro a b ha hb s
    rw [map_add,Polynomial.coeff_add]
    exact ((quotientPieces V K J).part _).add_mem (ha s) (hb s)
  neg_mem' := by
    intro a ha s
    rw [map_neg,Polynomial.coeff_neg]
    exact ((quotientPieces V K J).part _).neg_mem (ha s)

noncomputable def familyPieces (J : Ideal (P0 V K)) (w : V → ℕ) : Pieces (FamilyRing J w) where
  part := familyPart J w
  one_mem := by
    intro s
    rw [map_one,Polynomial.coeff_one]
    split
    · exact (quotientPieces V K J).one_mem
    · exact ((quotientPieces V K J).part _).zero_mem
  mul_mem := by
    intro i j a b ha hb s
    rw [map_mul,Polynomial.coeff_mul]
    exact AddSubgroup.sum_mem _ (fun t _ => (quotientPieces V K J).mul_mem (ha t.1) (hb t.2))

noncomputable def familyScalar (J : Ideal (P0 V K)) (w : V → ℕ) : K →+* FamilyRing J w :=
  (familyMk J w).comp (MvPolynomial.C.comp Polynomial.C)

noncomputable def familyPoint (J : Ideal (P0 V K)) (w : V → ℕ) (v : V) : FamilyRing J w :=
  familyMk J w (MvPolynomial.X v)

lemma embed_scalar (J : Ideal (P0 V K)) (w : V → ℕ) (b : K) :
    embed J w (familyScalar J w b) = Polynomial.C (constMap J b) := by
  change genericEval J w (MvPolynomial.C (Polynomial.C b)) = _
  simp [genericEval]

lemma embed_point (J : Ideal (P0 V K)) (w : V → ℕ) (v : V) :
    embed J w (familyPoint J w v) = Polynomial.C (rawVar J v) * Polynomial.X^w v := by
  change genericEval J w (MvPolynomial.X v) = _
  simp [genericEval]

noncomputable def standardFrame (h : WeightedInitial J D w) : Frame D K (FamilyRing J w) where
  pieces := familyPieces J w
  scalar := familyScalar J w
  point := familyPoint J w
  reduce := specialize h
  scalar_degree b := by
    intro s
    rw [embed_scalar,Polynomial.coeff_C]
    split
    · exact ⟨MvPolynomial.C b,MvPolynomial.isHomogeneous_C V b,rfl⟩
    · exact ((quotientPieces V K J).part _).zero_mem
  point_degree v := by
    intro s
    rw [embed_point,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial]
    split
    · exact quotient_X_mem V K J v
    · exact ((quotientPieces V K J).part _).zero_mem
  reduce_scalar b := by
    change specialEval D (MvPolynomial.C (Polynomial.C b)) = _
    simp [specialEval,atZero]
  reduce_point v := by
    change specialEval D (MvPolynomial.X v) = _
    simp [specialEval,atZero,LaClairFaceRing.vars]

noncomputable def standardParam (h : WeightedInitial J D w) : Parameter (standardFrame h) where
  t := familyMk J w Tvar
  regular := by
    intro a b hab
    apply embed_injective J w
    have he := congrArg (embed J w) hab
    change embed J w (familyMk J w Tvar*a)=embed J w (familyMk J w Tvar*b) at he
    rw [map_mul,map_mul,embed_mk,generic_Tvar] at he
    exact Polynomial.isRegular_X.1 he
  degree_zero := by
    intro s
    rw [embed_mk,generic_Tvar,Polynomial.coeff_X]
    split
    · exact (quotientPieces V K J).one_mem
    · exact ((quotientPieces V K J).part _).zero_mem
  divide_degree := by
    intro d a ha s
    have he := ha (s+1)
    change (embed J w (familyMk J w Tvar*a)).coeff (s+1) ∈ _ at he
    rwa [map_mul,embed_mk,generic_Tvar,Polynomial.coeff_X_mul] at he
  special_zero := special_Tvar D
  special_ker := by
    intro b hb
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨g,hg⟩ := generic_div h f hb
    refine ⟨familyMk J w g,embed_injective J w ?_⟩
    change embed J w (familyMk J w f) = embed J w (familyMk J w Tvar * familyMk J w g)
    rw [map_mul,embed_mk,embed_mk,embed_mk,generic_Tvar,hg]
  special_degree := by
    intro d b hb
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact special_homogeneous h f d hb

lemma cost_bound (w : V → ℕ) (e : V →₀ ℕ) : cost w e ≤ (∑ v,w v)*e.degree := by
  rw [Finsupp.degree_eq_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  exact Nat.mul_le_mul_right _ (Finset.single_le_sum_of_canonicallyOrdered (f := w) (Finset.mem_univ v))

noncomputable def standardRescaling (h : WeightedInitial J D w) :
    Rescaling (standardParam h) (quotientPieces V K J) (rawVar J) where
  weight := w
  embed := embed J w
  injective := embed_injective J w
  parameter := generic_Tvar J w
  points := embed_point J w
  grades := fun hh => hh
  cover := by
    intro d
    refine ⟨(∑ v,w v)*d.toNat,?_⟩
    intro S b hb s hs
    obtain ⟨p,hp,rfl⟩ := hb
    have hmem : Ideal.Quotient.mk J p ∈ (quotientPieces V K J).part (d-S.card) := ⟨p,hp,rfl⟩
    have hcost (e : V →₀ ℕ) (he : e ∈ p.support) : cost w e ≤ s := by
      have hd : e.degree ≤ d.toNat := by
        cases hdiff : d-(S.card : ℤ) with
        | ofNat n =>
          rw [hdiff] at hp
          have hh : p.IsHomogeneous n := hp
          have hdeg : e.degree=n := by rw [Finsupp.degree_eq_weight_one]; exact hh (MvPolynomial.mem_support_iff.mp he)
          change d-(S.card : ℤ)=(n : ℤ) at hdiff
          omega
        | negSucc n =>
          rw [hdiff] at hp
          have heq : p=0 := hp
          simp [heq] at he
      exact (cost_bound w e).trans ((Nat.mul_le_mul_left _ hd).trans hs)
    have he := generic_homogenize J w s p hcost
    refine ⟨familyMk J w (homogenize w s p),?_,he⟩
    intro k
    rw [embed_mk,he,Polynomial.coeff_monomial]
    split
    · exact hmem
    · exact ((quotientPieces V K J).part _).zero_mem

theorem squarefree_regularity {J : Ideal (P0 V K)} {D : Faces V} {w : V → ℕ}
    (h : WeightedInitial J D w) (r : ℕ) :
    RegularityBound (quotientPieces V K J) (rawVar J) r ↔ Leray D K r :=
  regularity_iff_leray (standardRescaling h) r

end LaClairInitial

namespace LaClairInitial

open LaClairFaces LaClairFaceRing MvPolynomial
open scoped BigOperators Classical
variable {V K : Type*} [Fintype V] [LinearOrder V] [Field K]

def Standard (D : Faces V) (p : P0 V K) : Prop := ∀ e ∈ p.support, Good D e

noncomputable def combination (p : P0 V K) (N : (V →₀ ℕ) → P0 V K) : P0 V K :=
  ∑ e ∈ p.support,C (p.coeff e) * N e

lemma combination_coeff (p : P0 V K) (N : (V →₀ ℕ) → P0 V K) (b : V →₀ ℕ) :
    (combination p N).coeff b = ∑ e ∈ p.support,p.coeff e * (N e).coeff b := by
  simp [combination,coeff_sum,coeff_C_mul]

lemma combination_support (p : P0 V K) (N : (V →₀ ℕ) → P0 V K) (b : V →₀ ℕ)
    (h : b ∈ (combination p N).support) : ∃ e ∈ p.support,b ∈ (N e).support := by
  by_contra! hn
  apply (mem_support_iff.mp h)
  rw [combination_coeff]
  exact Finset.sum_eq_zero (fun e he => by rw [notMem_support_iff.mp (hn e he),mul_zero])

lemma combination_congr (J : Ideal (P0 V K)) (p : P0 V K) (N : (V →₀ ℕ) → P0 V K)
    (h : ∀ e ∈ p.support, Ideal.Quotient.mk J (N e)=Ideal.Quotient.mk J (monomial e 1)) :
    Ideal.Quotient.mk J (combination p N) = Ideal.Quotient.mk J p := by
  conv_rhs => rw [p.as_sum,map_sum]
  rw [combination,map_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [map_mul,h e he,← map_mul,C_mul_monomial,mul_one]

structure Straightening (J : Ideal (P0 V K)) (D : Faces V) (w : V → ℕ) : Prop where
  independent : ∀ p ∈ J, Standard D p → p=0
  lower : ∀ e, ¬ Good D e → ∃ p : P0 V K,
    Ideal.Quotient.mk J p = Ideal.Quotient.mk J (monomial e 1) ∧
    ∀ b ∈ p.support, cost w b < cost w e
  homogeneous : ∀ p ∈ J, ∀ d : ℕ, homogeneousComponent d p ∈ J

variable {D : Faces V} {J : Ideal (P0 V K)} {w : V → ℕ}

lemma standard_representative (h : Straightening J D w) (a : V →₀ ℕ) :
    ∃ g : P0 V K, Standard D g ∧ Ideal.Quotient.mk J g = Ideal.Quotient.mk J (monomial a 1) ∧
      (Good D a → g=monomial a 1) ∧ (¬ Good D a → ∀ b ∈ g.support,cost w b < cost w a) := by
  induction ha : cost w a using Nat.strong_induction_on generalizing a with
  | h k ih =>
    by_cases hg : Good D a
    · refine ⟨monomial a 1,?_,rfl,fun _ => rfl,fun hn => (hn hg).elim⟩
      intro e he
      have heq : e=a := by simpa [eq_comm] using he
      rwa [heq]
    · obtain ⟨p,hp,hw⟩ := h.lower a hg
      have hn (e : V →₀ ℕ) : ∃ n : P0 V K, e ∈ p.support →
          Standard D n ∧ Ideal.Quotient.mk J n=Ideal.Quotient.mk J (monomial e 1) ∧
            ∀ b ∈ n.support,cost w b ≤ cost w e := by
        by_cases he : e ∈ p.support
        · obtain ⟨n,hs,hn,hg',hb⟩ := ih (cost w e) (ha ▸ hw e he) e rfl
          refine ⟨n,fun _ => ⟨hs,hn,?_⟩⟩
          intro b hh
          by_cases hgood : Good D e
          · rw [hg' hgood] at hh
            have heq : b=e := by simpa [eq_comm] using hh
            simp [heq]
          · exact (hb hgood b hh).le
        · exact ⟨0,fun hh => (he hh).elim⟩
      choose N hN using hn
      refine ⟨combination p N,?_,(combination_congr J p N (fun e he => (hN e he).2.1)).trans hp,
        fun hh => (hg hh).elim,?_⟩
      · intro b hb
        obtain ⟨e,he,hbe⟩ := combination_support p N b hb
        exact (hN e he).1 b hbe
      · intro _ b hb
        obtain ⟨e,he,hbe⟩ := combination_support p N b hb
        exact ((hN e he).2.2 b hbe).trans_lt (ha ▸ hw e he)

theorem weighted_of_straightening (h : Straightening J D w) : WeightedInitial J D w where
  lower := h.lower
  homogeneous := h.homogeneous
  leading := by
    intro p hp a ha hmax
    choose N hs hn hg hb using standard_representative h
    have hclass := combination_congr J p N (fun e _ => hn e)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp] at hclass
    have hzero := h.independent _ (Ideal.Quotient.eq_zero_iff_mem.mp hclass) (fun b hbe => by
      obtain ⟨e,_,he⟩ := combination_support p N b hbe
      exact hs e b he)
    by_cases hap : a ∈ p.support
    · have hc := congrArg (coeff a) hzero
      rw [combination_coeff,Finset.sum_eq_single a,hg a ha,coeff_monomial,if_pos rfl,mul_one,coeff_zero] at hc
      · exact hc
      · intro e he hne
        by_cases hgood : Good D e
        · simp [hg e hgood,coeff_monomial,hne]
        · have hn' : a ∉ (N e).support := fun hh => (not_lt_of_ge (hmax e he)) (hb e hgood a hh)
          simp [notMem_support_iff.mp hn']
      · exact fun hn => (hn hap).elim
    · exact notMem_support_iff.mp hap

end LaClairInitial

/- Change of field and colored graph initial ideals. -/

namespace LaClairExtension

open LaClairPower LaClairKoszul MvPolynomial
open scoped BigOperators Classical
variable {V K L : Type*} [Fintype V] [LinearOrder V] [Field K] [Field L] [Algebra K L]

noncomputable abbrev inc : MvPolynomial V K →+* MvPolynomial V L := MvPolynomial.map (algebraMap K L)

noncomputable def coeffMap {A B : Type*} [Field A] [Field B] (f : A →+ B) :
    MvPolynomial V A →+ MvPolynomial V B where
  toFun := AddMonoidAlgebra.map f
  map_zero' := AddMonoidAlgebra.map_zero f
  map_add' := AddMonoidAlgebra.map_add f

lemma coeff_coeffMap {A B : Type*} [Field A] [Field B] (f : A →+ B) (p : MvPolynomial V A)
    (e : V →₀ ℕ) : (coeffMap f p).coeff e = f (p.coeff e) := rfl

lemma coeffMap_degree {A B : Type*} [Field A] [Field B] (f : A →+ B) {p : MvPolynomial V A}
    {d : ℤ} (hp : p ∈ (polyPieces V A).part d) : coeffMap f p ∈ (polyPieces V B).part d := by
  cases d with
  | ofNat n =>
    change p.IsHomogeneous n at hp
    change (coeffMap f p).IsHomogeneous n
    intro e he
    exact hp (fun hh => he (by rw [coeff_coeffMap,hh,map_zero]))
  | negSucc n =>
    have hz : p=0 := hp
    simp [hz]

lemma coeffMap_inc (p : MvPolynomial V K) :
    coeffMap (algebraMap K L).toAddMonoidHom p = inc p := by
  ext e
  simp [coeff_coeffMap,inc,coeff_map]

lemma coeffMap_inc_mul (f : L →ₗ[K] K) (p : MvPolynomial V K) (q : MvPolynomial V L) :
    coeffMap f.toAddMonoidHom (inc p * q) = p * coeffMap f.toAddMonoidHom q := by
  ext e
  simp only [coeff_coeffMap,coeff_mul,inc,coeff_map,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change f ((algebraMap K L) (p.coeff j.1) * q.coeff j.2) = p.coeff j.1 * f (q.coeff j.2)
  simpa [Algebra.smul_def] using f.map_smul (p.coeff j.1) (q.coeff j.2)

lemma coeffMap_extended_mem (f : L →ₗ[K] K) (J : Ideal (MvPolynomial V K))
    {p : MvPolynomial V L} (hp : p ∈ J.map inc) : coeffMap f.toAddMonoidHom p ∈ J := by
  suffices hh : ∀ g, coeffMap f.toAddMonoidHom (g*p) ∈ J by simpa using hh 1
  change p ∈ Ideal.span (inc '' (J : Set (MvPolynomial V K))) at hp
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨a,ha,rfl⟩ := hq
    intro g
    rw [mul_comm,coeffMap_inc_mul]
    exact J.mul_mem_right _ ha
  | zero => intro g; simp
  | add p q hp hq ihp ihq => intro g; rw [mul_add,map_add]; exact J.add_mem (ihp g) (ihq g)
  | smul r p hp ih => intro g; rw [smul_eq_mul,← mul_assoc]; exact ih (g*r)

noncomputable def coeffCube {A B : Type*} [Field A] [Field B] (f : A →+ B)
    (z : Cube V (MvPolynomial V A)) : Cube V (MvPolynomial V B) := fun S => coeffMap f (z S)

lemma coeffCube_chain {A B : Type*} [Field A] [Field B] (f : A →+ B) {d i : ℤ}
    {z : Cube V (MvPolynomial V A)} (hz : Chain (polyPieces V A) 1 d i z) :
    Chain (polyPieces V B) 1 d i (coeffCube f z) := by
  intro S
  exact ⟨coeffMap_degree _ (hz S).1,fun hh => by simp [coeffCube,(hz S).2 hh]⟩

lemma coeffCube_diff (f : L →ₗ[K] K) (z : Cube V (MvPolynomial V L)) :
    coeffCube f.toAddMonoidHom (diff MvPolynomial.X z) = diff MvPolynomial.X (coeffCube f.toAddMonoidHom z) := by
  funext S
  change coeffMap f.toAddMonoidHom (boundary MvPolynomial.X z S) = boundary _ _ S
  simp only [boundary,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : inc (sign (R := MvPolynomial V K) S j * MvPolynomial.X j) =
      sign (R := MvPolynomial V L) S j * MvPolynomial.X j := by simp [inc,sign]
  rw [← he,coeffMap_inc_mul]
  rfl

def PolyExact (J : Ideal (MvPolynomial V K)) (d i : ℤ) : Prop :=
  ∀ z : Cube V (MvPolynomial V K), Chain (polyPieces V K) 1 d i z →
    (∀ S, diff MvPolynomial.X z S ∈ J) →
    ∃ b : Cube V (MvPolynomial V K), Chain (polyPieces V K) 1 d (i+1) b ∧
      ∀ S, z S - diff MvPolynomial.X b S ∈ J

theorem polyExact_iff (J : Ideal (MvPolynomial V K)) (d i : ℤ) :
    PolyExact J d i ↔ ExactIn (quotientPieces V K J) 1 (fun v => Ideal.Quotient.mk J (X v)) d i := by
  let h := Ideal.Quotient.mk J
  constructor
  · intro he z hz hc
    obtain ⟨p,hp,hpz⟩ := (chain_image_iff (polyPieces V K) h _ _ _ z).mp hz
    have hcycle : ∀ S, diff X p S ∈ J := by
      intro S
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have hn := map_diff h X p
      rw [hpz,hc] at hn
      exact congrFun hn S
    obtain ⟨b,hb,heb⟩ := he p hp hcycle
    refine ⟨fun S => h (b S),(chain_image_iff _ _ _ _ _ _).mpr ⟨b,hb,rfl⟩,?_⟩
    rw [← map_diff,← hpz]
    exact funext (fun S => (Ideal.Quotient.eq.mpr (heb S)).symm)
  · intro he z hz hc
    have hc' : diff (fun v => h (X v)) (fun S => h (z S))=0 := by
      rw [← map_diff]
      exact funext (fun S => Ideal.Quotient.eq_zero_iff_mem.mpr (hc S))
    obtain ⟨b,hb,heb⟩ := he _ ((chain_image_iff _ _ _ _ _ _).mpr ⟨z,hz,rfl⟩) hc'
    obtain ⟨t,ht,rfl⟩ := (chain_image_iff (polyPieces V K) h _ _ _ _).mp hb
    rw [← map_diff] at heb
    exact ⟨t,ht,fun S => Ideal.Quotient.eq.mp (congrFun heb S).symm⟩

end LaClairExtension

namespace LaClairExtension

open LaClairPower LaClairKoszul MvPolynomial
open scoped BigOperators Classical
variable {V K L : Type*} [Fintype V] [LinearOrder V] [Field K] [Field L] [Algebra K L]

noncomputable def extendCube (z : Cube V (MvPolynomial V K)) : Cube V (MvPolynomial V L) :=
  fun S => inc (z S)

lemma extend_chain {d i : ℤ} {z : Cube V (MvPolynomial V K)} (hz : Chain (polyPieces V K) 1 d i z) :
    Chain (polyPieces V L) 1 d i (extendCube z) := by
  have he : coeffCube (algebraMap K L).toAddMonoidHom z=extendCube z :=
    funext (fun S => coeffMap_inc (z S))
  rw [← he]
  exact coeffCube_chain _ hz

lemma extend_diff (z : Cube V (MvPolynomial V K)) :
    extendCube (L := L) (diff X z) = diff X (extendCube z) := by
  have hh := map_diff (inc (K := K) (L := L)) X z
  change (fun S => inc (diff X z S)) = diff X (fun S => inc (z S))
  simpa only [inc,MvPolynomial.map_X] using hh

lemma retract_extend (f : L →ₗ[K] K) (hf : ∀ b, f (algebraMap K L b)=b) (p : MvPolynomial V K) :
    coeffMap f.toAddMonoidHom (inc p) = p := by
  ext e
  simpa [coeff_coeffMap,inc,coeff_map] using hf (p.coeff e)

theorem exact_descends (J : Ideal (MvPolynomial V K)) (d i : ℤ)
    (he : PolyExact (J.map (inc (L := L))) d i) : PolyExact J d i := by
  obtain ⟨f,hf⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  have hleft (b : K) : f (algebraMap K L b)=b := LinearMap.congr_fun hf b
  intro z hz hc
  have hcycle (S : Finset V) : diff X (extendCube (L := L) z) S ∈ J.map inc := by
    rw [← extend_diff]
    exact Ideal.mem_map_of_mem _ (hc S)
  obtain ⟨b,hb,heb⟩ := he _ (extend_chain hz) hcycle
  refine ⟨coeffCube f.toAddMonoidHom b,coeffCube_chain _ hb,fun S => ?_⟩
  have hh := coeffMap_extended_mem f J (heb S)
  rw [map_sub,show extendCube z S=inc (z S) from rfl,retract_extend f hleft] at hh
  rwa [← coeffCube_diff]

noncomputable def keys {I : Type*} (B : Module.Basis I K L) (z : Cube V (MvPolynomial V L)) :
    Finset I :=
  Finset.univ.biUnion fun S => (z S).support.biUnion fun e => (B.repr ((z S).coeff e)).support

lemma keys_cover {I : Type*} (B : Module.Basis I K L) (z : Cube V (MvPolynomial V L))
    (S : Finset V) (e : V →₀ ℕ) : (B.repr ((z S).coeff e)).support ⊆ keys B z := by
  by_cases hh : e ∈ (z S).support
  · intro j hj
    exact Finset.mem_biUnion.mpr ⟨S,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨e,hh,hj⟩⟩
  · simp [notMem_support_iff.mp hh]

lemma scalars_reassemble {I : Type*} (B : Module.Basis I K L) (y : L) (s : Finset I)
    (hs : (B.repr y).support ⊆ s) : ∑ j ∈ s,B j * algebraMap K L (B.coord j y)=y := by
  have he := B.linearCombination_repr y
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at he
  change ∑ j ∈ s,B j * algebraMap K L (B.repr y j)=y
  rw [← Finset.sum_subset hs (fun j _ hj => by rw [Finsupp.notMem_support_iff.mp hj,map_zero,mul_zero])]
  simpa [Algebra.smul_def,mul_comm] using he

lemma reassemble {I : Type*} (B : Module.Basis I K L) (z : Cube V (MvPolynomial V L))
    (S : Finset V) : ∑ j ∈ keys B z,
      C (B j) * inc (coeffMap (B.coord j).toAddMonoidHom (z S)) = z S := by
  ext e
  simpa [coeff_sum,coeff_C_mul,inc,coeff_map,coeff_coeffMap] using
    scalars_reassemble B ((z S).coeff e) (keys B z) (keys_cover B z S e)

theorem exact_ascends (J : Ideal (MvPolynomial V K)) (d i : ℤ) (he : PolyExact J d i) :
    PolyExact (J.map (inc (L := L))) d i := by
  intro z hz hc
  let B := Module.Basis.ofVectorSpace K L
  have h (j : Module.Basis.ofVectorSpaceIndex K L) : ∃ b : Cube V (MvPolynomial V K),
      Chain (polyPieces V K) 1 d (i+1) b ∧
      ∀ S, coeffMap (B.coord j).toAddMonoidHom (z S)-diff X b S ∈ J := by
    apply he _ (coeffCube_chain _ hz)
    intro S
    rw [← coeffCube_diff]
    exact coeffMap_extended_mem _ _ (hc S)
  choose b hb heb using h
  let s := keys B z
  let w (j : Module.Basis.ofVectorSpaceIndex K L) : Cube V (MvPolynomial V L) :=
    (C (B j) : MvPolynomial V L) • extendCube (L := L) (b j)
  have hw (j) : Chain (polyPieces V L) 1 d (i+1) (w j) :=
    chain_scalar (MvPolynomial.isHomogeneous_C V (B j)) (extend_chain (hb j))
  refine ⟨∑ j ∈ s,w j,?_,?_⟩
  · intro S
    rw [Finset.sum_apply]
    exact ⟨AddSubgroup.sum_mem _ (fun j _ => (hw j S).1),
      fun hh => Finset.sum_eq_zero (fun j _ => (hw j S).2 hh)⟩
  · intro S
    have hdiff (j) : diff X (w j) S=C (B j)*inc (diff X (b j) S) := by
      change (diff X) (C (B j) • extendCube (b j)) S = _
      rw [map_smul,← extend_diff]
      rfl
    have heq : z S - diff X (∑ j ∈ s,w j) S =
        ∑ j ∈ s,C (B j)*inc (coeffMap (B.coord j).toAddMonoidHom (z S)-diff X (b j) S) := by
      calc
        _ = (∑ j ∈ s,C (B j)*inc (coeffMap (B.coord j).toAddMonoidHom (z S))) -
            diff X (∑ j ∈ s,w j) S :=
          congrArg (fun p => p-diff X (∑ j ∈ s,w j) S) (reassemble B z S).symm
        _ = _ := by
          simp only [map_sum,Finset.sum_apply,hdiff,map_sub,mul_sub,Finset.sum_sub_distrib]
    rw [heq]
    exact Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (heb j S)))

theorem field_extension_bound (J : Ideal (MvPolynomial V K)) (r : ℤ) :
    (∀ d i : ℤ, r+i<d → PolyExact J d i) ↔
      (∀ d i : ℤ, r+i<d → PolyExact (J.map (inc (L := L))) d i) :=
  ⟨fun h d i hb => exact_ascends J d i (h d i hb),fun h d i hb => exact_descends J d i (h d i hb)⟩

end LaClairExtension

/- Component allocation lemmas from the owner's agent u3. -/
namespace BoundedTokenTransport

open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def excess (k l : V → ℕ) : ℕ := ∑ i, (k i - l i)

def move (k : V → ℕ) (u v : V) (i : V) : ℕ :=
  if i = u then k u - 1 else if i = v then k v + 1 else k i

def Step (a : V → ℕ) (k q : V → ℕ) : Prop :=
  ∃ u v, u ≠ v ∧ 0 < k u ∧ k v < a v ∧ q = move k u v

lemma sum_two (f : V → ℕ) (u v : V) (hne : u ≠ v) :
    (∑ i, f i) = f u + f v + ∑ i ∈ (Finset.univ.erase u).erase v, f i := by
  have hu := Finset.add_sum_erase Finset.univ f (Finset.mem_univ u)
  have hv := Finset.add_sum_erase (Finset.univ.erase u) f
    (show v ∈ Finset.univ.erase u by simp [hne.symm])
  calc
    _ = f u + ∑ i ∈ Finset.univ.erase u, f i := hu.symm
    _ = f u + (f v + ∑ i ∈ (Finset.univ.erase u).erase v, f i) := by rw [hv]
    _ = _ := by omega

lemma sum_change_two (f g : V → ℕ) (u v : V) (hne : u ≠ v)
    (hoff : ∀ i, i ≠ u → i ≠ v → f i = g i) :
    (∑ i, f i) + g u + g v = (∑ i, g i) + f u + f v := by
  have he : (∑ i ∈ (Finset.univ.erase u).erase v, f i) =
      ∑ i ∈ (Finset.univ.erase u).erase v, g i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hoff i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      (Finset.mem_erase.mp hi).1
  rw [sum_two f u v hne, sum_two g u v hne, he]
  omega

lemma move_sum (k : V → ℕ) (u v : V) (hne : u ≠ v) (hu : 0 < k u) :
    (∑ i, move k u v i) = ∑ i, k i := by
  have h := sum_change_two (move k u v) k u v hne
    (by intro i hiu hiv; simp [move, hiu, hiv])
  have hmu : move k u v u = k u - 1 := by simp [move]
  have hmv : move k u v v = k v + 1 := by simp [move, hne.symm]
  rw [hmu, hmv] at h
  omega

lemma move_excess (k l : V → ℕ) (u v : V) (hne : u ≠ v)
    (hu : l u < k u) (hv : k v < l v) :
    excess (move k u v) l + 1 = excess k l := by
  have h := sum_change_two (fun i => move k u v i - l i)
    (fun i => k i - l i) u v hne
    (by intro i hiu hiv; simp [move, hiu, hiv])
  change excess (move k u v) l + (k u - l u) + (k v - l v) =
    excess k l + (move k u v u - l u) + (move k u v v - l v) at h
  have hmu : move k u v u = k u - 1 := by simp [move]
  have hmv : move k u v v = k v + 1 := by simp [move, hne.symm]
  rw [hmu, hmv] at h
  omega

lemma move_bounded (a k : V → ℕ) (u v : V) (hne : u ≠ v)
    (hk : ∀ i, k i ≤ a i) (hv : k v < a v) :
    ∀ i, move k u v i ≤ a i := by
  intro i
  by_cases hiu : i = u
  · subst i
    simpa [move] using (Nat.sub_le (k u) 1).trans (hk u)
  · by_cases hiv : i = v
    · subst i
      simpa [move, hne.symm] using Nat.succ_le_of_lt hv
    · simpa only [move, if_neg hiu, if_neg hiv] using hk i

theorem connected_allocations (a k l : V → ℕ)
    (hk : ∀ i, k i ≤ a i) (hl : ∀ i, l i ≤ a i)
    (hsum : (∑ i, k i) = ∑ i, l i) :
    Relation.ReflTransGen (Step a) k l := by
  classical
  have go : ∀ d : ℕ, ∀ q : V → ℕ, excess q l = d →
      (∀ i, q i ≤ a i) → (∑ i, q i) = (∑ i, l i) →
      Relation.ReflTransGen (Step a) q l := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro q hd hq hs
      by_cases hz : d = 0
      · have hle : ∀ i, q i ≤ l i := by
          intro i
          have hh : q i - l i ≤ excess q l :=
            by simpa only [excess] using
              (Finset.single_le_sum (fun j _ => Nat.zero_le (q j - l j)) (Finset.mem_univ i))
          omega
        have he := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hs
        have hfun : q = l := funext fun i => he i (Finset.mem_univ i)
        rw [hfun]
      · have hex : ∃ u, l u < q u := by
          by_contra hn
          push Not at hn
          have he : excess q l = 0 := by
            unfold excess
            apply Finset.sum_eq_zero
            intro i hi
            exact Nat.sub_eq_zero_of_le (hn i)
          omega
        obtain ⟨u, hu⟩ := hex
        have hexv : ∃ v, q v < l v := by
          by_contra hn
          push Not at hn
          have hh := Finset.sum_lt_sum (fun i _ => hn i)
            (show ∃ i ∈ (Finset.univ : Finset V), l i < q i from ⟨u, Finset.mem_univ u, hu⟩)
          omega
        obtain ⟨v, hv⟩ := hexv
        have hne : u ≠ v := by intro he; subst v; omega
        have hpos : 0 < q u := by omega
        have hcap : q v < a v := hv.trans_le (hl v)
        have hdec := move_excess q l u v hne hu hv
        have hlt : excess (move q u v) l < d := by omega
        have hrec := ih _ hlt (move q u v) rfl
          (move_bounded a q u v hne hq hcap) ((move_sum q u v hne hpos).trans hs)
        exact (Relation.ReflTransGen.single ⟨u, v, hne, hpos, hcap, rfl⟩).trans hrec
  exact go (excess k l) k rfl hk hsum

end BoundedTokenTransport


/- Own auxiliary for the component-count model of the binomial quotient.
   It is not a solution of the regularity conjecture.
   The root's exact ideal definition was formalized by @AkiRA-COM-FP #52820. -/
namespace LaClairPath
variable {V R : Type*} [CommRing R]

def minor (x y : V → R) (u v : V) : R := x u * y v - x v * y u

def ChainTo (G : SimpleGraph V) : V → List V → V → Prop
  | u, [], v => G.Adj u v
  | u, w :: rest, v => G.Adj u w ∧ ChainTo G w rest v

def weight (x y : V → R) (choice : V → Bool) (middle : List V) : R :=
  (middle.map (fun w => if choice w then x w else y w)).prod

theorem path_minor_mem (G : SimpleGraph V) (x y : V → R) (J : Ideal R)
    (hJ : ∀ u v, G.Adj u v → minor x y u v ∈ J)
    (choice : V → Bool) (middle : List V) (u v : V)
    (hpath : ChainTo G u middle v) :
    weight x y choice middle * minor x y u v ∈ J := by
  induction middle generalizing u with
  | nil => simpa [weight] using hJ u v hpath
  | cons w rest ih =>
    obtain ⟨huw, hrest⟩ := hpath
    have htail := ih w hrest
    have hedge := hJ u w huw
    cases hc : choice w
    · have hh : y u * (weight x y choice rest * minor x y w v) +
          (weight x y choice rest * y v) * minor x y u w ∈ J :=
        J.add_mem (J.mul_mem_left _ htail) (J.mul_mem_left _ hedge)
      convert hh using 1 <;> simp only [weight, List.map_cons, List.prod_cons, hc] <;>
        simp only [Bool.false_eq_true, ↓reduceIte, minor] <;> ring
    · have hh : x u * (weight x y choice rest * minor x y w v) +
          (weight x y choice rest * x v) * minor x y u w ∈ J :=
        J.add_mem (J.mul_mem_left _ htail) (J.mul_mem_left _ hedge)
      convert hh using 1 <;> simp only [weight, List.map_cons, List.prod_cons, hc] <;>
        simp only [↓reduceIte, minor] <;> ring

def edgeIdeal (G : SimpleGraph V) (x y : V → R) : Ideal R :=
  Ideal.span {f | ∃ u v, G.Adj u v ∧ f = minor x y u v}

theorem path_minor_span (G : SimpleGraph V) (x y : V → R)
    (choice : V → Bool) (middle : List V) (u v : V)
    (hpath : ChainTo G u middle v) :
    weight x y choice middle * minor x y u v ∈ edgeIdeal G x y := by
  apply path_minor_mem G x y (edgeIdeal G x y) _ choice middle u v hpath
  intro a b hab
  exact Ideal.subset_span ⟨a, b, hab, rfl⟩

end LaClairPath

namespace LaClairMonomial

open scoped BigOperators
variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

def allocation (x y : V → R) (a k : V → ℕ) : R :=
  ∏ i, (x i ^ k i * y i ^ (a i - k i))

def residueTerm (x y : V → R) (a k : V → ℕ) (u v i : V) : R :=
  x i ^ (k i - if i = u then 1 else 0) *
    y i ^ ((a i - k i) - if i = v then 1 else 0)

def residue (x y : V → R) (a k : V → ℕ) (u v : V) : R :=
  ∏ i, residueTerm x y a k u v i

lemma peel_product (f r : V → R) (u v : V) (c d : R)
    (h : ∀ i, f i = (if i = u then c else 1) *
      (if i = v then d else 1) * r i) :
    (∏ i, f i) = c * d * ∏ i, r i := by
  calc
    _ = ∏ i, ((if i = u then c else 1) * (if i = v then d else 1) * r i) :=
      Finset.prod_congr rfl (fun i _ => h i)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      simp

lemma allocation_peel (x y : V → R) (a k : V → ℕ) (u v : V)
    (hne : u ≠ v) (hu : 0 < k u) (hv : k v < a v) :
    allocation x y a k = x u * y v * residue x y a k u v := by
  apply peel_product (fun i => x i ^ k i * y i ^ (a i - k i))
    (residueTerm x y a k u v) u v (x u) (y v)
  intro i
  by_cases hiu : i = u
  · subst i
    have hp : x u ^ k u = x u * x u ^ (k u - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    simp [residueTerm, hne, hp, mul_assoc]
  · by_cases hiv : i = v
    · subst i
      have hp : y v ^ (a v - k v) = y v * y v ^ (a v - k v - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      simp [residueTerm, hne.symm, hp, mul_assoc, mul_left_comm, mul_comm]
    · simp [residueTerm, hiu, hiv]

lemma move_allocation_peel (x y : V → R) (a k : V → ℕ) (u v : V)
    (hne : u ≠ v) (hk : ∀ i, k i ≤ a i) (hu : 0 < k u) (hv : k v < a v) :
    allocation x y a (BoundedTokenTransport.move k u v) =
      y u * x v * residue x y a k u v := by
  apply peel_product
    (fun i => x i ^ BoundedTokenTransport.move k u v i *
      y i ^ (a i - BoundedTokenTransport.move k u v i))
    (residueTerm x y a k u v) u v (y u) (x v)
  intro i
  by_cases hiu : i = u
  · subst i
    have he : a u - (k u - 1) = (a u - k u) + 1 := by have h := hk u; omega
    simp [BoundedTokenTransport.move, residueTerm, hne, he, pow_succ,
      mul_assoc, mul_left_comm, mul_comm]
  · by_cases hiv : i = v
    · subst i
      have he : a v - (k v + 1) = (a v - k v) - 1 := by omega
      simp [BoundedTokenTransport.move, residueTerm, hne.symm, he, pow_succ,
        mul_assoc, mul_left_comm, mul_comm]
    · simp [BoundedTokenTransport.move, residueTerm, hiu, hiv]

theorem allocation_move_difference (x y : V → R) (a k : V → ℕ) (u v : V)
    (hne : u ≠ v) (hk : ∀ i, k i ≤ a i) (hu : 0 < k u) (hv : k v < a v) :
    allocation x y a k - allocation x y a (BoundedTokenTransport.move k u v) =
      LaClairPath.minor x y u v * residue x y a k u v := by
  rw [allocation_peel x y a k u v hne hu hv,
    move_allocation_peel x y a k u v hne hk hu hv]
  unfold LaClairPath.minor
  ring


def choice (k : V → ℕ) (i : V) : Bool := decide (0 < k i)

theorem path_weight_dvd_residue (x y : V → R) (a k : V → ℕ) (u v : V)
    (middle : List V) (hn : middle.Nodup) (hu : u ∉ middle) (hv : v ∉ middle)
    (ha : ∀ i ∈ middle, 0 < a i) :
    LaClairPath.weight x y (choice k) middle ∣ residue x y a k u v := by
  let f : V → R := fun i => if choice k i then x i else y i
  have hlocal : ∀ i ∈ middle.toFinset, f i ∣ residueTerm x y a k u v i := by
    intro i hi
    have him : i ∈ middle := List.mem_toFinset.mp hi
    have hiu : i ≠ u := by intro h; subst i; exact hu him
    have hiv : i ≠ v := by intro h; subst i; exact hv him
    simp only [residueTerm, if_neg hiu, if_neg hiv, Nat.sub_zero]
    by_cases hk : 0 < k i
    · have hp : x i ^ k i = x i * x i ^ (k i - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      refine ⟨x i ^ (k i - 1) * y i ^ (a i - k i), ?_⟩
      simp [f, choice, hk, hp, mul_assoc]
    · have hz : k i = 0 := by omega
      have hp : y i ^ a i = y i * y i ^ (a i - 1) := by
        rw [← pow_succ']
        congr 1
        have hpos := ha i him
        omega
      refine ⟨y i ^ (a i - 1), ?_⟩
      simp [f, choice, hk, hz, hp]
  have hprod := Finset.prod_dvd_prod_of_dvd f (residueTerm x y a k u v) hlocal
  have hall : (∏ i ∈ middle.toFinset, residueTerm x y a k u v i) ∣
      residue x y a k u v := by
    refine ⟨∏ i ∈ middle.toFinsetᶜ, residueTerm x y a k u v i, ?_⟩
    exact (Finset.prod_mul_prod_compl middle.toFinset (residueTerm x y a k u v)).symm
  change (middle.map f).prod ∣ residue x y a k u v
  rw [← List.prod_toFinset f hn]
  exact hprod.trans hall

theorem allocation_move_mem (G : SimpleGraph V) (x y : V → R) (J : Ideal R)
    (hJ : ∀ i j, G.Adj i j → LaClairPath.minor x y i j ∈ J)
    (a k : V → ℕ) (u v : V) (hne : u ≠ v) (hk : ∀ i, k i ≤ a i)
    (hu : 0 < k u) (hv : k v < a v)
    (middle : List V) (hpath : LaClairPath.ChainTo G u middle v)
    (hn : middle.Nodup) (hum : u ∉ middle) (hvm : v ∉ middle)
    (ha : ∀ i ∈ middle, 0 < a i) :
    allocation x y a k - allocation x y a (BoundedTokenTransport.move k u v) ∈ J := by
  have hdvd := path_weight_dvd_residue x y a k u v middle hn hum hvm ha
  obtain ⟨factor, hfactor⟩ := hdvd
  have hp := LaClairPath.path_minor_mem G x y J hJ (choice k) middle u v hpath
  have hm := J.mul_mem_left factor hp
  rw [allocation_move_difference x y a k u v hne hk hu hv, hfactor]
  convert hm using 1 <;> ring

end LaClairMonomial

namespace LaClairMonomial

open scoped BigOperators
variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

theorem allocation_sub_mem_of_paths (G : SimpleGraph V) (x y : V → R) (J : Ideal R)
    (hJ : ∀ i j, G.Adj i j → LaClairPath.minor x y i j ∈ J)
    (a k l : V → ℕ)
    (hpaths : ∀ u v, u ≠ v → ∃ middle : List V,
      LaClairPath.ChainTo G u middle v ∧ middle.Nodup ∧
        u ∉ middle ∧ v ∉ middle ∧ ∀ i ∈ middle, 0 < a i)
    (hk : ∀ i, k i ≤ a i) (hl : ∀ i, l i ≤ a i)
    (hsum : (∑ i, k i) = ∑ i, l i) :
    allocation x y a k - allocation x y a l ∈ J := by
  have ht := BoundedTokenTransport.connected_allocations a k l hk hl hsum
  have hclosed : ∀ q : V → ℕ,
      Relation.ReflTransGen (BoundedTokenTransport.Step a) k q →
      (∀ i, q i ≤ a i) ∧ allocation x y a k - allocation x y a q ∈ J := by
    intro q hq
    induction hq with
    | refl =>
        refine ⟨hk, ?_⟩
        simp
    | @tail q r htr hstep ih =>
        rcases hstep with ⟨u, v, hne, hpos, hcap, rfl⟩
        obtain ⟨middle, hpath, hn, hum, hvm, ha⟩ := hpaths u v hne
        refine ⟨BoundedTokenTransport.move_bounded a q u v hne ih.1 hcap, ?_⟩
        have hm := J.add_mem ih.2
          (allocation_move_mem G x y J hJ a q u v hne ih.1 hpos hcap
            middle hpath hn hum hvm ha)
        convert hm using 1 <;> ring
  exact (hclosed l ht).2

end LaClairMonomial

namespace LaClairMonomial

open SimpleGraph
open scoped BigOperators
variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

lemma chain_after_edge (G : SimpleGraph V) {w v : V} (p : G.Walk w v) :
    ∀ u, G.Adj u w → LaClairPath.ChainTo G u p.support.dropLast v := by
  induction p with
  | nil =>
      intro u h
      simpa [LaClairPath.ChainTo] using h
  | @cons w z v h p ih =>
      intro u hu
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil p.support_ne_nil]
      exact ⟨hu, ih w h⟩

lemma active_clean_chain (G : SimpleGraph V) (hG : G.Preconnected)
    (a : V → ℕ) (ha : ∀ i, 0 < a i) (u v : V) (hne : u ≠ v) :
    ∃ middle : List V, LaClairPath.ChainTo G u middle v ∧ middle.Nodup ∧
      u ∉ middle ∧ v ∉ middle ∧ ∀ i ∈ middle, 0 < a i := by
  classical
  obtain ⟨p⟩ := hG u v
  let q : G.Walk u v := p.toPath.val
  have hq : q.IsPath := p.toPath.property
  obtain ⟨w, huw, t, hqt⟩ := Walk.exists_eq_cons_of_ne hne q
  have hq' : (Walk.cons huw t).IsPath := hqt ▸ hq
  have ht : t.IsPath := (Walk.cons_isPath_iff huw t).mp hq' |>.1
  have huout : u ∉ t.support := (Walk.cons_isPath_iff huw t).mp hq' |>.2
  have hs : (t.support.dropLast ++ [v]).Nodup := by
    rw [Walk.dropLast_support_concat]
    exact ht.support_nodup
  have hparts := List.nodup_append.mp hs
  have hsub : t.support.dropLast ⊆ t.support := by
    intro i hi
    have hmem : i ∈ t.support.dropLast ++ [v] := List.mem_append.mpr (Or.inl hi)
    simpa only [Walk.dropLast_support_concat] using hmem
  refine ⟨t.support.dropLast, chain_after_edge G t u huw, hparts.1, ?_, ?_, ?_⟩
  · exact fun h => huout (hsub h)
  · intro hv
    exact hparts.2.2 v hv v (by simp) rfl
  · intro i hi
    exact ha i

theorem allocation_sub_mem_of_preconnected (G : SimpleGraph V) (hG : G.Preconnected)
    (x y : V → R) (J : Ideal R)
    (hJ : ∀ i j, G.Adj i j → LaClairPath.minor x y i j ∈ J)
    (a k l : V → ℕ) (ha : ∀ i, 0 < a i)
    (hk : ∀ i, k i ≤ a i) (hl : ∀ i, l i ≤ a i)
    (hsum : (∑ i, k i) = ∑ i, l i) :
    allocation x y a k - allocation x y a l ∈ J := by
  exact allocation_sub_mem_of_paths G x y J hJ a k l
    (active_clean_chain G hG a ha) hk hl hsum

end LaClairMonomial

namespace LaClairPolynomial

open scoped BigOperators
variable {K : Type*} [CommRing K] {n : ℕ}

abbrev P (K : Type*) [CommRing K] (n : ℕ) := MvPolynomial (Fin (n + n)) K

noncomputable def x (i : Fin n) : P K n := MvPolynomial.X (i.castAdd n)
noncomputable def y (i : Fin n) : P K n := MvPolynomial.X (Fin.natAdd n i)

noncomputable def coalesce : P K n →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C
    (Fin.addCases (fun _ : Fin n => Polynomial.X) (fun _ : Fin n => 1))

@[simp] lemma coalesce_x (i : Fin n) :
    coalesce (x i : P K n) = Polynomial.X := by
  simp only [coalesce, x, MvPolynomial.eval₂Hom_X', Fin.addCases_left]

@[simp] lemma coalesce_y (i : Fin n) :
    coalesce (y i : P K n) = 1 := by
  simp only [coalesce, y, MvPolynomial.eval₂Hom_X', Fin.addCases_right]

@[simp] lemma coalesce_C (c : K) :
    coalesce (MvPolynomial.C c : P K n) = Polynomial.C c := by
  simp [coalesce]

lemma edgeIdeal_le_ker (G : SimpleGraph (Fin n)) :
    LaClairPath.edgeIdeal G (x : Fin n → P K n) y ≤ RingHom.ker coalesce := by
  apply Ideal.span_le.mpr
  rintro f ⟨u, v, huv, rfl⟩
  change coalesce (LaClairPath.minor x y u v : P K n) = 0
  simp [LaClairPath.minor]

lemma coalesce_eq_zero_of_mem (G : SimpleGraph (Fin n)) (f : P K n)
    (hf : f ∈ LaClairPath.edgeIdeal G x y) : coalesce f = 0 :=
  edgeIdeal_le_ker G hf

@[simp] lemma coalesce_allocation (a k : Fin n → ℕ) :
    coalesce (LaClairMonomial.allocation (x : Fin n → P K n) y a k) =
      Polynomial.X ^ (∑ i, k i) := by
  simp only [LaClairMonomial.allocation, map_prod, map_mul, map_pow,
    coalesce_x, coalesce_y, one_pow, mul_one]
  exact Finset.prod_pow_eq_pow_sum _ _ _

theorem allocation_linear_independence {I : Type*} [DecidableEq I]
    (G : SimpleGraph (Fin n)) (a : Fin n → ℕ)
    (s : Finset I) (k : I → Fin n → ℕ) (c : I → K)
    (hinj : Set.InjOn (fun j => ∑ i, k j i) (↑s : Set I))
    (hmem : (∑ j ∈ s, MvPolynomial.C (c j) *
      LaClairMonomial.allocation (x : Fin n → P K n) y a (k j)) ∈
        LaClairPath.edgeIdeal G x y) :
    ∀ j ∈ s, c j = 0 := by
  classical
  have he := coalesce_eq_zero_of_mem G _ hmem
  simp only [map_sum, map_mul, coalesce_C, coalesce_allocation] at he
  intro j hj
  have hc := congrArg (fun p : Polynomial K => p.coeff (∑ i, k j i)) he
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
  have hs : (∑ b ∈ s, c b * if (∑ i, k j i) = ∑ i, k b i then 1 else 0) = c j := by
    calc
      _ = c j * (if (∑ i, k j i) = ∑ i, k j i then 1 else 0) := by
        apply Finset.sum_eq_single_of_mem j hj
        intro b hb hbj
        have hn : (∑ i, k j i) ≠ ∑ i, k b i := by
          intro h
          exact hbj (hinj hj hb h).symm
        simp [hn]
      _ = c j := by simp
  simpa only [hs] using hc

end LaClairPolynomial

namespace BoundedTokenTransport

open scoped BigOperators
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

def fibreSum (c : V → C) (k : V → ℕ) (t : C) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => c i = t), k i

def FibreStep (a : V → ℕ) (c : V → C) (k q : V → ℕ) : Prop :=
  ∃ u v, u ≠ v ∧ c u = c v ∧ 0 < k u ∧ k v < a v ∧ q = move k u v

lemma fibreSum_move (c : V → C) (k : V → ℕ) (u v : V)
    (hne : u ≠ v) (hc : c u = c v) (hu : 0 < k u) (t : C) :
    fibreSum c (move k u v) t = fibreSum c k t := by
  classical
  unfold fibreSum
  simp only [Finset.sum_filter]
  have h := sum_change_two
    (fun i => if c i = t then move k u v i else 0)
    (fun i => if c i = t then k i else 0) u v hne
    (by intro i hiu hiv; simp [move, hiu, hiv])
  by_cases hb : c u = t
  · have hb' : c v = t := hc.symm.trans hb
    have hmu : move k u v u = k u - 1 := by simp [move]
    have hmv : move k u v v = k v + 1 := by simp [move, hne.symm]
    simp only [hb, hb', if_true, hmu, hmv] at h
    omega
  · have hb' : c v ≠ t := by intro hvt; exact hb (hc.trans hvt)
    simp only [hb, hb', if_false, add_zero] at h
    exact h

theorem connected_fibre_allocations (a k l : V → ℕ) (c : V → C)
    (hk : ∀ i, k i ≤ a i) (hl : ∀ i, l i ≤ a i)
    (hsum : ∀ t, fibreSum c k t = fibreSum c l t) :
    Relation.ReflTransGen (FibreStep a c) k l := by
  classical
  have go : ∀ d : ℕ, ∀ q : V → ℕ, excess q l = d →
      (∀ i, q i ≤ a i) → (∀ t, fibreSum c q t = fibreSum c l t) →
      Relation.ReflTransGen (FibreStep a c) q l := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro q hd hq hs
      by_cases hz : d = 0
      · have hle : ∀ i, q i ≤ l i := by
          intro i
          have hh : q i - l i ≤ excess q l :=
            by simpa only [excess] using
              (Finset.single_le_sum (fun j _ => Nat.zero_le (q j - l j)) (Finset.mem_univ i))
          omega
        have hfun : q = l := by
          funext i
          have he := (Finset.sum_eq_sum_iff_of_le
            (fun j (_ : j ∈ Finset.univ.filter (fun v => c v = c i)) => hle j)).mp (hs (c i))
          exact he i (by simp)
        rw [hfun]
      · have hex : ∃ u, l u < q u := by
          by_contra hn
          push Not at hn
          have he : excess q l = 0 := by
            unfold excess
            apply Finset.sum_eq_zero
            intro i hi
            exact Nat.sub_eq_zero_of_le (hn i)
          omega
        obtain ⟨u, hu⟩ := hex
        have hexv : ∃ v, c v = c u ∧ q v < l v := by
          by_contra hn
          push Not at hn
          have hh := Finset.sum_lt_sum
            (fun i (hi : i ∈ Finset.univ.filter (fun v => c v = c u)) =>
              hn i (Finset.mem_filter.mp hi).2)
            (show ∃ i ∈ Finset.univ.filter (fun v => c v = c u), l i < q i from
              ⟨u, by simp, hu⟩)
          have he := hs (c u)
          unfold fibreSum at he
          omega
        obtain ⟨v, hcv, hv⟩ := hexv
        have hne : u ≠ v := by intro he; subst v; omega
        have hpos : 0 < q u := by omega
        have hcap : q v < a v := hv.trans_le (hl v)
        have hdec := move_excess q l u v hne hu hv
        have hlt : excess (move q u v) l < d := by omega
        have hrec := ih _ hlt (move q u v) rfl
          (move_bounded a q u v hne hq hcap)
          (fun t => (fibreSum_move c q u v hne hcv.symm hpos t).trans (hs t))
        exact (Relation.ReflTransGen.single ⟨u, v, hne, hcv.symm, hpos, hcap, rfl⟩).trans hrec
  exact go (excess k l) k rfl hk hsum

end BoundedTokenTransport

namespace LaClairMonomial

open scoped BigOperators
variable {V C R : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [CommRing R]

theorem allocation_sub_mem_of_fibre_paths
    (G : SimpleGraph V) (x y : V → R) (J : Ideal R)
    (hJ : ∀ i j, G.Adj i j → LaClairPath.minor x y i j ∈ J)
    (a k l : V → ℕ) (c : V → C)
    (hpaths : ∀ u v, u ≠ v → c u = c v → 0 < a u → 0 < a v →
      ∃ middle : List V, LaClairPath.ChainTo G u middle v ∧ middle.Nodup ∧
        u ∉ middle ∧ v ∉ middle ∧ ∀ i ∈ middle, 0 < a i)
    (hk : ∀ i, k i ≤ a i) (hl : ∀ i, l i ≤ a i)
    (hsum : ∀ t, BoundedTokenTransport.fibreSum c k t =
      BoundedTokenTransport.fibreSum c l t) :
    allocation x y a k - allocation x y a l ∈ J := by
  have ht := BoundedTokenTransport.connected_fibre_allocations a k l c hk hl hsum
  have hclosed : ∀ q, Relation.ReflTransGen (BoundedTokenTransport.FibreStep a c) k q →
      (∀ i, q i ≤ a i) ∧ allocation x y a k - allocation x y a q ∈ J := by
    intro q hq
    induction hq with
    | refl => exact ⟨hk, by simp⟩
    | @tail q r htr hstep ih =>
        rcases hstep with ⟨u, v, hne, hc, hpos, hcap, rfl⟩
        obtain ⟨middle, hpath, hn, hum, hvm, ha⟩ := hpaths u v hne hc
          (hpos.trans_le (ih.1 u)) (Nat.zero_le (q v) |>.trans_lt hcap)
        refine ⟨BoundedTokenTransport.move_bounded a q u v hne ih.1 hcap, ?_⟩
        have hm := J.add_mem ih.2
          (allocation_move_mem G x y J hJ a q u v hne ih.1 hpos hcap
            middle hpath hn hum hvm ha)
        convert hm using 1 <;> ring
  exact (hclosed l ht).2

end LaClairMonomial

namespace LaClairPolynomial

open scoped BigOperators
variable {K C : Type*} [CommRing K] [DecidableEq C] {n : ℕ}

noncomputable def componentCoalesce (a : Fin n → ℕ) (c : Fin n → C) :
    P K n →+* MvPolynomial C K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.addCases
    (fun i : Fin n => if 0 < a i then MvPolynomial.X (c i) else 0)
    (fun i : Fin n => if 0 < a i then 1 else 0))

@[simp] lemma componentCoalesce_x (a : Fin n → ℕ) (c : Fin n → C) (i : Fin n) :
    componentCoalesce a c (x i : P K n) =
      if 0 < a i then MvPolynomial.X (c i) else 0 := by
  simp only [componentCoalesce, x, MvPolynomial.eval₂Hom_X', Fin.addCases_left]

@[simp] lemma componentCoalesce_y (a : Fin n → ℕ) (c : Fin n → C) (i : Fin n) :
    componentCoalesce a c (y i : P K n) = if 0 < a i then 1 else 0 := by
  simp only [componentCoalesce, y, MvPolynomial.eval₂Hom_X', Fin.addCases_right]

@[simp] lemma componentCoalesce_C (a : Fin n → ℕ) (c : Fin n → C) (b : K) :
    componentCoalesce a c (MvPolynomial.C b : P K n) = MvPolynomial.C b := by
  simp [componentCoalesce]

noncomputable def countExponent (c : Fin n → C) (k : Fin n → ℕ) : C →₀ ℕ :=
  ∑ i, Finsupp.single (c i) (k i)

lemma countExponent_apply (c : Fin n → C) (k : Fin n → ℕ) (t : C) :
    countExponent c k t = BoundedTokenTransport.fibreSum c k t := by
  simp [countExponent, BoundedTokenTransport.fibreSum, Finset.sum_filter,
    Finsupp.single_apply]

lemma edgeIdeal_le_component_ker (G : SimpleGraph (Fin n))
    (a : Fin n → ℕ) (c : Fin n → C)
    (hc : ∀ u v, G.Adj u v → 0 < a u → 0 < a v → c u = c v) :
    LaClairPath.edgeIdeal G (x : Fin n → P K n) y ≤
      RingHom.ker (componentCoalesce a c) := by
  apply Ideal.span_le.mpr
  rintro f ⟨u, v, huv, rfl⟩
  change componentCoalesce a c (LaClairPath.minor x y u v : P K n) = 0
  simp only [LaClairPath.minor, map_sub, map_mul,
    componentCoalesce_x, componentCoalesce_y]
  by_cases hu : 0 < a u <;> by_cases hv : 0 < a v
  · simp [hu, hv, hc u v huv hu hv]
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]

@[simp] lemma componentCoalesce_allocation (a k : Fin n → ℕ) (c : Fin n → C)
    (hk : ∀ i, k i ≤ a i) :
    componentCoalesce a c (LaClairMonomial.allocation (x : Fin n → P K n) y a k) =
      MvPolynomial.monomial (countExponent c k) 1 := by
  classical
  simp only [LaClairMonomial.allocation, map_prod, map_mul, map_pow,
    componentCoalesce_x, componentCoalesce_y]
  have h : ∀ i : Fin n,
      (if 0 < a i then MvPolynomial.X (c i) else 0 : MvPolynomial C K) ^ k i *
        (if 0 < a i then 1 else 0 : MvPolynomial C K) ^ (a i - k i) =
          MvPolynomial.X (c i) ^ k i := by
    intro i
    by_cases ha : 0 < a i
    · simp [ha]
    · have ha0 : a i = 0 := by omega
      have hk0 : k i = 0 := by have hh := hk i; omega
      simp [ha0, hk0]
  calc
    _ = ∏ i, (MvPolynomial.X (c i) : MvPolynomial C K) ^ k i :=
      Finset.prod_congr rfl (fun i _ => h i)
    _ = _ := by
      simp only [MvPolynomial.X_pow_eq_monomial, countExponent, MvPolynomial.monomial_sum_one]

theorem allocation_component_linear_independence {I : Type*} [DecidableEq I]
    (G : SimpleGraph (Fin n)) (a : Fin n → ℕ) (c : Fin n → C)
    (hc : ∀ u v, G.Adj u v → 0 < a u → 0 < a v → c u = c v)
    (s : Finset I) (k : I → Fin n → ℕ) (b : I → K)
    (hk : ∀ j ∈ s, ∀ i, k j i ≤ a i)
    (hinj : Set.InjOn (fun j => countExponent c (k j)) (↑s : Set I))
    (hmem : (∑ j ∈ s, MvPolynomial.C (b j) *
      LaClairMonomial.allocation (x : Fin n → P K n) y a (k j)) ∈
        LaClairPath.edgeIdeal G x y) :
    ∀ j ∈ s, b j = 0 := by
  classical
  have he : componentCoalesce a c (∑ j ∈ s, MvPolynomial.C (b j) *
      LaClairMonomial.allocation (x : Fin n → P K n) y a (k j)) = 0 :=
    edgeIdeal_le_component_ker G a c hc hmem
  have he' : (∑ j ∈ s, MvPolynomial.C (b j) *
      MvPolynomial.monomial (countExponent c (k j)) (1 : K)) = 0 := by
    rw [map_sum] at he
    convert he using 1
    apply Finset.sum_congr rfl
    intro j hj
    simp [componentCoalesce_allocation a (k j) c (hk j hj)]
  intro j hj
  have hcoeff := congrArg (MvPolynomial.coeff (countExponent c (k j))) he'
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at hcoeff
  have hs : (∑ q ∈ s, b q * if countExponent c (k q) = countExponent c (k j)
      then 1 else 0) = b j := by
    calc
      _ = b j * (if countExponent c (k j) = countExponent c (k j) then 1 else 0) := by
        apply Finset.sum_eq_single_of_mem j hj
        intro q hq hqj
        have hn : countExponent c (k q) ≠ countExponent c (k j) := by
          intro h
          exact hqj (hinj hq hj h)
        simp [hn]
      _ = b j := by simp
  simpa only [hs] using hcoeff

end LaClairPolynomial

namespace LaClairPath

lemma chainTo_map {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hf : ∀ u v, G.Adj u v → H.Adj (f u) (f v))
    (middle : List V) (u v : V) (hp : ChainTo G u middle v) :
    ChainTo H (f u) (middle.map f) (f v) := by
  induction middle generalizing u with
  | nil => exact hf u v hp
  | cons w rest ih => exact ⟨hf u w hp.1, ih w hp.2⟩

end LaClairPath

namespace LaClairMonomial

open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma clean_chain_of_reachable (G : SimpleGraph V) (u v : V)
    (hne : u ≠ v) (hr : G.Reachable u v) :
    ∃ middle : List V, LaClairPath.ChainTo G u middle v ∧ middle.Nodup ∧
      u ∉ middle ∧ v ∉ middle := by
  classical
  obtain ⟨p⟩ := hr
  let q : G.Walk u v := p.toPath.val
  have hq : q.IsPath := p.toPath.property
  obtain ⟨w, huw, t, hqt⟩ := Walk.exists_eq_cons_of_ne hne q
  have hq' : (Walk.cons huw t).IsPath := hqt ▸ hq
  have ht : t.IsPath := (Walk.cons_isPath_iff huw t).mp hq' |>.1
  have huout : u ∉ t.support := (Walk.cons_isPath_iff huw t).mp hq' |>.2
  have hs : (t.support.dropLast ++ [v]).Nodup := by
    rw [Walk.dropLast_support_concat]
    exact ht.support_nodup
  have hparts := List.nodup_append.mp hs
  have hsub : t.support.dropLast ⊆ t.support := by
    intro i hi
    have hmem : i ∈ t.support.dropLast ++ [v] := List.mem_append.mpr (Or.inl hi)
    simpa only [Walk.dropLast_support_concat] using hmem
  refine ⟨t.support.dropLast, chain_after_edge G t u huw, hparts.1, ?_, ?_⟩
  · exact fun h => huout (hsub h)
  · intro hv
    exact hparts.2.2 v hv v (by simp) rfl

abbrev activeGraph (G : SimpleGraph V) (a : V → ℕ) :=
  G.induce {i | 0 < a i}

noncomputable def activeLabel (G : SimpleGraph V) (a : V → ℕ) (i : V) :
    Option (activeGraph G a).ConnectedComponent :=
  if h : 0 < a i then some ((activeGraph G a).connectedComponentMk ⟨i, h⟩) else none

lemma activeLabel_eq_of_adj (G : SimpleGraph V) (a : V → ℕ)
    (u v : V) (huv : G.Adj u v) (hu : 0 < a u) (hv : 0 < a v) :
    activeLabel G a u = activeLabel G a v := by
  simp only [activeLabel, dif_pos hu, dif_pos hv]
  congr 1
  exact ConnectedComponent.connectedComponentMk_eq_of_adj
    (show (activeGraph G a).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)

lemma activeLabel_clean_chain (G : SimpleGraph V) (a : V → ℕ)
    (u v : V) (hne : u ≠ v) (hc : activeLabel G a u = activeLabel G a v)
    (hu : 0 < a u) (hv : 0 < a v) :
    ∃ middle : List V, LaClairPath.ChainTo G u middle v ∧ middle.Nodup ∧
      u ∉ middle ∧ v ∉ middle ∧ ∀ i ∈ middle, 0 < a i := by
  classical
  have hcl : (activeGraph G a).connectedComponentMk ⟨u, hu⟩ =
      (activeGraph G a).connectedComponentMk ⟨v, hv⟩ := by
    simp only [activeLabel, dif_pos hu, dif_pos hv, Option.some.injEq] at hc
    exact hc
  have hr := ConnectedComponent.exact hcl
  have hne' : (⟨u, hu⟩ : {i | 0 < a i}) ≠ ⟨v, hv⟩ := by
    intro he
    exact hne (congrArg Subtype.val he)
  obtain ⟨middle, hp, hn, hum, hvm⟩ := clean_chain_of_reachable
    (activeGraph G a) ⟨u, hu⟩ ⟨v, hv⟩ hne' hr
  refine ⟨middle.map Subtype.val,
    LaClairPath.chainTo_map (activeGraph G a) G Subtype.val (by intro i j h; exact h)
      middle ⟨u, hu⟩ ⟨v, hv⟩ hp,
    hn.map Subtype.val_injective, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨w, hw, he⟩ := List.mem_map.mp h
    have hw' : w = ⟨u, hu⟩ := Subtype.ext he
    exact hum (hw' ▸ hw)
  · intro h
    obtain ⟨w, hw, he⟩ := List.mem_map.mp h
    have hw' : w = ⟨v, hv⟩ := Subtype.ext he
    exact hvm (hw' ▸ hw)
  · intro i hi
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hi
    exact w.property

theorem allocation_sub_mem_of_component_counts {R : Type*} [CommRing R]
    (G : SimpleGraph V) (x y : V → R) (a k l : V → ℕ)
    (hk : ∀ i, k i ≤ a i) (hl : ∀ i, l i ≤ a i)
    (hsum : ∀ t, BoundedTokenTransport.fibreSum (activeLabel G a) k t =
      BoundedTokenTransport.fibreSum (activeLabel G a) l t) :
    allocation x y a k - allocation x y a l ∈ LaClairPath.edgeIdeal G x y := by
  classical
  exact allocation_sub_mem_of_fibre_paths G x y (LaClairPath.edgeIdeal G x y)
    (by intro i j hij; exact Ideal.subset_span ⟨i, j, hij, rfl⟩)
    a k l (activeLabel G a) (activeLabel_clean_chain G a) hk hl hsum

end LaClairMonomial

namespace LaClairFiniteFibre

open scoped BigOperators
variable {I E R : Type*} [DecidableEq I] [DecidableEq E] [CommRing R]

theorem sum_mem_of_fibre_zero (s : Finset I) (label : I → E) (f b : I → R)
    (J : Ideal R)
    (hsame : ∀ i ∈ s, ∀ j ∈ s, label i = label j → f i - f j ∈ J)
    (hzero : ∀ e, (∑ i ∈ s.filter (fun i => label i = e), b i) = 0) :
    (∑ i ∈ s, b i * f i) ∈ J := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (show ∀ i ∈ s, label i ∈ s.image label from fun i hi => Finset.mem_image_of_mem label hi)
    (fun i => b i * f i)]
  apply J.sum_mem
  intro e he
  obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp he
  have hm : (∑ i ∈ s.filter (fun i => label i = e), b i * (f i - f j)) ∈ J := by
    apply J.sum_mem
    intro i hi
    have hip := Finset.mem_filter.mp hi
    exact J.mul_mem_left _ (hsame i hip.1 j hj (hip.2.trans hje.symm))
  have hrewrite : (∑ i ∈ s.filter (fun i => label i = e), b i * (f i - f j)) =
      ∑ i ∈ s.filter (fun i => label i = e), b i * f i := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hzero e, zero_mul, sub_zero]
  rwa [hrewrite] at hm

end LaClairFiniteFibre

namespace LaClairPolynomial

open scoped BigOperators Classical
variable {K : Type*} [CommRing K] {n : ℕ}

theorem fixed_allocation_mem_iff_evaluation_zero {I : Type*} [DecidableEq I]
    (G : SimpleGraph (Fin n)) (a : Fin n → ℕ)
    (s : Finset I) (k : I → Fin n → ℕ) (b : I → K)
    (hk : ∀ j ∈ s, ∀ i, k j i ≤ a i) :
    let c := LaClairMonomial.activeLabel G a
    let f := ∑ j ∈ s, MvPolynomial.C (b j) *
      LaClairMonomial.allocation (x : Fin n → P K n) y a (k j)
    f ∈ LaClairPath.edgeIdeal G x y ↔ componentCoalesce a c f = 0 := by
  classical
  let c := LaClairMonomial.activeLabel G a
  have hc : ∀ u v, G.Adj u v → 0 < a u → 0 < a v → c u = c v :=
    LaClairMonomial.activeLabel_eq_of_adj G a
  dsimp only
  constructor
  · exact fun h => edgeIdeal_le_component_ker G a c hc h
  · intro he
    change componentCoalesce a c (∑ j ∈ s, MvPolynomial.C (b j) *
      LaClairMonomial.allocation (x : Fin n → P K n) y a (k j)) = 0 at he
    have he' : (∑ j ∈ s, MvPolynomial.C (b j) *
        MvPolynomial.monomial (countExponent c (k j)) (1 : K)) = 0 := by
      rw [map_sum] at he
      convert he using 1
      apply Finset.sum_congr rfl
      intro j hj
      simp [componentCoalesce_allocation a (k j) c (hk j hj)]
    have hzero : ∀ e, (∑ j ∈ s.filter (fun j => countExponent c (k j) = e), b j) = 0 := by
      intro e
      have hh := congrArg (MvPolynomial.coeff e) he'
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at hh
      simpa [Finset.sum_filter, mul_ite] using hh
    apply LaClairFiniteFibre.sum_mem_of_fibre_zero s
      (fun j => countExponent c (k j))
      (fun j => LaClairMonomial.allocation (x : Fin n → P K n) y a (k j))
      (fun j => MvPolynomial.C (b j)) (LaClairPath.edgeIdeal G x y)
    · intro i hi j hj hij
      apply LaClairMonomial.allocation_sub_mem_of_component_counts G x y a (k i) (k j)
        (hk i hi) (hk j hj)
      intro t
      have hh := congrArg (fun d => d t) hij
      simpa only [countExponent_apply] using hh
    · intro e
      have hh := congrArg (MvPolynomial.C : K →+* P K n) (hzero e)
      simpa only [map_sum, map_zero] using hh

end LaClairPolynomial

namespace LaClairPolynomial

open scoped BigOperators Classical
variable {K : Type*} [CommRing K] {n : ℕ}

def IsVertexHomogeneous (a : Fin n → ℕ) (f : P K n) : Prop :=
  ∀ d ∈ f.support, ∀ i : Fin n, d (i.castAdd n) + d (Fin.natAdd n i) = a i

lemma monomial_eq_allocation (a : Fin n → ℕ) (d : Fin (n + n) →₀ ℕ)
    (hd : ∀ i : Fin n, d (i.castAdd n) + d (Fin.natAdd n i) = a i) :
    MvPolynomial.monomial d (1 : K) =
      LaClairMonomial.allocation (x : Fin n → P K n) y a (fun i => d (i.castAdd n)) := by
  classical
  calc
    _ = ∏ j : Fin (n + n), (MvPolynomial.X j : P K n) ^ d j := by
      rw [MvPolynomial.monic_monomial_eq]
      exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
    _ = (∏ i : Fin n, (x i : P K n) ^ d (i.castAdd n)) *
        ∏ i : Fin n, (y i : P K n) ^ d (Fin.natAdd n i) := by
      simpa only [x, y] using Fin.prod_univ_add
        (fun j : Fin (n + n) => (MvPolynomial.X j : P K n) ^ d j)
    _ = _ := by
      unfold LaClairMonomial.allocation
      rw [Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      congr 1
      change d (Fin.natAdd n i) = a i - d (i.castAdd n)
      rw [← hd i, Nat.add_sub_cancel_left]

lemma vertex_homogeneous_allocation_expansion (a : Fin n → ℕ) (f : P K n)
    (hf : IsVertexHomogeneous a f) :
    f = ∑ d ∈ f.support, MvPolynomial.C (f.coeff d) *
      LaClairMonomial.allocation (x : Fin n → P K n) y a (fun i => d (i.castAdd n)) := by
  classical
  calc
    f = ∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d) := MvPolynomial.as_sum f
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← monomial_eq_allocation a d (hf d hd), MvPolynomial.C_mul_monomial, mul_one]

theorem vertex_homogeneous_mem_iff_evaluation_zero
    (G : SimpleGraph (Fin n)) (a : Fin n → ℕ) (f : P K n)
    (hf : IsVertexHomogeneous a f) :
    f ∈ LaClairPath.edgeIdeal G x y ↔
      componentCoalesce a (LaClairMonomial.activeLabel G a) f = 0 := by
  classical
  have hrepr := vertex_homogeneous_allocation_expansion a f hf
  have hk : ∀ d ∈ f.support, ∀ i : Fin n, d (i.castAdd n) ≤ a i := by
    intro d hd i
    have hh := hf d hd i
    omega
  have hh := fixed_allocation_mem_iff_evaluation_zero G a f.support
    (fun d i => d (i.castAdd n)) (fun d => f.coeff d) hk
  simpa only [← hrepr] using hh

end LaClairPolynomial

namespace LaClairPolynomial
open scoped BigOperators Classical
variable {K : Type*} [CommRing K] {n : ℕ}

theorem allocation_mem_iff_partition_evaluation_zero
    {C I : Type*} [DecidableEq C] [DecidableEq I]
    (G : SimpleGraph (Fin n)) (a : Fin n → ℕ) (c : Fin n → C)
    (hc : ∀ u v, G.Adj u v → 0 < a u → 0 < a v → c u = c v)
    (hpaths : ∀ u v, u ≠ v → c u = c v → 0 < a u → 0 < a v →
      ∃ middle : List (Fin n), LaClairPath.ChainTo G u middle v ∧ middle.Nodup ∧
        u ∉ middle ∧ v ∉ middle ∧ ∀ i ∈ middle, 0 < a i)
    (s : Finset I) (k : I → Fin n → ℕ) (b : I → K)
    (hk : ∀ j ∈ s, ∀ i, k j i ≤ a i) :
    (∑ j ∈ s, MvPolynomial.C (b j) *
      LaClairMonomial.allocation (x : Fin n → P K n) y a (k j)) ∈
        LaClairPath.edgeIdeal G x y ↔
      componentCoalesce a c (∑ j ∈ s, MvPolynomial.C (b j) *
        LaClairMonomial.allocation (x : Fin n → P K n) y a (k j)) = 0 := by
  classical
  constructor
  · exact fun h => edgeIdeal_le_component_ker G a c hc h
  · intro he
    have he' : (∑ j ∈ s, MvPolynomial.C (b j) *
        MvPolynomial.monomial (countExponent c (k j)) (1 : K)) = 0 := by
      rw [map_sum] at he
      convert he using 1
      apply Finset.sum_congr rfl
      intro j hj
      simp [componentCoalesce_allocation a (k j) c (hk j hj)]
    have hzero : ∀ e, (∑ j ∈ s.filter (fun j => countExponent c (k j) = e), b j) = 0 := by
      intro e
      have hh := congrArg (MvPolynomial.coeff e) he'
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at hh
      simpa [Finset.sum_filter, mul_ite] using hh
    apply LaClairFiniteFibre.sum_mem_of_fibre_zero s
      (fun j => countExponent c (k j))
      (fun j => LaClairMonomial.allocation (x : Fin n → P K n) y a (k j))
      (fun j => MvPolynomial.C (b j)) (LaClairPath.edgeIdeal G x y)
    · intro i hi j hj hij
      apply LaClairMonomial.allocation_sub_mem_of_fibre_paths G x y
        (LaClairPath.edgeIdeal G x y)
        (by intro u v huv; exact Ideal.subset_span ⟨u, v, huv, rfl⟩)
        a (k i) (k j) c hpaths (hk i hi) (hk j hj)
      intro t
      have hh := congrArg (fun d => d t) hij
      simpa only [countExponent_apply] using hh
    · intro e
      have hh := congrArg (MvPolynomial.C : K →+* P K n) (hzero e)
      simpa only [map_sum, map_zero] using hh


theorem vertex_homogeneous_mem_iff_partition_evaluation_zero
    {C : Type*} [DecidableEq C]
    (G : SimpleGraph (Fin n)) (a : Fin n → ℕ) (c : Fin n → C)
    (hc : ∀ u v, G.Adj u v → 0 < a u → 0 < a v → c u = c v)
    (hpaths : ∀ u v, u ≠ v → c u = c v → 0 < a u → 0 < a v →
      ∃ middle : List (Fin n), LaClairPath.ChainTo G u middle v ∧ middle.Nodup ∧
        u ∉ middle ∧ v ∉ middle ∧ ∀ i ∈ middle, 0 < a i)
    (f : P K n) (hf : IsVertexHomogeneous a f) :
    f ∈ LaClairPath.edgeIdeal G x y ↔ componentCoalesce a c f = 0 := by
  classical
  have hrepr := vertex_homogeneous_allocation_expansion a f hf
  have hk : ∀ d ∈ f.support, ∀ i : Fin n, d (i.castAdd n) ≤ a i := by
    intro d hd i
    have hh := hf d hd i
    omega
  have hh := allocation_mem_iff_partition_evaluation_zero G a c hc hpaths f.support
    (fun d i => d (i.castAdd n)) (fun d => f.coeff d) hk
  simpa only [← hrepr] using hh

end LaClairPolynomial

namespace LaClairPolynomial

open scoped BigOperators Classical
variable {K C D : Type*} [CommRing K] [DecidableEq C] [DecidableEq D] {n : ℕ}

lemma componentCoalesce_allocation_of_support (a b k : Fin n → ℕ) (c : Fin n → C)
    (hk : ∀ i, k i ≤ a i) (hab : ∀ i, 0 < a i → 0 < b i) :
    componentCoalesce b c (LaClairMonomial.allocation (x : Fin n → P K n) y a k) =
      MvPolynomial.monomial (countExponent c k) 1 := by
  classical
  simp only [LaClairMonomial.allocation, map_prod, map_mul, map_pow,
    componentCoalesce_x, componentCoalesce_y]
  have h : ∀ i : Fin n,
      (if 0 < b i then MvPolynomial.X (c i) else 0 : MvPolynomial C K) ^ k i *
        (if 0 < b i then 1 else 0 : MvPolynomial C K) ^ (a i - k i) =
          MvPolynomial.X (c i) ^ k i := by
    intro i
    by_cases hb : 0 < b i
    · simp [hb]
    · have ha0 : a i = 0 := by
        by_contra hn
        exact hb (hab i (Nat.pos_of_ne_zero hn))
      have hk0 : k i = 0 := by have hh := hk i; omega
      simp [ha0, hk0]
  calc
    _ = ∏ i, (MvPolynomial.X (c i) : MvPolynomial C K) ^ k i :=
      Finset.prod_congr rfl (fun i _ => h i)
    _ = _ := by
      simp only [MvPolynomial.X_pow_eq_monomial, countExponent, MvPolynomial.monomial_sum_one]

lemma countExponent_relabel (a k : Fin n → ℕ) (c : Fin n → C) (d : Fin n → D)
    (q : C → D) (hk : ∀ i, k i ≤ a i)
    (hmap : ∀ i, 0 < a i → q (c i) = d i) :
    Finsupp.mapDomain q (countExponent c k) = countExponent d k := by
  classical
  simp only [countExponent, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases ha : 0 < a i
  · rw [hmap i ha]
  · have ha0 : a i = 0 := by omega
    have hk0 : k i = 0 := by have hh := hk i; omega
    simp [hk0]

theorem component_x_multiplication (a b k : Fin n → ℕ) (c : Fin n → C)
    (d : Fin n → D) (q : C → D) (v : Fin n)
    (hk : ∀ i, k i ≤ a i) (hab : ∀ i, 0 < a i → 0 < b i)
    (hv : 0 < b v) (hmap : ∀ i, 0 < a i → q (c i) = d i) :
    componentCoalesce b d (x v * LaClairMonomial.allocation (x : Fin n → P K n) y a k) =
      MvPolynomial.X (d v) * MvPolynomial.rename q
        (componentCoalesce a c (LaClairMonomial.allocation (x : Fin n → P K n) y a k)) := by
  rw [map_mul, componentCoalesce_x, if_pos hv,
    componentCoalesce_allocation_of_support a b k d hk hab,
    componentCoalesce_allocation a k c hk, MvPolynomial.rename_monomial,
    countExponent_relabel a k c d q hk hmap]

theorem component_y_multiplication (a b k : Fin n → ℕ) (c : Fin n → C)
    (d : Fin n → D) (q : C → D) (v : Fin n)
    (hk : ∀ i, k i ≤ a i) (hab : ∀ i, 0 < a i → 0 < b i)
    (hv : 0 < b v) (hmap : ∀ i, 0 < a i → q (c i) = d i) :
    componentCoalesce b d (y v * LaClairMonomial.allocation (x : Fin n → P K n) y a k) =
      MvPolynomial.rename q
        (componentCoalesce a c (LaClairMonomial.allocation (x : Fin n → P K n) y a k)) := by
  rw [map_mul, componentCoalesce_y, if_pos hv, one_mul,
    componentCoalesce_allocation_of_support a b k d hk hab,
    componentCoalesce_allocation a k c hk, MvPolynomial.rename_monomial,
    countExponent_relabel a k c d q hk hmap]

end LaClairPolynomial

namespace LaClairMonomial

open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def activeInclusion (G : SimpleGraph V) (a b : V → ℕ)
    (hab : ∀ i, 0 < a i → 0 < b i) : activeGraph G a →g activeGraph G b where
  toFun i := ⟨i.val, hab i.val i.property⟩
  map_rel' h := h

noncomputable def activeComponentMap (G : SimpleGraph V) (a b : V → ℕ)
    (hab : ∀ i, 0 < a i → 0 < b i) :
    Option (activeGraph G a).ConnectedComponent → Option (activeGraph G b).ConnectedComponent :=
  Option.map (ConnectedComponent.map (activeInclusion G a b hab))

lemma activeComponentMap_label (G : SimpleGraph V) (a b : V → ℕ)
    (hab : ∀ i, 0 < a i → 0 < b i) (i : V) (hi : 0 < a i) :
    activeComponentMap G a b hab (activeLabel G a i) = activeLabel G b i := by
  simp only [activeLabel, dif_pos hi, dif_pos (hab i hi), activeComponentMap,
    Option.map_some, ConnectedComponent.map_mk]
  rfl

end LaClairMonomial

namespace BoundedTokenTransport

open scoped BigOperators
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

theorem exists_bounded_sum (s : Finset V) (a : V → ℕ) (t : ℕ)
    (ht : t ≤ ∑ i ∈ s, a i) :
    ∃ k : V → ℕ, (∀ i ∈ s, k i ≤ a i) ∧ (∀ i ∉ s, k i = 0) ∧
      (∑ i ∈ s, k i) = t := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
      have ht0 : t = 0 := by simpa using ht
      subst t
      exact ⟨fun _ => 0, by simp⟩
  | @insert v s hv ih =>
      have hr : t - a v ≤ ∑ i ∈ s, a i := by
        rw [Finset.sum_insert hv] at ht
        omega
      obtain ⟨k, hk, hoff, hs⟩ := ih (t - a v) hr
      refine ⟨Function.update k v (min (a v) t), ?_, ?_, ?_⟩
      · intro i hi
        by_cases hiv : i = v
        · subst i
          simpa using Nat.min_le_left (a v) t
        · simpa [Function.update_of_ne hiv] using hk i
            ((Finset.mem_insert.mp hi).resolve_left hiv)
      · intro i hi
        have hiv : i ≠ v := by intro he; subst i; exact hi (Finset.mem_insert_self _ _)
        have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
        simpa [Function.update_of_ne hiv] using hoff i his
      · rw [Finset.sum_insert hv]
        have he : (∑ i ∈ s, Function.update k v (min (a v) t) i) = ∑ i ∈ s, k i := by
          apply Finset.sum_congr rfl
          intro i hi
          have hiv : i ≠ v := by intro he; subst i; exact hv hi
          exact Function.update_of_ne hiv _ _
        rw [Function.update_self, he, hs]
        omega

theorem exists_bounded_fibre_allocation (a : V → ℕ) (c : V → C) (t : C → ℕ)
    (ht : ∀ e, t e ≤ fibreSum c a e) :
    ∃ k : V → ℕ, (∀ i, k i ≤ a i) ∧ (∀ e, fibreSum c k e = t e) := by
  classical
  have hex : ∀ e, ∃ k : V → ℕ,
      (∀ i ∈ Finset.univ.filter (fun i => c i = e), k i ≤ a i) ∧
      (∀ i ∉ Finset.univ.filter (fun i => c i = e), k i = 0) ∧
      (∑ i ∈ Finset.univ.filter (fun i => c i = e), k i) = t e := by
    intro e
    exact exists_bounded_sum _ a (t e) (ht e)
  choose f hbound hoff hsum using hex
  refine ⟨fun i => f (c i) i, ?_, ?_⟩
  · intro i
    exact hbound (c i) i (by simp)
  · intro e
    unfold fibreSum
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i => c i = e), f e i := by
        apply Finset.sum_congr rfl
        intro i hi
        change f (c i) i = f e i
        rw [(Finset.mem_filter.mp hi).2]
      _ = t e := hsum e

end BoundedTokenTransport

namespace LaClairPolynomial

open scoped BigOperators Classical
variable {K C : Type*} [CommRing K] [DecidableEq C] {n : ℕ}

noncomputable def allocationExponent (a k : Fin n → ℕ) : Fin (n + n) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.addCases k (fun i => a i - k i))

@[simp] lemma allocationExponent_x (a k : Fin n → ℕ) (i : Fin n) :
    allocationExponent a k (i.castAdd n) = k i := by
  change Fin.addCases k (fun i => a i - k i) (i.castAdd n) = k i
  simp only [Fin.addCases_left]

@[simp] lemma allocationExponent_y (a k : Fin n → ℕ) (i : Fin n) :
    allocationExponent a k (Fin.natAdd n i) = a i - k i := by
  change Fin.addCases k (fun i => a i - k i) (Fin.natAdd n i) = a i - k i
  simp only [Fin.addCases_right]

lemma allocation_as_monomial (a k : Fin n → ℕ) (hk : ∀ i, k i ≤ a i) :
    LaClairMonomial.allocation (x : Fin n → P K n) y a k =
      MvPolynomial.monomial (allocationExponent a k) 1 := by
  have hh := monomial_eq_allocation (K := K) a (allocationExponent a k) (by
    intro i
    simp only [allocationExponent_x, allocationExponent_y]
    exact Nat.add_sub_of_le (hk i))
  simpa only [allocationExponent_x] using hh.symm

lemma vertex_homogeneous_allocation (a k : Fin n → ℕ) (hk : ∀ i, k i ≤ a i) :
    IsVertexHomogeneous a (LaClairMonomial.allocation (x : Fin n → P K n) y a k) := by
  intro d hd i
  rw [allocation_as_monomial a k hk] at hd
  have he : d = allocationExponent a k := by
    by_contra hne
    have hcoeff := MvPolynomial.mem_support_iff.mp hd
    exact hcoeff (by simp only [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)])
  rw [he]
  simp only [allocationExponent_x, allocationExponent_y]
  exact Nat.add_sub_of_le (hk i)

lemma vertex_homogeneous_C_mul (a : Fin n → ℕ) (f : P K n) (b : K)
    (hf : IsVertexHomogeneous a f) : IsVertexHomogeneous a (MvPolynomial.C b * f) := by
  intro d hd i
  have hcoeff := MvPolynomial.mem_support_iff.mp hd
  have hfd : f.coeff d ≠ 0 := by
    intro hz
    exact hcoeff (by simp [MvPolynomial.coeff_C_mul, hz])
  exact hf d (MvPolynomial.mem_support_iff.mpr hfd) i

lemma vertex_homogeneous_sum {I : Type*} (a : Fin n → ℕ) (s : Finset I)
    (f : I → P K n) (hf : ∀ j ∈ s, IsVertexHomogeneous a (f j)) :
    IsVertexHomogeneous a (∑ j ∈ s, f j) := by
  classical
  intro d hd i
  have hcoeff := MvPolynomial.mem_support_iff.mp hd
  have hex : ∃ j ∈ s, (f j).coeff d ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hcoeff
    rw [MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero (fun j hj => hn j hj)
  obtain ⟨j, hj, hne⟩ := hex
  exact hf j hj d (MvPolynomial.mem_support_iff.mpr hne) i

theorem componentCoalesce_surjective_bounded (a : Fin n → ℕ) (c : Fin n → C)
    (p : MvPolynomial C K)
    (hp : ∀ e ∈ p.support, ∀ t, e t ≤ BoundedTokenTransport.fibreSum c a t) :
    ∃ f : P K n, IsVertexHomogeneous a f ∧ componentCoalesce a c f = p := by
  classical
  have hex : ∀ e : C →₀ ℕ, ∃ k : Fin n → ℕ,
      e ∈ p.support → (∀ i, k i ≤ a i) ∧ countExponent c k = e := by
    intro e
    by_cases he : e ∈ p.support
    · obtain ⟨k, hk, hsum⟩ := BoundedTokenTransport.exists_bounded_fibre_allocation
        a c (fun t => e t) (hp e he)
      refine ⟨k, fun _ => ⟨hk, ?_⟩⟩
      ext t
      rw [countExponent_apply, hsum t]
    · exact ⟨fun _ => 0, fun h => (he h).elim⟩
  choose k hk using hex
  let f : P K n := ∑ e ∈ p.support, MvPolynomial.C (p.coeff e) *
    LaClairMonomial.allocation (x : Fin n → P K n) y a (k e)
  refine ⟨f, ?_, ?_⟩
  · apply vertex_homogeneous_sum
    intro e he
    exact vertex_homogeneous_C_mul a _ _
      (vertex_homogeneous_allocation a (k e) (hk e he).1)
  · change componentCoalesce a c (∑ e ∈ p.support, MvPolynomial.C (p.coeff e) *
        LaClairMonomial.allocation (x : Fin n → P K n) y a (k e)) = p
    rw [map_sum]
    calc
      _ = ∑ e ∈ p.support, MvPolynomial.monomial e (p.coeff e) := by
        apply Finset.sum_congr rfl
        intro e he
        rw [map_mul, componentCoalesce_C,
          componentCoalesce_allocation a (k e) c (hk e he).1, (hk e he).2,
          MvPolynomial.C_mul_monomial, mul_one]
      _ = p := (MvPolynomial.as_sum p).symm

end LaClairPolynomial

namespace LaClairPolynomial

open scoped BigOperators Classical
variable {K C : Type*} [CommRing K] [DecidableEq C] {n : ℕ}

def ComponentDegreeBounded (cap : C → ℕ) (p : MvPolynomial C K) : Prop :=
  ∀ e ∈ p.support, ∀ t, e t ≤ cap t

lemma componentDegreeBounded_monomial (cap : C → ℕ) (e : C →₀ ℕ) (b : K)
    (he : ∀ t, e t ≤ cap t) : ComponentDegreeBounded cap (MvPolynomial.monomial e b) := by
  intro d hd t
  have hde : d = e := by
    by_contra hn
    exact (MvPolynomial.mem_support_iff.mp hd)
      (by simp only [MvPolynomial.coeff_monomial, if_neg (Ne.symm hn)])
  rw [hde]
  exact he t

lemma componentDegreeBounded_sum {I : Type*} (cap : C → ℕ) (s : Finset I)
    (f : I → MvPolynomial C K) (hf : ∀ j ∈ s, ComponentDegreeBounded cap (f j)) :
    ComponentDegreeBounded cap (∑ j ∈ s, f j) := by
  classical
  intro e he t
  have hcoeff := MvPolynomial.mem_support_iff.mp he
  have hex : ∃ j ∈ s, (f j).coeff e ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hcoeff
    rw [MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero (fun j hj => hn j hj)
  obtain ⟨j, hj, hne⟩ := hex
  exact hf j hj e (MvPolynomial.mem_support_iff.mpr hne) t

lemma componentDegreeBounded_C_mul (cap : C → ℕ) (p : MvPolynomial C K) (b : K)
    (hp : ComponentDegreeBounded cap p) : ComponentDegreeBounded cap (MvPolynomial.C b * p) := by
  intro e he t
  have hcoeff := MvPolynomial.mem_support_iff.mp he
  have hne : p.coeff e ≠ 0 := by
    intro hz
    exact hcoeff (by simp [MvPolynomial.coeff_C_mul, hz])
  exact hp e (MvPolynomial.mem_support_iff.mpr hne) t

theorem componentCoalesce_bounded (a : Fin n → ℕ) (c : Fin n → C)
    (f : P K n) (hf : IsVertexHomogeneous a f) :
    ComponentDegreeBounded (BoundedTokenTransport.fibreSum c a) (componentCoalesce a c f) := by
  classical
  have hrepr := vertex_homogeneous_allocation_expansion a f hf
  rw [hrepr, map_sum]
  apply componentDegreeBounded_sum
  intro e he
  have hk : ∀ i : Fin n, e (i.castAdd n) ≤ a i := by
    intro i
    have hh := hf e he i
    omega
  rw [map_mul, componentCoalesce_C,
    componentCoalesce_allocation a _ c hk, MvPolynomial.C_mul_monomial, mul_one]
  apply componentDegreeBounded_monomial
  intro t
  rw [countExponent_apply]
  exact Finset.sum_le_sum (fun i hi => hk i)

noncomputable def homogeneousDegreeSpace (a : Fin n → ℕ) : Submodule K (P K n) where
  carrier := {f | IsVertexHomogeneous a f}
  zero_mem' := by intro e he; simp at he
  add_mem' {f g} hf hg := by
    intro e he i
    have hn := MvPolynomial.mem_support_iff.mp he
    by_cases hfe : MvPolynomial.coeff e f = 0
    · apply hg e
      apply MvPolynomial.mem_support_iff.mpr
      intro hge
      exact hn (by simp [MvPolynomial.coeff_add, hfe, hge])
    · exact hf e (MvPolynomial.mem_support_iff.mpr hfe) i
  smul_mem' b f hf := by
    rw [MvPolynomial.smul_eq_C_mul]
    exact vertex_homogeneous_C_mul a f b hf

noncomputable def boundedComponentSpace (cap : C → ℕ) : Submodule K (MvPolynomial C K) where
  carrier := {p | ComponentDegreeBounded cap p}
  zero_mem' := by intro e he; simp at he
  add_mem' {p q} hp hq := by
    intro e he t
    have hn := MvPolynomial.mem_support_iff.mp he
    by_cases hpe : MvPolynomial.coeff e p = 0
    · apply hq e
      apply MvPolynomial.mem_support_iff.mpr
      intro hqe
      exact hn (by simp [MvPolynomial.coeff_add, hpe, hqe])
    · exact hp e (MvPolynomial.mem_support_iff.mpr hpe) t
  smul_mem' b p hp := by
    rw [MvPolynomial.smul_eq_C_mul]
    exact componentDegreeBounded_C_mul cap p b hp

noncomputable def homogeneousCoalesce (a : Fin n → ℕ) (c : Fin n → C) :
    homogeneousDegreeSpace (K := K) a →ₗ[K]
      boundedComponentSpace (K := K) (BoundedTokenTransport.fibreSum c a) where
  toFun f := ⟨componentCoalesce a c f.val, componentCoalesce_bounded a c f.val f.property⟩
  map_add' f g := by
    apply Subtype.ext
    exact map_add (componentCoalesce a c) f.val g.val
  map_smul' b f := by
    apply Subtype.ext
    change componentCoalesce a c (b • f.val) = b • componentCoalesce a c f.val
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, componentCoalesce_C]

theorem homogeneousCoalesce_surjective (a : Fin n → ℕ) (c : Fin n → C) :
    Function.Surjective (homogeneousCoalesce (K := K) a c) := by
  intro p
  obtain ⟨f, hf, he⟩ := componentCoalesce_surjective_bounded a c p.val p.property
  refine ⟨⟨f, hf⟩, ?_⟩
  apply Subtype.ext
  exact he

noncomputable def homogeneousGraphRelations (G : SimpleGraph (Fin n)) (a : Fin n → ℕ) :
    Submodule K (homogeneousDegreeSpace (K := K) a) :=
  ((LaClairPath.edgeIdeal G (x : Fin n → P K n) y).restrictScalars K).comap
    (homogeneousDegreeSpace (K := K) a).subtype

theorem homogeneousCoalesce_ker (G : SimpleGraph (Fin n)) (a : Fin n → ℕ) :
    LinearMap.ker (homogeneousCoalesce (K := K) a (LaClairMonomial.activeLabel G a)) =
      homogeneousGraphRelations G a := by
  ext f
  change homogeneousCoalesce a (LaClairMonomial.activeLabel G a) f = 0 ↔
    f.val ∈ LaClairPath.edgeIdeal G x y
  constructor
  · intro h
    apply (vertex_homogeneous_mem_iff_evaluation_zero G a f.val f.property).mpr
    exact congrArg Subtype.val h
  · intro h
    apply Subtype.ext
    exact (vertex_homogeneous_mem_iff_evaluation_zero G a f.val f.property).mp h

noncomputable def homogeneousGraphQuotientEquiv (G : SimpleGraph (Fin n)) (a : Fin n → ℕ) :
    (homogeneousDegreeSpace (K := K) a ⧸ homogeneousGraphRelations (K := K) G a) ≃ₗ[K]
      boundedComponentSpace (K := K)
        (BoundedTokenTransport.fibreSum (LaClairMonomial.activeLabel G a) a) :=
  (Submodule.quotEquivOfEq _ _ (homogeneousCoalesce_ker (K := K) G a).symm).trans
    (LinearMap.quotKerEquivOfSurjective _
      (homogeneousCoalesce_surjective (K := K) a (LaClairMonomial.activeLabel G a)))

end LaClairPolynomial

namespace LaClairStrand
open scoped BigOperators Classical
open LaClairPolynomial
variable {K : Type*} [CommRing K] {n : ℕ}

def vertexWeight (n : ℕ) : Fin (n+n) → (Fin n → ℕ) :=
  Fin.addCases (fun v => Pi.single v 1) (fun v => Pi.single v 1)

lemma vertex_weight_apply (d : Fin (n+n) →₀ ℕ) (i : Fin n) :
    Finsupp.weight (vertexWeight n) d i = d (i.castAdd n) + d (Fin.natAdd n i) := by
  rw [Finsupp.weight_eq_sum, Fin.sum_univ_add]
  simp only [vertexWeight,Fin.addCases_left,Fin.addCases_right,
    Finset.sum_apply,Pi.add_apply,Pi.smul_apply]
  simp [Pi.single_apply]

lemma vertex_homogeneous_iff_weighted (a : Fin n → ℕ) (f : P K n) :
    IsVertexHomogeneous a f ↔ f.IsWeightedHomogeneous (vertexWeight n) a := by
  constructor
  · intro hf d hd
    funext i
    rw [vertex_weight_apply]
    exact hf d (MvPolynomial.mem_support_iff.mpr hd) i
  · intro hf d hd i
    have he := congrFun (hf (MvPolynomial.mem_support_iff.mp hd)) i
    simpa only [vertex_weight_apply] using he

noncomputable def vertexPart (a : Fin n → ℕ) : P K n →ₗ[K] P K n :=
  MvPolynomial.weightedHomogeneousComponent (vertexWeight n) a

lemma vertexPart_homogeneous (a : Fin n → ℕ) (f : P K n) :
    IsVertexHomogeneous a (vertexPart a f) := by
  apply (vertex_homogeneous_iff_weighted a _).mpr
  exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous a f

lemma vertexPart_same (a : Fin n → ℕ) (f : P K n) (hf : IsVertexHomogeneous a f) :
    vertexPart a f = f :=
  ((vertex_homogeneous_iff_weighted a f).mp hf).weightedHomogeneousComponent_same

lemma vertexPart_ne (a b : Fin n → ℕ) (f : P K n)
    (hf : IsVertexHomogeneous b f) (hab : a ≠ b) : vertexPart a f = 0 := by
  exact ((vertex_homogeneous_iff_weighted b f).mp hf).weightedHomogeneousComponent_ne a hab

noncomputable local instance : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule K (vertexWeight n)) :=
  MvPolynomial.weightedGradedAlgebra K (vertexWeight n)

theorem edgeIdeal_vertex_homogeneous (G : SimpleGraph (Fin n)) :
    (LaClairPath.edgeIdeal G (x : Fin n → P K n) y).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule K (vertexWeight n)) := by
  apply Ideal.homogeneous_span
  rintro f ⟨u,v,huv,rfl⟩
  refine ⟨Pi.single u 1 + Pi.single v 1,?_⟩
  change (LaClairPath.minor (x : Fin n → P K n) y u v).IsWeightedHomogeneous
    (vertexWeight n) (Pi.single u 1 + Pi.single v 1)
  have hxu : (x u : P K n).IsWeightedHomogeneous (vertexWeight n) (Pi.single u 1) := by
    simpa only [x,vertexWeight,Fin.addCases_left] using
      MvPolynomial.isWeightedHomogeneous_X K (vertexWeight n) (u.castAdd n)
  have hxv : (x v : P K n).IsWeightedHomogeneous (vertexWeight n) (Pi.single v 1) := by
    simpa only [x,vertexWeight,Fin.addCases_left] using
      MvPolynomial.isWeightedHomogeneous_X K (vertexWeight n) (v.castAdd n)
  have hyu : (y u : P K n).IsWeightedHomogeneous (vertexWeight n) (Pi.single u 1) := by
    simpa only [y,vertexWeight,Fin.addCases_right] using
      MvPolynomial.isWeightedHomogeneous_X K (vertexWeight n) (Fin.natAdd n u)
  have hyv : (y v : P K n).IsWeightedHomogeneous (vertexWeight n) (Pi.single v 1) := by
    simpa only [y,vertexWeight,Fin.addCases_right] using
      MvPolynomial.isWeightedHomogeneous_X K (vertexWeight n) (Fin.natAdd n v)
  exact (hxu.mul hyv).sub (by simpa only [add_comm] using hxv.mul hyu)

theorem vertexPart_mem (G : SimpleGraph (Fin n)) (a : Fin n → ℕ) (f : P K n)
    (hf : f ∈ LaClairPath.edgeIdeal G x y) :
    vertexPart a f ∈ LaClairPath.edgeIdeal G x y :=
  MvPolynomial.weightedHomogeneousComponent_mem_of_mem K (vertexWeight n)
    (edgeIdeal_vertex_homogeneous G) hf a

end LaClairStrand

namespace LaClairColors

open scoped BigOperators Classical
variable {V C A B T : Type*} [Fintype V] [LinearOrder V]

abbrev Allocation (a : V → ℕ) := ∀ v, Fin (a v+1)

def Standard {a : V → ℕ} (c : V → C) (color : V → A) (k : Allocation a) : Prop :=
  (∀ u v, c u=c v → 0 < (k u : ℕ) → 0 < (k v : ℕ) → color u=color v) ∧
    ∀ u v, c u=c v → color u=color v → u<v → 0 < (k u : ℕ) → (k v : ℕ)=a v

noncomputable def marked {a : V → ℕ} (c : V → C) (k : Allocation a) (t : C) : Finset V :=
  Finset.univ.filter (fun v => c v=t ∧ 0 < (k v : ℕ))

lemma mem_marked {a : V → ℕ} (c : V → C) (k : Allocation a) (t : C) (v : V) :
    v ∈ marked c k t ↔ c v=t ∧ 0 < (k v : ℕ) := by simp [marked]

noncomputable def pivot {a : V → ℕ} (c : V → C) (k : Allocation a) (t : C) : Option V :=
  if h : (marked c k t).Nonempty then some ((marked c k t).min' h) else none

lemma pivot_none_iff {a : V → ℕ} (c : V → C) (k : Allocation a) (t : C) :
    pivot c k t = none ↔ ∀ v, c v=t → (k v : ℕ)=0 := by
  rw [pivot]
  split
  next h =>
    obtain ⟨v,hv⟩ := h
    obtain ⟨hc,hp⟩ := (mem_marked _ _ _ _).mp hv
    constructor
    · intro hh
      cases hh
    · intro hh
      exact (hp.ne' (hh v hc)).elim
  next h =>
    exact ⟨fun _ v hv => Nat.eq_zero_of_not_pos (fun hp => h
      ⟨v,(mem_marked _ _ _ _).mpr ⟨hv,hp⟩⟩),fun _ => rfl⟩

lemma pivot_some_iff {a : V → ℕ} (c : V → C) (k : Allocation a) (t : C) (v : V) :
    pivot c k t=some v ↔ c v=t ∧ 0 < (k v : ℕ) ∧ ∀ u, c u=t → 0 < (k u : ℕ) → v ≤ u := by
  rw [pivot]
  split
  next h =>
    have hm := (mem_marked _ _ _ _).mp (Finset.min'_mem (marked c k t) h)
    constructor
    · rintro he
      cases Option.some.inj he
      exact ⟨hm.1,hm.2,fun u hu hp => Finset.min'_le _ u ((mem_marked _ _ _ _).mpr ⟨hu,hp⟩)⟩
    · rintro ⟨hc,hp,hl⟩
      apply congrArg some
      exact le_antisymm (Finset.min'_le _ v ((mem_marked _ _ _ _).mpr ⟨hc,hp⟩))
        (hl _ hm.1 hm.2)
  next h =>
    constructor
    · intro he
      cases he
    · intro hh
      exact (h ⟨v,(mem_marked _ _ _ _).mpr ⟨hh.1,hh.2.1⟩⟩).elim

noncomputable def recolor {a : V → ℕ} (c : V → C) (color : V → B) (k : Allocation a)
    (v : V) : Fin (a v+1) :=
  match pivot c k (c v) with
  | none => 0
  | some p => if p=v then k v else if p<v ∧ color p=color v then Fin.last (a v) else 0

lemma recolor_at {a : V → ℕ} (c : V → C) (color : V → B) (k : Allocation a)
    (v : V) (hp : pivot c k (c v)=some v) : recolor c color k v=k v := by
  simp [recolor,hp]

lemma recolor_positive {a : V → ℕ} (c : V → C) (color : V → B) (k : Allocation a)
    {p v : V} (hp : pivot c k (c v)=some p) (hv : 0 < (recolor c color k v : ℕ)) :
    p ≤ v ∧ color p=color v := by
  by_cases he : p=v
  · simp [he]
  · by_cases hh : p<v ∧ color p=color v
    · exact ⟨hh.1.le,hh.2⟩
    · simp [recolor,hp,he,hh] at hv

lemma pivot_recolor {a : V → ℕ} (c : V → C) (color : V → B) (k : Allocation a) (t : C) :
    pivot c (recolor c color k) t = pivot c k t := by
  cases hp : pivot c k t with
  | none =>
    apply (pivot_none_iff _ _ _).mpr
    intro v hv
    simp [recolor,hv,hp]
  | some p =>
    obtain ⟨hcp,hpp,_⟩ := (pivot_some_iff _ _ _ _).mp hp
    apply (pivot_some_iff _ _ _ _).mpr
    refine ⟨hcp,?_,fun v hc hv => (recolor_positive c color k (hc ▸ hp) hv).1⟩
    simpa [recolor,hcp,hp] using hpp

theorem standard_recolor {a : V → ℕ} (c : V → C) (color : V → B) (k : Allocation a) :
    Standard c color (recolor c color k) := by
  constructor
  · intro u v hc hu hv
    cases hp : pivot c k (c u) with
    | none => simp [recolor,hp] at hu
    | some p =>
      exact (recolor_positive c color k hp hu).2.symm.trans
        (recolor_positive c color k (hc ▸ hp) hv).2
  · intro u v hc he huv hu
    cases hp : pivot c k (c u) with
    | none => simp [recolor,hp] at hu
    | some p =>
      obtain ⟨hle,hcol⟩ := recolor_positive c color k hp hu
      have hpv := lt_of_le_of_lt hle huv
      simp [recolor,← hc,hp,hpv.ne,hpv,hcol.trans he]

theorem recolor_identity {a : V → ℕ} (c : V → C) (color : V → A) (k : Allocation a)
    (hk : Standard c color k) : recolor c color k = k := by
  funext v
  cases hp : pivot c k (c v) with
  | none =>
    have hv := (pivot_none_iff _ _ _).mp hp v rfl
    apply Fin.ext
    simp [recolor,hp,hv]
  | some p =>
    obtain ⟨hc,hpos,hmin⟩ := (pivot_some_iff _ _ _ _).mp hp
    by_cases he : p=v
    · subst p
      exact recolor_at _ _ _ _ hp
    · by_cases hh : p<v ∧ color p=color v
      · apply Fin.ext
        simp [recolor,hp,he,hh,hk.2 p v hc hh.2 hh.1 hpos]
      · have hz : (k v : ℕ)=0 := Nat.eq_zero_of_not_pos (fun hv =>
          hh ⟨lt_of_le_of_ne (hmin v rfl hv) he,hk.1 p v hc hpos hv⟩)
        apply Fin.ext
        simp [recolor,hp,he,hh,hz]

lemma recolor_recolor {a : V → ℕ} (c : V → C) (f : V → A) (g : V → B) (k : Allocation a) :
    recolor c g (recolor c f k) = recolor c g k := by
  funext v
  cases hp : pivot c k (c v) with
  | none => simp [recolor,pivot_recolor,hp]
  | some p =>
    by_cases he : p=v
    · subst p
      rw [recolor_at _ _ _ _ ((pivot_recolor c f k _).trans hp),recolor_at _ _ _ _ hp,
        recolor_at _ _ _ _ hp]
    · simp [recolor,pivot_recolor,hp,he]

noncomputable def standardEquiv (a : V → ℕ) (c : V → C) (f : V → A) (g : V → B) :
    {k : Allocation a // Standard c f k} ≃ {k : Allocation a // Standard c g k} where
  toFun k := ⟨recolor c g k.1,standard_recolor _ _ _⟩
  invFun k := ⟨recolor c f k.1,standard_recolor _ _ _⟩
  left_inv k := Subtype.ext ((recolor_recolor c g f k.1).trans (recolor_identity _ _ _ k.2))
  right_inv k := Subtype.ext ((recolor_recolor c f g k.1).trans (recolor_identity _ _ _ k.2))

end LaClairColors

namespace LaClairGraph

open LaClairPolynomial LaClairMonomial LaClairFaces LaClairFaceRing LaClairColors
open scoped BigOperators Classical
variable {A : Type*} {n : ℕ}

abbrev Slot (n : ℕ) := Fin (n+n)
abbrev Exponent (n : ℕ) := Slot n →₀ ℕ
abbrev xi (v : Fin n) : Slot n := v.castAdd n
abbrev yi (v : Fin n) : Slot n := Fin.natAdd n v

def owner : Slot n → Fin n := Fin.addCases id id

@[simp] lemma owner_x (v : Fin n) : owner (xi v)=v := by simp [owner,xi]
@[simp] lemma owner_y (v : Fin n) : owner (yi v)=v := by
  simp only [owner,yi,Fin.addCases_right,id_eq]

def vd (e : Exponent n) (v : Fin n) : ℕ := e (xi v)+e (yi v)

noncomputable def counts (e : Exponent n) : Allocation (vd e) :=
  fun v => ⟨e (xi v),by simp [vd]⟩

def admissible (G : SimpleGraph (Fin n)) (α : Fin n → A) (a : Fin n → ℕ)
    (X Y : Fin n → Prop) : Prop :=
  (∀ u v, activeLabel G a u=activeLabel G a v → X u → X v → α u=α v) ∧
  ∀ u v, activeLabel G a u=activeLabel G a v → α u=α v → u<v → X u → ¬ Y v

lemma label_push (G : SimpleGraph (Fin n)) (a b : Fin n → ℕ)
    (hab : ∀ i, 0<a i → 0<b i) {u v : Fin n} (hu : 0<a u) (hv : 0<a v)
    (he : activeLabel G a u=activeLabel G a v) : activeLabel G b u=activeLabel G b v := by
  simpa only [activeComponentMap_label G a b hab u hu,activeComponentMap_label G a b hab v hv] using
    congrArg (activeComponentMap G a b hab) he

lemma admissible_pull (G : SimpleGraph (Fin n)) (α : Fin n → A) (a b : Fin n → ℕ)
    (X Y U W : Fin n → Prop) (hab : ∀ i, 0<a i → 0<b i)
    (hx : ∀ i, X i → 0<a i ∧ U i) (hy : ∀ i, Y i → 0<a i ∧ W i)
    (hh : admissible G α b U W) : admissible G α a X Y := by
  constructor
  · intro u v he hu hv
    exact hh.1 u v (label_push G a b hab (hx u hu).1 (hx v hv).1 he) (hx u hu).2 (hx v hv).2
  · intro u v he ha huv hu hv
    exact hh.2 u v (label_push G a b hab (hx u hu).1 (hy v hv).1 he) ha huv (hx u hu).2 (hy v hv).2

noncomputable def active (T : Finset (Slot n)) (i : Fin n) : ℕ :=
  if xi i ∈ T ∨ yi i ∈ T then 1 else 0

lemma active_pos (T : Finset (Slot n)) (i : Fin n) : 0<active T i ↔ xi i ∈ T ∨ yi i ∈ T := by
  unfold active
  split <;> simp_all

noncomputable def faces (G : SimpleGraph (Fin n)) (α : Fin n → A) : Faces (Slot n) where
  allow S := admissible G α (active Sᶜ) (fun i => xi i ∈ Sᶜ) (fun i => yi i ∈ Sᶜ)
  up := by
    intro S T h hh
    have ht : Tᶜ ⊆ Sᶜ := compl_le_compl h
    apply admissible_pull G α (active Tᶜ) (active Sᶜ) _ _ _ _ _ _ _ hh
    · intro i hi
      exact (active_pos _ _).mpr (((active_pos _ _).mp hi).imp (@ht _) (@ht _))
    · exact fun i hi => ⟨(active_pos _ _).mpr (Or.inl hi),ht hi⟩
    · exact fun i hi => ⟨(active_pos _ _).mpr (Or.inr hi),ht hi⟩

lemma face_iff (G : SimpleGraph (Fin n)) (α : Fin n → A) (T : Finset (Slot n)) :
    faceOf (faces G α) T ↔ admissible G α (active T) (fun i => xi i ∈ T) (fun i => yi i ∈ T) := by
  simp [faceOf,faces]

lemma good_iff (G : SimpleGraph (Fin n)) (α : Fin n → A) (e : Exponent n) :
    Good (faces G α) e ↔ Standard (activeLabel G (vd e)) α (counts e) := by
  rw [Good,face_iff]
  have ha (i : Fin n) : 0<active e.support i ↔ 0<vd e i := by
    rw [active_pos]
    simp only [Finsupp.mem_support_iff,vd]
    omega
  have he : admissible G α (active e.support) (fun i => xi i ∈ e.support) (fun i => yi i ∈ e.support) ↔
      admissible G α (vd e) (fun i => 0<e (xi i)) (fun i => 0<e (yi i)) := by
    constructor
    · apply admissible_pull
      · exact fun i => (ha i).mpr
      · exact fun i hi => ⟨by unfold vd; omega,Finsupp.mem_support_iff.mpr hi.ne'⟩
      · exact fun i hi => ⟨by unfold vd; omega,Finsupp.mem_support_iff.mpr hi.ne'⟩
    · apply admissible_pull
      · exact fun i => (ha i).mp
      · exact fun i hi => ⟨(active_pos _ _).mpr (Or.inl hi),Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)⟩
      · exact fun i hi => ⟨(active_pos _ _).mpr (Or.inr hi),Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)⟩
  rw [he]
  simp [admissible,Standard,counts,vd,Nat.pos_iff_ne_zero]

end LaClairGraph

namespace LaClairGraph

open LaClairPolynomial LaClairPath MvPolynomial
open scoped BigOperators Classical
variable {K : Type*} [Field K] {n : ℕ}

noncomputable def yα (α : Fin n → K) (i : Fin n) : P K n := y i+C (α i)*x i

noncomputable def graphIdeal (G : SimpleGraph (Fin n)) (α : Fin n → K) : Ideal (P K n) :=
  edgeIdeal G x (yα α)

noncomputable def mon (e : Exponent n) : P K n := monomial e 1

noncomputable def incAt (e : Exponent n) (j : Slot n) : Exponent n := e+Finsupp.single j 1

noncomputable def decAt (e : Exponent n) (j : Slot n) : Exponent n := e-Finsupp.single j 1

lemma inc_dec (e : Exponent n) {j : Slot n} (h : 0<e j) : incAt (decAt e j) j=e :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)

lemma mon_inc (e : Exponent n) (j : Slot n) :
    mon (incAt e j) = (mon e : P K n)*X j := by
  simp [mon,incAt,MvPolynomial.X,monomial_mul]

lemma dec_other (e : Exponent n) (j l : Slot n) (h : l≠j) : decAt e j l=e l := by
  simp [decAt,Finsupp.tsub_apply,Finsupp.single_apply,h.symm]

lemma vd_dec_other (e : Exponent n) (j : Slot n) (i : Fin n) (h : i ≠ owner j) :
    vd (decAt e j) i=vd e i := by
  have hx : xi i ≠ j := fun hh => h (by rw [← hh,owner_x])
  have hy : yi i ≠ j := fun hh => h (by rw [← hh,owner_y])
  simp only [vd,dec_other e j _ hx,dec_other e j _ hy]

lemma edge_mem (G : SimpleGraph (Fin n)) (α : Fin n → K) {u v : Fin n} (h : G.Adj u v) :
    minor x (yα α) u v ∈ graphIdeal G α := Ideal.subset_span ⟨u,v,h,rfl⟩

lemma minor_step {R : Type*} [CommRing R] (J : Ideal R) (a b : Fin n → R)
    (q : R) (u w v : Fin n) (ht : q*minor a b w v ∈ J) (he : minor a b u w ∈ J) :
    q*a w*minor a b u v ∈ J ∧ q*b w*minor a b u v ∈ J := by
  constructor
  · convert J.add_mem (J.mul_mem_left (a u) ht) (J.mul_mem_left (q*a v) he) using 1
    unfold minor
    ring
  · convert J.add_mem (J.mul_mem_left (b u) ht) (J.mul_mem_left (q*b v) he) using 1
    unfold minor
    ring

lemma path_mem (G : SimpleGraph (Fin n)) (α : Fin n → K) (middle : List (Fin n))
    (u v : Fin n) (hp : ChainTo G u middle v) (hn : middle.Nodup) (e : Exponent n)
    (ha : ∀ i ∈ middle, 0<vd e i) :
    mon e * minor x (yα α) u v ∈ graphIdeal G α := by
  induction middle generalizing u e with
  | nil => exact (graphIdeal G α).mul_mem_left _ (edge_mem G α hp)
  | cons w rest ih =>
    have ⟨huw,hr⟩ := hp
    obtain ⟨hwr,hn'⟩ := List.nodup_cons.mp hn
    have haw := ha w List.mem_cons_self
    have step (j : Slot n) (hj : owner j=w) :
        mon (decAt e j) * x w * minor x (yα α) u v ∈ graphIdeal G α ∧
        mon (decAt e j) * yα α w * minor x (yα α) u v ∈ graphIdeal G α := by
      apply minor_step
      · apply ih w hr hn' (decAt e j)
        intro i hi
        rw [vd_dec_other e j i (fun he => hwr (he.trans hj ▸ hi))]
        exact ha i (List.mem_cons_of_mem w hi)
      · exact edge_mem G α huw
    by_cases hx : 0<e (xi w)
    · have hh := (step (xi w) (owner_x _)).1
      rw [← inc_dec e hx,mon_inc]
      exact hh
    · have hy : 0<e (yi w) := by unfold vd at haw; omega
      obtain ⟨hhx,hhy⟩ := step (yi w) (owner_y _)
      rw [← inc_dec e hy,mon_inc]
      change mon (decAt e (yi w))*y w*minor x (yα α) u v ∈ graphIdeal G α
      convert (graphIdeal G α).sub_mem hhy ((graphIdeal G α).mul_mem_left (C (α w)) hhx) using 1
      unfold yα
      ring

lemma endpoint_path (G : SimpleGraph (Fin n)) (α : Fin n → K) (e : Exponent n)
    {u v : Fin n} (hne : u≠v) (hu : 0<vd e u) (hv : 0<vd e v)
    (hc : LaClairMonomial.activeLabel G (vd e) u=LaClairMonomial.activeLabel G (vd e) v)
    (j l : Slot n) (hj : owner j=u) (hl : owner l=v) :
    mon (decAt (decAt e j) l)*minor x (yα α) u v ∈ graphIdeal G α := by
  obtain ⟨m,hp,hn,hum,hvm,ha⟩ := LaClairMonomial.activeLabel_clean_chain G (vd e) u v hne hc hu hv
  apply path_mem G α m u v hp hn
  intro i hi
  rw [vd_dec_other _ l i (fun he => hvm (he.trans hl ▸ hi)),
    vd_dec_other _ j i (fun he => hum (he.trans hj ▸ hi))]
  exact ha i hi

end LaClairGraph

namespace LaClairGraph

open LaClairPolynomial LaClairMonomial LaClairPath LaClairFaces LaClairFaceRing MvPolynomial
open scoped BigOperators Classical
variable {K : Type*} [Field K] {n : ℕ}

def wt (n : ℕ) : Slot n → ℕ := Fin.addCases (fun i => n-i.val) (fun _ => 0)
noncomputable def score (e : Exponent n) : ℕ := Finsupp.weight (wt n) e

@[simp] lemma wt_x (i : Fin n) : wt n (xi i)=n-i.val := by
  simp only [wt,xi,Fin.addCases_left]

@[simp] lemma wt_y (i : Fin n) : wt n (yi i)=0 := by
  simp only [wt,yi,Fin.addCases_right]

lemma score_inc (e : Exponent n) (j : Slot n) : score (incAt e j)=score e+wt n j := by
  simp [score,incAt,Finsupp.weight_single]

noncomputable def pair (e : Exponent n) (j l : Slot n) : Exponent n := incAt (incAt e j) l

lemma pair_comm (e : Exponent n) (j l : Slot n) : pair e j l=pair e l j := by
  simp [pair,incAt,add_right_comm]

lemma peel_pair (e : Exponent n) {j l : Slot n} (hj : 0<e j) (hl : 0<e l) (hne : l≠j) :
    pair (decAt (decAt e j) l) j l=e := by
  rw [pair_comm,pair,inc_dec _ (show 0<decAt e j l by rwa [dec_other _ _ _ hne]),inc_dec e hj]

lemma score_pair (e : Exponent n) (j l : Slot n) : score (pair e j l)=score e+wt n j+wt n l := by
  simp only [pair,score_inc]

lemma mon_pair (e : Exponent n) (j l : Slot n) :
    mon (pair e j l) = (mon e : P K n)*X j*X l := by simp only [pair,mon_inc]

lemma x_ne_y (u v : Fin n) : xi u ≠ yi v := by
  intro h
  have he := congrArg Fin.val h
  change u.val=n+v.val at he
  omega

lemma vd_inc_x (e : Exponent n) (u i : Fin n) :
    vd (incAt e (xi u)) i=vd e i+if u=i then 1 else 0 := by
  simp only [vd,incAt,Finsupp.add_apply,Finsupp.single_apply,if_neg (x_ne_y u i),
    add_zero,Fin.castAdd_inj]
  omega

lemma vd_inc_y (e : Exponent n) (u i : Fin n) :
    vd (incAt e (yi u)) i=vd e i+if u=i then 1 else 0 := by
  simp only [vd,incAt,Finsupp.add_apply,Finsupp.single_apply,if_neg (x_ne_y i u).symm,
    add_zero,Fin.natAdd_inj,add_assoc]

lemma pair_vd (e : Exponent n) (u v : Fin n) :
    vd (pair e (xi u) (yi v))=vd (pair e (xi u) (xi v)) ∧
    vd (pair e (xi v) (yi u))=vd (pair e (xi u) (xi v)) := by
  constructor <;> funext i <;> simp only [pair,vd_inc_x,vd_inc_y] <;> omega

lemma relation (G : SimpleGraph (Fin n)) (α : Fin n → K) (e : Exponent n) (u v : Fin n)
    (he : mon e * minor x (yα α) u v ∈ graphIdeal G α) :
    mon (pair e (xi u) (yi v))-mon (pair e (xi v) (yi u))+
      C (α v-α u)*mon (pair e (xi u) (xi v)) ∈ graphIdeal G α := by
  convert he using 1
  simp only [mon_pair,map_sub,LaClairPath.minor,yα,x,y,xi,yi]
  ring

lemma lower (G : SimpleGraph (Fin n)) (α : Fin n → K) (e : Exponent n) (bad : ¬ Good (faces G α) e) :
    ∃ p : P K n, Ideal.Quotient.mk (graphIdeal G α) p=Ideal.Quotient.mk _ (mon e) ∧
      ∀ b ∈ p.support,score b<score e ∧ vd b=vd e := by
  rw [good_iff,LaClairColors.Standard] at bad
  by_cases hd : ∃ u v, activeLabel G (vd e) u=activeLabel G (vd e) v ∧
      0<e (xi u) ∧ 0<e (xi v) ∧ α u≠α v
  · obtain ⟨u,v,hc,hu,hv,hne⟩ := hd
    have huv : u≠v := fun he => hne (congrArg α he)
    let q := decAt (decAt e (xi u)) (xi v)
    let A := pair q (xi u) (yi v)
    let B := pair q (xi v) (yi u)
    have hq : pair q (xi u) (xi v)=e :=
      peel_pair _ hu hv (fun he => huv (by simpa only [owner_x] using (congrArg owner he).symm))
    have hh := relation G α q u v (endpoint_path G α e huv
      (by unfold vd; omega) (by unfold vd; omega) hc _ _ (owner_x u) (owner_x v))
    change mon A-mon B+C (α v-α u)*mon (pair q (xi u) (xi v)) ∈ _ at hh
    rw [hq] at hh
    have hδ : α v-α u≠0 := sub_ne_zero.mpr hne.symm
    have hinv : (C (α v-α u)⁻¹ : P K n)*C (α v-α u)=1 := by
      rw [← map_mul,inv_mul_cancel₀ hδ,map_one]
    refine ⟨C (α v-α u)⁻¹*(mon B-mon A),Eq.symm (Ideal.Quotient.eq.mpr ?_),?_⟩
    · convert (graphIdeal G α).mul_mem_left (C (α v-α u)⁻¹) hh using 1
      linear_combination -(mon e)*hinv
    · intro b hb
      have hor : b=B ∨ b=A := by
        by_contra! h
        exact mem_support_iff.mp hb (by simp [coeff_C_mul,coeff_sub,mon,coeff_monomial,h.1.symm,h.2.symm])
      rw [← hq]
      have hdegree := pair_vd q u v
      have hu' := u.isLt
      have hv' := v.isLt
      rcases hor with rfl|rfl
      · exact ⟨by simp only [B,score_pair,wt_x,wt_y]; omega,hdegree.2⟩
      · exact ⟨by simp only [A,score_pair,wt_x,wt_y]; omega,hdegree.1⟩
  · have hcol : ∀ u v, activeLabel G (vd e) u=activeLabel G (vd e) v →
        0<e (xi u) → 0<e (xi v) → α u=α v := by
      intro u v hc hu hv
      by_contra he
      exact hd ⟨u,v,hc,hu,hv,he⟩
    have hs := not_and.mp bad hcol
    push_neg at hs
    obtain ⟨u,v,hc,hcolor,huv,hu,hv'⟩ := hs
    change 0<e (xi u) at hu
    change e (xi v)≠vd e v at hv'
    have hv : 0<e (yi v) := by unfold vd at hv'; omega
    let q := decAt (decAt e (xi u)) (yi v)
    let B := pair q (xi v) (yi u)
    have hq : pair q (xi u) (yi v)=e := peel_pair _ hu hv (x_ne_y u v).symm
    have hh := relation G α q u v (endpoint_path G α e huv.ne
      (by unfold vd; omega) (by unfold vd; omega) hc _ _ (owner_x u) (owner_y v))
    simp only [hq,← hcolor,sub_self,map_zero,zero_mul,add_zero] at hh
    refine ⟨mon B,Eq.symm (Ideal.Quotient.eq.mpr hh),?_⟩
    intro b hb
    have heq : b=B := by simpa [mon,eq_comm] using hb
    rw [heq,← hq]
    have hl : u.val<v.val := huv
    have hn := v.isLt
    exact ⟨by simp only [B,score_pair,wt_x,wt_y]; omega,
      (pair_vd q u v).2.trans (pair_vd q u v).1.symm⟩

end LaClairGraph

namespace LaClairGraph

open LaClairPolynomial LaClairMonomial LaClairColors MvPolynomial Submodule
open scoped BigOperators Classical
variable {K : Type*} [Field K] {n : ℕ}

abbrev Family {A : Type*} (G : SimpleGraph (Fin n)) (a : Fin n → ℕ) (α : Fin n → A) :=
  {k : Allocation a // Standard (activeLabel G a) α k}

noncomputable def exponent {a : Fin n → ℕ} (k : Allocation a) : Exponent n :=
  allocationExponent a (fun i => k i)

@[simp] lemma exponent_x {a : Fin n → ℕ} (k : Allocation a) (i : Fin n) :
    exponent k (xi i)=k i := allocationExponent_x _ _ _

@[simp] lemma exponent_y {a : Fin n → ℕ} (k : Allocation a) (i : Fin n) :
    exponent k (yi i)=a i-k i := allocationExponent_y _ _ _

@[simp] lemma vd_exponent {a : Fin n → ℕ} (k : Allocation a) : vd (exponent k)=a := by
  funext i
  simp only [vd,exponent_x,exponent_y]
  exact Nat.add_sub_of_le (Nat.le_of_lt_succ (k i).isLt)

lemma exponent_counts (e : Exponent n) : exponent (counts e)=e := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact exponent_x _ i
  · change exponent (counts e) (yi i)=e (yi i)
    simp only [exponent_y,counts,vd,Nat.add_sub_cancel_left]

lemma packed_injective {C : Type*} [DecidableEq C] (a : Fin n → ℕ) (c : Fin n → C)
    (k l : Allocation a) (hk : Standard c (fun _ => ()) k) (hl : Standard c (fun _ => ()) l)
    (he : countExponent c (fun i => k i)=countExponent c (fun i => l i)) : k=l := by
  have one (b d : Allocation a) (hb : Standard c (fun _ => ()) b)
      (hd : Standard c (fun _ => ()) d) (eqc : countExponent c (fun i => b i)=countExponent c (fun i => d i))
      (u : Fin n) : (b u : ℕ)≤d u := by
    by_contra! hu
    let s := Finset.univ.filter (fun i => c i=c u)
    have hs : ∑ i ∈ s,(b i : ℕ)=∑ i ∈ s,(d i : ℕ) := by
      simpa only [countExponent_apply,BoundedTokenTransport.fibreSum] using
        congrArg (fun e : C →₀ ℕ => e (c u)) eqc
    obtain ⟨v,hv,hlt⟩ : ∃ v ∈ s,(b v : ℕ)<d v := by
      by_contra! hg
      have hh := Finset.sum_lt_sum hg ⟨u,by simp [s],hu⟩
      omega
    have hcv : c v=c u := (Finset.mem_filter.mp hv).2
    rcases lt_trichotomy u v with huv|huv|hvu
    · have hv' := hb.2 u v hcv.symm rfl huv (by omega)
      have hvb := (d v).isLt
      omega
    · subst v
      omega
    · have hu' := hd.2 v u hcv rfl hvu (by omega)
      have hub := (b u).isLt
      omega
  funext i
  exact Fin.ext (le_antisymm (one k l hk hl he i) (one l k hl hk he.symm i))

lemma ordinary_independent (G : SimpleGraph (Fin n)) (a : Fin n → ℕ) :
    LinearIndependent K (fun k : Family G a (fun _ => ()) =>
      Ideal.Quotient.mkₐ K (LaClairPath.edgeIdeal G x y) (mon (exponent k.1) : P K n)) := by
  rw [linearIndependent_iff']
  intro s b he
  have hz : (∑ k ∈ s,C (b k)*LaClairMonomial.allocation x y a (fun i => (k.1 i : ℕ))) ∈
      LaClairPath.edgeIdeal G (x : Fin n → P K n) y := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ K _ _ = 0
    simpa only [allocation_as_monomial _ _ (fun i => Nat.le_of_lt_succ (Fin.isLt _)),
      C_mul',map_sum,map_smul,exponent,mon] using he
  apply allocation_component_linear_independence G a (activeLabel G a) (activeLabel_eq_of_adj G a)
    s (fun k i => (k.1 i : ℕ)) b (fun k _ i => Nat.le_of_lt_succ (k.1 i).isLt) _ hz
  intro k hk l hl he
  exact Subtype.ext (packed_injective _ _ _ _ k.2 l.2 he)

lemma independent_of_equal_count {I J M : Type*} [Fintype I] [Fintype J]
    [AddCommGroup M] [Module K M] (E : I ≃ J) (f : I → M) (g : J → M)
    (hf : LinearIndependent K f) (hspan : ∀ i,f i ∈ span K (Set.range g)) :
    LinearIndependent K g := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  rw [← Fintype.card_congr E,← finrank_span_eq_card hf]
  letI := FiniteDimensional.span_of_finite (K := K) (Set.finite_range g)
  exact Submodule.finrank_mono (span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hspan i))

end LaClairGraph

namespace LaClairGraph

open LaClairPolynomial LaClairPath MvPolynomial
open scoped BigOperators Classical
variable {K : Type*} [Field K] {n : ℕ}

noncomputable def shift (α : Fin n → K) : P K n →ₐ[K] P K n :=
  aeval (Fin.addCases x (yα α))

@[simp] lemma shift_x (α : Fin n → K) (i : Fin n) : shift α (x i)=x i := by
  simp only [shift,x,aeval_X,Fin.addCases_left]

@[simp] lemma shift_y (α : Fin n → K) (i : Fin n) : shift α (y i)=yα α i := by
  simp only [shift,y,aeval_X,Fin.addCases_right]

@[simp] lemma shift_C (α : Fin n → K) (b : K) : shift α (C b)=C b := (shift α).commutes b

lemma shift_yα (α β : Fin n → K) (i : Fin n) : shift β (yα α i)=yα (α+β) i := by
  simp only [yα,map_add,map_mul,shift_y,shift_x,shift_C,Pi.add_apply]
  ring

lemma shift_inverse (α : Fin n → K) (p : P K n) : shift (-α) (shift α p)=p := by
  have he : (shift (-α)).comp (shift α) = AlgHom.id K (P K n) := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · change shift (-α) (shift α (x i))=x i
      simp only [shift_x]
    · change shift (-α) (shift α (y i))=y i
      simp [shift_y,shift_yα,yα]
  exact AlgHom.congr_fun he p

lemma shift_ideal (G : SimpleGraph (Fin n)) (α β γ : Fin n → K) (he : α+β=γ) :
    graphIdeal G α ≤ (graphIdeal G γ).comap (shift β).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨u,v,huv,rfl⟩
  change shift β (minor x (yα α) u v) ∈ graphIdeal G γ
  simp only [minor,map_sub,map_mul,shift_x,shift_yα,he]
  exact edge_mem G γ huv

lemma zero_ideal (G : SimpleGraph (Fin n)) :
    graphIdeal G (0 : Fin n → K)=edgeIdeal G x y := by
  have he : yα (0 : Fin n → K)=y := by funext i; simp [yα]
  rw [graphIdeal,he]

noncomputable def shiftLift (G : SimpleGraph (Fin n)) (α β γ : Fin n → K) (h : α+β=γ) :
    P K n ⧸ graphIdeal G α →ₐ[K] P K n ⧸ graphIdeal G γ :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K _).comp (shift β)) (fun _ hp =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (shift_ideal G α β γ h hp))

lemma shiftLift_mk (G : SimpleGraph (Fin n)) (α β γ : Fin n → K) (h : α+β=γ) (p : P K n) :
    shiftLift G α β γ h (Ideal.Quotient.mkₐ K _ p)=Ideal.Quotient.mkₐ K _ (shift β p) := rfl

lemma shift_weighted {M : Type*} [AddCommMonoid M] (w : Slot n → M)
    (hw : ∀ i,w (xi i)=w (yi i)) (α : Fin n → K) {m : M} {p : P K n}
    (hp : p.IsWeightedHomogeneous w m) : (shift α p).IsWeightedHomogeneous w m := by
  let f : Slot n → P K n := Fin.addCases x (yα α)
  have hf (j : Slot n) : (f j).IsWeightedHomogeneous w (w j) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [f,Fin.addCases_left,x] using isWeightedHomogeneous_X K w (xi i)
    · simp only [f,Fin.addCases_right]
      apply (isWeightedHomogeneous_X K w (yi i)).add
      exact hw i ▸ (isWeightedHomogeneous_X K w (xi i)).C_mul (α i)
  apply IsWeightedHomogeneous.induction_on (motive := fun q _ => (shift α q).IsWeightedHomogeneous w m)
    _ _ _ hp
  · rw [map_zero]
    exact isWeightedHomogeneous_zero _ _ _
  · intro q r _ _ hq hr
    rw [map_add]
    exact hq.add hr
  · intro e b he
    change (aeval f (monomial e b)).IsWeightedHomogeneous w m
    rw [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),← he,Finsupp.weight_eq_sum]
    exact (IsWeightedHomogeneous.prod Finset.univ _ _ (fun j _ => (hf j).pow (e j))).C_mul b

lemma graph_part {M : Type*} [AddCommMonoid M] [DecidableEq M] (w : Slot n → M)
    (hw : ∀ i,w (xi i)=w (yi i)) (G : SimpleGraph (Fin n)) (α : Fin n → K) (m : M)
    (p : P K n) (hp : p ∈ graphIdeal G α) :
    weightedHomogeneousComponent w m p ∈ graphIdeal G α := by
  letI : GradedAlgebra (weightedHomogeneousSubmodule K w) := weightedGradedAlgebra K w
  apply weightedHomogeneousComponent_mem_of_mem K w _ hp m
  apply Ideal.homogeneous_span
  rintro q ⟨u,v,huv,rfl⟩
  refine ⟨w (xi u)+w (xi v),?_⟩
  change (minor x (yα α) u v).IsWeightedHomogeneous w (w (xi u)+w (xi v))
  have hx (j : Fin n) : (x j : P K n).IsWeightedHomogeneous w (w (xi j)) :=
    isWeightedHomogeneous_X K w (xi j)
  have hy (j : Fin n) : (yα α j).IsWeightedHomogeneous w (w (xi j)) := by
    apply IsWeightedHomogeneous.add _ ((hx j).C_mul _)
    exact (hw j).symm ▸ isWeightedHomogeneous_X K w (yi j)
  exact ((hx u).mul (hy v)).sub (by simpa only [add_comm] using (hx v).mul (hy u))

lemma graph_total_part (G : SimpleGraph (Fin n)) (α : Fin n → K) (p : P K n)
    (hp : p ∈ graphIdeal G α) (d : ℕ) : homogeneousComponent d p ∈ graphIdeal G α :=
  graph_part 1 (fun _ => rfl) G α d p hp

lemma wvertex (i : Fin n) : LaClairStrand.vertexWeight n (xi i)=LaClairStrand.vertexWeight n (yi i) := by
  simp only [LaClairStrand.vertexWeight,xi,yi,Fin.addCases_left,Fin.addCases_right]

lemma shift_vertex (α : Fin n → K) (a : Fin n → ℕ) {p : P K n} (hp : IsVertexHomogeneous a p) :
    IsVertexHomogeneous a (shift α p) :=
  (LaClairStrand.vertex_homogeneous_iff_weighted _ _).mpr (shift_weighted _ wvertex α
    ((LaClairStrand.vertex_homogeneous_iff_weighted _ _).mp hp))

end LaClairGraph

namespace LaClairGraph

open LaClairPolynomial LaClairMonomial LaClairColors LaClairFaceRing MvPolynomial Submodule
open scoped BigOperators Classical
variable {K : Type*} [Field K] {n : ℕ}

noncomputable def image (G : SimpleGraph (Fin n)) (a : Fin n → ℕ) (α : Fin n → K)
    (k : Family G a α) : P K n ⧸ graphIdeal G α :=
  Ideal.Quotient.mkₐ K _ (mon (exponent k.1))

lemma good_rep (G : SimpleGraph (Fin n)) (a : Fin n → ℕ) (α : Fin n → K) (e : Exponent n)
    (ha : vd e=a) (hg : Good (faces G α) e) : ∃ k : Family G a α,exponent k.1=e := by
  subst a
  exact ⟨⟨counts e,(good_iff _ _ _).mp hg⟩,exponent_counts _⟩

lemma linear_expand (J : Ideal (P K n)) (p : P K n) :
    Ideal.Quotient.mkₐ K J p = ∑ e ∈ p.support,p.coeff e • Ideal.Quotient.mkₐ K J (mon e) := by
  conv_lhs => rw [p.as_sum,map_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [← map_smul,← C_mul',mon,C_mul_monomial,mul_one]

lemma mon_span (G : SimpleGraph (Fin n)) (α : Fin n → K) (a : Fin n → ℕ) (e : Exponent n)
    (ha : vd e=a) :
    Ideal.Quotient.mkₐ K (graphIdeal G α) (mon e) ∈ span K (Set.range (image G a α)) := by
  induction hs : score e using Nat.strong_induction_on generalizing e with
  | h j ih =>
    by_cases hg : Good (faces G α) e
    · obtain ⟨k,hk⟩ := good_rep G a α e ha hg
      exact subset_span ⟨k,by change Ideal.Quotient.mkₐ K _ (mon (exponent k.1))=_; rw [hk]⟩
    · obtain ⟨p,hp,hb⟩ := lower G α e hg
      change Ideal.Quotient.mkₐ K _ p=Ideal.Quotient.mkₐ K _ (mon e) at hp
      rw [← hp,linear_expand]
      apply Submodule.sum_mem
      intro b hm
      have hh := hb b hm
      exact Submodule.smul_mem _ _ (ih (score b) (hs ▸ hh.1) b (hh.2.trans ha) rfl)

lemma poly_span (G : SimpleGraph (Fin n)) (α : Fin n → K) (a : Fin n → ℕ) (p : P K n)
    (ha : IsVertexHomogeneous a p) :
    Ideal.Quotient.mkₐ K (graphIdeal G α) p ∈ span K (Set.range (image G a α)) := by
  rw [linear_expand]
  exact Submodule.sum_mem _ (fun e he => Submodule.smul_mem _ _ (mon_span G α a e (funext (ha e he))))

lemma mon_hom {a : Fin n → ℕ} (k : Allocation a) :
    IsVertexHomogeneous a (mon (exponent k) : P K n) := by
  intro e he
  have hb : e=exponent k := by simpa [mon,eq_comm] using he
  subst e
  exact congrFun (vd_exponent k)

theorem colored_independent (G : SimpleGraph (Fin n)) (a : Fin n → ℕ) (α : Fin n → K) :
    LinearIndependent K (image G a α) := by
  let g := shiftLift G 0 α α (zero_add _)
  have hg : Function.Injective g := by
    have hl : Function.LeftInverse (shiftLift G α (-α) 0 (add_neg_cancel _)) g := by
      intro p
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ p
      simp only [g,shiftLift_mk,shift_inverse]
    exact hl.injective
  let f (k : Family G a (fun _ => ())) :=
    Ideal.Quotient.mkₐ K (graphIdeal G (0 : Fin n → K)) (mon (exponent k.1))
  have hf : LinearIndependent K f := by
    unfold f
    rw [zero_ideal]
    exact ordinary_independent G a
  letI : Fintype (Family G a α) := Fintype.ofFinite _
  letI : Fintype (Family G a (fun _ => ())) := Fintype.ofFinite _
  apply independent_of_equal_count (standardEquiv a (activeLabel G a) (fun _ => ()) α)
    (g ∘ f) (image G a α) (hf.map' g.toLinearMap (LinearMap.ker_eq_bot.mpr hg))
  intro k
  exact poly_span G α a _ (shift_vertex α a (mon_hom k.1))

lemma fixed_independent (G : SimpleGraph (Fin n)) (α : Fin n → K) (a : Fin n → ℕ) (p : P K n)
    (ha : IsVertexHomogeneous a p) (hm : p ∈ graphIdeal G α)
    (hg : ∀ e ∈ p.support,Good (faces G α) e) : p=0 := by
  obtain ⟨k,hk⟩ : ∃ k : (e : p.support) → Family G a α,∀ e,exponent (k e).1=e.val := by
    choose k h using fun e : p.support => good_rep G a α e.val (funext (ha e e.2)) (hg e e.2)
    exact ⟨k,h⟩
  have hi : Function.Injective k := by
    intro b c h
    exact Subtype.ext ((hk b).symm.trans ((congrArg (fun x : Family G a α => exponent x.1) h).trans (hk c)))
  have hv := (colored_independent G a α).comp k hi
  have hzero : ∑ e : p.support, p.coeff e.val • (image G a α ∘ k) e=0 := by
    have hval (e : p.support) : (image G a α ∘ k) e=Ideal.Quotient.mkₐ K _ (mon e.val) := by
      simp only [Function.comp_apply,image,hk]
    simp only [hval,Finset.univ_eq_attach]
    rw [Finset.sum_attach p.support (fun e => p.coeff e • Ideal.Quotient.mkₐ K (graphIdeal G α) (mon e)),
      ← linear_expand]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
  ext e
  by_cases he : e ∈ p.support
  · simpa using (Fintype.linearIndependent_iff.mp hv _ hzero ⟨e,he⟩)
  · simp [notMem_support_iff.mp he]

theorem standard_independent (G : SimpleGraph (Fin n)) (α : Fin n → K) (p : P K n)
    (hm : p ∈ graphIdeal G α) (hg : ∀ e ∈ p.support,Good (faces G α) e) : p=0 := by
  ext e
  let a := vd e
  let q := LaClairStrand.vertexPart a p
  have hs : q.support ⊆ p.support := by
    intro b hb
    have h := mem_support_iff.mp hb
    change coeff b (weightedHomogeneousComponent _ a p)≠0 at h
    rw [coeff_weightedHomogeneousComponent] at h
    split at h
    · exact mem_support_iff.mpr h
    · exact (h rfl).elim
  have hq := fixed_independent G α a q (LaClairStrand.vertexPart_homogeneous a p)
    (graph_part _ wvertex G α a p hm) (fun b hb => hg b (hs hb))
  have hh := congrArg (coeff e) hq
  change coeff e (weightedHomogeneousComponent _ a p)=_ at hh
  have hweight : Finsupp.weight (LaClairStrand.vertexWeight n) e=a := funext (LaClairStrand.vertex_weight_apply e)
  rw [coeff_weightedHomogeneousComponent,if_pos hweight] at hh
  exact hh

end LaClairGraph

namespace LaClairElementary

open LaClairPower LaClairFaces LaClairKoszul
open scoped BigOperators Classical
variable {V R : Type*} [Fintype V] [LinearOrder V] [CommRing R]

lemma diff_split_value (c : V → R) (v : V) (z : Cube V R) :
    diff c z = diff (Function.update c v 0) z + c v • diff (unitAt v) z := by
  have he : Function.update c v (c v) = c := Function.update_eq_self_iff.mpr rfl
  simpa only [he] using diff_at c v (c v) z

lemma upper_raise_all (v : V) (z : Cube V R) : upper v (raise v z) = raise v z := by
  ext S
  by_cases hv : v ∈ S <;> simp [upper_apply,raise,hv]

lemma off_raise_all (c : V → R) (v : V) (z : Cube V R) :
    diff (Function.update c v 0) (raise v z) + raise v (diff (Function.update c v 0) z) = 0 := by
  let h := diff (Function.update c v 0)
  let b := diff (unitAt (R := R) v)
  have he := off_axis c v (raise v z)
  rw [axis_raise,← lower_off] at he
  have hzero : b (h (raise v z) + raise v (h z)) = 0 := by
    rw [map_add]
    change diff (unitAt v) (diff (Function.update c v 0) (raise v z)) +
      diff (unitAt v) (raise v (diff (Function.update c v 0) z)) = 0
    rw [axis_raise,add_comm]
    exact he
  have hh := congrArg (raise v) hzero
  change raise v (diff (unitAt v)
    (diff (Function.update c v 0) (raise v z) + raise v (diff (Function.update c v 0) z))) = _ at hh
  rwa [raise_axis,map_add,upper_off,upper_raise_all,upper_raise_all,map_zero] at hh

lemma raise_identity (c : V → R) (v : V) (z : Cube V R) :
    diff c (raise v z) + raise v (diff c z) = c v • z := by
  rw [diff_split_value c v (raise v z),diff_split_value c v z,map_add,map_smul,raise_axis,axis_raise]
  calc
    _ = (diff (Function.update c v 0) (raise v z) + raise v (diff (Function.update c v 0) z)) +
        c v • (lower v z + upper v z) := by rw [smul_add]; abel
    _ = c v • z := by rw [off_raise_all,zero_add,lower_upper]

lemma axis_anticommute (c : V → R) (v : V) (z : Cube V R) :
    diff c (diff (unitAt v) z) + diff (unitAt v) (diff c z) = 0 := by
  rw [diff_split_value c v (diff (unitAt v) z),diff_split_value c v z,map_add,map_smul,
    diff_square,smul_zero,add_zero,add_zero,off_axis]

noncomputable def replace (u v : V) : Module.End R (Cube V R) := (raise u).comp (diff (unitAt v))

lemma replace_diff (c : V → R) (u v : V) (z : Cube V R) :
    diff c (replace u v z) = replace u v (diff c z) + c u • diff (unitAt v) z := by
  have he := raise_identity c u (diff (unitAt v) z)
  have hh := congrArg (raise u) (axis_anticommute c v z)
  rw [map_add,map_zero] at hh
  change diff c (raise u (diff (unitAt v) z)) = raise u (diff (unitAt v) (diff c z)) + _
  rw [eq_neg_of_add_eq_zero_left hh] at he
  rw [← sub_eq_add_neg,sub_eq_iff_eq_add] at he
  rw [he,add_comm]

lemma replace_axis (u v : V) (z : Cube V R) : replace u v (diff (unitAt v) z) = 0 := by
  simp [replace,diff_square]

lemma replace_square (u v : V) (hne : u ≠ v) (z : Cube V R) : replace u v (replace u v z) = 0 := by
  have he : diff (unitAt v) (raise u (diff (unitAt v) z)) = 0 := by
    ext S
    by_cases hv : v ∈ S
    · simp [unitAt_apply,hv]
    · by_cases hu : u ∈ insert v S
      · have hvm : v ∈ (insert v S).erase u := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_insert_self _ _⟩
        simp [unitAt_apply,raise,hv,hu,hvm,hne.symm]
      · simp [unitAt_apply,raise,hv,hu]
  change raise u (diff (unitAt v) (raise u (diff (unitAt v) z))) = 0
  rw [he,map_zero]

noncomputable def shear (u v : V) (a : R) : Module.End R (Cube V R) :=
  LinearMap.id + a • replace u v

lemma shear_formula (u v : V) (a : R) (z : Cube V R) : shear u v a z = z + a • replace u v z := rfl

lemma shear_inverse (u v : V) (hne : u ≠ v) (a : R) (z : Cube V R) :
    shear u v (-a) (shear u v a z) = z := by
  simp only [shear_formula,map_add,map_smul,replace_square u v hne,smul_zero,add_zero,neg_smul]
  abel

noncomputable def changed (c : V → R) (u v : V) (a : R) :=
  Function.update c v (c v+a*c u)

lemma diff_changed (c : V → R) (u v : V) (a : R) (z : Cube V R) :
    diff (changed c u v a) z = diff c z + (a*c u) • diff (unitAt v) z := by
  rw [changed,diff_at,add_smul,← add_assoc,← diff_split_value]

lemma shear_comm (c : V → R) (u v : V) (a : R) (z : Cube V R) :
    diff c (shear u v a z) = shear u v a (diff (changed c u v a) z) := by
  simp only [shear_formula,map_add,map_smul,replace_diff,diff_changed,replace_axis,
    smul_zero,add_zero,smul_add,smul_smul]
  abel

lemma axis_chain (P : Pieces R) (v : V) {d i : ℤ} {z : Cube V R} (hz : Chain P 1 d i z) :
    Chain P 1 (d-1) (i-1) (diff (unitAt v) z) := by
  intro S
  rw [unitAt_apply]
  by_cases hv : v ∈ S
  · simp [hv]
  · rw [if_neg hv]
    obtain ⟨hm,hc⟩ := hz (insert v S)
    simp only [Pi.one_apply,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_insert_of_notMem hv,
      Nat.cast_add,Nat.cast_one] at hm ⊢
    exact ⟨by convert P.mul_mem (sign_mem P S v) hm using 2 <;> ring,
      fun hn => by rw [hc (by rw [Finset.card_insert_of_notMem hv]; push_cast; omega),mul_zero]⟩

lemma raise_chain (P : Pieces R) (v : V) {d i : ℤ} {z : Cube V R} (hz : Chain P 1 d i z) :
    Chain P 1 (d+1) (i+1) (raise v z) := by
  intro S
  by_cases hv : v ∈ S
  · have hn := Finset.card_erase_add_one hv
    obtain ⟨hm,hc⟩ := hz (S.erase v)
    simp only [raise,LinearMap.coe_mk,AddHom.coe_mk,hv,if_true,Pi.one_apply,Finset.sum_const,
      nsmul_eq_mul,mul_one] at hm ⊢
    refine ⟨?_,fun hh => by rw [hc (by omega),mul_zero]⟩
    convert P.mul_mem (sign_mem P (S.erase v) v) hm using 2 <;> omega
  · simp [raise,hv]

lemma shear_chain (P : Pieces R) (u v : V) (a : R) (ha : a ∈ P.part 0)
    {d i : ℤ} {z : Cube V R} (hz : Chain P 1 d i z) : Chain P 1 d i (shear u v a z) := by
  rw [shear_formula]
  refine chain_add hz (chain_scalar ha ?_)
  simpa [replace] using raise_chain P u (axis_chain P v hz)

lemma changed_back (c : V → R) (u v : V) (hne : u ≠ v) (a : R) :
    changed (changed c u v a) u v (-a) = c := by
  funext j
  by_cases h : j=v <;> simp [changed,h,hne]

theorem exact_under_shear (P : Pieces R) (c : V → R) (u v : V) (hne : u ≠ v)
    (a : R) (ha : a ∈ P.part 0) (d i : ℤ) :
    ExactIn P 1 c d i ↔ ExactIn P 1 (changed c u v a) d i := by
  have one (b : V → R) (t : R) (ht : t ∈ P.part 0) (h : ExactIn P 1 b d i) :
      ExactIn P 1 (changed b u v t) d i := by
    intro z hz hcz
    obtain ⟨y,hy,hey⟩ := h (shear u v t z) (shear_chain P u v t ht hz)
      (by rw [shear_comm,hcz,map_zero])
    refine ⟨shear u v (-t) y,shear_chain P u v _ ((P.part 0).neg_mem ht) hy,?_⟩
    rw [shear_comm,changed_back b u v hne t,hey,shear_inverse u v hne]
  exact ⟨one c a ha,fun h => changed_back c u v hne a ▸
    one (changed c u v a) (-a) ((P.part 0).neg_mem ha) h⟩

end LaClairElementary

namespace LaClairPower

open LaClairKoszul
open scoped BigOperators
variable {V R T : Type*} [Fintype V] [LinearOrder V] [CommRing R] [CommRing T]

lemma chain_under_map (P : Pieces R) (Q : Pieces T) (f : R →+* T)
    (hf : ∀ j,∀ x ∈ P.part j,f x ∈ Q.part j) {w : V → ℤ} {d i : ℤ} {z : Cube V R}
    (hz : Chain P w d i z) : Chain Q w d i (fun S => f (z S)) :=
  fun S => ⟨hf _ _ (hz S).1,fun h => (congrArg f ((hz S).2 h)).trans f.map_zero⟩

lemma exact_retract (P : Pieces R) (Q : Pieces T) (f : R →+* T) (g : T →+* R)
    (hf : ∀ j,∀ x ∈ P.part j,f x ∈ Q.part j) (hg : ∀ j,∀ x ∈ Q.part j,g x ∈ P.part j)
    (hfg : ∀ y,f (g y)=y) (c : V → R) (b : V → T)
    (hc : (fun v => f (c v))=b) (hb : (fun v => g (b v))=c)
    (w : V → ℤ) (d i : ℤ) (h : ExactIn P w c d i) : ExactIn Q w b d i := by
  intro z hz hdz
  obtain ⟨s,hs,he⟩ := h _ (chain_under_map Q P g hg hz) (by
    rw [← hb,← map_diff,hdz]
    exact funext (fun _ => g.map_zero))
  refine ⟨_,chain_under_map P Q f hf hs,?_⟩
  rw [← hc,← map_diff,he]
  exact funext (fun S => hfg (z S))

end LaClairPower

namespace LaClairGraph

open LaClairPolynomial LaClairPower LaClairKoszul LaClairElementary MvPolynomial
open scoped BigOperators Classical
variable {K R : Type*} [Field K] [CommRing R] {n : ℕ}

noncomputable def columns (c : Slot n → R) (a : Fin n → R) (s : Finset (Fin n)) : Slot n → R :=
  Fin.addCases (fun i => c (xi i)) (fun i => c (yi i)+if i∈s then a i*c (xi i) else 0)

lemma columns_empty (c : Slot n → R) (a : Fin n → R) : columns c a ∅=c := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [columns,Fin.addCases_left,xi]
  · simp only [columns,Fin.addCases_right,Finset.notMem_empty,ite_false,add_zero,yi]

lemma columns_insert (c : Slot n → R) (a : Fin n → R) (s : Finset (Fin n)) (u : Fin n) (hu : u∉s) :
    columns c a (insert u s)=changed (columns c a s) (xi u) (yi u) (a u) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · change columns c a (insert u s) (xi i)=changed (columns c a s) (xi u) (yi u) (a u) (xi i)
    rw [changed,Function.update_of_ne (x_ne_y i u)]
    simp only [columns,xi,Fin.addCases_left]
  · by_cases he : i=u
    · subst i
      simp only [columns,changed,yi,xi,Function.update_self,Fin.addCases_right,Fin.addCases_left,
        Finset.mem_insert_self,ite_true,if_neg hu,add_zero]
    · have hne : yi i ≠ yi u := fun h => he (by simpa only [owner_y] using congrArg owner h)
      change columns c a (insert u s) (yi i)=changed (columns c a s) (xi u) (yi u) (a u) (yi i)
      rw [changed,Function.update_of_ne hne]
      simp only [columns,yi,Fin.addCases_right,Finset.mem_insert,he,false_or]

lemma exact_columns (P : Pieces R) (c : Slot n → R) (a : Fin n → R)
    (ha : ∀ i,a i ∈ P.part 0) (s : Finset (Fin n)) (d i : ℤ) :
    ExactIn P 1 c d i ↔ ExactIn P 1 (columns c a s) d i := by
  induction s using Finset.induction_on with
  | empty => rw [columns_empty]
  | insert u s hu ih => rw [columns_insert _ _ _ _ hu]; exact ih.trans (exact_under_shear _ _ _ _ (x_ne_y u u) _ (ha u) _ _)

lemma lift_degree (G : SimpleGraph (Fin n)) (α β γ : Fin n → K) (h : α+β=γ)
    (j : ℤ) (z : P K n ⧸ graphIdeal G α) (hz : z ∈ (quotientPieces _ K _).part j) :
    shiftLift G α β γ h z ∈ (quotientPieces _ K _).part j := by
  obtain ⟨p,hp,he⟩ := hz
  subst z
  refine ⟨shift β p,?_,rfl⟩
  cases j with
  | ofNat j => exact shift_weighted (1 : Slot n → ℕ) (fun _ => rfl) β hp
  | negSucc j => have hh : p=0 := hp; rw [hh,map_zero]; exact (polyPieces _ K |>.part _).zero_mem

noncomputable def vars (J : Ideal (P K n)) (j : Slot n) := Ideal.Quotient.mk J (X j)

theorem graph_exact_colors (G : SimpleGraph (Fin n)) (α : Fin n → K) (d i : ℤ) :
    ExactIn (quotientPieces _ K (graphIdeal G 0)) 1 (vars _) d i ↔
      ExactIn (quotientPieces _ K (graphIdeal G α)) 1 (vars _) d i := by
  let f := shiftLift G 0 α α (zero_add _)
  let g := shiftLift G α (-α) 0 (add_neg_cancel _)
  let c := vars (graphIdeal G (0 : Fin n → K))
  let b := vars (graphIdeal G α)
  let W := quotientPieces _ K (graphIdeal G α)
  let a (j : Fin n) := Ideal.Quotient.mk (graphIdeal G α) (C (α j))
  have ha j : a j ∈ W.part 0 := ⟨C (α j),isHomogeneous_C _ _,rfl⟩
  have hleft (z) : g (f z)=z := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ z
    simp only [f,g,shiftLift_mk,shift_inverse]
  have hright (z) : f (g z)=z := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ z
    simpa only [f,g,shiftLift_mk,neg_neg] using
      congrArg (Ideal.Quotient.mkₐ K (graphIdeal G α)) (shift_inverse (-α) p)
  have hc : (fun j => f (c j))=columns b a Finset.univ := by
    funext j
    refine Fin.addCases (fun v => ?_) (fun v => ?_) j
    · change Ideal.Quotient.mkₐ K _ (shift α (x v))=columns b a Finset.univ (xi v)
      simp only [columns,xi,Fin.addCases_left,shift_x]
      rfl
    · change Ideal.Quotient.mkₐ K _ (shift α (y v))=columns b a Finset.univ (yi v)
      simp only [columns,yi,Fin.addCases_right,Finset.mem_univ,ite_true,shift_y,yα,map_add,map_mul]
      rfl
  have hb : (fun j => g (columns b a Finset.univ j))=c := by rw [← hc]; exact funext (fun j => hleft (c j))
  have eqc := exact_columns W b a ha Finset.univ d i
  constructor
  · intro he
    exact eqc.mpr (exact_retract _ _ f.toRingHom g.toRingHom (lift_degree _ _ _ _ _)
      (lift_degree _ _ _ _ _) hright c _ hc hb 1 d i he)
  · intro he
    exact exact_retract _ _ g.toRingHom f.toRingHom (lift_degree _ _ _ _ _)
      (lift_degree _ _ _ _ _) hleft _ c hb hc 1 d i (eqc.mp he)

end LaClairGraph

namespace LaClairGraph

open LaClairPower LaClairInitial LaClairFaces OMA.S_arxiv_2405_14833 MvPolynomial
open scoped BigOperators Classical
variable {K : Type} [Field K] {n : ℕ}

lemma cost_score (e : Exponent n) : cost (wt n) e=score e := by
  simp only [cost,score,Finsupp.weight_eq_sum,nsmul_eq_mul,Nat.cast_id,mul_comm]

theorem colored_initial (G : SimpleGraph (Fin n)) (α : Fin n → K) :
    WeightedInitial (graphIdeal G α) (faces G α) (wt n) := by
  apply weighted_of_straightening
  refine ⟨standard_independent G α,?_,graph_total_part G α⟩
  intro e he
  obtain ⟨p,hp,hs⟩ := lower G α e he
  exact ⟨p,hp,fun b hb => by simpa only [cost_score] using (hs b hb).1⟩

def Bound (G : SimpleGraph (Fin n)) (K : Type) [Field K] (r : ℤ) :=
  RegularityBound (quotientPieces _ K (binomialEdgeIdeal K G)) (idealVars _) r

noncomputable def reg (G : SimpleGraph (Fin n)) (K : Type) [Field K] : ℕ :=
  regularity (binomialEdgeIdeal K G)

theorem graph_bound (G : SimpleGraph (Fin n)) (α : Fin n → K) (r : ℕ) :
    Bound G K r ↔ Leray (faces G α) K r := by
  rw [← squarefree_regularity (colored_initial G α)]
  change RegularityBound (quotientPieces _ K (LaClairPath.edgeIdeal G LaClairPolynomial.x
      LaClairPolynomial.y)) (vars _) r ↔ RegularityBound _ (vars _) _
  rw [← zero_ideal G]
  exact ⟨fun hh d i hdi => (graph_exact_colors G α d i).mp (hh d i hdi),
    fun hh d i hdi => (graph_exact_colors G α d i).mpr (hh d i hdi)⟩

theorem reg_bound (G : SimpleGraph (Fin n)) (K : Type) [Field K] : Bound G K (reg G K) := by
  apply bound_at_regularity _ (number (faces G (0 : Fin n → K)) K)
  exact (graph_bound G _ _).mpr (leray_number _ _)

theorem graph_reg_eq_number (G : SimpleGraph (Fin n)) (α : Fin n → K) :
    reg G K=number (faces G α) K := le_antisymm
  (regularity_le_of_bound _ _ ((graph_bound G α _).mpr (leray_number _ _)))
  (number_le ((graph_bound G α _).mp (reg_bound G K)))

variable {L : Type} [Field L] [Algebra K L]
open LaClairExtension LaClairPolynomial LaClairPath

lemma graph_map (G : SimpleGraph (Fin n)) :
    (binomialEdgeIdeal K G).map (inc (L := L))=binomialEdgeIdeal L G := by
  unfold binomialEdgeIdeal
  rw [Ideal.map_span]
  congr 1
  ext q
  constructor
  · rintro ⟨p,⟨u,v,huv,rfl⟩,rfl⟩
    exact ⟨u,v,huv,by simp [inc]⟩
  · rintro ⟨u,v,huv,rfl⟩
    exact ⟨_,⟨u,v,huv,rfl⟩,by simp [inc]⟩

theorem bound_extension (G : SimpleGraph (Fin n)) (r : ℤ) : Bound G K r ↔ Bound G L r := by
  have hh := field_extension_bound (L := L) (binomialEdgeIdeal K G) r
  rw [graph_map] at hh
  constructor
  · intro h d i hdi
    exact (polyExact_iff _ _ _).mp (hh.mp (fun a b hab =>
      (polyExact_iff _ _ _).mpr (h a b hab)) d i hdi)
  · intro h d i hdi
    exact (polyExact_iff _ _ _).mp (hh.mpr (fun a b hab =>
      (polyExact_iff _ _ _).mpr (h a b hab)) d i hdi)

theorem reg_extension (G : SimpleGraph (Fin n)) : reg G K=reg G L := le_antisymm
  (regularity_le_of_bound _ _ ((bound_extension (K := K) (L := L) G _).mpr (reg_bound G L)))
  (regularity_le_of_bound _ _ ((bound_extension (K := K) (L := L) G _).mp (reg_bound G K)))

end LaClairGraph

/- Vertex identification and the simplicial case. -/

namespace LaClairGraph

open LaClairPath LaClairMonomial LaClairFaces
open scoped Classical
variable {A V : Type*} {n : ℕ}

def present (T : Finset (Slot n)) (i : Fin n) : Prop := xi i∈T ∨ yi i∈T

def Marks (G : SimpleGraph V) (α : V → A) (X T : V → Prop) : Prop :=
  ∃ f : V → Option A, (∀ i,X i → f i=some (α i)) ∧
    ∀ u v,G.Adj u v → T u → T v → f u=f v

lemma marks_pull (G : SimpleGraph V) (α : V → A) {X T Y U : V → Prop}
    (hx : ∀ i,X i → Y i) (ht : ∀ i,T i → U i) (h : Marks G α Y U) : Marks G α X T := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,fun i hi => hf i (hx i hi),fun u v huv hu hv => he u v huv (ht u hu) (ht v hv)⟩

noncomputable def rooted (G : SimpleGraph (Fin n)) (α : Fin n → A) : Faces (Slot n) where
  allow S := Marks G α (fun i => xi i ∈ Sᶜ) (present Sᶜ)
  up := by
    intro S T h hh
    have hm : Tᶜ ⊆ Sᶜ := compl_le_compl h
    exact marks_pull G α (fun _ => @hm _) (fun _ h => h.imp (@hm _) (@hm _)) hh

lemma rooted_face (G : SimpleGraph (Fin n)) (α : Fin n → A) (T : Finset (Slot n)) :
    faceOf (rooted G α) T ↔ Marks G α (fun i => xi i∈T) (present T) := by
  simp only [faceOf,rooted,compl_compl]

lemma chain_equal {T : V → Prop} (G : SimpleGraph V) (f : V → Option A)
    (hf : ∀ u v,G.Adj u v → T u → T v → f u=f v)
    (m : List V) (u v : V) (hp : ChainTo G u m v) (hu : T u) (hv : T v)
    (hm : ∀ i ∈ m,T i) : f u=f v := by
  induction m generalizing u with
  | nil => exact hf u v hp hu hv
  | cons w m ih =>
    have hw := hm w List.mem_cons_self
    exact (hf u w hp.1 hu hw).trans (ih w hp.2 hw (fun i hi => hm i (List.mem_cons_of_mem _ hi)))

lemma marks_iff (G : SimpleGraph (Fin n)) (α : Fin n → A) (T : Finset (Slot n)) :
    Marks G α (fun i => xi i∈T) (present T) ↔
    ∀ u v,activeLabel G (active T) u=activeLabel G (active T) v → xi u∈T → xi v∈T → α u=α v := by
  constructor
  · rintro ⟨f,hf,he⟩ u v hc hu hv
    by_cases huv : u=v
    · exact congrArg α huv
    have hpu : present T u := Or.inl hu
    have hpv : present T v := Or.inl hv
    obtain ⟨m,hp,_,_,_,ha⟩ := activeLabel_clean_chain G (active T) u v huv hc
      ((active_pos _ _).mpr hpu) ((active_pos _ _).mpr hpv)
    apply Option.some.inj
    exact (hf u hu).symm.trans ((chain_equal G f he m u v hp hpu hpv
      (fun i hi => (active_pos _ _).mp (ha i hi))).trans (hf v hv))
  · intro hh
    let c := activeLabel G (active T)
    let label (b : Option (activeGraph G (active T)).ConnectedComponent) : Option A :=
      if h : ∃ u,xi u∈T ∧ c u=b then some (α h.choose) else none
    refine ⟨fun i => label (c i),?_,?_⟩
    · intro i hi
      have h : ∃ u,xi u∈T ∧ c u=c i := ⟨i,hi,rfl⟩
      simp only [label,dif_pos h]
      exact congrArg some (hh _ _ h.choose_spec.2 h.choose_spec.1 hi)
    · intro u v huv hu hv
      exact congrArg label (activeLabel_eq_of_adj G (active T) u v huv
        ((active_pos _ _).mpr hu) ((active_pos _ _).mpr hv))

lemma face_rooted (G : SimpleGraph (Fin n)) (α : Fin n → A) (T : Finset (Slot n))
    (noinv : ∀ u v,xi u∈T → yi v∈T → u<v → α u≠α v) :
    faceOf (faces G α) T ↔ faceOf (rooted G α) T := by
  rw [face_iff,rooted_face,marks_iff]
  exact ⟨And.left,fun hh => ⟨hh,fun u v _ he huv hu hv => noinv u v hu hv huv he⟩⟩

lemma faces_equal_of_faceOf {P Q : Faces (Slot n)} (h : ∀ T,faceOf P T ↔ faceOf Q T) :
    P=Q := faces_ext (fun S => by simpa only [faceOf,compl_compl] using h Sᶜ)

lemma injective_faces (G : SimpleGraph (Fin n)) (α : Fin n → A) (h : Function.Injective α) :
    faces G α=rooted G α :=
  faces_equal_of_faceOf (fun T => face_rooted G α T (fun _ _ _ _ huv he => huv.ne (h he)))

def only (P : Faces (Slot n)) (T : Finset (Slot n)) : Faces (Slot n) := avoid P Tᶜ

lemma only_face (P : Faces (Slot n)) (T W : Finset (Slot n)) :
    faceOf (only P T) W ↔ W ⊆ T ∧ faceOf P W := by
  change (Tᶜ ⊆ Wᶜ ∧ _) ↔ _
  rw [compl_le_compl_iff_le]
  rfl

lemma restricted_faces (G : SimpleGraph (Fin n)) (α : Fin n → A) (T : Finset (Slot n))
    (noinv : ∀ u v,xi u∈T → yi v∈T → u<v → α u≠α v) :
    only (faces G α) T=only (rooted G α) T := by
  apply faces_equal_of_faceOf
  intro W
  rw [only_face,only_face]
  exact and_congr_right (fun h => face_rooted G α W (fun u v hu hv => noinv u v (h hu) (h hv)))

end LaClairGraph

namespace LaClairFaces

open LaClairPower LaClairStrandExact LaClairElementary
open scoped BigOperators Classical
variable {V R : Type*} [Fintype V] [LinearOrder V] [CommRing R]

def Cone (P : Faces V) (v : V) : Prop := ∀ W,faceOf P W → faceOf P (insert v W)

lemma face_delete (P : Faces V) (v : V) (W : Finset V) :
    faceOf (delete P v) W ↔ v∉W ∧ faceOf P W := by
  simp only [faceOf,delete,Finset.mem_compl]

lemma face_link (P : Faces V) (v : V) (W : Finset V) :
    faceOf (link P v) W ↔ v∉W ∧ faceOf P (insert v W) := by
  simp only [faceOf,link,Finset.mem_compl,Finset.compl_insert]

lemma cone_erase {P : Faces V} {v : V} (h : Cone P v) (S : Finset V) :
    P.allow (S.erase v) ↔ P.allow S := by
  constructor
  · exact P.up (Finset.erase_subset _ _)
  · intro hs
    have hh := h Sᶜ (by simpa only [faceOf,compl_compl] using hs)
    simpa only [faceOf,Finset.compl_insert,compl_compl] using hh

lemma cone_raise {P : Faces V} {v : V} (h : Cone P v) (z : Cube V R) :
    mask P (raise v z)=raise v (mask P z) := by
  funext S
  by_cases hp : P.allow S
  · rw [mask_on _ _ hp]
    by_cases hv : v∈S <;> simp [raise,hv,mask_on P z ((cone_erase h S).mpr hp)]
  · rw [mask_off _ _ hp]
    by_cases hv : v∈S <;> simp [raise,hv,mask_off P z (fun he => hp ((cone_erase h S).mp he))]

theorem cone_exact {P : Faces V} {v : V} (h : Cone P v) (i : ℤ) : (cochains P R).ExactAt i := by
  intro z ⟨hz,hp⟩ hd
  change mask P (diff 1 z)=0 at hd
  have hr : mask P (raise v z)=raise v z := by rw [cone_raise h,mask_fixed hz]
  refine ⟨raise v z,⟨hr ▸ mask_supported P (raise v z),raise_pure v hp⟩,?_⟩
  have hh := congrArg (mask P) (raise_identity (1 : V → R) v z)
  simp only [map_add,cone_raise h,hd,map_zero,add_zero,Pi.one_apply,one_smul,mask_fixed hz] at hh
  exact hh

lemma exact_add_cone_link (P : Faces V) (v : V) (i : ℤ) (hd : (cochains (delete P v) R).ExactAt i)
    (hl : (cochains (link P v) R).ExactAt (i+1)) : (cochains P R).ExactAt i := by
  apply (attachment_exact (deleted_attachment P v) i).mpr
  apply fiber_exact_of_covered _ _ hd
  intro b hb hdb
  obtain ⟨y,hy,hey⟩ := hl _ hb hdb
  refine ⟨0,((cochains (delete P v) R).level _).zero_mem,map_zero _, -y,
    ((cochains (link P v) R).level _).neg_mem hy,?_⟩
  simp only [map_zero,map_neg,hey,zero_sub,neg_neg]

end LaClairFaces

namespace LaClairGraph

open LaClairFaces
open scoped BigOperators Classical
variable {A R : Type*} [CommRing R] {n : ℕ}

def DisjointSlots (T : Finset (Slot n)) : Prop := ∀ i,xi i∈T → yi i∉T

lemma rooted_twin (G : SimpleGraph (Fin n)) (α : Fin n → A) (T : Finset (Slot n)) (u : Fin n)
    (hu : xi u∈T) (h : faceOf (rooted G α) T) : faceOf (rooted G α) (insert (yi u) T) := by
  rw [rooted_face] at h ⊢
  apply marks_pull G α _ _ h
  · intro i hi
    exact (Finset.mem_insert.mp hi).resolve_left (x_ne_y _ _)
  · intro i hi
    rcases hi with hi|hi
    · exact Or.inl ((Finset.mem_insert.mp hi).resolve_left (x_ne_y _ _))
    · rcases Finset.mem_insert.mp hi with he|hh
      · have he' : i=u := by simpa only [owner_y] using congrArg owner he
        exact Or.inl (he' ▸ hu)
      · exact Or.inr hh

lemma twin_cone (G : SimpleGraph (Fin n)) (α : Fin n → A) (T : Finset (Slot n)) (u : Fin n)
    (hy : yi u∈T) : Cone (link (only (rooted G α) T) (xi u)) (yi u) := by
  intro W h
  rw [face_link,only_face] at h ⊢
  refine ⟨fun hi => h.1 ((Finset.mem_insert.mp hi).resolve_left (x_ne_y _ _)),?_,?_⟩
  · rw [Finset.insert_comm]
    exact Finset.insert_subset hy h.2.1
  · rw [Finset.insert_comm]
    exact rooted_twin _ _ _ u (Finset.mem_insert_self _ _) h.2.2

lemma delete_only (P : Faces (Slot n)) (T : Finset (Slot n)) (v : Slot n) :
    delete (only P T) v=only P (T.erase v) := by
  apply faces_equal_of_faceOf
  intro W
  simp only [face_delete,only_face,Finset.subset_erase]
  tauto

theorem check_disjoint (G : SimpleGraph (Fin n)) (α : Fin n → A) (i : ℤ)
    (h : ∀ T, DisjointSlots T → (cochains (only (rooted G α) T) R).ExactAt i) :
    ∀ T, (cochains (only (rooted G α) T) R).ExactAt i := by
  intro T
  induction ht : T.card using Nat.strong_induction_on generalizing T with
  | h k ih =>
    by_cases hd : DisjointSlots T
    · exact h T hd
    · have he : ∃ u,xi u∈T ∧ yi u∈T := by
        by_contra hne
        exact hd (fun u hx hy => hne ⟨u,hx,hy⟩)
      obtain ⟨u,hx,hy⟩ := he
      apply exact_add_cone_link _ (xi u) _
      · rw [delete_only]
        exact ih _ (ht ▸ Finset.card_erase_lt_of_mem hx) _ rfl
      · exact cone_exact (twin_cone G α T u hy) _

end LaClairGraph

namespace LaClairMoves

open LaClairGraph
open scoped Classical
variable {V A : Type*} [DecidableEq V]

def merge (u v : V) (i : V) := if i=u then v else i

@[simp] lemma merge_u (u v : V) : merge u v u=v := by simp [merge]
lemma merge_other (u v i : V) (h : i≠u) : merge u v i=i := if_neg h
@[simp] lemma merge_v (u v : V) : merge u v v=v := by by_cases h : v=u <;> simp [merge,h]

def folded (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj i j := i≠j ∧ ∃ a b,G.Adj a b ∧ merge u v a=i ∧ merge u v b=j
  symm := ⟨by rintro i j ⟨h,a,b,hab,ha,hb⟩; exact ⟨h.symm,b,a,hab.symm,hb,ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def plus (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj i j := G.Adj i j ∨ (i≠j ∧ ((i=u ∧ j=v) ∨ (i=v ∧ j=u)))
  symm := ⟨by rintro i j (h|⟨h,hp⟩); exact Or.inl h.symm; exact Or.inr ⟨h.symm,by tauto⟩⟩
  loopless := ⟨by rintro i (h|h); exact G.loopless.irrefl i h; exact h.1 rfl⟩

def completed (G : SimpleGraph V) (u : V) : SimpleGraph V where
  Adj i j := G.Adj i j ∨ (i≠j ∧ G.Adj u i ∧ G.Adj u j)
  symm := ⟨by rintro i j (h|⟨h,hi,hj⟩); exact Or.inl h.symm; exact Or.inr ⟨h.symm,hj,hi⟩⟩
  loopless := ⟨by rintro i (h|h); exact G.loopless.irrefl i h; exact h.1 rfl⟩

def Simplicial (G : SimpleGraph V) (u : V) : Prop :=
  ∀ i j,i≠j → G.Adj u i → G.Adj u j → G.Adj i j

lemma complete_neighbor (G : SimpleGraph V) (u i : V) : (completed G u).Adj u i ↔ G.Adj u i :=
  ⟨fun h => h.elim id (fun h => (G.loopless.irrefl _ h.2.1).elim),Or.inl⟩

lemma completed_simplicial (G : SimpleGraph V) (u : V) : Simplicial (completed G u) u :=
  fun i j hij hi hj => Or.inr ⟨hij,(complete_neighbor _ _ _).mp hi,(complete_neighbor _ _ _).mp hj⟩

lemma folded_isolated (G : SimpleGraph V) {u v : V} (hne : u≠v) (i : V) :
    ¬ (folded G u v).Adj u i := by
  rintro ⟨_,a,b,_,ha,_⟩
  by_cases he : a=u
  · exact hne (by simpa [he] using ha.symm)
  · exact he ((merge_other u v a he).symm.trans ha)

lemma marks_agree (G H : SimpleGraph V) (α β : V → A) (X T : V → Prop)
    (hc : ∀ i,X i → α i=β i) (he : ∀ i j,T i → T j → (G.Adj i j ↔ H.Adj i j)) :
    Marks G α X T ↔ Marks H β X T := by
  constructor
  · rintro ⟨f,hf,ha⟩
    exact ⟨f,fun i hi => (hf i hi).trans (congrArg some (hc i hi)),
      fun i j hij hi hj => ha i j ((he i j hi hj).mpr hij) hi hj⟩
  · rintro ⟨f,hf,ha⟩
    exact ⟨f,fun i hi => (hf i hi).trans (congrArg some (hc i hi).symm),
      fun i j hij hi hj => ha i j ((he i j hi hj).mp hij) hi hj⟩

theorem fold_marks (G : SimpleGraph V) {u v : V} (hne : u≠v) (α : V → A) (X T : V → Prop)
    (hX : ¬X u) (hT : ¬T u) : Marks (folded G u v) α X T ↔
    Marks (plus G u v) (α ∘ merge u v) (X ∘ merge u v) (T ∘ merge u v) := by
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨f ∘ merge u v,fun i hi => hf _ hi,?_⟩
    rintro i j (hij|⟨_,hij⟩) hi hj
    · by_cases heq : merge u v i=merge u v j
      · exact congrArg f heq
      · exact he _ _ ⟨heq,i,j,hij,rfl,rfl⟩ hi hj
    · rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [Function.comp_apply,merge_u,merge_v]
  · rintro ⟨f,hf,he⟩
    have hp (i : V) (hi : T (merge u v i)) : f i=f (merge u v i) := by
      by_cases hu : i=u
      · subst i
        rw [merge_u]
        exact he u v (Or.inr ⟨hne,Or.inl ⟨rfl,rfl⟩⟩) hi (by simpa only [Function.comp_apply,merge_v,merge_u] using hi)
      · rw [merge_other _ _ _ hu]
    refine ⟨f,?_,?_⟩
    · intro i hi
      have hn : i≠u := fun he => hX (he ▸ hi)
      simpa only [Function.comp_apply,merge_other u v i hn] using hf i (by
        simpa only [Function.comp_apply,merge_other u v i hn] using hi)
    · rintro i j ⟨_,a,b,hab,rfl,rfl⟩ hi hj
      exact (hp a hi).symm.trans ((he a b (Or.inl hab) hi hj).trans (hp b hj))

lemma plus_marked (G : SimpleGraph V) (u v : V) (α : V → A) (X T : V → Prop)
    (hc : α u=α v) (hm : T u → T v → X u ∧ X v) :
    Marks (plus G u v) α X T ↔ Marks G α X T := by
  constructor
  · rintro ⟨f,hf,he⟩
    exact ⟨f,hf,fun i j hij => he i j (Or.inl hij)⟩
  · rintro ⟨f,hf,he⟩
    have eqv (hu : T u) (hv : T v) : f u=f v :=
      (hf u (hm hu hv).1).trans ((congrArg some hc).trans (hf v (hm hu hv).2).symm)
    refine ⟨f,hf,?_⟩
    rintro i j (hij|⟨_,hij⟩) hi hj
    · exact he i j hij hi hj
    · rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact eqv hi hj
      · exact (eqv hj hi).symm

theorem complete_marks (G : SimpleGraph V) (u : V) (α : V → A) (X T : V → Prop)
    (hu : ¬T u) (hx : ∀ i,X i → T i) :
    Marks G α X (fun i => T i ∨ i=u) ↔ Marks (completed G u) α X T := by
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨f,hf,?_⟩
    rintro i j (hij|⟨_,hi,hj⟩) hti htj
    · exact he i j hij (Or.inl hti) (Or.inl htj)
    · exact (he u i hi (Or.inr rfl) (Or.inl hti)).symm.trans (he u j hj (Or.inr rfl) (Or.inl htj))
  · rintro ⟨f,hf,he⟩
    let z := if h : ∃ i,T i ∧ G.Adj u i then f h.choose else none
    have hz (i : V) (hi : T i) (ha : G.Adj u i) : z=f i := by
      have h : ∃ i,T i ∧ G.Adj u i := ⟨i,hi,ha⟩
      simp only [z,dif_pos h]
      by_cases hh : h.choose=i
      · exact congrArg f hh
      · exact he _ _ (Or.inr ⟨hh,h.choose_spec.2,ha⟩) h.choose_spec.1 hi
    refine ⟨Function.update f u z,fun i hi => (Function.update_of_ne
      (show i≠u from fun h => hu (h ▸ hx i hi)) _ _).trans (hf i hi),?_⟩
    rintro i j hij (hi|rfl) (hj|rfl)
    · have hni : i≠u := fun h => hu (h ▸ hi)
      have hnj : j≠u := fun h => hu (h ▸ hj)
      simpa only [Function.update_of_ne hni,Function.update_of_ne hnj] using he i j (Or.inl hij) hi hj
    · rw [Function.update_self,Function.update_of_ne hij.ne]
      exact (hz i hi hij.symm).symm
    · rw [Function.update_self,Function.update_of_ne hij.ne.symm]
      exact hz j hj hij
    · exact (G.loopless.irrefl _ hij).elim

end LaClairMoves

namespace LaClairMoves

open LaClairGraph LaClairFaces
open scoped Classical
variable {A : Type*} {n : ℕ}

lemma completed_active (G : SimpleGraph (Fin n)) (u : Fin n) (α : Fin n → A)
    (X T : Fin n → Prop) (hx : ∀ i,X i → T i) :
    Marks G α X (fun i => T i ∨ i=u) ↔ Marks (completed G u) α X T := by
  by_cases hu : T u
  · constructor
    · rintro ⟨f,hf,he⟩
      refine ⟨f,hf,?_⟩
      rintro i j (hij|⟨_,hi,hj⟩) hti htj
      · exact he i j hij (Or.inl hti) (Or.inl htj)
      · exact (he u i hi (Or.inr rfl) (Or.inl hti)).symm.trans (he u j hj (Or.inr rfl) (Or.inl htj))
    · rintro ⟨f,hf,he⟩
      have h (i : Fin n) : T i ∨ i=u → T i := fun hh => hh.elim id (fun hi => hi ▸ hu)
      exact ⟨f,hf,fun i j hij hi hj => he i j (Or.inl hij) (h i hi) (h j hj)⟩
  · exact complete_marks G u α X T hu hx

lemma present_insert_y (T : Finset (Slot n)) (u i : Fin n) :
    present (insert (yi u) T) i ↔ present T i ∨ i=u := by
  simp only [present,Finset.mem_insert,(x_ne_y i u),false_or,yi,Fin.natAdd_inj]
  tauto

lemma rooted_completion (G : SimpleGraph (Fin n)) (α : Fin n → A) (u : Fin n) (T : Finset (Slot n)) :
    faceOf (rooted (completed G u) α) T ↔ faceOf (rooted G α) (insert (yi u) T) := by
  rw [rooted_face,rooted_face]
  have hmark : (fun i => xi i∈insert (yi u) T)=(fun i => xi i∈T) := by
    funext i
    simp only [Finset.mem_insert,x_ne_y,false_or]
  rw [hmark,show present (insert (yi u) T)=(fun i => present T i ∨ i=u) from
    funext (fun i => propext (present_insert_y T u i))]
  exact (completed_active G u α _ _ (fun _ hi => Or.inl hi)).symm

lemma completed_cone (G : SimpleGraph (Fin n)) (α : Fin n → A) (u : Fin n) :
    Cone (rooted (completed G u) α) (yi u) := by
  intro T h
  rw [rooted_completion] at h ⊢
  rwa [Finset.insert_idem]

lemma delete_completed (G : SimpleGraph (Fin n)) (α : Fin n → A) (u : Fin n) :
    delete (rooted (completed G u) α) (yi u)=link (rooted G α) (yi u) := by
  apply faces_equal_of_faceOf
  intro T
  rw [face_delete,face_link,rooted_completion]

lemma only_cone {P : Faces (Slot n)} {v : Slot n} (h : Cone P v) (T : Finset (Slot n)) (hv : v∈T) :
    Cone (only P T) v := by
  intro W hw
  rw [only_face] at hw ⊢
  exact ⟨Finset.insert_subset hv hw.1,h W hw.2⟩

lemma only_delete (P : Faces (Slot n)) (T : Finset (Slot n)) (v : Slot n) (hv : v∉T) :
    only P T=only (delete P v) T := by
  apply faces_equal_of_faceOf
  intro W
  rw [only_face,only_face,face_delete]
  exact ⟨fun h => ⟨h.1,fun hh => hv (h.1 hh),h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

variable {K : Type} [Field K]

lemma rooted_reg (G : SimpleGraph (Fin n)) (α : Fin n → K) (hi : Function.Injective α) :
    Leray (rooted G α) K (reg G K) := by
  rw [← injective_faces _ _ hi]
  exact (graph_bound G α _).mp (reg_bound _ _)

noncomputable def distinct (K : Type) [Infinite K] (n : ℕ) (i : Fin n) : K :=
  Infinite.natEmbedding K i.val

lemma distinct_inj (K : Type) [Infinite K] (n : ℕ) : Function.Injective (distinct K n) :=
  fun _ _ he => Fin.ext ((Infinite.natEmbedding K).injective he)

theorem completed_le [Infinite K] (G : SimpleGraph (Fin n)) (u : Fin n) :
    reg (completed G u) K≤reg G K := by
  let α := distinct K n
  have hi := distinct_inj K n
  rw [graph_reg_eq_number _ α,injective_faces _ _ hi]
  apply number_le
  intro X k hk
  let T := Xᶜ
  change (cochains (avoid (rooted (completed G u) α) X) K).ExactAt _
  have e (P : Faces (Slot n)) : avoid P X=only P T := by simp [only,T]
  rw [e]
  by_cases hy : yi u∈T
  · exact cone_exact (only_cone (completed_cone _ _ _) T hy) _
  · rw [only_delete _ T _ hy,delete_completed]
    exact leray_link (rooted_reg G α hi) (yi u) Tᶜ k hk

end LaClairMoves

namespace LaClairInitial

open LaClairFaces LaClairFaceRing MvPolynomial
open scoped BigOperators Classical Pointwise
variable {V K : Type*} [Fintype V] [LinearOrder V] [Field K]

lemma standard_poly {J : Ideal (P0 V K)} {D : Faces V} {w : V → ℕ} (h : Straightening J D w)
    (p : P0 V K) : ∃ q : P0 V K,Standard D q ∧ Ideal.Quotient.mk J q=Ideal.Quotient.mk J p := by
  choose N hs hn _ _ using standard_representative h
  refine ⟨combination p N,?_,combination_congr J p N (fun e _ => hn e)⟩
  intro b hb
  obtain ⟨e,_,hbe⟩ := combination_support p N b hb
  exact hs e b hbe

lemma cost_axis (w : V → ℕ) (v : V) : cost w (Finsupp.single v 1)=w v := by
  simp [cost,Finsupp.single_apply,mul_ite]

lemma cone_good {D : Faces V} {v : V} (h : Cone D v) {a : V →₀ ℕ} (ha : Good D a) :
    Good D (Finsupp.single v 1+a) := by
  have he : (Finsupp.single v 1+a).support=insert v a.support := by
    ext j
    by_cases hj : v=j <;> simp [Finsupp.mem_support_iff,Finsupp.single_apply,hj,eq_comm]
  change faceOf D (Finsupp.single v 1+a).support
  rw [he]
  exact h _ ha

theorem regular_cone_linear {J : Ideal (P0 V K)} {D : Faces V} {w : V → ℕ}
    (h : Straightening J D w) (v : V) (hc : Cone D v) (q : P0 V K)
    (hq : ∀ b ∈ q.support,cost w b < w v) (p : P0 V K)
    (hp : (X v+q)*p ∈ J) : p ∈ J := by
  obtain ⟨g,hs,hg⟩ := standard_poly h p
  have hm : (X v+q)*g ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_mul,hg,← map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hp])
  by_contra hn
  have gn : g≠0 := fun he => hn (Ideal.Quotient.eq_zero_iff_mem.mp (hg.symm.trans (he ▸ map_zero _)))
  obtain ⟨e,he,hemax⟩ := g.support.exists_max_image (cost w) (by
    by_contra! hh
    exact gn (by ext a; simp [notMem_support_iff.mp (show a∉g.support by simp [hh])]))
  let b := Finsupp.single v 1+e
  have hcost : cost w b=w v+cost w e := by simp only [b,cost_add,cost_axis]
  have ltq (a) (ha : a ∈ (q*g).support) : cost w a < cost w b := by
    obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (support_mul q g ha)
    rw [cost_add,hcost]
    exact Nat.add_lt_add_of_lt_of_le (hq i hi) (hemax j hj)
  have hmax (a) (ha : a ∈ ((X v+q)*g).support) : cost w a ≤ cost w b := by
    rw [add_mul] at ha
    rcases Finset.mem_union.mp (support_add ha) with hl|hr
    · rw [support_X_mul] at hl
      obtain ⟨j,hj,hj'⟩ := Finset.mem_map.mp hl
      change Finsupp.single v 1+j=a at hj'
      rw [← hj',cost_add,cost_axis,hcost]
      exact Nat.add_le_add_left (hemax _ hj) _
    · exact (ltq a hr).le
  have hh := (weighted_of_straightening h).leading _ hm b (cone_good hc (hs e he)) hmax
  have hoff : b∉(q*g).support := fun hb => (ltq b hb).false
  rw [add_mul,coeff_add,notMem_support_iff.mp hoff,add_zero] at hh
  exact mem_support_iff.mp he (by simpa only [b,coeff_X_mul] using hh)

end LaClairInitial

namespace LaClairGraph

open LaClairPolynomial LaClairInitial LaClairMoves LaClairFaces MvPolynomial
open scoped BigOperators Classical
variable {K : Type} [Field K] [Infinite K] {n : ℕ}

noncomputable def columnWt (u : Fin n) (v : Slot n) : ℕ := wt n v+if owner v=u then n+1 else 0

lemma columnCost (u : Fin n) (e : Exponent n) : cost (columnWt u) e=score e+(n+1)*vd e u := by
  rw [← cost_score]
  simp only [cost,columnWt,add_mul,Finset.sum_add_distrib]
  congr 1
  rw [← add_mul,Fin.sum_univ_add]
  change (∑ i : Fin n,(if owner (xi i)=u then n+1 else 0)*e (xi i))+
    (∑ i : Fin n,(if owner (yi i)=u then n+1 else 0)*e (yi i))=(n+1)*vd e u
  simp only [owner_x,owner_y,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,vd,mul_add]

lemma columnStraight (G : SimpleGraph (Fin n)) (α : Fin n → K) (u : Fin n) :
    Straightening (graphIdeal G α) (faces G α) (columnWt u) := by
  refine ⟨standard_independent G α,?_,graph_total_part G α⟩
  intro e he
  obtain ⟨p,hp,hs⟩ := lower G α e he
  refine ⟨p,hp,?_⟩
  intro b hb
  have hh := hs b hb
  simp only [columnCost,hh.2,add_lt_add_iff_right,hh.1]

lemma simplicial_eq_completed (G : SimpleGraph (Fin n)) {u : Fin n} (h : Simplicial G u) :
    completed G u=G := by
  ext i j
  exact ⟨fun hh => hh.elim id (fun hg => h i j hg.1 hg.2.1 hg.2.2),Or.inl⟩

lemma lighter_neighbor (α : Fin n → K) {u v : Fin n} (hn : u≠v) (b : Exponent n)
    (hb : b ∈ (-(yα α v)).support) : cost (columnWt u) b<columnWt u (yi u) := by
  have hor : b=Finsupp.single (yi v) 1 ∨ b=Finsupp.single (xi v) 1 := by
    by_contra! h
    have hx : coeff b (x v : P K n)=0 := by
      change coeff b (X (xi v) : P K n)=0
      rw [coeff_X,if_neg h.2.symm]
    have hy : coeff b (y v : P K n)=0 := by
      change coeff b (X (yi v) : P K n)=0
      rw [coeff_X,if_neg h.1.symm]
    exact mem_support_iff.mp hb (by simp only [yα,coeff_neg,coeff_add,coeff_C_mul,hx,hy,mul_zero,add_zero,neg_zero])
  have h0 : columnWt u (yi u)=n+1 := by rw [columnWt,owner_y,if_pos rfl,wt_y,zero_add]
  have h1 : columnWt u (yi v)=0 := by rw [columnWt,owner_y,if_neg hn.symm,wt_y,zero_add]
  have h2 : columnWt u (xi v)=n-v.val := by rw [columnWt,owner_x,if_neg hn.symm,wt_x,add_zero]
  rcases hor with rfl|rfl
  · rw [cost_axis,h0,h1]; omega
  · rw [cost_axis,h0,h2]; omega

lemma shift_difference (α : Fin n → K) (u v : Fin n) (hu : α u=0) :
    shift α (y u-y v)=X (yi u) + -(yα α v) := by
    rw [map_sub,shift_y,shift_y]
    simp only [yα,hu,map_zero,zero_mul,add_zero,sub_eq_add_neg]
    rfl

lemma apply_shift_mem (G : SimpleGraph (Fin n)) (α β γ : Fin n → K) (he : α+β=γ)
    (q : P K n) (hq : q∈graphIdeal G α) : shift β q∈graphIdeal G γ :=
  @shift_ideal K _ n G α β γ he q hq

lemma pull_regular (G : SimpleGraph (Fin n)) (α : Fin n → K) (p : P K n) (hp : shift α p∈graphIdeal G α) :
    p∈graphIdeal G (0 : Fin n → K) := by
  exact (shift_inverse α p) ▸ apply_shift_mem G α (-α) 0 (add_neg_cancel α) (shift α p) hp

lemma shifted_regular (G : SimpleGraph (Fin n)) (α : Fin n → K) {u v : Fin n} (hn : u≠v)
    (hcone : Cone (faces G α) (yi u)) (hu : α u=0) (p : P K n)
    (hp : (y u-y v)*p ∈ graphIdeal G (0 : Fin n → K)) : p ∈ graphIdeal G (0 : Fin n → K) := by
  have hm := apply_shift_mem G 0 α α (zero_add α) ((y u-y v)*p) hp
  rw [map_mul,shift_difference α u v hu] at hm
  apply pull_regular G α p
  exact regular_cone_linear (columnStraight G α u) (yi u) hcone _ (lighter_neighbor α hn) _ hm

theorem regular_difference (G : SimpleGraph (Fin n)) {u v : Fin n} (hn : u≠v) (hs : Simplicial G u)
    (p : P K n) (hp : (y u-y v)*p ∈ LaClairPath.edgeIdeal G x y) :
    p ∈ LaClairPath.edgeIdeal G x y := by
  let α (i : Fin n) := distinct K n i-distinct K n u
  have hi : Function.Injective α := fun i j he => distinct_inj K n (sub_left_inj.mp he)
  have hcone : Cone (faces G α) (yi u) := by
    rw [injective_faces _ _ hi,← simplicial_eq_completed G hs]
    exact completed_cone _ _ _
  rw [← zero_ideal G] at hp ⊢
  exact shifted_regular G α hn hcone (sub_self _) p hp

end LaClairGraph

namespace LaClairAxis

open MvPolynomial
open scoped BigOperators Classical
variable {V K : Type*} [Fintype V] [LinearOrder V] [Field K]

noncomputable def drop (v : V) : MvPolynomial V K →ₐ[K] MvPolynomial V K :=
  aeval (Function.update X v 0)

lemma drop_X (v i : V) : drop v (X i : MvPolynomial V K)=if i=v then 0 else X i := by
  by_cases h : i=v <;> simp [drop,h,Function.update_of_ne]

lemma drop_C (v : V) (b : K) : drop v (C b)=C b := (drop v).commutes b

lemma drop_monomial (v : V) (a : V →₀ ℕ) (b : K) :
    drop v (monomial a b)=if a v=0 then monomial a b else 0 := by
  rw [drop,aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  by_cases h : a v=0
  · rw [if_pos h]
    change C b*(∏ j : V,Function.update X v (0 : MvPolynomial V K) j ^ a j)=monomial a b
    rw [show monomial a b=C b*monomial a (1 : K) by rw [C_mul_monomial,mul_one],monic_monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j=v
    · simp [hj,h]
    · rw [Function.update_of_ne hj]
  · rw [if_neg h,Finset.prod_eq_zero (Finset.mem_univ v) (by rw [Function.update_self,zero_pow h]),mul_zero]

lemma coeff_drop (v : V) (p : MvPolynomial V K) (a : V →₀ ℕ) :
    coeff a (drop v p)=if a v=0 then coeff a p else 0 := by
  conv_lhs => rw [p.as_sum,map_sum,coeff_sum]
  rw [Finset.sum_eq_single a,drop_monomial]
  · split <;> simp [coeff_monomial]
  · intro b _ hba
    rw [drop_monomial]
    split <;> simp [coeff_monomial,hba]
  · intro h
    simp [notMem_support_iff.mp h]

lemma drop_twice (v : V) (p : MvPolynomial V K) : drop v (drop v p)=drop v p := by
  ext a
  simp only [coeff_drop]
  split <;> rfl

lemma drop_homogeneous (v : V) (d : ℕ) (p : MvPolynomial V K) :
    drop v (homogeneousComponent d p)=homogeneousComponent d (drop v p) := by
  ext a
  simp only [coeff_drop,coeff_homogeneousComponent]
  split <;> split <;> rfl

lemma lift_drop (v : V) (I : Ideal (MvPolynomial V K)) (p : MvPolynomial V K)
    (hp : p ∈ I.map (drop v).toRingHom) : ∃ q ∈ I,drop v q=drop v p := by
  change p ∈ Ideal.span _ at hp
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨q,hq,rfl⟩ := hf
    exact ⟨q,hq,(drop_twice v q).symm⟩
  | zero => exact ⟨0,I.zero_mem,rfl⟩
  | add p q _ _ hp hq =>
    obtain ⟨s,hs,he⟩ := hp
    obtain ⟨t,ht,hf⟩ := hq
    exact ⟨s+t,I.add_mem hs ht,by rw [map_add,map_add,he,hf]⟩
  | smul b p _ ih =>
    obtain ⟨q,hq,he⟩ := ih
    exact ⟨b*q,I.mul_mem_left b hq,by rw [smul_eq_mul,map_mul,map_mul,he]⟩

lemma lift_drop_homogeneous (v : V) (I : Ideal (MvPolynomial V K))
    (hi : ∀ p ∈ I,∀ d : ℕ,homogeneousComponent d p ∈ I) (p : MvPolynomial V K)
    (hp : p ∈ I.map (drop v).toRingHom) {d : ℕ} (hd : p.IsHomogeneous d) :
    ∃ q ∈ I,q.IsHomogeneous d ∧ drop v q=drop v p := by
  obtain ⟨q,hq,he⟩ := lift_drop v I p hp
  exact ⟨homogeneousComponent d q,hi _ hq _,homogeneousComponent_isHomogeneous _ _,
    by rw [drop_homogeneous,he,← drop_homogeneous,MvPolynomial.homogeneousComponent_eq_self hd]⟩

lemma least_axis (v : V) (p : MvPolynomial V K) (hp : p≠0) :
    ∃ j : ℕ,∃ q : MvPolynomial V K,p=X v^j*q ∧ drop v q≠0 ∧
      ∀ e,coeff e q=coeff (Finsupp.single v j+e) p := by
  have hn : p.support.Nonempty := by
    by_contra! h
    exact hp (by ext a; simp [notMem_support_iff.mp (show a∉p.support by simp [h])])
  obtain ⟨a,ha,hmin⟩ := p.support.exists_min_image (fun e => e v) hn
  let s := Finsupp.single v (a v)
  have hs : ∀ b ∈ p.support,s≤b := fun b hb => Finsupp.single_le_iff.mpr (hmin b hb)
  have hz : modMonomial p s=0 := by
    ext b
    by_cases h : s≤b
    · simp only [coeff_modMonomial_of_le _ h,coeff_zero]
    · rw [coeff_modMonomial_of_not_le _ h,notMem_support_iff.mp (fun hb => h (hs b hb)),coeff_zero]
  refine ⟨a v,divMonomial p s,?_,?_,fun e => coeff_divMonomial _ _ _⟩
  · simpa only [X_pow_eq_monomial,hz,add_zero] using (divMonomial_add_modMonomial p s).symm
  · intro h
    have he := congrArg (coeff (a-s)) h
    have hval : (a-s) v=0 := by simp [s,Finsupp.tsub_apply]
    rw [coeff_drop,if_pos hval,coeff_divMonomial,add_tsub_cancel_of_le (hs a ha),coeff_zero] at he
    exact mem_support_iff.mp ha he

end LaClairAxis

namespace LaClairAxis

open LaClairPower LaClairElementary MvPolynomial
open scoped BigOperators Classical
variable {V K : Type*} [Fintype V] [LinearOrder V] [Field K]

noncomputable def transvection (s t : V) (k : K) : MvPolynomial V K →ₐ[K] MvPolynomial V K :=
  aeval (Function.update X t (X t+C k*X s))

lemma trans_X (s t j : V) (k : K) : transvection s t k (X j)=
    if j=t then X t+C k*X s else X j := by
  by_cases he : j=t <;> simp [transvection,he,Function.update_of_ne]

lemma trans_C (s t : V) (k b : K) : transvection s t k (C b)=C b := (transvection s t k).commutes b

lemma trans_back (s t : V) (hne : s≠t) (k : K) (p : MvPolynomial V K) :
    transvection s t (-k) (transvection s t k p)=p := by
  have h : (transvection s t (-k)).comp (transvection s t k) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro j
    change transvection s t (-k) (transvection s t k (X j))=X j
    by_cases he : j=t
    · subst j
      rw [trans_X,if_pos rfl,map_add,map_mul,trans_X,if_pos rfl,trans_X,if_neg hne,trans_C,map_neg]
      ring
    · rw [trans_X,if_neg he,trans_X,if_neg he]
  exact AlgHom.congr_fun h p

lemma trans_homogeneous (s t : V) (k : K) (d : ℕ) (p : MvPolynomial V K) (hp : p.IsHomogeneous d) :
    (transvection s t k p).IsHomogeneous d := by
  let f : V → MvPolynomial V K := Function.update X t (X t+C k*X s)
  have hf (j : V) : (f j).IsHomogeneous 1 := by
    by_cases he : j=t
    · subst j
      simpa only [f,Function.update_self] using (isHomogeneous_X K t).add ((isHomogeneous_X K s).C_mul k)
    · simpa only [f,Function.update_of_ne he] using isHomogeneous_X K j
  apply IsWeightedHomogeneous.induction_on (motive := fun q _ => (transvection s t k q).IsHomogeneous d)
    _ _ _ hp
  · rw [map_zero]
    exact isWeightedHomogeneous_zero _ _ _
  · intro q r _ _ hq hr; rw [map_add]; exact hq.add hr
  · intro e b he
    change (aeval f (monomial e b)).IsWeightedHomogeneous 1 d
    rw [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),← he,Finsupp.weight_eq_sum]
    exact (IsWeightedHomogeneous.prod Finset.univ _ _ (fun j _ =>
      (show (f j).IsWeightedHomogeneous (1 : V → ℕ) ((1 : V → ℕ) j) from hf j).pow (e j))).C_mul b

lemma inverse_image {I : Ideal (MvPolynomial V K)} (s t : V) (hn : s≠t) (k : K) :
    I.map (transvection s t k).toRingHom ≤ I.comap (transvection s t (-k)).toRingHom := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro p hp
  change transvection s t (-k) (transvection s t k p) ∈ I
  rwa [trans_back s t hn k]

noncomputable def send (I J : Ideal (MvPolynomial V K)) (f : MvPolynomial V K →ₐ[K] MvPolynomial V K)
    (h : I≤J.comap f.toRingHom) : MvPolynomial V K ⧸ I →ₐ[K] MvPolynomial V K ⧸ J :=
  Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ K J).comp f) (fun _ hp => Ideal.Quotient.eq_zero_iff_mem.mpr (h hp))

lemma send_mk {I J : Ideal (MvPolynomial V K)} {f : MvPolynomial V K →ₐ[K] MvPolynomial V K}
    (h : I≤J.comap f.toRingHom) (p : MvPolynomial V K) :
    send I J f h (Ideal.Quotient.mkₐ K I p)=Ideal.Quotient.mkₐ K J (f p) := rfl

lemma send_degree (s t : V) (k : K) {I J : Ideal (MvPolynomial V K)}
    (h : I≤J.comap (transvection s t k).toRingHom) (j : ℤ) (z : MvPolynomial V K ⧸ I)
    (hz : z ∈ (quotientPieces V K I).part j) :
    send I J _ h z ∈ (quotientPieces V K J).part j := by
  obtain ⟨p,hp,rfl⟩ := hz
  refine ⟨transvection s t k p,?_,rfl⟩
  cases j with
  | ofNat j => exact trans_homogeneous s t k j p hp
  | negSucc j => have hh : p=0 := hp; rw [hh,map_zero]; exact (polyPieces V K |>.part _).zero_mem

theorem exact_transvection (I : Ideal (MvPolynomial V K)) (s t : V) (hn : s≠t) (k : K) (d i : ℤ) :
    let J := I.map (transvection s t k).toRingHom
    ExactIn (quotientPieces V K I) 1 (fun j => Ideal.Quotient.mk I (X j)) d i ↔
      ExactIn (quotientPieces V K J) 1 (fun j => Ideal.Quotient.mk J (X j)) d i := by
  dsimp only
  let J := I.map (transvection s t k).toRingHom
  have h : I≤J.comap (transvection s t k).toRingHom := Ideal.le_comap_map
  have h' := inverse_image (I := I) s t hn k
  let f := send I J (transvection s t k) h
  let g := send J I (transvection s t (-k)) h'
  let c (j : V) := Ideal.Quotient.mk I (X j)
  let b (j : V) := Ideal.Quotient.mk J (X j)
  let a := Ideal.Quotient.mk J (C k)
  have ha : a∈(quotientPieces V K J).part 0 := ⟨C k,isHomogeneous_C V k,rfl⟩
  have hg (z) : g (f z)=z := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ z
    simp only [f,g,send_mk,trans_back s t hn k]
  have hf (z) : f (g z)=z := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ z
    simpa only [f,g,send_mk,neg_neg] using congrArg (Ideal.Quotient.mkₐ K J) (trans_back s t hn (-k) p)
  have hc : (fun j => f (c j))=changed b s t a := by
    funext j
    change Ideal.Quotient.mk J (transvection s t k (X j))=_
    rw [trans_X]
    by_cases he : j=t
    · subst j
      simp only [changed,Function.update_self,ite_true,map_add,map_mul,b,a]
    · simp only [changed,Function.update_of_ne he,if_neg he,b]
  have hb : (fun j => g (changed b s t a j))=c := by rw [← hc]; exact funext (fun j => hg (c j))
  have ht := exact_under_shear (quotientPieces V K J) b s t hn a ha d i
  constructor
  · intro he
    exact ht.mpr (exact_retract _ _ f.toRingHom g.toRingHom (send_degree _ _ _ h)
      (send_degree _ _ _ h') hf c _ hc hb 1 d i he)
  · intro he
    exact exact_retract _ _ g.toRingHom f.toRingHom (send_degree _ _ _ h')
      (send_degree _ _ _ h) hg _ c hb hc 1 d i (ht.mp he)

end LaClairAxis

namespace LaClairMoves

open LaClairGraph LaClairAxis LaClairPath LaClairPolynomial MvPolynomial LaClairPower
open scoped BigOperators Classical
variable {K : Type} [Field K] {n : ℕ}

lemma map_edge {B C V : Type*} [CommRing B] [CommRing C] (f : B →+* C) (G : SimpleGraph V) (a b : V → B) :
    (edgeIdeal G a b).map f=edgeIdeal G (f ∘ a) (f ∘ b) := by
  rw [edgeIdeal,Ideal.map_span,edgeIdeal]
  congr 1
  ext p
  constructor
  · rintro ⟨q,⟨u,v,huv,rfl⟩,rfl⟩
    exact ⟨u,v,huv,by simp [minor]⟩
  · rintro ⟨u,v,huv,rfl⟩
    exact ⟨_,⟨u,v,huv,rfl⟩,by simp [minor]⟩

noncomputable def moveX (u v : Fin n) := transvection (K := K) (xi v) (xi u) 1
noncomputable def moveY (u v : Fin n) := transvection (K := K) (yi v) (yi u) 1
noncomputable def colX (u v i : Fin n) : P K n := if i=u then x u+x v else x i
noncomputable def colY (u v i : Fin n) : P K n := if i=u then y u+y v else y i

lemma moveX_x (u v i : Fin n) : moveX u v (x i : P K n)=colX u v i := by
  change transvection _ _ _ (X (xi i))=_
  rw [trans_X]
  simp only [xi,Fin.castAdd_inj,map_one,one_mul,colX,x]

lemma moveX_y (u v i : Fin n) : moveX u v (y i : P K n)=y i := by
  change transvection _ _ _ (X (yi i))=_
  rw [trans_X,if_neg (x_ne_y u i).symm]
  rfl

lemma moveY_x (u v i : Fin n) : moveY u v (x i : P K n)=x i := by
  change transvection _ _ _ (X (xi i))=_
  rw [trans_X,if_neg (x_ne_y i u)]
  rfl

lemma moveY_y (u v i : Fin n) : moveY u v (y i : P K n)=colY u v i := by
  change transvection _ _ _ (X (yi i))=_
  rw [trans_X]
  simp only [yi,Fin.natAdd_inj,map_one,one_mul,colY,y]

noncomputable def moved (G : SimpleGraph (Fin n)) (u v : Fin n) : Ideal (P K n) :=
  edgeIdeal G (colX u v) (colY u v)

noncomputable def first (G : SimpleGraph (Fin n)) (u v : Fin n) : Ideal (P K n) :=
  edgeIdeal G (colX u v) (y ∘ merge u v)

lemma map_moved (G : SimpleGraph (Fin n)) (u v : Fin n) :
    ((edgeIdeal G (x : Fin n → P K n) y).map (moveX u v).toRingHom).map (moveY u v).toRingHom=
      moved G u v := by
  rw [map_edge,map_edge,moved]
  congr 1
  · funext i
    change moveY u v (moveX u v (x i : P K n))=_
    rw [moveX_x]
    by_cases h : i=u <;> simp only [colX,h,ite_true,ite_false,map_add,moveY_x]
  · funext i
    change moveY u v (moveX u v (y i : P K n))=_
    rw [moveX_y,moveY_y]

lemma drop_first (G : SimpleGraph (Fin n)) {u v : Fin n} (hn : u≠v) :
    (moved (K := K) G u v).map (drop (yi u)).toRingHom=first G u v := by
  rw [moved,map_edge,first]
  congr 1
  · funext i
    have hx (j : Fin n) : drop (yi u) (x j : P K n)=x j := by
      change drop _ (X (xi j) : P K n)=_; rw [drop_X,if_neg (x_ne_y _ _)]; rfl
    change drop (yi u) (colX u v i : P K n)=colX u v i
    by_cases h : i=u <;> simp only [colX,h,ite_true,ite_false,map_add,hx]
  · funext i
    by_cases h : i=u
    · subst i
      change drop (yi u) (colY u v u : P K n)=y (merge u v u)
      rw [colY,if_pos rfl,map_add,merge_u]
      change drop _ (X (yi u) : P K n)+drop _ (X (yi v))=X (yi v)
      rw [drop_X,if_pos rfl,drop_X,if_neg (fun he => hn (by simpa only [owner_y] using (congrArg owner he).symm)),zero_add]
    · change drop (yi u) (colY u v i : P K n)=y (merge u v i)
      rw [colY,if_neg h,merge_other _ _ _ h]
      change drop _ (X (yi i) : P K n)=_
      rw [drop_X,if_neg (fun he => h (by simpa only [owner_y] using congrArg owner he))]
      rfl

lemma collapsed_edge (G : SimpleGraph (Fin n)) (u v : Fin n) :
    edgeIdeal G ((x : Fin n → P K n) ∘ merge u v) (y ∘ merge u v)=edgeIdeal (folded G u v) x y := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro p ⟨i,j,hij,rfl⟩
    by_cases he : merge u v i=merge u v j
    · simp [minor,he]
    · exact Ideal.subset_span ⟨merge u v i,merge u v j,⟨he,i,j,hij,rfl,rfl⟩,rfl⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨_,_,⟨_,i,j,hij,rfl,rfl⟩,rfl⟩
    exact Ideal.subset_span ⟨i,j,hij,rfl⟩

lemma drop_fold (G : SimpleGraph (Fin n)) {u v : Fin n} (hn : u≠v) :
    (first (K := K) G u v).map (drop (xi u)).toRingHom=edgeIdeal (folded G u v) x y := by
  rw [first,map_edge,← collapsed_edge]
  congr 1
  · funext i
    by_cases h : i=u
    · subst i
      change drop (xi u) (colX u v u : P K n)=x (merge u v u)
      rw [colX,if_pos rfl,map_add,merge_u]
      change drop _ (X (xi u) : P K n)+drop _ (X (xi v))=X (xi v)
      rw [drop_X,if_pos rfl,drop_X,if_neg (fun he => hn (by simpa only [owner_x] using (congrArg owner he).symm)),zero_add]
    · change drop (xi u) (colX u v i : P K n)=x (merge u v i)
      rw [colX,if_neg h,merge_other _ _ _ h]
      change drop _ (X (xi i) : P K n)=_
      rw [drop_X,if_neg (fun he => h (by simpa only [owner_x] using congrArg owner he))]
      rfl
  · funext i
    change drop (xi u) (X (yi (merge u v i)) : P K n)=_
    rw [drop_X,if_neg (x_ne_y _ _).symm]
    rfl

lemma moved_bound (G : SimpleGraph (Fin n)) {u v : Fin n} (hn : u≠v) (r : ℤ) :
    Bound G K r ↔ RegularityBound (quotientPieces _ K (moved G u v)) (vars _) r := by
  rw [← map_moved]
  have hx : xi v≠xi u := fun h => hn (by simpa only [owner_x] using (congrArg owner h).symm)
  have hy : yi v≠yi u := fun h => hn (by simpa only [owner_y] using (congrArg owner h).symm)
  let J := edgeIdeal G (x : Fin n → P K n) y
  have hf (d i : ℤ) := (exact_transvection J _ _ hx 1 d i).trans
    (exact_transvection (J.map (moveX u v).toRingHom) _ _ hy 1 d i)
  exact ⟨fun h d i hi => (hf d i).mp (h _ _ hi),fun h d i hi => (hf d i).mpr (h _ _ hi)⟩

lemma inv_mem (I : Ideal (P K n)) (s t : Slot n) (h : s≠t) (q : P K n)
    (hp : q∈I.map (transvection s t (1 : K)).toRingHom) : transvection s t (-1) q∈I :=
  @inverse_image (Slot n) K _ _ _ I s t h 1 q hp

lemma moved_regular [Infinite K] (G : SimpleGraph (Fin n)) {u v : Fin n} (hn : u≠v)
    (hs : Simplicial G u) (p : P K n) (hp : y u*p∈moved G u v) : p∈moved G u v := by
  let J := edgeIdeal G (x : Fin n → P K n) y
  let invX := transvection (K := K) (xi v) (xi u) (-1)
  let invY := transvection (K := K) (yi v) (yi u) (-1)
  have hx : xi v≠xi u := fun h => hn (by simpa only [owner_x] using (congrArg owner h).symm)
  have hy : yi v≠yi u := fun h => hn (by simpa only [owner_y] using (congrArg owner h).symm)
  rw [← map_moved] at hp ⊢
  have hpre : invX (invY (y u*p)) ∈ J :=
    inv_mem J _ _ hx (invY (y u*p)) (inv_mem (J.map (moveX u v).toRingHom) _ _ hy (y u*p) hp)
  have heY : invY (y u)=y u-y v := by
    change transvection _ _ _ (X (yi u))=X (yi u)-X (yi v)
    rw [trans_X,if_pos rfl,map_neg,map_one,neg_one_mul,sub_eq_add_neg]
  have heX (i : Fin n) : invX (y i)=y i := by
    change transvection _ _ _ (X (yi i))=X (yi i)
    rw [trans_X,if_neg (x_ne_y _ _).symm]
  rw [map_mul,map_mul,heY,map_sub,heX,heX] at hpre
  have h0 := regular_difference G hn hs _ hpre
  have h1 := Ideal.mem_map_of_mem (moveX u v).toRingHom h0
  have h2 := Ideal.mem_map_of_mem (moveY u v).toRingHom h1
  have hxf (q : P K n) : moveX u v (invX q)=q := by
    simpa only [invX,moveX,neg_neg] using trans_back (xi v) (xi u) hx (-1 : K) q
  have hyf (q : P K n) : moveY u v (invY q)=q := by
    simpa only [invY,moveY,neg_neg] using trans_back (yi v) (yi u) hy (-1 : K) q
  change moveY u v (moveX u v (invX (invY p)))∈_ at h2
  rwa [hxf,hyf] at h2

end LaClairMoves

namespace LaClairMoves

open LaClairGraph LaClairFaces
open scoped Classical
variable {A : Type*} {n : ℕ}

def slotMerge (u v : Fin n) : Slot n → Slot n :=
  Fin.addCases (fun i => xi (merge u v i)) (fun i => yi (merge u v i))

@[simp] lemma slotMerge_x (u v i : Fin n) : slotMerge u v (xi i)=xi (merge u v i) := by
  simp only [slotMerge,xi,Fin.addCases_left]

@[simp] lemma slotMerge_y (u v i : Fin n) : slotMerge u v (yi i)=yi (merge u v i) := by
  simp only [slotMerge,yi,Fin.addCases_right]

lemma slotMerge_other (u v : Fin n) (j : Slot n) (h : owner j≠u) : slotMerge u v j=j := by
  revert h
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · change owner (xi i)≠u → slotMerge u v (xi i)=xi i
    simp only [owner_x,slotMerge_x]; exact fun h => congrArg xi (merge_other _ _ _ h)
  · change owner (yi i)≠u → slotMerge u v (yi i)=yi i
    simp only [owner_y,slotMerge_y]; exact fun h => congrArg yi (merge_other _ _ _ h)

noncomputable def pre (u v : Fin n) (T : Finset (Slot n)) := Finset.univ.filter (fun j => slotMerge u v j∈T)

@[simp] lemma pre_mem (u v : Fin n) (T : Finset (Slot n)) (j : Slot n) :
    j∈pre u v T ↔ slotMerge u v j∈T := by simp [pre]

lemma pre_mark (u v : Fin n) (T : Finset (Slot n)) :
    (fun i => xi i∈pre u v T)=(fun i => xi i∈T) ∘ merge u v := by
  funext i
  simp only [pre_mem,slotMerge_x,Function.comp_apply]

lemma pre_present (u v : Fin n) (T : Finset (Slot n)) :
    present (pre u v T)=present T ∘ merge u v := by
  funext i
  simp only [present,pre_mem,slotMerge_x,slotMerge_y,Function.comp_apply]

lemma fold_face (G : SimpleGraph (Fin n)) {u v : Fin n} (hne : u≠v) (α : Fin n → A)
    (T : Finset (Slot n)) (hu : ¬ present T u) :
    faceOf (rooted (folded G u v) α) T ↔ faceOf (rooted (plus G u v) (α ∘ merge u v)) (pre u v T) := by
  rw [rooted_face,rooted_face,pre_present,pre_mark]
  exact fold_marks G hne α _ _ (fun h => hu (Or.inl h)) hu

lemma fold_face_marked (G : SimpleGraph (Fin n)) {u v : Fin n} (hne : u≠v) (α : Fin n → A)
    (T : Finset (Slot n)) (hu : ¬ present T u) (hv : yi v∉T) :
    faceOf (rooted (folded G u v) α) T ↔ faceOf (rooted G (α ∘ merge u v)) (pre u v T) := by
  rw [fold_face G hne α T hu,rooted_face,rooted_face,pre_present,pre_mark]
  apply plus_marked
  · simp only [Function.comp_apply,merge_u,merge_v]
  · intro _ hh
    have hm : present T v := by simpa only [Function.comp_apply,merge_v] using hh
    have hx := hm.resolve_right hv
    simpa only [Function.comp_apply,merge_u,merge_v,and_self] using hx

lemma folded_adj_iff (G : SimpleGraph (Fin n)) {u v i j : Fin n} (hi : i≠u) (hj : j≠u) :
    (folded G u v).Adj i j ↔ i≠j ∧ (G.Adj i j ∨ (i=v ∧ G.Adj u j) ∨ (j=v ∧ G.Adj i u)) := by
  constructor
  · rintro ⟨hne,a,b,hab,ha,hb⟩
    refine ⟨hne,?_⟩
    by_cases h1 : a=u <;> by_cases h2 : b=u
    · exact (hab.ne (h1.trans h2.symm)).elim
    · rw [h1,merge_u] at ha
      rw [merge_other _ _ _ h2] at hb
      exact Or.inr (Or.inl ⟨ha.symm,h1 ▸ hb ▸ hab⟩)
    · rw [h2,merge_u] at hb
      rw [merge_other _ _ _ h1] at ha
      exact Or.inr (Or.inr ⟨hb.symm,ha ▸ h2 ▸ hab⟩)
    · rw [merge_other _ _ _ h1] at ha
      rw [merge_other _ _ _ h2] at hb
      exact Or.inl (ha ▸ hb ▸ hab)
  · rintro ⟨hne,h⟩
    refine ⟨hne,?_⟩
    rcases h with h|⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨i,j,h,merge_other _ _ _ hi,merge_other _ _ _ hj⟩
    · exact ⟨u,j,h,merge_u _ _,merge_other _ _ _ hj⟩
    · exact ⟨i,u,h,merge_other _ _ _ hi,merge_u _ _⟩

lemma completed_plus_away (G : SimpleGraph (Fin n)) {u v i j : Fin n} (hn : u≠v)
    (hi : i≠u) (hj : j≠u) :
    (completed (plus G u v) u).Adj i j ↔ (folded (completed G u) u v).Adj i j := by
  rw [folded_adj_iff _ hi hj]
  have hsym : G.Adj u i ↔ G.Adj i u := G.adj_comm _ _
  have hneq : G.Adj i j → i≠j := fun h => h.ne
  have hc : i=v → j=v → i=j := fun h k => h.trans k.symm
  change (G.Adj i j ∨ (i≠j ∧ ((i=u ∧ j=v) ∨ (i=v ∧ j=u)))) ∨
    (i≠j ∧ (G.Adj u i ∨ (u≠i ∧ ((u=u ∧ i=v) ∨ (u=v ∧ i=u)))) ∧
      (G.Adj u j ∨ (u≠j ∧ ((u=u ∧ j=v) ∨ (u=v ∧ j=u))))) ↔ _
  have hright : (completed G u).Adj i u ↔ G.Adj i u := by
    rw [(completed G u).adj_comm,complete_neighbor,G.adj_comm]
  rw [complete_neighbor,hright]
  change _ ↔ i≠j ∧ ((G.Adj i j ∨ (i≠j ∧ G.Adj u i ∧ G.Adj u j)) ∨ _)
  have hi' := Ne.symm hi
  have hj' := Ne.symm hj
  tauto

end LaClairMoves

namespace LaClairFaces

open LaClairPower LaClairStrandExact
open scoped Classical
variable {V R : Type*} [Fintype V] [LinearOrder V] [CommRing R]

noncomputable def clone (a b : V) (T : Finset V) := if b∈T then insert a T else T

lemma ext_face {P Q : Faces V} (h : ∀ T,faceOf P T ↔ faceOf Q T) : P=Q :=
  faces_ext (fun S => by simpa only [faceOf,compl_compl] using h Sᶜ)

theorem collapse_exact (P T : Faces V) {a b : V} (hne : a≠b)
    (h : ∀ W,faceOf T W ↔ a∉W ∧ faceOf P (clone a b W)) (i : ℤ)
    (hd : (cochains (delete (delete P b) a) R).ExactAt i)
    (hp : (cochains (delete P b) R).ExactAt i)
    (hq : (cochains (link P a) R).ExactAt i) : (cochains T R).ExactAt i := by
  have e0 : delete T b=delete (delete P b) a := by
    apply ext_face
    intro W
    simp only [face_delete,h]
    by_cases hb : b∈W <;> simp [clone,hb,and_comm]
  have e1 : link T b=link (link P a) b := by
    apply ext_face
    intro W
    simp only [face_link,h,clone,Finset.mem_insert_self,ite_true]
  have em : delete (link P a) b=link (delete P b) a := by
    apply ext_face
    intro W
    simp only [face_delete,face_link,Finset.mem_insert,not_or,hne.symm,not_false_eq_true,true_and]
    tauto
  have hh := deleted_attachment T b
  rw [e0,e1] at hh
  have hl := deleted_attachment (link P a) b
  rw [em] at hl
  exact two_vertex_vanishing (deleted_attachment (delete P b) a) hl hh i hd hp hq

end LaClairFaces

namespace LaClairMoves

open LaClairGraph LaClairFaces
open scoped Classical
variable {A : Type*} {n : ℕ}

def tag (isX : Bool) (i : Fin n) := if isX then xi i else yi i

@[simp] lemma owner_tag (s : Bool) (i : Fin n) : owner (tag s i)=i := by
  cases s <;> simp only [tag,Bool.false_eq_true,ite_false,ite_true,owner_x,owner_y]

lemma tag_eq {s t : Bool} {i j : Fin n} : tag s i=tag t j ↔ s=t ∧ i=j := by
  constructor
  · intro h
    have he : i=j := by simpa only [owner_tag] using congrArg owner h
    subst j
    cases s <;> cases t <;> simp only [tag,Bool.false_eq_true,ite_false,ite_true] at h ⊢
    · simp
    · exact ((x_ne_y i i) h.symm).elim
    · exact ((x_ne_y i i) h).elim
    · simp
  · rintro ⟨rfl,rfl⟩
    rfl

lemma cases_tag (j : Slot n) : ∃ s i,j=tag s i :=
  Fin.addCases (fun i => ⟨true,i,rfl⟩) (fun i => ⟨false,i,rfl⟩) j

lemma tag_present {s : Bool} {i : Fin n} {T : Finset (Slot n)} (h : tag s i∈T) : present T i := by
  cases s
  · exact Or.inr h
  · exact Or.inl h

lemma tag_merge (s : Bool) (i u v : Fin n) : slotMerge u v (tag s i)=tag s (merge u v i) := by
  cases s
  · exact slotMerge_y _ _ _
  · exact slotMerge_x _ _ _

lemma pre_clone (u v : Fin n) (T : Finset (Slot n)) (s : Bool) (hu : ¬ present T u)
    (hv : tag (!s) v∉T) : pre u v T=clone (tag s u) (tag s v) T := by
  ext j
  obtain ⟨t,i,rfl⟩ := cases_tag j
  simp only [pre_mem,tag_merge,clone]
  by_cases hi : i=u
  · subst i
    have hoff : tag t u∉T := fun h => hu (tag_present h)
    rw [merge_u]
    by_cases he : t=s
    · subst t
      by_cases hx : tag s v∈T <;> simp [hx,hoff]
    · have het : t= !s := by cases t <;> cases s <;> simp_all
      have hne : tag t u≠tag s u := fun hh => he (tag_eq.mp hh).1
      have htv : tag t v∉T := het ▸ hv
      by_cases hx : tag s v∈T <;> simp only [hx,ite_true,ite_false,Finset.mem_insert,hne,false_or,hoff,htv]
  · rw [merge_other _ _ _ hi]
    have hne : tag t i≠tag s u := fun he => hi (tag_eq.mp he).2
    by_cases hx : tag s v∈T <;> simp [hx,hne]

lemma clone_subset {a b : Slot n} {T W : Finset (Slot n)} (hT : a∉T) (hW : a∉W) :
    clone a b W ⊆ clone a b T ↔ W⊆T := by
  by_cases ht : b∈T <;> by_cases hw : b∈W <;> simp only [clone,ht,hw,ite_true,ite_false]
  · exact ⟨fun h i hi => (Finset.mem_insert.mp (h (Finset.mem_insert_of_mem hi))).resolve_left
        (fun he => hW (he ▸ hi)),fun h => Finset.insert_subset_insert _ h⟩
  · exact ⟨fun h i hi => (Finset.mem_insert.mp (h hi)).resolve_left (fun he => hW (he ▸ hi)),
      fun h => h.trans (Finset.subset_insert _ _)⟩
  · exact ⟨fun h => (hT (h (Finset.mem_insert_self _ _))).elim,fun h => (ht (h hw)).elim⟩

lemma fold_restricted (G H : SimpleGraph (Fin n)) (α β : Fin n → A) (u v : Fin n)
    (s : Bool) (T : Finset (Slot n)) (hu : ¬ present T u) (hv : tag (!s) v∉T)
    (he : ∀ W ⊆ T,faceOf (rooted H β) W ↔ faceOf (rooted G α) (pre u v W)) (W : Finset (Slot n)) :
    faceOf (only (rooted H β) T) W ↔ tag s u∉W ∧
      faceOf (only (rooted G α) (pre u v T)) (clone (tag s u) (tag s v) W) := by
  rw [only_face,only_face,pre_clone u v T s hu hv]
  have hT : tag s u∉T := fun h => hu (tag_present h)
  have eqW (hw : W⊆T) : pre u v W=clone (tag s u) (tag s v) W :=
    pre_clone u v W s (fun h => hu (h.imp (@hw _) (@hw _))) (fun h => hv (hw h))
  constructor
  · rintro ⟨hw,hh⟩
    have hW : tag s u∉W := fun h => hT (hw h)
    exact ⟨hW,(clone_subset hT hW).mpr hw,eqW hw ▸ (he W hw).mp hh⟩
  · rintro ⟨hW,hw,hh⟩
    have hs := (clone_subset hT hW).mp hw
    exact ⟨hs,(he W hs).mpr (eqW hs ▸ hh)⟩

end LaClairMoves

namespace LaClairMoves

open LaClairGraph LaClairFaces
open scoped Classical
variable {A : Type*} {K : Type} [Field K] [Infinite K] {n : ℕ}

lemma only_bound (G : SimpleGraph (Fin n)) (α : Fin n → K) (T : Finset (Slot n))
    (h : ∀ i j,xi i∈T → yi j∈T → i<j → α i≠α j) :
    Leray (only (rooted G α) T) K (reg G K) := by
  rw [← restricted_faces G α T h]
  exact leray_avoid ((graph_bound G α _).mp (reg_bound _ _)) _

lemma pre_noinv (β : Fin n → K) (hβ : Function.Injective β) (u v : Fin n) (T : Finset (Slot n))
    (hT : DisjointSlots T) : ∀ i j,xi i∈pre u v T → yi j∈pre u v T → i<j →
      (β ∘ merge u v) i≠(β ∘ merge u v) j := by
  intro i j hi hj _ he
  have hh := hβ he
  rw [pre_mem,slotMerge_x,hh] at hi
  rw [pre_mem,slotMerge_y] at hj
  exact hT _ hi hj

lemma leray_delete {P : Faces (Slot n)} {r : ℤ} (h : Leray P K r) (j : Slot n) :
    Leray (delete P j) K r := by
  have he : delete P j=avoid P {j} := ext_face (fun W => by
    simp only [faceOf,delete,avoid,Finset.singleton_subset_iff,Finset.mem_compl])
  rw [he]
  exact leray_avoid h _

lemma leray_at {P : Faces (Slot n)} {r k : ℤ} (h : Leray P K r) (hk : r≤k) :
    (cochains P K).ExactAt (Fintype.card (Slot n)-k-1) := by simpa only [avoid_empty] using h ∅ k hk

lemma isolated_cone (G : SimpleGraph (Fin n)) (α : Fin n → A) (u : Fin n)
    (hiso : ∀ i,¬G.Adj u i) (s : Bool) : Cone (rooted G α) (tag s u) := by
  intro T h
  rw [rooted_face] at h ⊢
  obtain ⟨f,hf,he⟩ := h
  have other (j : Slot n) (hj : owner j≠u) (hh : j∈insert (tag s u) T) : j∈T :=
    (Finset.mem_insert.mp hh).resolve_left (fun eqn => hj (eqn ▸ owner_tag _ _))
  have hp (i : Fin n) (hi : i≠u) (hh : present (insert (tag s u) T) i) : present T i :=
    hh.imp (other _ (by rwa [owner_x])) (other _ (by rwa [owner_y]))
  refine ⟨Function.update f u (some (α u)),?_,?_⟩
  · intro i hi
    by_cases hn : i=u
    · simp [hn]
    · rw [Function.update_of_ne hn]
      exact hf i (other _ (by rwa [owner_x]) hi)
  · intro i j hij hi hj
    have h1 : i≠u := fun h => hiso j (h ▸ hij)
    have h2 : j≠u := fun h => hiso i (h ▸ hij.symm)
    rw [Function.update_of_ne h1,Function.update_of_ne h2]
    exact he i j hij (hp i h1 hi) (hp j h2 hj)

lemma plus_restrict_off (G : SimpleGraph (Fin n)) (u v : Fin n) (α : Fin n → A)
    (T : Finset (Slot n)) (hv : ¬present T v) :
    only (rooted (plus G u v) α) T=only (rooted G α) T := by
  apply ext_face
  intro W
  rw [only_face,only_face]
  apply and_congr_right
  intro hW
  rw [rooted_face,rooted_face]
  apply marks_agree _ _ _ _ _ _ (fun _ _ => rfl)
  intro i j hi hj
  have hni : i≠v := fun h => hv (h ▸ hi.imp (@hW _) (@hW _))
  have hnj : j≠v := fun h => hv (h ▸ hj.imp (@hW _) (@hW _))
  exact ⟨fun h => h.elim id (fun hh => (hh.2.elim (fun h => hnj h.2) (fun h => hni h.1)).elim),Or.inl⟩

lemma unmarked_link (G : SimpleGraph (Fin n)) {u v : Fin n} (hn : u≠v) (β : Fin n → A)
    (T : Finset (Slot n)) (hu : ¬present T u) (hy : yi v∈T) (hx : xi v∉T) :
    link (only (rooted (plus G u v) (β ∘ merge u v)) (pre u v T)) (yi u)=
      only (rooted (folded (completed G u) u v) β) T := by
  have hpre : pre u v T=insert (yi u) T := by
    rw [pre_clone u v T false hu hx]
    change (if yi v∈T then _ else _)=_
    rw [if_pos hy]
    rfl
  have huu : yi u∉T := fun h => hu (Or.inr h)
  apply ext_face
  intro W
  rw [face_link,only_face,only_face,hpre,← rooted_completion]
  have co (hw : W⊆T) :
      faceOf (rooted (completed (plus G u v) u) (β ∘ merge u v)) W ↔
        faceOf (rooted (folded (completed G u) u v) β) W := by
    rw [rooted_face,rooted_face]
    have hni (i : Fin n) (hi : present W i) : i≠u := fun h => hu (h ▸ hi.imp (@hw _) (@hw _))
    exact marks_agree _ _ _ _ _ _ (fun i hi => congrArg β (merge_other u v i (hni i (Or.inl hi))))
      (fun _ _ hi hj => completed_plus_away G hn (hni _ hi) (hni _ hj))
  constructor
  · rintro ⟨ha,hs,hf⟩
    have hW : W⊆T := fun j hj => (Finset.mem_insert.mp (hs (Finset.mem_insert_of_mem hj))).resolve_left
      (fun h => ha (h ▸ hj))
    exact ⟨hW,(co hW).mp hf⟩
  · rintro ⟨hw,hf⟩
    exact ⟨fun h => huu (hw h),Finset.insert_subset_insert _ hw,(co hw).mpr hf⟩

def SimplicialBound (K : Type) [Field K] (n : ℕ) :=
  ∀ (G : SimpleGraph (Fin n)) (u v : Fin n),u≠v → ¬G.Adj u v → Simplicial G u →
    reg (folded G u v) K≤reg G K

theorem folded_le (hbase : SimplicialBound K n) (G : SimpleGraph (Fin n)) {u v : Fin n}
    (hne : u≠v) (hmiss : ¬G.Adj u v) : reg (folded G u v) K≤reg G K := by
  let β := distinct K n
  let α := β ∘ merge u v
  have hβ := distinct_inj K n
  rw [graph_reg_eq_number _ β,injective_faces _ _ hβ]
  apply number_le
  intro X k hk
  have hT := check_disjoint (R := K) (folded G u v) β (Fintype.card (Slot n)-k-1)
  have bound (T : Finset (Slot n)) (hd : DisjointSlots T) :
      (cochains (only (rooted (folded G u v) β) T) K).ExactAt (Fintype.card (Slot n)-k-1) := by
    by_cases hu : present T u
    · rcases hu with hx|hy
      · exact cone_exact (only_cone (isolated_cone _ β u (folded_isolated G hne) true) T hx) _
      · exact cone_exact (only_cone (isolated_cone _ β u (folded_isolated G hne) false) T hy) _
    have noinv := pre_noinv β hβ u v T hd
    by_cases hy : yi v∈T
    · have hx : xi v∉T := fun h => hd v h hy
      let P := only (rooted (plus G u v) α) (pre u v T)
      have hp : Leray (delete P (yi v)) K (reg G K) := by
        rw [show delete P (yi v)=only (rooted (plus G u v) α) ((pre u v T).erase (yi v)) from delete_only _ _ _]
        rw [plus_restrict_off _ _ _ _ _ (by
          rintro (h|h)
          · exact hx (by simpa only [pre_mem,slotMerge_x,merge_v] using (Finset.mem_erase.mp h).2)
          · exact Finset.notMem_erase _ _ h)]
        exact only_bound G α _ (fun i j hi hj => noinv i j (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj))
      have hg : reg (folded (completed G u) u v) K≤reg G K :=
        (hbase _ u v hne (fun h => hmiss ((complete_neighbor _ _ _).mp h)) (completed_simplicial _ _)).trans
          (completed_le G u)
      apply collapse_exact P _ (a := yi u) (b := yi v) (fun h => hne (by simpa only [owner_y] using congrArg owner h))
        (fold_restricted _ _ α β u v false T hu hx (fun W hw => fold_face G hne β W
          (fun h => hu (h.imp (@hw _) (@hw _))))) _
      · exact leray_at (leray_delete hp _) hk
      · exact leray_at hp hk
      · rw [show link P (yi u)=_ from unmarked_link G hne β T hu hy hx]
        exact rooted_reg _ β hβ Tᶜ k (le_trans (by exact_mod_cast hg) hk)
    · let P := only (rooted G α) (pre u v T)
      have hp : Leray P K (reg G K) := only_bound G α _ noinv
      apply collapse_exact P _ (a := xi u) (b := xi v) (fun h => hne (by simpa only [owner_x] using congrArg owner h))
        (fold_restricted _ _ α β u v true T hu hy (fun W hw => fold_face_marked G hne β W
          (fun h => hu (h.imp (@hw _) (@hw _))) (fun h => hy (hw h)))) _
      · exact leray_at (leray_delete (leray_delete hp _) _) hk
      · exact leray_at (leray_delete hp _) hk
      · exact leray_at (leray_link hp _) hk
  simpa only [only,compl_compl] using hT bound Xᶜ

end LaClairMoves

namespace LaClairInitial

open LaClairFaceRing LaClairFaces MvPolynomial
open scoped BigOperators Classical Pointwise
variable {V K : Type*} [Fintype V] [LinearOrder V] [Field K]

noncomputable def square (T : Finset V) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun v => if v∈T then 1 else 0)

lemma square_apply (T : Finset V) (v : V) : square T v=if v∈T then 1 else 0 := rfl

@[simp] lemma support_square (T : Finset V) : (square T).support=T := by
  ext v
  simp only [Finsupp.mem_support_iff,square_apply,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not]

lemma square_le (a : V →₀ ℕ) : square a.support ≤ a := by
  intro v
  by_cases h : v ∈ a.support
  · rw [square_apply,if_pos h]
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)
  · simp [square_apply,h]

noncomputable def len (a : V →₀ ℕ) := ∑ v,a v

lemma len_square (T : Finset V) : len (square T)=T.card := by simp [len,square_apply]

lemma coordinate_le_len (a : V →₀ ℕ) (v : V) : a v ≤ len a := Finset.single_le_sum (f := a)
  (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)

lemma weight_le_length (w : V → ℕ) (a : V →₀ ℕ) : cost w a≤(∑ j,w j)*len a := by
  unfold cost len
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_right _ (Finset.single_le_sum
    (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))

noncomputable def outside (v : V) (m : ℕ) (j : V) : ℕ := if j=v then 0 else m

lemma outside_cost (v : V) (m : ℕ) (a : V →₀ ℕ) : cost (outside v m) a=m*(len a-a v) := by
  have h (j : V) : outside v m j*a j=m*(if j=v then 0 else a j) := by
    by_cases he : j=v <;> simp [outside,he]
  unfold cost
  simp only [h,← Finset.mul_sum]
  congr 1
  have he : (∑ j : V,(if j=v then 0 else a j))+a v=len a := by
    unfold len
    rw [← Finset.sum_erase_add _ a (Finset.mem_univ v)]
    congr 1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
    simp only [if_pos rfl,add_zero]
    exact Finset.sum_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj))
  omega

noncomputable def firstPenalty (w : V → ℕ) := (∑ j,w j)*Fintype.card V+1
noncomputable def lastPenalty (w : V → ℕ) := firstPenalty w*(Fintype.card V+1)

noncomputable def blockWeight (w : V → ℕ) (d l : V) (j : V) :=
  w j+outside d (firstPenalty w) j+outside l (lastPenalty w) j

lemma cost_weight_add (w t : V → ℕ) (a : V →₀ ℕ) : cost (fun i => w i+t i) a=cost w a+cost t a := by
  simp only [cost,add_mul,Finset.sum_add_distrib]

lemma block_cost (w : V → ℕ) (d l : V) (a : V →₀ ℕ) : cost (blockWeight w d l) a=
    cost w a+firstPenalty w*(len a-a d)+lastPenalty w*(len a-a l) := by
  unfold blockWeight
  rw [cost_weight_add,cost_weight_add,outside_cost,outside_cost]

def Earlier (w : V → ℕ) (d l : V) (a b : V →₀ ℕ) : Prop :=
  a l<b l ∨ (a l=b l ∧ (a d<b d ∨ (a d=b d ∧ cost w b<cost w a)))

lemma earlier_cost (w : V → ℕ) (d l : V) (a b : V →₀ ℕ) (hab : len b=len a)
    (hl : len a≤Fintype.card V) (he : Earlier w d l a b) :
    cost (blockWeight w d l) b<cost (blockWeight w d l) a := by
  have hsmall : cost w b<firstPenalty w := by
    unfold firstPenalty
    exact Nat.lt_succ_of_le ((weight_le_length w b).trans (Nat.mul_le_mul_left _ (hab ▸ hl)))
  have hpair : cost w b+firstPenalty w*(len b-b d)<lastPenalty w := by
    unfold lastPenalty
    rw [Nat.mul_succ]
    have hle := Nat.mul_le_mul_left (firstPenalty w) ((Nat.sub_le (len b) (b d)).trans (hab ▸ hl))
    omega
  have ad := coordinate_le_len a d
  have al := coordinate_le_len a l
  have bd := coordinate_le_len b d
  have bl := coordinate_le_len b l
  rw [block_cost,block_cost]
  rcases he with h|⟨hl',hd|⟨hd,h⟩⟩
  · have hh : (len b-b l)+1≤len a-a l := by omega
    have ht := Nat.mul_le_mul_left (lastPenalty w) hh
    rw [Nat.mul_succ] at ht
    omega
  · have hh : (len b-b d)+1≤len a-a d := by omega
    have ht := Nat.mul_le_mul_left (firstPenalty w) hh
    rw [Nat.mul_succ] at ht
    rw [hab] at ht
    rw [hab,← hl']
    omega
  · simpa only [hab,← hl',← hd,add_lt_add_iff_right] using h

theorem lower_from_square (D : Faces V) (J : Ideal (P0 V K)) (w : V → ℕ) (d l : V)
    (h : ∀ T,¬ faceOf D T → ∃ p : P0 V K,
      Ideal.Quotient.mk J p=Ideal.Quotient.mk J (monomial (square T) 1) ∧
      ∀ b ∈ p.support,len b=T.card ∧ Earlier w d l (square T) b)
    (a : V →₀ ℕ) (ha : ¬Good D a) : ∃ p : P0 V K,
      Ideal.Quotient.mk J p=Ideal.Quotient.mk J (monomial a 1) ∧
      ∀ b ∈ p.support,cost (blockWeight w d l) b<cost (blockWeight w d l) a := by
  obtain ⟨q,hq,hs⟩ := h a.support ha
  let s := square a.support
  let m := a-s
  have he : m+s=a := tsub_add_cancel_of_le (square_le a)
  refine ⟨monomial m 1*q,?_,?_⟩
  · rw [map_mul,hq,← map_mul,monomial_mul,one_mul,show m+square a.support=a from he]
  · intro b hb
    obtain ⟨j,hj,k,hk,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hb)
    have hj' : j=m := by simpa only [Finset.mem_singleton] using support_monomial_subset hj
    subst j
    obtain ⟨hsize,hlt⟩ := hs k hk
    have hw := earlier_cost w d l s k (hsize.trans (len_square _).symm)
      ((len_square _).le.trans (Finset.card_le_univ _)) hlt
    rw [← he,cost_add,cost_add]
    exact Nat.add_lt_add_left hw _

end LaClairInitial

namespace LaClairMoves

open LaClairGraph LaClairFaces LaClairMonomial
open scoped BigOperators Classical
variable {V : Type*} {n : ℕ}

def cliqueOn (G : SimpleGraph V) (C : V → Prop) : SimpleGraph V where
  Adj i j := G.Adj i j ∨ (i≠j ∧ C i ∧ C j)
  symm := ⟨by rintro i j (h|⟨h,hi,hj⟩); exact Or.inl h.symm; exact Or.inr ⟨h.symm,hj,hi⟩⟩
  loopless := ⟨by rintro i (h|h); exact G.loopless.irrefl i h; exact h.1 rfl⟩

noncomputable def discard (u : Fin n) (T : Finset (Slot n)) := T.filter (fun j => owner j≠u)

lemma discard_mono (u : Fin n) {S T : Finset (Slot n)} (h : S⊆T) : discard u S ⊆ discard u T :=
  Finset.filter_subset_filter _ h

@[simp] lemma xi_discard (u i : Fin n) (T : Finset (Slot n)) :
    xi i ∈ discard u T ↔ xi i∈T ∧ i≠u := by simp only [discard,Finset.mem_filter,owner_x]

@[simp] lemma yi_discard (u i : Fin n) (T : Finset (Slot n)) :
    yi i ∈ discard u T ↔ yi i∈T ∧ i≠u := by simp only [discard,Finset.mem_filter,owner_y]

lemma present_discard (u i : Fin n) (T : Finset (Slot n)) :
    present (discard u T) i ↔ present T i ∧ i≠u := by
  simp only [present,xi_discard,yi_discard]
  tauto

def connectedOn (G : SimpleGraph (Fin n)) (T : Finset (Slot n)) (i j : Fin n) : Prop :=
  present T i ∧ present T j ∧ activeLabel G (active T) i=activeLabel G (active T) j

lemma present_mono {S T : Finset (Slot n)} (h : S⊆T) {i : Fin n} (hi : present S i) :
    present T i := hi.imp (@h _) (@h _)

lemma conn_mono (G : SimpleGraph (Fin n)) {S T : Finset (Slot n)} (h : S⊆T) {i j : Fin n}
    (hc : connectedOn G S i j) : connectedOn G T i j := by
  obtain ⟨hi,hj,he⟩ := hc
  refine ⟨present_mono h hi,present_mono h hj,?_⟩
  exact label_push G _ _ (fun k hk => (active_pos _ _).mpr (present_mono h ((active_pos _ _).mp hk)))
    ((active_pos _ _).mpr hi) ((active_pos _ _).mpr hj) he

lemma conn_adj (G : SimpleGraph (Fin n)) {T : Finset (Slot n)} {i j : Fin n} (hi : present T i)
    (hj : present T j) (h : G.Adj i j) : connectedOn G T i j :=
  ⟨hi,hj,activeLabel_eq_of_adj G _ i j h ((active_pos _ _).mpr hi) ((active_pos _ _).mpr hj)⟩

lemma conn_refl (G : SimpleGraph (Fin n)) {T : Finset (Slot n)} {i : Fin n} (hi : present T i) :
    connectedOn G T i i := ⟨hi,hi,rfl⟩

lemma conn_symm {G : SimpleGraph (Fin n)} {T : Finset (Slot n)} {i j : Fin n}
    (h : connectedOn G T i j) : connectedOn G T j i := ⟨h.2.1,h.1,h.2.2.symm⟩

lemma conn_trans {G : SimpleGraph (Fin n)} {T : Finset (Slot n)} {i j k : Fin n}
    (h : connectedOn G T i j) (h' : connectedOn G T j k) : connectedOn G T i k :=
  ⟨h.1,h'.2.1,h.2.2.trans h'.2.2⟩

lemma conn_path (G : SimpleGraph (Fin n)) {T : Finset (Slot n)} {i j : Fin n}
    (h : connectedOn G T i j) (hne : i≠j) : ∃ m : List (Fin n),LaClairPath.ChainTo G i m j ∧
      m.Nodup ∧ i∉m ∧ j∉m ∧ ∀ k∈m,present T k := by
  obtain ⟨m,hp,hn,hi,hj,ha⟩ := activeLabel_clean_chain G _ i j hne h.2.2
    ((active_pos _ _).mpr h.1) ((active_pos _ _).mpr h.2.1)
  exact ⟨m,hp,hn,hi,hj,fun k hk => (active_pos _ _).mp (ha k hk)⟩

lemma const_of_conn {B : Type*} (G : SimpleGraph (Fin n)) (T : Finset (Slot n)) (f : Fin n → B)
    (h : ∀ i j,G.Adj i j → present T i → present T j → f i=f j)
    {i j : Fin n} (hc : connectedOn G T i j) : f i=f j := by
  by_cases he : i=j
  · exact congrArg f he
  obtain ⟨m,hp,_,_,_,ha⟩ := conn_path G hc he
  exact Option.some.inj (chain_equal G (fun i => some (f i)) (fun u v huv hu hv =>
    congrArg some (h u v huv hu hv)) m i j hp hc.1 hc.2.1 ha)

lemma conn_transport (G H : SimpleGraph (Fin n)) (S T : Finset (Slot n))
    (hs : ∀ i,present S i → present T i)
    (he : ∀ i j,G.Adj i j → present S i → present S j → connectedOn H T i j)
    {i j : Fin n} (h : connectedOn G S i j) : connectedOn H T i j :=
  ⟨hs _ h.1,hs _ h.2.1,const_of_conn G S _ (fun u v huv hu hv => (he u v huv hu hv).2.2) h⟩

def packed (G : SimpleGraph (Fin n)) (T : Finset (Slot n)) :=
  faceOf (faces G (fun _ => ())) T

lemma packed_iff (G : SimpleGraph (Fin n)) (T : Finset (Slot n)) :
    packed G T ↔ ∀ i j,xi i∈T → yi j∈T → i<j → ¬connectedOn G T i j := by
  rw [packed,face_iff]
  constructor
  · intro h i j hi hj hij hc
    exact h.2 i j hc.2.2 rfl hij hi hj
  · intro h
    exact ⟨fun _ _ _ _ _ => rfl,fun i j hc _ hij hi hj => h i j hi hj hij ⟨Or.inl hi,Or.inr hj,hc⟩⟩

lemma packed_down (G : SimpleGraph (Fin n)) {S T : Finset (Slot n)} (h : S⊆T) :
    packed G T → packed G S := (faces G (fun _ => ())).up (compl_le_compl h)

def hasY (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) : Prop :=
  ∃ c i,G.Adj u c ∧ yi i∈T ∧ connectedOn (folded G u v) T c i

def meets (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) : Prop :=
  ∃ c b,G.Adj u c ∧ G.Adj v b ∧ connectedOn G (discard v T) c b

lemma hasY_mono (G : SimpleGraph (Fin n)) (u v : Fin n) {S T : Finset (Slot n)} (h : S⊆T) :
    hasY G u v S → hasY G u v T := by
  rintro ⟨c,i,hc,hi,hj⟩
  exact ⟨c,i,hc,h hi,conn_mono _ h hj⟩

lemma meets_mono (G : SimpleGraph (Fin n)) (u v : Fin n) {S T : Finset (Slot n)} (h : S⊆T) :
    meets G u v S → meets G u v T := by
  rintro ⟨c,b,hc,hb,he⟩
  exact ⟨c,b,hc,hb,conn_mono G (discard_mono _ h) he⟩

def augmented (G : SimpleGraph (Fin n)) (u v : Fin n) := cliqueOn (folded G u v) (G.Adj v)

def sectionAllows (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) : Prop :=
  packed (folded G u v) (discard u T) ∧
    (xi u∈T → hasY G u v (discard u T) →
      ¬meets G u v (discard u T) ∧ packed (augmented G u v) (discard u T))

noncomputable def sectionFaces (G : SimpleGraph (Fin n)) (u v : Fin n) : Faces (Slot n) where
  allow S := sectionAllows G u v Sᶜ
  up := by
    intro S T h hh
    have hts : Tᶜ⊆Sᶜ := compl_le_compl h
    have hd := discard_mono u hts
    refine ⟨packed_down _ hd hh.1,?_⟩
    intro hx hy
    obtain ⟨hn,hp⟩ := hh.2 (hts hx) (hasY_mono G _ _ hd hy)
    exact ⟨fun he => hn (meets_mono G _ _ hd he),packed_down _ hd hp⟩

lemma section_face (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) :
    faceOf (sectionFaces G u v) T ↔ sectionAllows G u v T := by
  simp only [faceOf,sectionFaces,compl_compl]

end LaClairMoves

namespace LaClairMoves

open LaClairGraph LaClairAxis LaClairPolynomial LaClairMonomial LaClairPath MvPolynomial
open scoped BigOperators Classical
variable {K : Type} [Field K] {n : ℕ}

noncomputable def columnsEval {R : Type*} [CommRing R] [Algebra K R] (a b : Fin n → R) : P K n →ₐ[K] R :=
  aeval (Fin.addCases a b)

@[simp] lemma eval_x {R : Type*} [CommRing R] [Algebra K R] (a b : Fin n → R) (i : Fin n) :
    columnsEval a b (x i : P K n)=a i := by simp only [columnsEval,x,aeval_X,Fin.addCases_left]

@[simp] lemma eval_y {R : Type*} [CommRing R] [Algebra K R] (a b : Fin n → R) (i : Fin n) :
    columnsEval a b (y i : P K n)=b i := by simp only [columnsEval,y,aeval_X,Fin.addCases_right]

lemma eval_drop {R : Type*} [CommRing R] [Algebra K R] (f : P K n →ₐ[K] R) (j : Slot n)
    (h : f (X j)=0) (p : P K n) : f (drop j p)=f p := by
  have he : f.comp (drop j)=f := by
    apply MvPolynomial.algHom_ext
    intro t
    change f (drop j (X t))=f (X t)
    by_cases ht : t=j <;> simp [drop_X,ht,h]
  exact AlgHom.congr_fun he p

lemma eval_edge {R : Type*} [CommRing R] [Algebra K R] (f : P K n →ₐ[K] R)
    (G : SimpleGraph (Fin n)) (a b : Fin n → P K n)
    (h : ∀ i j,G.Adj i j → f (a i)*f (b j)=f (a j)*f (b i)) :
    edgeIdeal G a b≤RingHom.ker f.toRingHom := by
  apply Ideal.span_le.mpr
  rintro q ⟨i,j,hij,rfl⟩
  change f (minor a b i j)=0
  simp only [minor,map_sub,map_mul,sub_eq_zero]
  exact h i j hij

lemma neighbors_fold (G : SimpleGraph (Fin n)) {u v c : Fin n} (hn : u≠v) (hc : G.Adj u c) (hvc : c≠v) :
    (folded G u v).Adj v c := ⟨hvc.symm,u,c,hc,merge_u _ _,merge_other _ _ _ hc.ne.symm⟩

lemma away_fold (G : SimpleGraph (Fin n)) {u v i j : Fin n} (hi : i≠u) (hj : j≠u)
    (he : G.Adj i j) : (folded G u v).Adj i j :=
  ⟨he.ne,i,j,he,merge_other _ _ _ hi,merge_other _ _ _ hj⟩

abbrev Label (F : SimpleGraph (Fin n)) (T : Finset (Slot n)) :=
  Option (activeGraph F (active T)).ConnectedComponent

noncomputable def slope (F : SimpleGraph (Fin n)) (T : Finset (Slot n)) (i : Fin n) :
    MvPolynomial (Label F T) K := X (activeLabel F (active T) i)

def forced (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) (i : Fin n) :=
  ∃ c,G.Adj u c ∧ connectedOn (folded G u v) T c i

lemma forced_same (G : SimpleGraph (Fin n)) {u v i j : Fin n} {T : Finset (Slot n)}
    (he : connectedOn (folded G u v) T i j) : forced G u v T i ↔ forced G u v T j :=
  ⟨fun ⟨c,hc,hi⟩ => ⟨c,hc,conn_trans hi he⟩,fun ⟨c,hc,hj⟩ => ⟨c,hc,conn_trans hj (conn_symm he)⟩⟩

noncomputable def ax (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) (i : Fin n) :
    MvPolynomial (Label (folded G u v) T) K :=
  if present T i then if forced G u v T i then 1 else slope (folded G u v) T i else 0

noncomputable def ay (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) (i : Fin n) :
    MvPolynomial (Label (folded G u v) T) K :=
  if present T i ∧ ¬forced G u v T i then 1 else 0

lemma chartA_edge (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) (i j : Fin n)
    (h : (folded G u v).Adj i j) :
    ax (K := K) G u v T i*ay G u v T j=ax G u v T j*ay G u v T i := by
  by_cases hi : present T i <;> by_cases hj : present T j
  · have he := conn_adj _ hi hj h
    have hf := forced_same G he
    simp only [ax,ay,hi,hj,ite_true,true_and,← hf,slope,he.2.2]
  · simp [ax,ay,hj]
  · simp [ax,ay,hi]
  · simp [ax,ay,hi,hj]

noncomputable def arcA (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) :
    P K n →ₐ[K] Polynomial (MvPolynomial (Label (folded G u v) T) K) :=
  columnsEval (Function.update (Polynomial.C ∘ ax G u v T) u Polynomial.X)
    (Polynomial.C ∘ ay G u v T)

lemma arcA_d (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) :
    arcA (K := K) G u v T (x u)=Polynomial.X := by simp [arcA,eval_x]

lemma arcA_first (G : SimpleGraph (Fin n)) {u v : Fin n} (hn : u≠v) (hm : ¬G.Adj u v)
    (T : Finset (Slot n)) : first G u v≤RingHom.ker (arcA (K := K) G u v T).toRingHom := by
  let f := arcA (K := K) G u v T
  let a := ax (K := K) G u v T
  let b := ay (K := K) G u v T
  have ha (i : Fin n) (hi : i≠u) : f (colX u v i)=Polynomial.C (a i) := by
    simp only [f,a,colX,if_neg hi,arcA,eval_x,Function.update_of_ne hi,Function.comp_apply]
  have hb (i : Fin n) : f ((y ∘ merge u v) i)=Polynomial.C (b (merge u v i)) := eval_y _ _ _
  have hub (i : Fin n) (hi : G.Adj u i) : f (colX u v u)*f ((y ∘ merge u v) i)=
      f (colX u v i)*f ((y ∘ merge u v) u) := by
    have hni : i≠u := hi.ne.symm
    have hiv : i≠v := fun h => hm (h ▸ hi)
    rw [ha i hni,hb,hb,merge_u,merge_other _ _ _ hni]
    by_cases he : present T i
    · have hfi : forced G u v T i := ⟨i,hi,conn_refl _ he⟩
      have hz : b v=0 := by
        by_cases hv : present T v
        · have hfv : forced G u v T v := (forced_same G (conn_adj _ he hv (neighbors_fold G hn hi hiv).symm)).mp hfi
          simp [b,ay,hfv]
        · simp [b,ay,hv]
      have hzi : b i=0 := by simp [b,ay,hfi]
      rw [hzi,hz,map_zero,mul_zero,mul_zero]
    · simp [a,b,ax,ay,he]
  apply eval_edge f G (colX u v) (y ∘ merge u v)
  intro i j hij
  by_cases hi : i=u
  · subst i; exact hub j hij
  by_cases hj : j=u
  · subst j; exact (hub i hij.symm).symm
  rw [ha i hi,ha j hj,hb,hb,merge_other _ _ _ hi,merge_other _ _ _ hj,← map_mul,← map_mul]
  exact congrArg Polynomial.C (chartA_edge G u v T i j (away_fold G hi hj hij))

end LaClairMoves

namespace LaClairMoves

open LaClairGraph LaClairPolynomial LaClairMonomial LaClairPath MvPolynomial
open scoped BigOperators Classical
variable {K : Type} [Field K] {n : ℕ}

def tailC (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) (i : Fin n) :=
  ∃ c,G.Adj u c ∧ connectedOn G (discard v T) c i

lemma tailC_same (G : SimpleGraph (Fin n)) {u v i j : Fin n} {T : Finset (Slot n)}
    (he : connectedOn G (discard v T) i j) : tailC G u v T i ↔ tailC G u v T j :=
  ⟨fun ⟨c,hc,hi⟩ => ⟨c,hc,conn_trans hi he⟩,fun ⟨c,hc,hj⟩ => ⟨c,hc,conn_trans hj (conn_symm he)⟩⟩

abbrev Slopes (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) (K : Type) [Field K] :=
  MvPolynomial (Label (augmented G u v) T) K

noncomputable def nSlope (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) : Slopes G u v T K :=
  if present T v then slope (augmented G u v) T v else
    if h : ∃ i,G.Adj v i ∧ present T i then slope (augmented G u v) T h.choose else 0

lemma nSlope_at (G : SimpleGraph (Fin n)) {u v i : Fin n} (hn : u≠v) (hm : ¬G.Adj u v)
    (T : Finset (Slot n)) (hi : G.Adj v i) (ha : present T i) :
    nSlope (K := K) G u v T=slope (augmented G u v) T i := by
  have hni : i≠u := fun he => hm (he ▸ hi.symm)
  by_cases hv : present T v
  · rw [nSlope,if_pos hv]
    exact congrArg X (conn_adj (augmented G u v) hv ha (Or.inl (away_fold G hn.symm hni hi))).2.2
  · have h : ∃ i,G.Adj v i ∧ present T i := ⟨i,hi,ha⟩
    rw [nSlope,if_neg hv,dif_pos h]
    by_cases he : h.choose=i
    · rw [he]
    · exact congrArg X (conn_adj (augmented G u v) h.choose_spec.2 ha (Or.inr ⟨he,h.choose_spec.1,hi⟩)).2.2

lemma cSlope_at (G : SimpleGraph (Fin n)) {u v c i : Fin n} (hs : Simplicial G u)
    (T : Finset (Slot n)) (hc : G.Adj u c) (hca : present T c) (hi : G.Adj u i) (hia : present T i) :
    slope (K := K) (augmented G u v) T c=slope (augmented G u v) T i := by
  by_cases he : c=i
  · rw [he]
  · exact congrArg X (conn_adj (augmented G u v) hca hia
      (Or.inl (away_fold G hc.ne.symm hi.ne.symm (hs c i he hc hi)))).2.2

noncomputable def baseX (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) (i : Fin n) :
    Polynomial (Slopes G u v T K) :=
  if present T i then Polynomial.C (slope (augmented G u v) T i)+
    (if tailC G u v T i then Polynomial.X else 0) else 0

noncomputable def baseY (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) (i : Fin n) :
    Polynomial (Slopes G u v T K) := if present T i then 1 else 0

noncomputable def scaleV (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) :
    Polynomial (Slopes G u v T K) := (if present T v then 1 else 0)+Polynomial.X

noncomputable def delta (G : SimpleGraph (Fin n)) (u v c : Fin n) (T : Finset (Slot n)) :
    Polynomial (Slopes G u v T K) :=
  scaleV G u v T*(Polynomial.C (slope (augmented G u v) T c)+Polynomial.X-Polynomial.C (nSlope G u v T))

noncomputable def arcB (G : SimpleGraph (Fin n)) (u v c : Fin n) (T : Finset (Slot n)) :
    P K n →ₐ[K] Polynomial (Slopes G u v T K) :=
  columnsEval (Function.update (Function.update (baseX G u v T) v
    (scaleV G u v T*Polynomial.C (nSlope G u v T))) u (delta G u v c T))
    (Function.update (baseY G u v T) v (scaleV G u v T))

lemma curve_d_ne (G : SimpleGraph (Fin n)) (u v c : Fin n) (T : Finset (Slot n)) :
    delta (K := K) G u v c T≠0 := by
  apply mul_ne_zero
  · intro h
    have hh := congrArg (fun p : Polynomial (Slopes G u v T K) => p.coeff 1) h
    by_cases hv : present T v <;> simp [scaleV,hv,Polynomial.coeff_one] at hh
  · intro h
    have hh := congrArg (fun p : Polynomial (Slopes G u v T K) => p.coeff 1) h
    simp at hh

lemma arcB_first (G : SimpleGraph (Fin n)) {u v c : Fin n} (hn : u≠v) (hm : ¬G.Adj u v)
    (hs : Simplicial G u) (T : Finset (Slot n)) (hc : G.Adj u c) (ha : present T c)
    (hsep : ¬meets G u v T) :
    first G u v≤RingHom.ker (arcB (K := K) G u v c T).toRingHom := by
  let f := arcB (K := K) G u v c T
  let s := scaleV (K := K) G u v T
  let z := Polynomial.C (nSlope (K := K) G u v T)
  let t := Polynomial.C (slope (K := K) (augmented G u v) T c)+Polynomial.X
  have atV : f (x v)=s*z := by
    simp only [f,arcB,eval_x,Function.update_of_ne hn.symm,Function.update_self,s,z]
  have axu : f (colX u v u)=s*t := by
    rw [colX,if_pos rfl,map_add,atV]
    have hdu : f (x u)=delta G u v c T := by simp only [f,arcB,eval_x,Function.update_self]
    rw [hdu]
    change s*(t-z)+s*z=s*t
    ring
  have axv : f (colX u v v)=s*z := by rwa [colX,if_neg hn.symm]
  have ayu : f ((y ∘ merge u v) u)=s := by
    simp only [f,Function.comp_apply,merge_u,arcB,eval_y,Function.update_self,s]
  have ayv : f ((y ∘ merge u v) v)=s := by
    simp only [f,Function.comp_apply,merge_v,arcB,eval_y,Function.update_self,s]
  have axo (i : Fin n) (hi : i≠u) (hj : i≠v) : f (colX u v i)=baseX G u v T i := by
    simp only [f,colX,if_neg hi,arcB,eval_x,Function.update_of_ne hi,Function.update_of_ne hj]
  have ayo (i : Fin n) (hi : i≠u) (hj : i≠v) : f ((y ∘ merge u v) i)=baseY G u v T i := by
    simp only [f,Function.comp_apply,merge_other _ _ _ hi,arcB,eval_y,Function.update_of_ne hj]
  have atU (i : Fin n) (hi : G.Adj u i) : f (colX u v u)*f ((y ∘ merge u v) i)=
      f (colX u v i)*f ((y ∘ merge u v) u) := by
    have hiv : i≠v := fun he => hm (he ▸ hi)
    rw [axu,ayu,axo i hi.ne.symm hiv,ayo i hi.ne.symm hiv]
    by_cases h : present T i
    · have htail : tailC G u v T i := ⟨i,hi,conn_refl _ ((present_discard _ _ _).mpr ⟨h,hiv⟩)⟩
      simp only [baseY,baseX,if_pos h,if_pos htail,mul_one,one_mul,t,← cSlope_at G hs T hc ha hi h,mul_comm]
    · simp [baseY,baseX,h]
  have atN (i : Fin n) (hi : G.Adj v i) : f (colX u v v)*f ((y ∘ merge u v) i)=
      f (colX u v i)*f ((y ∘ merge u v) v) := by
    have hiu : i≠u := fun he => hm (he ▸ hi.symm)
    rw [axv,ayv,axo i hiu hi.ne.symm,ayo i hiu hi.ne.symm]
    by_cases h : present T i
    · have htail : ¬tailC G u v T i := fun ⟨b,hb,hj⟩ => hsep ⟨b,i,hb,hi,hj⟩
      simp only [baseY,baseX,if_pos h,if_neg htail,mul_one,one_mul,add_zero,z,nSlope_at G hn hm T hi h,mul_comm]
    · simp [baseY,baseX,h]
  apply eval_edge f G (colX u v) (y ∘ merge u v)
  intro i j hij
  by_cases hi : i=u
  · subst i; exact atU _ hij
  by_cases hj : j=u
  · subst j; exact (atU _ hij.symm).symm
  by_cases hiv : i=v
  · subst i; exact atN _ hij
  by_cases hjv : j=v
  · subst j; exact (atN _ hij.symm).symm
  rw [axo i hi hiv,axo j hj hjv,ayo i hi hiv,ayo j hj hjv]
  by_cases hai : present T i <;> by_cases haj : present T j
  · have hconn := conn_adj G ((present_discard _ _ _).mpr ⟨hai,hiv⟩) ((present_discard _ _ _).mpr ⟨haj,hjv⟩) hij
    have he := (conn_adj (augmented G u v) hai haj (Or.inl (away_fold G hi hj hij))).2.2
    simp only [baseX,baseY,if_pos hai,if_pos haj,mul_one,tailC_same G hconn,slope,he]
  · simp [baseX,baseY,haj]
  · simp [baseX,baseY,hai]
  · simp [baseX,baseY,hai,haj]

end LaClairMoves

namespace LaClairMoves

open LaClairGraph LaClairAxis LaClairMonomial LaClairPolynomial MvPolynomial
open scoped BigOperators Classical
variable {K B : Type} [Field K] [CommRing B] [Algebra K B] {n : ℕ}

noncomputable def atZero : Polynomial B →ₐ[K] B where
  toRingHom := Polynomial.evalRingHom 0
  commutes' b := Polynomial.eval_C

lemma atZero_apply (p : Polynomial B) : atZero (K := K) p=p.eval 0 := rfl

lemma arc_vanish [IsDomain B] (J : Ideal (P K n)) (f : P K n →ₐ[K] Polynomial B) (g : P K n →ₐ[K] B)
    (hk : J≤RingHom.ker f.toRingHom) (hg : atZero.comp f=g) (j : Slot n)
    (hd : f (X j)≠0) (hz : g (X j)=0) (m : ℕ) (p : P K n) (hp : X j^m*p∈J) :
    g (drop j p)=0 := by
  have hh : f (X j^m*p)=0 := hk hp
  rw [map_mul,map_pow] at hh
  have hq := (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hd)
  rw [eval_drop g j hz,← hg,AlgHom.comp_apply,hq,map_zero]

lemma arcA_zero (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) (hu : ¬present T u) :
    atZero.comp (arcA (K := K) G u v T)=columnsEval (ax G u v T) (ay G u v T) := by
  apply MvPolynomial.algHom_ext
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · change atZero (K := K) (arcA G u v T (x i : P K n))=columnsEval (K := K) _ _ (x i)
    rw [eval_x,arcA,eval_x,atZero_apply]
    by_cases hi : i=u
    · subst i
      simp only [Function.update_self,Polynomial.eval_X,ax,if_neg hu]
    · simp only [Function.update_of_ne hi,Function.comp_apply,Polynomial.eval_C]
  · change atZero (K := K) (arcA G u v T (y i : P K n))=columnsEval (K := K) _ _ (y i)
    rw [eval_y,arcA,eval_y,atZero_apply,Function.comp_apply,Polynomial.eval_C]

noncomputable def genericX (F : SimpleGraph (Fin n)) (T : Finset (Slot n)) (i : Fin n) :
    MvPolynomial (Label F T) K := if present T i then slope F T i else 0

noncomputable def genericY (F : SimpleGraph (Fin n)) (T : Finset (Slot n)) (i : Fin n) :
    MvPolynomial (Label F T) K := if present T i then 1 else 0

lemma delta_zero (G : SimpleGraph (Fin n)) {u v c : Fin n} (hn : u≠v) (hm : ¬G.Adj u v)
    (T : Finset (Slot n)) (hc : G.Adj u c) (ha : present T c) :
    (delta (K := K) G u v c T).eval 0=0 := by
  have hcv : c≠v := fun hh => hm (hh ▸ hc)
  by_cases hv : present T v
  · have he := (conn_adj (augmented G u v) ha hv (Or.inl (neighbors_fold G hn hc hcv).symm)).2.2
    simp [delta,nSlope,hv,slope,he]
  · simp [delta,scaleV,hv]

lemma arcB_zero (G : SimpleGraph (Fin n)) {u v c : Fin n} (hn : u≠v) (hm : ¬G.Adj u v)
    (T : Finset (Slot n)) (hu : ¬present T u) (hc : G.Adj u c) (ha : present T c) :
    atZero.comp (arcB (K := K) G u v c T)=
      columnsEval (genericX (augmented G u v) T) (genericY (augmented G u v) T) := by
  apply MvPolynomial.algHom_ext
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · change atZero (K := K) (arcB G u v c T (x i : P K n))=columnsEval (K := K) _ _ (x i)
    rw [eval_x,arcB,eval_x,atZero_apply]
    by_cases hi : i=u
    · subst i
      rw [Function.update_self,delta_zero G hn hm T hc ha,genericX,if_neg hu]
    rw [Function.update_of_ne hi]
    by_cases hv : i=v
    · subst i
      by_cases hp : present T v <;> simp [scaleV,genericX,nSlope,hp]
    rw [Function.update_of_ne hv]
    by_cases hp : present T i <;> by_cases ht : tailC G u v T i <;> simp [baseX,genericX,hp,ht]
  · change atZero (K := K) (arcB G u v c T (y i : P K n))=columnsEval (K := K) _ _ (y i)
    rw [eval_y,arcB,eval_y,atZero_apply]
    by_cases hi : i=v
    · subst i
      by_cases hp : present T v <;> simp [scaleV,genericY,hp]
    · rw [Function.update_of_ne hi]
      by_cases hp : present T i <;> simp [baseY,genericY,hp]

lemma test_chartA (G : SimpleGraph (Fin n)) {u v : Fin n} (hn : u≠v) (hm : ¬G.Adj u v)
    (T : Finset (Slot n)) (hu : ¬present T u) (m : ℕ) (p : P K n) (hp : x u^m*p∈first G u v) :
    columnsEval (ax (K := K) G u v T) (ay G u v T) (drop (xi u) p)=0 := by
  apply arc_vanish _ (arcA G u v T) _ (arcA_first G hn hm T) (arcA_zero _ _ _ _ hu) (xi u) _ _ m p hp
  · change arcA G u v T (x u : P K n)≠0
    rw [arcA_d]; exact Polynomial.X_ne_zero
  · change columnsEval _ _ (x u : P K n)=0
    rw [eval_x,ax,if_neg hu]

lemma test_chartB (G : SimpleGraph (Fin n)) {u v c : Fin n} (hn : u≠v) (hm : ¬G.Adj u v)
    (hs : Simplicial G u) (T : Finset (Slot n)) (hu : ¬present T u) (hc : G.Adj u c)
    (ha : present T c) (hsep : ¬meets G u v T) (m : ℕ) (p : P K n) (hp : x u^m*p∈first G u v) :
    columnsEval (genericX (K := K) (augmented G u v) T) (genericY (augmented G u v) T) (drop (xi u) p)=0 := by
  apply arc_vanish _ (arcB G u v c T) _ (arcB_first G hn hm hs T hc ha hsep)
    (arcB_zero G hn hm T hu hc ha) (xi u) _ _ m p hp
  · change arcB G u v c T (x u : P K n)≠0
    rw [arcB,eval_x,Function.update_self]
    exact curve_d_ne _ _ _ _ _
  · change columnsEval _ _ (x u : P K n)=0
    rw [eval_x,genericX,if_neg hu]

end LaClairMoves

namespace LaClairMoves

open LaClairGraph LaClairPolynomial LaClairMonomial LaClairColors MvPolynomial
open scoped BigOperators Classical
variable {K : Type} [Field K] {n : ℕ}

lemma support_present (e : Exponent n) (i : Fin n) : present e.support i ↔ 0<vd e i := by
  simp only [present,vd,Finsupp.mem_support_iff]
  omega

lemma conn_same_active (G : SimpleGraph (Fin n)) {S T : Finset (Slot n)}
    (h : ∀ i,present S i↔present T i) {i j : Fin n} :
    connectedOn G S i j ↔ connectedOn G T i j :=
  ⟨conn_transport G G S T (fun i => (h i).mp) (fun i j he hi hj => conn_adj G ((h i).mp hi) ((h j).mp hj) he),
   conn_transport G G T S (fun i => (h i).mpr) (fun i j he hi hj => conn_adj G ((h i).mpr hi) ((h j).mpr hj) he)⟩

lemma meets_same_active (G : SimpleGraph (Fin n)) (u v : Fin n) {S T : Finset (Slot n)}
    (h : ∀ i,present S i↔present T i) : meets G u v S ↔ meets G u v T := by
  have hd (i : Fin n) : present (discard v S) i ↔ present (discard v T) i := by
    rw [present_discard,present_discard,h i]
  exact ⟨fun ⟨c,b,hc,hb,he⟩ => ⟨c,b,hc,hb,(conn_same_active G hd).mp he⟩,
    fun ⟨c,b,hc,hb,he⟩ => ⟨c,b,hc,hb,(conn_same_active G hd).mpr he⟩⟩

lemma y_test (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) (e : Exponent n)
    (h : ∀ i,present e.support i↔present T i) :
    hasY G u v e.support ↔ ∃ i,forced G u v T i ∧ 0<e (yi i) := by
  constructor
  · rintro ⟨c,i,hc,hy,he⟩
    exact ⟨i,⟨c,hc,(conn_same_active _ h).mp he⟩,Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy)⟩
  · rintro ⟨i,⟨c,hc,he⟩,hy⟩
    exact ⟨c,i,hc,Finsupp.mem_support_iff.mpr hy.ne',(conn_same_active _ h).mpr he⟩

lemma eval_mon {R : Type*} [CommRing R] [Algebra K R] (A B : Fin n → R) (e : Exponent n) :
    columnsEval A B (mon e : P K n)=∏ i,A i ^ e (xi i)*B i ^ e (yi i) := by
  rw [mon,monomial_eq_allocation (vd e) e (fun _ => rfl)]
  simp only [LaClairMonomial.allocation,map_prod,map_mul,map_pow,eval_x,eval_y,vd,Nat.add_sub_cancel_left]

lemma normal_word (G : SimpleGraph (Fin n)) (a : Fin n → ℕ) (T : Finset (Slot n)) (e : Exponent n)
    (h : ∀ i,present e.support i ↔ present T i) (hv : vd e=a) (hp : packed G e.support) :
    Standard (activeLabel G (active T)) (fun _ => ()) (fun i =>
      (⟨e (xi i),by have he := congrFun hv i; unfold vd at he; omega⟩ : Fin (a i+1))) := by
  refine ⟨fun _ _ _ _ _ => rfl,?_⟩
  intro i j hc _ hij hi
  change e (xi j)=a j
  have he := congrFun hv j
  change e (xi j)+e (yi j)=a j at he
  by_contra hneq
  have hy : 0<e (yi j) := by omega
  have hxi : xi i∈e.support := Finsupp.mem_support_iff.mpr (show 0<e (xi i) from hi).ne'
  have hyj : yi j∈e.support := Finsupp.mem_support_iff.mpr hy.ne'
  exact (packed_iff _ _).mp hp i j hxi hyj hij ((conn_same_active G h).mpr
    ⟨(h i).mp (Or.inl hxi),(h j).mp (Or.inr hyj),hc⟩)

lemma packed_words_injective (G : SimpleGraph (Fin n)) (a : Fin n → ℕ) (T : Finset (Slot n))
    {e b : Exponent n} (he : ∀ i,present e.support i ↔ present T i)
    (hb : ∀ i,present b.support i ↔ present T i) (hve : vd e=a) (hvb : vd b=a)
    (hpe : packed G e.support) (hpb : packed G b.support)
    (hh : countExponent (activeLabel G (active T)) (fun i => e (xi i))=
      countExponent (activeLabel G (active T)) (fun i => b (xi i))) : e=b := by
  have heq := packed_injective _ _ _ _ (normal_word G a T e he hve hpe) (normal_word G a T b hb hvb hpb) hh
  have hx (i : Fin n) : e (xi i)=b (xi i) := congrArg Fin.val (congrFun heq i)
  ext j
  refine Fin.addCases (fun i => hx i) (fun i => ?_) j
  have hv := congrFun (hve.trans hvb.symm) i
  change e (xi i)+e (yi i)=b (xi i)+b (yi i) at hv
  exact Nat.add_left_cancel ((hx i) ▸ hv)

lemma generic_word (F : SimpleGraph (Fin n)) (T : Finset (Slot n)) (e : Exponent n)
    (h : ∀ i,present e.support i↔ present T i) :
    columnsEval (genericX (K := K) F T) (genericY F T) (mon e : P K n)=
      monomial (countExponent (activeLabel F (active T)) (fun i => e (xi i))) 1 := by
  rw [eval_mon,countExponent,monomial_sum_one Finset.univ (fun i : Fin n =>
    Finsupp.single (activeLabel F (active T) i) (e (xi i)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [← X_pow_eq_monomial]
  by_cases hi : present T i
  · simp [genericX,genericY,hi,slope]
  · have hz : ¬present e.support i := fun hh => hi ((h i).mp hh)
    have hx : e (xi i)=0 := not_ne_iff.mp (fun hh => hz (Or.inl (Finsupp.mem_support_iff.mpr hh)))
    have hy : e (yi i)=0 := not_ne_iff.mp (fun hh => hz (Or.inr (Finsupp.mem_support_iff.mpr hh)))
    simp only [hx,hy,pow_zero,one_mul]

noncomputable def omitX (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) (e : Exponent n) :=
  countExponent (activeLabel (folded G u v) (active T)) (fun i => if forced G u v T i then 0 else e (xi i))

lemma axis_word (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) (e : Exponent n)
    (h : ∀ i,present e.support i↔present T i) :
    columnsEval (ax (K := K) G u v T) (ay G u v T) (mon e : P K n)=
      if hasY G u v e.support then 0 else monomial (omitX G u v T e) 1 := by
  rw [eval_mon]
  by_cases hy : hasY G u v e.support
  · rw [if_pos hy]
    obtain ⟨i,hf,he⟩ := (y_test G u v T e h).mp hy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      have hh : ay (K := K) G u v T i=0 := if_neg (fun h => h.2 hf)
      rw [hh,zero_pow he.ne',mul_zero])
  · rw [if_neg hy,omitX,countExponent,monomial_sum_one Finset.univ (fun i : Fin n =>
      Finsupp.single (activeLabel (folded G u v) (active T) i) (if forced G u v T i then 0 else e (xi i)))]
    apply Finset.prod_congr rfl
    intro i _
    rw [← X_pow_eq_monomial]
    by_cases hf : forced G u v T i
    · have h0 : e (yi i)=0 := Nat.eq_zero_of_not_pos (fun he => hy ((y_test G u v T e h).mpr ⟨i,hf,he⟩))
      have hpr := hf.choose_spec.2.2.1
      rw [h0]
      simp [ax,hpr,hf]
    · by_cases hi : present T i
      · simp [ax,ay,hi,hf,slope]
      · have hz : ¬present e.support i := fun hh => hi ((h i).mp hh)
        have hx : e (xi i)=0 := not_ne_iff.mp (fun hh => hz (Or.inl (Finsupp.mem_support_iff.mpr hh)))
        have hy' : e (yi i)=0 := not_ne_iff.mp (fun hh => hz (Or.inr (Finsupp.mem_support_iff.mpr hh)))
        rw [hx,hy']
        simp [hf]

lemma restore_counts (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) (a : Fin n → ℕ)
    (e : Exponent n) (h : ∀ i,present e.support i↔present T i) (ha : vd e=a) (hn : ¬hasY G u v e.support) :
    omitX G u v T e+countExponent (activeLabel (folded G u v) (active T))
      (fun i => if forced G u v T i then a i else 0)=
      countExponent (activeLabel (folded G u v) (active T)) (fun i => e (xi i)) := by
  simp only [omitX,countExponent,← Finset.sum_add_distrib,← Finsupp.single_add]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hf : forced G u v T i
  · have hy : e (yi i)=0 := Nat.eq_zero_of_not_pos (fun he => hn ((y_test G u v T e h).mpr ⟨i,hf,he⟩))
    have hx := congrFun ha i
    simp only [vd,hy,add_zero] at hx
    simp only [if_pos hf,zero_add,hx]
  · simp [hf]

end LaClairMoves

namespace LaClairMoves

open LaClairGraph LaClairPolynomial LaClairMonomial LaClairAxis MvPolynomial
open scoped BigOperators Classical
variable {K : Type} [Field K] {n : ℕ}

lemma test_coefficient {B : Type*} (f : P K n →ₐ[K] MvPolynomial B K) (p : P K n)
    (hf : f p=0) {e : Exponent n} (he : e∈p.support) (d : B →₀ ℕ)
    (h1 : coeff d (f (mon e))=1)
    (h0 : ∀ b∈p.support,b≠e → coeff d (f (mon b))=0) : False := by
  have term (b : Exponent n) : f (monomial b (coeff b p))=C (coeff b p)*f (mon b) := by
    have heq : monomial b (coeff b p)=C (coeff b p)*(mon b : P K n) := by rw [mon,C_mul_monomial,mul_one]
    have hc : f (C (coeff b p))=C (coeff b p) := f.commutes (coeff b p)
    rw [heq,map_mul,hc]
  have hz := congrArg (coeff d) hf
  conv_lhs at hz => rw [p.as_sum,map_sum,coeff_sum]
  simp only [term,coeff_C_mul,coeff_zero] at hz
  rw [Finset.sum_eq_single e,h1,mul_one] at hz
  · exact mem_support_iff.mp he hz
  · intro b hb hne
    rw [h0 b hb hne,mul_zero]
  · exact fun h => (h he).elim

lemma axis_survivors (G : SimpleGraph (Fin n)) {u v : Fin n} (hn : u≠v)
    (hm : ¬G.Adj u v) (T : Finset (Slot n)) (hu : ¬present T u) (j : ℕ)
    (q : P K n) (hq : x u^j*q∈first G u v) (a : Fin n → ℕ)
    (ha : ∀ e∈(drop (xi u) q).support,vd e=a)
    (ht : ∀ e∈(drop (xi u) q).support,∀ i,present e.support i↔present T i)
    (hp : ∀ e∈(drop (xi u) q).support,packed (folded G u v) e.support) :
    ∀ e∈(drop (xi u) q).support,hasY G u v e.support := by
  intro e he
  by_contra hy
  apply test_coefficient _ _ (test_chartA G hn hm T hu j q hq) he (omitX G u v T e)
  · rw [axis_word G u v T e (ht e he),if_neg hy,coeff_monomial,if_pos rfl]
  · intro b hb hbe
    rw [axis_word G u v T b (ht b hb)]
    by_cases hbY : hasY G u v b.support
    · rw [if_pos hbY,coeff_zero]
    · have hne : omitX G u v T b≠omitX G u v T e := by
        intro eqn
        apply hbe
        apply packed_words_injective (folded G u v) a T (ht b hb) (ht e he) (ha b hb) (ha e he) (hp b hb) (hp e he)
        rw [← restore_counts G u v T a b (ht b hb) (ha b hb) hbY,
          ← restore_counts G u v T a e (ht e he) (ha e he) hy,eqn]
      rw [if_neg hbY,coeff_monomial,if_neg hne]

theorem residual_independent (G : SimpleGraph (Fin n)) {u v : Fin n} (hn : u≠v)
    (hm : ¬G.Adj u v) (hs : Simplicial G u) (j : ℕ) (q : P K n) (hq : x u^j*q∈first G u v)
    (a : Fin n → ℕ) (hu : a u=0)
    (ha : ∀ e∈(drop (xi u) q).support,vd e=a)
    (hp : ∀ e∈(drop (xi u) q).support,packed (folded G u v) e.support ∧
      (hasY G u v e.support → ¬meets G u v e.support ∧ packed (augmented G u v) e.support)) :
    drop (xi u) q=0 := by
  let p := drop (xi u) q
  ext e
  by_cases he : e∈p.support
  · exfalso
    let T := e.support
    have ht (b) (hb : b∈p.support) (i) : present b.support i↔present T i := by
      change present b.support i↔present e.support i
      rw [support_present,support_present,ha b hb,ha e he]
    have hu' : ¬present T u := by
      change ¬present e.support u
      rw [support_present,ha e he,hu]
      exact Nat.lt_irrefl 0
    have hy := axis_survivors G hn hm T hu' j q hq a ha ht (fun b hb => (hp b hb).1)
    obtain ⟨c,i,hc,_,hci⟩ := hy e he
    have hs' := ((hp e he).2 (hy e he)).1
    let F := augmented G u v
    let label := activeLabel F (active T)
    apply test_coefficient _ p (test_chartB G hn hm hs T hu' hc hci.1 hs' j q hq) he
      (countExponent label (fun i => e (xi i)))
    · rw [generic_word F T e (ht e he),coeff_monomial,if_pos rfl]
    · intro b hb hne
      have ne : countExponent label (fun i => b (xi i))≠countExponent label (fun i => e (xi i)) :=
        fun heq => hne (packed_words_injective F a T (ht b hb) (ht e he) (ha b hb) (ha e he)
          ((hp b hb).2 (hy b hb)).2 ((hp e he).2 (hy e he)).2 heq)
      rw [generic_word F T b (ht b hb),coeff_monomial,if_neg ne]
  · rw [coeff_zero]
    exact notMem_support_iff.mp he

end LaClairMoves

namespace LaClairMoves

open LaClairGraph LaClairPath LaClairPolynomial LaClairStrand LaClairAxis MvPolynomial
open scoped BigOperators Classical
variable {K : Type} [Field K] {n : ℕ}

lemma edge_component {M : Type*} [AddCommMonoid M] [DecidableEq M] (w : Slot n → M)
    (G : SimpleGraph (Fin n)) (a b : Fin n → P K n) (t : Fin n → M)
    (ha : ∀ i,(a i).IsWeightedHomogeneous w (t i))
    (hb : ∀ i,(b i).IsWeightedHomogeneous w (t i)) (m : M) (q : P K n) (hq : q∈edgeIdeal G a b) :
    weightedHomogeneousComponent w m q∈edgeIdeal G a b := by
  letI : GradedAlgebra (weightedHomogeneousSubmodule K w) := weightedGradedAlgebra K w
  apply weightedHomogeneousComponent_mem_of_mem K w _ hq m
  apply Ideal.homogeneous_span
  rintro _ ⟨i,j,hij,rfl⟩
  refine ⟨t i+t j,?_⟩
  change (minor a b i j).IsWeightedHomogeneous w (t i+t j)
  exact ((ha i).mul (hb j)).sub (by simpa only [add_comm] using (ha j).mul (hb i))

lemma column_degrees {M : Type*} [AddCommMonoid M] (w : Slot n → M)
    (hxy : ∀ i,w (xi i)=w (yi i)) (u v : Fin n) (h : w (xi u)=w (xi v)) (i : Fin n) :
    (colX u v i : P K n).IsWeightedHomogeneous w (w (xi i)) ∧
    (colY u v i : P K n).IsWeightedHomogeneous w (w (xi i)) ∧
    (y (merge u v i) : P K n).IsWeightedHomogeneous w (w (xi i)) := by
  have hx (j) : (x j : P K n).IsWeightedHomogeneous w (w (xi j)) := isWeightedHomogeneous_X K w (xi j)
  have hy (j) : (y j : P K n).IsWeightedHomogeneous w (w (xi j)) := (hxy j).symm ▸ isWeightedHomogeneous_X K w (yi j)
  by_cases hi : i=u
  · subst i
    simp only [colX,colY,if_pos rfl,merge_u]
    exact ⟨(hx u).add (h ▸ hx v),(hy u).add (h ▸ hy v),h ▸ hy v⟩
  · simp only [colX,colY,if_neg hi,merge_other _ _ _ hi]
    exact ⟨hx i,hy i,hy i⟩

lemma first_part {M : Type*} [AddCommMonoid M] [DecidableEq M] (w : Slot n → M)
    (hxy : ∀ i,w (xi i)=w (yi i)) (G : SimpleGraph (Fin n)) (u v : Fin n) (h : w (xi u)=w (xi v))
    (m : M) (q : P K n) (hq : q∈first G u v) : weightedHomogeneousComponent w m q∈first G u v :=
  edge_component w G _ _ _ (fun i => (column_degrees w hxy u v h i).1)
    (fun i => (column_degrees w hxy u v h i).2.2) m q hq

lemma first_total (G : SimpleGraph (Fin n)) (u v : Fin n) (q : P K n) (hq : q∈first G u v) (d : ℕ) :
    homogeneousComponent d q∈first G u v := first_part 1 (fun _ => rfl) G u v rfl d q hq

lemma moved_total (G : SimpleGraph (Fin n)) (u v : Fin n) (q : P K n) (hq : q∈moved G u v) (d : ℕ) :
    homogeneousComponent d q∈moved G u v :=
  edge_component (1 : Slot n → ℕ) G _ _ _ (fun i => (column_degrees _ (fun _ => rfl) u v rfl i).1)
    (fun i => (column_degrees _ (fun _ => rfl) u v rfl i).2.1) d q hq

noncomputable def mergedWeight (u v : Fin n) (j : Slot n) : Fin n → ℕ :=
  if owner j=u then Pi.single v 1 else vertexWeight n j

lemma merged_x (u v i : Fin n) : mergedWeight u v (xi i)=Pi.single (merge u v i) 1 := by
  by_cases h : i=u <;> simp only [mergedWeight,owner_x,merge,h,ite_true,ite_false,vertexWeight,xi,Fin.addCases_left]

lemma merged_y (u v i : Fin n) : mergedWeight u v (yi i)=Pi.single (merge u v i) 1 := by
  by_cases h : i=u <;> simp only [mergedWeight,owner_y,merge,h,ite_true,ite_false,vertexWeight,yi,Fin.addCases_right]

lemma vertex_away (u v : Fin n) (e : Exponent n) (hx : e (xi u)=0) (hy : e (yi u)=0) :
    Finsupp.weight (mergedWeight u v) e=vd e := by
  have he : Finsupp.weight (vertexWeight n) e=vd e := funext (vertex_weight_apply e)
  rw [← he,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : owner j=u
  · have hz : e j=0 := by
      obtain ⟨i,rfl⟩|⟨i,rfl⟩ := (show (∃ i,j=xi i) ∨ (∃ i,j=yi i) from
        Fin.addCases (motive := fun j => (∃ i,j=xi i) ∨ (∃ i,j=yi i))
          (fun i => Or.inl ⟨i,rfl⟩) (fun i => Or.inr ⟨i,rfl⟩) j)
      · rw [owner_x] at hj; rwa [hj]
      · rw [owner_y] at hj; rwa [hj]
    simp only [hz,zero_smul]
  · simp only [mergedWeight,if_neg hj]

lemma least_support (s : Slot n) (j : ℕ) (p q : P K n)
    (hc : ∀ e,coeff e q=coeff (Finsupp.single s j+e) p)
    (e : Exponent n) (he : e∈(drop s q).support) :
    e s=0 ∧ Finsupp.single s j+e∈p.support := by
  have hd := mem_support_iff.mp he
  rw [coeff_drop] at hd
  split at hd
  · exact ⟨by assumption,mem_support_iff.mpr ((hc e) ▸ hd)⟩
  · exact (hd rfl).elim

lemma discard_single (u : Fin n) (s : Slot n) (hs : owner s=u) (j : ℕ) (e : Exponent n) :
    discard u (Finsupp.single s j+e).support=discard u e.support := by
  ext t
  by_cases ht : owner t=u
  · simp [discard,ht]
  · have hne : s≠t := fun he => ht (he ▸ hs)
    simp [discard,ht,Finsupp.mem_support_iff,Finsupp.single_apply,hne]

lemma discard_away (u : Fin n) (T : Finset (Slot n)) (hu : ¬present T u) : discard u T=T := by
  apply Finset.filter_eq_self.mpr
  intro t ht h
  apply hu
  obtain ⟨i,rfl⟩|⟨i,rfl⟩ := (show (∃ i,t=xi i) ∨ (∃ i,t=yi i) from
    Fin.addCases (motive := fun t => (∃ i,t=xi i) ∨ (∃ i,t=yi i))
      (fun i => Or.inl ⟨i,rfl⟩) (fun i => Or.inr ⟨i,rfl⟩) t)
  · rw [owner_x] at h; exact h ▸ Or.inl ht
  · rw [owner_y] at h; exact h ▸ Or.inr ht

end LaClairMoves

namespace LaClairMoves

open LaClairGraph LaClairPolynomial LaClairAxis LaClairFaces LaClairFaceRing LaClairPath MvPolynomial
open scoped BigOperators Classical
variable {K : Type} [Field K] {n : ℕ}

lemma packed_field (F : SimpleGraph (Fin n)) (T : Finset (Slot n)) :
    packed F T ↔ faceOf (faces F (0 : Fin n → K)) T := by
  rw [packed,face_iff,face_iff]
  exact ⟨fun h => ⟨fun _ _ _ _ _ => rfl,fun i j hc _ => h.2 i j hc rfl⟩,
    fun h => ⟨fun _ _ _ _ _ => rfl,fun i j hc _ => h.2 i j hc rfl⟩⟩

lemma support_nonempty (q : P K n) (hq : q≠0) : q.support.Nonempty := by
  by_contra! h
  exact hq (by ext e; exact (notMem_support_iff.mp (show e∉q.support by simp [h])).trans (coeff_zero e).symm)

lemma first_fixed_independent (G : SimpleGraph (Fin n)) {u v : Fin n} (hn : u≠v)
    (hm : ¬G.Adj u v) (hs : Simplicial G u) (m : Fin n → ℕ) (p : P K n) (hp : p∈first G u v)
    (hd : p.IsWeightedHomogeneous (mergedWeight u v) m)
    (hg : ∀ e∈p.support,e (yi u)=0 ∧ sectionAllows G u v e.support) : p=0 := by
  by_contra hbad
  obtain ⟨j,q,he,hq,hc⟩ := least_axis (xi u) p hbad
  have hmemb : x u^j*q∈first G u v := he ▸ hp
  let p0 := drop (xi u) q
  let s := Finsupp.single (xi u) j
  have shift (b : Exponent n) (hb : b∈p0.support) : b (xi u)=0 ∧ s+b∈p.support :=
    least_support _ j p q hc b hb
  have yzero (b : Exponent n) (hb : b∈p0.support) : b (yi u)=0 := by
    have hh := (hg _ (shift b hb).2).1
    simpa only [s,Finsupp.add_apply,Finsupp.single_apply,if_neg (x_ne_y u u),zero_add] using hh
  have shrink (b : Exponent n) (hb : b∈p0.support) : discard u (s+b).support=b.support := by
    rw [discard_single u _ (owner_x u)]
    apply discard_away
    rw [support_present]
    simp only [vd,(shift b hb).1,yzero b hb,add_zero,lt_self_iff_false,not_false_eq_true]
  have packedF (b : Exponent n) (hb : b∈p0.support) : packed (folded G u v) b.support := by
    rw [← shrink b hb]
    exact (hg _ (shift b hb).2).2.1
  by_cases hj : j=0
  · subst j
    have hqmem : q∈first G u v := by simpa only [pow_zero,one_mul] using hmemb
    have himage : p0∈edgeIdeal (folded G u v) x y := by
      rw [← drop_fold G hn]
      exact Ideal.mem_map_of_mem (drop (xi u)).toRingHom hqmem
    rw [← zero_ideal (folded G u v)] at himage
    exact hq (standard_independent _ _ p0 himage (fun b hb => (packed_field _ _).mp (packedF b hb)))
  · obtain ⟨e,he0⟩ := support_nonempty p0 hq
    let a := vd e
    have hdeg (b : Exponent n) (hb : b∈p0.support) : Finsupp.weight (mergedWeight u v) s+vd b=m := by
      rw [← vertex_away u v b (shift b hb).1 (yzero b hb),← map_add]
      exact hd (mem_support_iff.mp (shift b hb).2)
    have ha (b : Exponent n) (hb : b∈p0.support) : vd b=a := add_left_cancel ((hdeg b hb).trans (hdeg e he0).symm)
    apply hq (residual_independent G hn hm hs j q hmemb a (by
      simp only [a,vd,(shift e he0).1,yzero e he0,add_zero]) ha _)
    intro b hb
    refine ⟨packedF b hb,?_⟩
    have hx : xi u∈(s+b).support := Finsupp.mem_support_iff.mpr (by
      simpa only [s,Finsupp.add_apply,Finsupp.single_eq_same,(shift b hb).1,add_zero] using hj)
    have hh := (hg _ (shift b hb).2).2.2 hx
    rwa [shrink b hb] at hh

theorem first_independent (G : SimpleGraph (Fin n)) {u v : Fin n} (hn : u≠v) (hm : ¬G.Adj u v)
    (hs : Simplicial G u) (p : P K n) (hp : p∈first G u v)
    (hg : ∀ e∈p.support,e (yi u)=0 ∧ sectionAllows G u v e.support) : p=0 := by
  let w := mergedWeight u v
  ext e
  let m := Finsupp.weight w e
  let q := weightedHomogeneousComponent w m p
  have hsub : q.support⊆p.support := by
    intro b hb
    have h := mem_support_iff.mp hb
    change coeff b (weightedHomogeneousComponent w m p)≠0 at h
    rw [coeff_weightedHomogeneousComponent] at h
    split at h
    · exact mem_support_iff.mpr h
    · exact (h rfl).elim
  have hq : q∈first G u v := first_part w (fun i => (merged_x u v i).trans (merged_y u v i).symm)
    G u v (by simp only [w,merged_x,merge_u,merge_v]) m p hp
  have hh := congrArg (coeff e) (first_fixed_independent G hn hm hs m q hq
    (weightedHomogeneousComponent_isWeightedHomogeneous m p) (fun b hb => hg b (hsub hb)))
  change coeff e (weightedHomogeneousComponent w m p)=_ at hh
  rwa [coeff_weightedHomogeneousComponent,if_pos rfl] at hh

theorem section_independent_of_regular (G : SimpleGraph (Fin n)) {u v : Fin n} (hn : u≠v)
    (hm : ¬G.Adj u v) (hs : Simplicial G u)
    (hreg : ∀ q : P K n,y u*q∈moved G u v → q∈moved G u v)
    (p : P K n) (hp : p∈moved G u v) (hg : ∀ e∈p.support,Good (sectionFaces G u v) e) : p=0 := by
  by_contra hbad
  obtain ⟨j,q,he,hq,hc⟩ := least_axis (yi u) p hbad
  have cancel (l : ℕ) (f : P K n) (hf : y u^l*f∈moved G u v) : f∈moved G u v := by
    induction l with
    | zero => simpa only [pow_zero,one_mul] using hf
    | succ l ih =>
      rw [pow_succ',mul_assoc] at hf
      exact ih (hreg _ hf)
  have hmem := cancel j q (he ▸ hp)
  have hfirst : drop (yi u) q∈first G u v := by
    rw [← drop_first G hn]
    exact Ideal.mem_map_of_mem (drop (yi u)).toRingHom hmem
  apply hq (first_independent G hn hm hs _ hfirst _)
  intro b hb
  have ⟨hy,hp'⟩ := least_support (yi u) j p q hc b hb
  have h := (section_face G u v _).mp (hg _ hp')
  refine ⟨hy,?_⟩
  unfold sectionAllows at h ⊢
  rw [discard_single u _ (owner_y u)] at h
  have hx : xi u∈(Finsupp.single (yi u) j+b).support ↔ xi u∈b.support := by
    simp only [Finsupp.mem_support_iff,Finsupp.add_apply,Finsupp.single_apply,if_neg (x_ne_y u u).symm,zero_add]
  rwa [hx] at h

end LaClairMoves

namespace LaClairMoves

open LaClairGraph LaClairPath LaClairMonomial
open scoped Classical
variable {n : ℕ}

lemma conn_enlarge (G : SimpleGraph (Fin n)) {S T : Finset (Slot n)}
    (h : ∀ i,present S i → present T i) {i j : Fin n} (hc : connectedOn G S i j) :
    connectedOn G T i j :=
  conn_transport G G S T h (fun a b he ha hb => conn_adj G (h a ha) (h b hb) he) hc

lemma conn_within (G : SimpleGraph (Fin n)) {S T : Finset (Slot n)} {i j : Fin n}
    (hc : connectedOn G S i j) (keep : ∀ k,connectedOn G S i k → present T k) :
    connectedOn G T i j := by
  have start := keep i (conn_refl G hc.1)
  by_cases he : i=j
  · subst j; exact conn_refl G start
  obtain ⟨m,hp,_,_,_,ha⟩ := conn_path G hc he
  have go (l : List (Fin n)) (k : Fin n) (hpath : ChainTo G k l j)
      (hk : connectedOn G S i k) (ht : connectedOn G T i k)
      (hl : ∀ b∈l,present S b) : connectedOn G T i j := by
    induction l generalizing k with
    | nil => exact conn_trans ht (conn_adj G ht.2.1 (keep j hc) hpath)
    | cons b l ih =>
      have hb := conn_trans hk (conn_adj G hk.2.1 (hl b List.mem_cons_self) hpath.1)
      exact ih b hpath.2 hb (conn_trans ht (conn_adj G ht.2.1 (keep b hb) hpath.1))
        (fun z hz => hl z (List.mem_cons_of_mem _ hz))
  exact go m i hp (conn_refl G hc.1) (conn_refl G start) ha

def attached (G : SimpleGraph (Fin n)) (C : Fin n → Prop) (T : Finset (Slot n)) (i : Fin n) : Prop :=
  ∃ c,C c ∧ connectedOn G T i c

lemma attached_iff (F : SimpleGraph (Fin n)) (C : Fin n → Prop) {T : Finset (Slot n)} {i j : Fin n}
    (h : connectedOn F T i j) : attached F C T i ↔ attached F C T j :=
  ⟨fun ⟨c,hc,hi⟩ => ⟨c,hc,conn_trans (conn_symm h) hi⟩,fun ⟨c,hc,hj⟩ => ⟨c,hc,conn_trans h hj⟩⟩

lemma joined_components (F : SimpleGraph (Fin n)) (C : Fin n → Prop) (T : Finset (Slot n))
    {i j : Fin n} (h : connectedOn (cliqueOn F C) T i j) (old : ¬connectedOn F T i j) :
    attached F C T i ∧ attached F C T j := by
  let f (k : Fin n) : Option (Label F T) := if attached F C T k then none else some (activeLabel F (active T) k)
  have heq : f i=f j := by
    apply const_of_conn (cliqueOn F C) T f _ h
    rintro a b (hab|⟨_,ha,hb⟩) pa pb
    · have hc := conn_adj F pa pb hab
      simp only [f,attached_iff F C hc,hc.2.2]
    · have aa : attached F C T a := ⟨a,ha,conn_refl F pa⟩
      have ab : attached F C T b := ⟨b,hb,conn_refl F pb⟩
      simp only [f,if_pos aa,if_pos ab]
  by_cases hi : attached F C T i <;> by_cases hj : attached F C T j
  · exact ⟨hi,hj⟩
  · simp only [f,if_pos hi,if_neg hj,reduceCtorEq] at heq
  · simp only [f,if_neg hi,if_pos hj,reduceCtorEq] at heq
  · exact (old ⟨h.1,h.2.1,Option.some.inj (by simpa only [f,if_neg hi,if_neg hj] using heq)⟩).elim

lemma meet_to_v (G : SimpleGraph (Fin n)) {u v : Fin n} (hm : ¬G.Adj u v) (hs : Simplicial G u)
    {T U : Finset (Slot n)} (h : meets G u v T) (keep : ∀ i,present (discard v T) i → present U i)
    (hv : present U v) {c : Fin n} (hc : G.Adj u c) (ha : present T c) :
    connectedOn G U c v := by
  obtain ⟨b,z,hb,hz,he⟩ := h
  have hcv : c≠v := fun hh => hm (hh ▸ hc)
  have hca : present (discard v T) c := (present_discard _ _ _).mpr ⟨ha,hcv⟩
  have hcb : connectedOn G (discard v T) c b := by
    by_cases hh : c=b
    · subst b; exact conn_refl G hca
    · exact conn_adj G hca he.1 (hs c b hh hc hb)
  exact conn_trans (conn_enlarge G keep (conn_trans hcb he)) (conn_adj G (keep _ he.2.1) hv hz.symm)

lemma fold_met (G : SimpleGraph (Fin n)) {u v : Fin n} (hm : ¬G.Adj u v) (hs : Simplicial G u)
    {T : Finset (Slot n)} (hu : ¬present T u) (h : meets G u v T) {i j : Fin n}
    (hc : connectedOn (folded G u v) T i j) : connectedOn G T i j := by
  apply conn_transport _ G T T (fun _ ht => ht) _ hc
  intro a b he ha hb
  have hna : a≠u := fun eqn => hu (eqn ▸ ha)
  have hnb : b≠u := fun eqn => hu (eqn ▸ hb)
  rcases ((folded_adj_iff G hna hnb).mp he).2 with hab|⟨rfl,hab⟩|⟨rfl,hab⟩
  · exact conn_adj G ha hb hab
  · exact conn_symm (meet_to_v G hm hs h (fun k hk => ((present_discard _ _ _).mp hk).1) ha hab hb)
  · exact meet_to_v G hm hs h (fun k hk => ((present_discard _ _ _).mp hk).1) hb hab.symm ha

lemma fold_inactive (G : SimpleGraph (Fin n)) {u v : Fin n} {T : Finset (Slot n)}
    (hu : ¬present T u) (hv : ¬present T v) {i j : Fin n} (hc : connectedOn (folded G u v) T i j) :
    connectedOn G T i j := by
  apply conn_transport _ G T T (fun _ ht => ht) _ hc
  intro a b he ha hb
  have hna : a≠u := fun eqn => hu (eqn ▸ ha)
  have hnb : b≠u := fun eqn => hu (eqn ▸ hb)
  rcases ((folded_adj_iff G hna hnb).mp he).2 with hab|⟨he,_⟩|⟨he,_⟩
  · exact conn_adj G ha hb hab
  · exact (hv (he ▸ ha)).elim
  · exact (hv (he ▸ hb)).elim

lemma augmented_active (G : SimpleGraph (Fin n)) {u v : Fin n} (hn : u≠v) {T : Finset (Slot n)}
    (hu : ¬present T u) (hv : present T v) {i j : Fin n} (h : connectedOn (augmented G u v) T i j) :
    connectedOn (folded G u v) T i j := by
  apply conn_transport _ _ T T (fun _ hh => hh) _ h
  rintro a b (he|⟨_,ha,hb⟩) pa pb
  · exact conn_adj _ pa pb he
  · have hau : a≠u := fun he => hu (he ▸ pa)
    have hbu : b≠u := fun he => hu (he ▸ pb)
    exact conn_trans (conn_adj _ pa hv (away_fold G hau hn.symm ha.symm))
      (conn_adj _ hv pb (away_fold G hn.symm hbu hb))

lemma new_inversion (G : SimpleGraph (Fin n)) {u v : Fin n} (hn : u≠v) (T : Finset (Slot n))
    (hu : ¬present T u) (hp : packed (folded G u v) T) (bad : ¬packed (augmented G u v) T) :
    ¬present T v ∧ ∃ i j,xi i∈T ∧ yi j∈T ∧ i<j ∧ attached G (G.Adj v) T i ∧ attached G (G.Adj v) T j := by
  rw [packed_iff] at bad
  push_neg at bad
  obtain ⟨i,j,hi,hj,hlt,hc⟩ := bad
  have ho := (packed_iff _ _).mp hp i j hi hj hlt
  have hv : ¬present T v := fun h => ho (augmented_active G hn hu h hc)
  obtain ⟨⟨a,ha,hia⟩,b,hb,hjb⟩ := joined_components (folded G u v) (G.Adj v) T hc ho
  exact ⟨hv,i,j,hi,hj,hlt,⟨a,ha,fold_inactive G hu hv hia⟩,⟨b,hb,fold_inactive G hu hv hjb⟩⟩

lemma separated_away (G : SimpleGraph (Fin n)) {u v : Fin n} {T : Finset (Slot n)} (hv : ¬present T v)
    (hsep : ¬meets G u v T) {c i : Fin n} (hc : G.Adj u c) (hi : attached G (G.Adj v) T i) :
    ¬connectedOn G T c i := by
  obtain ⟨b,hb,hib⟩ := hi
  intro he
  exact hsep ⟨c,b,hc,hb,by rw [discard_away v T hv]; exact conn_trans he hib⟩

end LaClairMoves

namespace LaClairMoves

open LaClairGraph LaClairPolynomial LaClairPath LaClairMonomial MvPolynomial
open scoped BigOperators Classical
variable {K : Type} [Field K] {n : ℕ}

def without (G : SimpleGraph (Fin n)) (u : Fin n) : SimpleGraph (Fin n) where
  Adj i j := i≠u ∧ j≠u ∧ G.Adj i j
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun i h => G.loopless.irrefl i h.2.2⟩

lemma tail_ideal (G : SimpleGraph (Fin n)) (u v : Fin n) :
    edgeIdeal (without G u) (x : Fin n → P K n) y ≤ first G u v := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,j,⟨hi,hj,hij⟩,rfl⟩
  exact Ideal.subset_span ⟨i,j,hij,by simp only [minor,colX,if_neg hi,if_neg hj,Function.comp_apply,
    merge_other _ _ _ hi,merge_other _ _ _ hj]⟩

lemma first_minor (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n))
    (hu : ¬present T u) {i j : Fin n} (hc : connectedOn G T i j) (q : Exponent n)
    (hq : ∀ k,present T k → k≠i → k≠j → 0<vd q k) :
    (mon q : P K n)*minor x y i j∈first G u v := by
  by_cases he : i=j
  · simp [he,minor]
  have hh := conn_transport G (without G u) T T (fun _ h => h) (fun a b h ha hb =>
    conn_adj (without G u) ha hb ⟨fun eqn => hu (eqn ▸ ha),fun eqn => hu (eqn ▸ hb),h⟩) hc
  obtain ⟨l,hl,hn,hi,hj,ha⟩ := conn_path (without G u) hh he
  have hm := path_mem (without G u) (0 : Fin n → K) l i j hl hn q
    (fun k hk => hq k (ha k hk) (fun eqn => hi (eqn ▸ hk)) (fun eqn => hj (eqn ▸ hk)))
  have hy : yα (0 : Fin n → K)=y := by funext k; simp [yα]
  rw [zero_ideal,hy] at hm
  exact tail_ideal G u v hm

noncomputable abbrev smk (G : SimpleGraph (Fin n)) (u v : Fin n) :
    P K n →+* P K n ⧸ first G u v := Ideal.Quotient.mk _

lemma relocate_y (G : SimpleGraph (Fin n)) (u v : Fin n) (e : Exponent n) (hu : ¬present e.support u)
    {c z : Fin n} (hc : connectedOn G e.support c z) (hz : yi z∈e.support) :
    ∃ q : Exponent n,smk (K := K) G u v (mon e)=smk G u v (mon q*y c) ∧
      ∀ k,k≠c → vd q k=vd e k := by
  by_cases hy : 0<e (yi c)
  · let q := decAt e (yi c)
    refine ⟨q,?_,fun k h => vd_dec_other e _ k (by rwa [owner_y])⟩
    have he := congrArg (mon (K := K)) (inc_dec e hy)
    rw [mon_inc] at he
    exact congrArg (smk G u v) he.symm
  · have hx : 0<e (xi c) := by have hh := (support_present e c).mp hc.1; unfold vd at hh; omega
    have hz' := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hz)
    let r := decAt (decAt e (xi c)) (yi z)
    let q := incAt r (xi z)
    have he : pair r (xi c) (yi z)=e := peel_pair e hx hz' (x_ne_y c z).symm
    have hr (k : Fin n) (hk : k≠c) (hk' : k≠z) : vd r k=vd e k := by
      rw [show r=decAt (decAt e (xi c)) (yi z) from rfl,vd_dec_other _ _ k (by rwa [owner_y]),
        vd_dec_other _ _ k (by rwa [owner_x])]
    have hminor := first_minor (K := K) G u v e.support hu hc r
      (fun k hk h1 h2 => (hr k h1 h2).symm ▸ (support_present e k).mp hk)
    refine ⟨q,Ideal.Quotient.eq.mpr ?_,?_⟩
    · convert hminor using 1
      rw [← he,mon_pair,show q=incAt r (xi z) from rfl,mon_inc]
      change mon r*x c*y z-mon r*x z*y c=mon r*minor x y c z
      unfold minor
      ring
    · intro k hk
      rw [← he]
      simp only [q,pair,vd_inc_y,vd_inc_x,if_neg hk.symm,add_zero]

lemma difference_y (G : SimpleGraph (Fin n)) {u v c : Fin n} (hc : G.Adj u c) :
    smk (K := K) G u v (x u*y c) = -smk G u v (minor x y v c) := by
  rw [← map_neg]
  apply Ideal.Quotient.eq.mpr
  have h : minor (colX u v) (y ∘ merge u v) u c∈first (K := K) G u v := Ideal.subset_span ⟨u,c,hc,rfl⟩
  convert h using 1
  simp only [minor,colX,ite_true,if_neg hc.ne.symm,Function.comp_apply,merge_u,merge_other _ _ _ hc.ne.symm]
  ring

lemma difference_relocate (G : SimpleGraph (Fin n)) {u v c : Fin n} (hc : G.Adj u c)
    (e q : Exponent n) (he : smk (K := K) G u v (mon e)=smk G u v (mon q*y c)) (f : P K n) :
    smk G u v (x u*mon e*f) = -smk G u v (mon q*minor x y v c*f) := by
  calc
    _ = smk G u v (mon q)*smk G u v (x u*y c)*smk G u v f := by simp only [map_mul,he]; ring
    _ = _ := by rw [difference_y G hc]; simp only [map_mul]; ring

lemma present_add_x (T : Finset (Slot n)) (v k : Fin n) :
    present (insert (xi v) T) k ↔ k=v ∨ present T k := by
  simp only [present,Finset.mem_insert,Fin.castAdd_inj,if_false,(x_ne_y v k).symm,false_or,or_assoc]

lemma meet_kills (G : SimpleGraph (Fin n)) {u v : Fin n} (hn : u≠v) (hm : ¬G.Adj u v) (hs : Simplicial G u)
    (e : Exponent n) (hu : ¬present e.support u) (hy : hasY G u v e.support) (hmeet : meets G u v e.support) :
    x u*(mon e : P K n)∈first G u v := by
  obtain ⟨c,z,hc,hz,hcz⟩ := hy
  obtain ⟨q,hq,hd⟩ := relocate_y (K := K) G u v e hu (fold_met G hm hs hu hmeet hcz) hz
  let U := insert (xi v) e.support
  have hU : ¬present U u := fun h => ((present_add_x _ _ _).mp h).elim hn hu
  have hcv : connectedOn G U c v := meet_to_v G hm hs hmeet (fun k hk =>
    (present_add_x _ _ _).mpr (Or.inr ((present_discard _ _ _).mp hk).1))
    ((present_add_x _ _ _).mpr (Or.inl rfl)) hc hcz.1
  have hminor := first_minor (K := K) G u v U hU (conn_symm hcv) q (fun k hk hkv hkc => by
    rw [hd k hkc]
    exact (support_present e k).mp (((present_add_x _ _ _).mp hk).resolve_left hkv))
  have hh := difference_relocate G hc e q hq (1 : P K n)
  simp only [mul_one,Ideal.Quotient.eq_zero_iff_mem.mpr hminor,neg_zero] at hh
  exact Ideal.Quotient.eq_zero_iff_mem.mp hh

end LaClairMoves

namespace LaClairMoves

open LaClairGraph LaClairPath LaClairPolynomial MvPolynomial
open scoped BigOperators Classical
variable {K : Type} [Field K] {n : ℕ}

lemma neighbor_minors (G : SimpleGraph (Fin n)) {u v c i j : Fin n} (hn : u≠v)
    (T : Finset (Slot n)) (hu : ¬present T u) (hi : present T i) (hj : present T j)
    (hcu : c≠u) (ai : attached G (G.Adj v) T i) (aj : attached G (G.Adj v) T j)
    (ci : ¬connectedOn G T c i) (cj : ¬connectedOn G T c j) (q : Exponent n)
    (off : ∀ k,k≠i → k≠j → k≠c → (0<vd q k ↔ present T k)) :
    smk (K := K) G u v (mon q*minor x y v c*minor x y i j)=0 := by
  have ui : u≠i := fun he => hu (he ▸ hi)
  have uj : u≠j := fun he => hu (he ▸ hj)
  let U := insert (xi v) (insert (xi i) (insert (xi j) q.support))
  have pres (k) : present U k ↔ k=v ∨ k=i ∨ k=j ∨ 0<vd q k := by
    simp only [U,present_add_x,support_present]
  have hU : ¬present U u := by
    rw [pres,off u ui uj hcu.symm]
    exact fun hh => hh.elim hn (fun h => h.elim ui (fun h' => h'.elim uj hu))
  have keep (a : Fin n) (hca : ¬connectedOn G T c a) (k : Fin n) (hk : connectedOn G T a k) :
      present U k := by
    apply (pres k).mpr
    by_cases hki : k=i
    · exact Or.inr (Or.inl hki)
    by_cases hkj : k=j
    · exact Or.inr (Or.inr (Or.inl hkj))
    have hkc : k≠c := fun he => hca (he ▸ conn_symm hk)
    exact Or.inr (Or.inr (Or.inr ((off k hki hkj hkc).mpr hk.2.1)))
  have reach (a : Fin n) (hat : attached G (G.Adj v) T a) (hca : ¬connectedOn G T c a) :
      connectedOn G U a v := by
    obtain ⟨b,hb,hab⟩ := hat
    have hab' := conn_within G hab (keep a hca)
    exact conn_trans hab' (conn_adj G hab'.2.1 ((pres v).mpr (Or.inl rfl)) hb.symm)
  have path := conn_trans (reach i ai ci) (conn_symm (reach j aj cj))
  have interior (k : Fin n) (hk : present U k) (hki : k≠i) (hkj : k≠j) :
      0<vd q k+(if v=k then 1 else 0) := by
    rcases (pres k).mp hk with hh|hh|hh|hh
    · subst k; simp
    · exact (hki hh).elim
    · exact (hkj hh).elim
    · omega
  have hx := first_minor (K := K) G u v U hU path (incAt q (xi v)) (fun k hk hki hkj => by
    rw [vd_inc_x]; exact interior k hk hki hkj)
  have hy := first_minor (K := K) G u v U hU path (incAt q (yi v)) (fun k hk hki hkj => by
    rw [vd_inc_y]; exact interior k hk hki hkj)
  rw [mon_inc] at hx hy
  have zx : smk (K := K) G u v (mon q*x v*minor x y i j)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have zy : smk (K := K) G u v (mon q*y v*minor x y i j)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have eqn : (mon q : P K n)*minor x y v c*minor x y i j=
      (mon q*x v*minor x y i j)*y c-(mon q*y v*minor x y i j)*x c := by unfold minor; ring
  rw [eqn,map_sub,map_mul,zx,zero_mul,map_mul,zy,zero_mul,sub_self]

theorem separated_swap (G : SimpleGraph (Fin n)) {u v : Fin n} (hn : u≠v) (e : Exponent n)
    (hu : ¬present e.support u) (hp : packed (folded G u v) e.support)
    (hy : hasY G u v e.support) (hm : ¬meets G u v e.support) (bad : ¬packed (augmented G u v) e.support) :
    ∃ b : Exponent n,score b<score e ∧ vd b=vd e ∧ x u*(mon e-mon b : P K n)∈first G u v := by
  obtain ⟨hv,i,j,hi,hj,hlt,ai,aj⟩ := new_inversion G hn e.support hu hp bad
  obtain ⟨c,z,hc,hz,hcz'⟩ := hy
  have hcz := fold_inactive G hu hv hcz'
  have ci := separated_away G hv hm hc ai
  have cj := separated_away G hv hm hc aj
  let r := decAt (decAt e (xi i)) (yi j)
  let b := pair r (xi j) (yi i)
  have peel : pair r (xi i) (yi j)=e := peel_pair e (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)) (x_ne_y i j).symm
  have same (k : Fin n) (hi' : k≠i) (hj' : k≠j) : vd r k=vd e k := by
    rw [show r=decAt (decAt e (xi i)) (yi j) from rfl,vd_dec_other _ _ k (by rwa [owner_y]),
      vd_dec_other _ _ k (by rwa [owner_x])]
  have outside (k : Fin n) (hk : connectedOn G e.support c k) : k≠i ∧ k≠j :=
    ⟨fun eqn => ci (eqn ▸ hk),fun eqn => cj (eqn ▸ hk)⟩
  have hczr := conn_within (T := r.support) G hcz (fun k hk => (support_present r k).mpr (by
    rw [same k (outside k hk).1 (outside k hk).2]
    exact (support_present e k).mp hk.2.1))
  have hur : ¬present r.support u := by
    rw [support_present,same u (fun he => hu (he ▸ Or.inl hi)) (fun he => hu (he ▸ Or.inr hj))]
    exact fun h => hu ((support_present e u).mpr h)
  have hzy : yi z∈r.support := by
    have hzj : yi z≠yi j := fun h => (outside z hcz).2 (by simpa only [owner_y] using congrArg owner h)
    rw [Finsupp.mem_support_iff,show r=decAt (decAt e (xi i)) (yi j) from rfl,
      dec_other _ _ _ hzj,dec_other _ _ _ (x_ne_y i z).symm]
    exact Finsupp.mem_support_iff.mp hz
  obtain ⟨q,hq,hdeg⟩ := relocate_y (K := K) G u v r hur hczr hzy
  have hzero := neighbor_minors (K := K) G hn e.support hu (Or.inl hi) (Or.inr hj) hc.ne.symm ai aj ci cj q
    (fun k hki hkj hkc => by rw [hdeg k hkc,same k hki hkj,support_present])
  have hrel := difference_relocate G hc r q hq (minor x y i j)
  rw [hzero,neg_zero] at hrel
  refine ⟨b,?_,?_,?_⟩
  · rw [← peel,show b=pair r (xi j) (yi i) from rfl,score_pair,score_pair,wt_x,wt_x,wt_y,wt_y]
    have hlt' : i.val<j.val := hlt
    have hbound := j.isLt
    omega
  · rw [← peel]
    exact (pair_vd r i j).2.trans (pair_vd r i j).1.symm
  · have heq : x u*(mon e-mon b : P K n)=x u*mon r*minor x y i j := by
      rw [← peel,show b=pair r (xi j) (yi i) from rfl,mon_pair,mon_pair]
      change x u*(mon r*x i*y j-mon r*x j*y i)=x u*mon r*minor x y i j
      unfold minor
      ring
    rw [heq]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hrel

end LaClairMoves

namespace LaClairMoves

open LaClairGraph LaClairPolynomial LaClairInitial LaClairAxis LaClairPath MvPolynomial
open scoped BigOperators Classical Pointwise
variable {K : Type} [Field K] {n : ℕ}

def LowerRep (I : Ideal (P K n)) (e : Exponent n) (P : Exponent n → Prop) : Prop :=
  ∃ p : LaClairPolynomial.P K n,Ideal.Quotient.mk I p=Ideal.Quotient.mk I (mon e) ∧
    ∀ b ∈ p.support,len b=len e ∧ P b

lemma len_weight (e : Exponent n) : Finsupp.weight (1 : Slot n → ℕ) e=len e := by
  simp [Finsupp.weight_eq_sum,len]

lemma len_add (e b : Exponent n) : len (e+b)=len e+len b := by
  simp only [len,Finsupp.add_apply,Finset.sum_add_distrib]

lemma len_vd (e : Exponent n) : len e=∑ i,vd e i := by
  rw [len,Fin.sum_univ_add]
  simp only [vd,Finset.sum_add_distrib]

lemma mon_len (e : Exponent n) : (mon e : P K n).IsHomogeneous (len e) := by
  intro b hb
  have he : b=e := by simpa [mon,eq_comm] using (mem_support_iff.mpr hb : b∈(mon e : P K n).support)
  rw [he,len_weight]

lemma lower_lift (I : Ideal (P K n)) (s : Slot n)
    (hi : ∀ p∈I,∀ d,homogeneousComponent d p∈I) (e : Exponent n) (P : Exponent n → Prop)
    (h : LowerRep (I.map (drop s).toRingHom) e P) :
    LowerRep I e (fun b => 0<b s ∨ P b) := by
  obtain ⟨p,hp,hs⟩ := h
  have hhom : p.IsHomogeneous (len e) := fun {b} hb => (len_weight b).trans (hs b (mem_support_iff.mpr hb)).1
  obtain ⟨g,hg,hd,he⟩ := lift_drop_homogeneous s I hi (mon e-p) (Ideal.Quotient.eq.mp hp.symm)
    ((mon_len e).sub hhom)
  let r := (mon e : LaClairPolynomial.P K n)-g
  have hr : r.IsHomogeneous (len e) := (mon_len e).sub hd
  have hr0 : drop s r=drop s p := by
    simp only [r,map_sub,he,sub_sub_cancel]
  refine ⟨r,by simp only [r,map_sub,Ideal.Quotient.eq_zero_iff_mem.mpr hg,sub_zero],?_⟩
  intro b hb
  refine ⟨(len_weight b).symm.trans (hr (mem_support_iff.mp hb)),?_⟩
  by_cases h0 : b s=0
  · have hcoeff := congrArg (coeff b) hr0
    simp only [coeff_drop,if_pos h0] at hcoeff
    exact Or.inr (hs b (mem_support_iff.mpr (hcoeff ▸ mem_support_iff.mp hb))).2
  · exact Or.inl (Nat.pos_of_ne_zero h0)

lemma mon_add (s e : Exponent n) : (mon (s+e) : P K n)=mon s*mon e := by simp only [mon,monomial_mul,one_mul]

lemma lower_translate (I : Ideal (P K n)) (s e : Exponent n) (P Q : Exponent n → Prop)
    (h : LowerRep I e P) (trans : ∀ b,P b → Q (s+b)) : LowerRep I (s+e) Q := by
  obtain ⟨p,hp,hs⟩ := h
  refine ⟨mon s*p,by rw [mon_add,map_mul,map_mul,hp],?_⟩
  intro b hb
  obtain ⟨k,hk,a,ha,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hb)
  have eqn : k=s := by simpa [mon,eq_comm] using hk
  subst k
  exact ⟨by rw [len_add,len_add,(hs a ha).1],trans a (hs a ha).2⟩

lemma lower_monomial (I : Ideal (P K n)) (a b : Exponent n) (P : Exponent n → Prop)
    (h : Ideal.Quotient.mk I (mon a)=Ideal.Quotient.mk I (mon b)) (hd : len b=len a) (hp : P b) :
    LowerRep I a P := by
  refine ⟨mon b,h.symm,?_⟩
  intro e he
  have heq : e=b := by simpa [mon,eq_comm] using he
  exact heq ▸ ⟨hd,hp⟩

lemma lower_zero (I : Ideal (P K n)) (a : Exponent n) (P : Exponent n → Prop)
    (h : mon a∈I) : LowerRep I a P :=
  ⟨0,(map_zero _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr h).symm,
    fun b hb => (by simpa only [support_zero,Finset.notMem_empty] using hb : False).elim⟩

lemma axis_word_poly (s : Slot n) (k : ℕ) (e : Exponent n) :
    (mon (Finsupp.single s k+e) : P K n)=X s^k*mon e := by
  rw [mon_add,X_pow_eq_monomial]
  rfl

lemma raise_congruence (I : Ideal (P K n)) (s : Slot n) (p q : P K n) (h : X s*(p-q)∈I) (k : ℕ) :
    Ideal.Quotient.mk I (X s^(k+1)*p)=Ideal.Quotient.mk I (X s^(k+1)*q) := by
  apply Ideal.Quotient.eq.mpr
  rw [← mul_sub,pow_succ,mul_assoc]
  exact I.mul_mem_left _ h

lemma fold_bad_lower (F : SimpleGraph (Fin n)) (e : Exponent n) (bad : ¬packed F e.support) :
    LowerRep (edgeIdeal F (x : Fin n → P K n) y) e (fun b => score b<score e) := by
  obtain ⟨p,hp,hs⟩ := lower F (0 : Fin n → K) e (fun h => bad ((packed_field F _).mpr h))
  rw [zero_ideal] at hp
  exact ⟨p,hp,fun b hb => ⟨by rw [len_vd,len_vd,(hs b hb).2],(hs b hb).1⟩⟩

def dEarlier (u : Fin n) (e b : Exponent n) :=
  e (xi u)<b (xi u) ∨ (e (xi u)=b (xi u) ∧ score b<score e)

lemma d_raise (u : Fin n) (s e b : Exponent n) (h : dEarlier u e b) : dEarlier u (s+e) (s+b) := by
  simpa only [dEarlier,Finsupp.add_apply,score,map_add,add_lt_add_iff_left,add_right_inj] using h

lemma first_reduced (G : SimpleGraph (Fin n)) {u v : Fin n} (hn : u≠v) (hm : ¬G.Adj u v) (hs : Simplicial G u)
    (e : Exponent n) (hu : ¬present e.support u) (k : ℕ)
    (bad : ¬packed (folded G u v) e.support ∨ (0<k ∧ hasY G u v e.support ∧
      (meets G u v e.support ∨ ¬packed (augmented G u v) e.support))) :
    let a := Finsupp.single (xi u) k+e
    LowerRep (first (K := K) G u v) a (dEarlier u a) := by
  dsimp only
  let s := Finsupp.single (xi u) k
  have hx : e (xi u)=0 := not_ne_iff.mp (fun h => hu (Or.inl (Finsupp.mem_support_iff.mpr h)))
  by_cases hp : packed (folded G u v) e.support
  · obtain ⟨hk,hy,hbad⟩ := bad.resolve_left (not_not_intro hp)
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    by_cases hit : meets G u v e.support
    · apply lower_zero
      rw [axis_word_poly,pow_succ,mul_assoc]
      exact (first G u v).mul_mem_left _ (meet_kills G hn hm hs e hu hy hit)
    · obtain ⟨b,hlt,hdeg,hrel⟩ := separated_swap (K := K) G hn e hu hp hy hit (hbad.resolve_left hit)
      have hz := congrFun hdeg u
      have he0 : vd e u=0 := Nat.eq_zero_of_not_pos (fun h => hu ((support_present e u).mpr h))
      rw [he0] at hz
      have hb0 : b (xi u)=0 := by unfold vd at hz; omega
      apply lower_monomial _ _ (Finsupp.single (xi u) (l+1)+b)
      · rw [axis_word_poly,axis_word_poly]
        exact raise_congruence _ _ _ _ hrel l
      · rw [len_add,len_add,len_vd b,len_vd e,hdeg]
      · exact d_raise _ _ _ _ (Or.inr ⟨hx.trans hb0.symm,hlt⟩)
  · have h := fold_bad_lower (K := K) (folded G u v) e hp
    rw [← drop_fold G hn] at h
    apply lower_translate _ s e _ _ (lower_lift _ (xi u) (first_total G u v) e _ h)
    intro b hb
    apply d_raise
    by_cases h0 : b (xi u)=0
    · exact Or.inr ⟨hx.trans h0.symm,hb.resolve_left (by rw [h0]; exact Nat.lt_irrefl _)⟩
    · exact Or.inl (hx ▸ Nat.pos_of_ne_zero h0)

end LaClairMoves

namespace LaClairMoves

open LaClairGraph LaClairPolynomial LaClairInitial LaClairAxis LaClairFaces LaClairFaceRing MvPolynomial
open scoped BigOperators Classical
variable {K : Type} [Field K] {n : ℕ}

lemma owner_cases (j : Slot n) : j=xi (owner j) ∨ j=yi (owner j) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact Or.inl (congrArg xi (owner_x i).symm)
  · exact Or.inr (congrArg yi (owner_y i).symm)

lemma square_without (u : Fin n) (T : Finset (Slot n)) (j : Slot n) (h : owner j=u) :
    square (discard u T) j=0 := by simp only [square_apply,discard,Finset.mem_filter,h,ne_self_iff_false,and_false,ite_false]

lemma square_split (u : Fin n) (T : Finset (Slot n)) :
    Finsupp.single (yi u) (square T (yi u))+(Finsupp.single (xi u) (square T (xi u))+square (discard u T))=square T := by
  ext j
  by_cases hy : j=yi u
  · subst j
    simp only [Finsupp.add_apply,Finsupp.single_apply,ite_true,if_neg (x_ne_y u u),
      square_without u T _ (owner_y u),add_zero]
  by_cases hx : j=xi u
  · subst j
    simp only [Finsupp.add_apply,Finsupp.single_apply,ite_true,if_neg (x_ne_y u u).symm,
      square_without u T _ (owner_x u),zero_add,add_zero]
  have ho : owner j≠u := fun he => (owner_cases j).elim (fun hh => hx (he ▸ hh)) (fun hh => hy (he ▸ hh))
  have hm : j∈discard u T ↔ j∈T := ⟨fun h => (Finset.mem_filter.mp h).1,fun h => Finset.mem_filter.mpr ⟨h,ho⟩⟩
  simp only [Finsupp.add_apply,Finsupp.single_apply,if_neg (Ne.symm hy),if_neg (Ne.symm hx),zero_add,square_apply,hm]

lemma base_bad (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n))
    (bad : ¬faceOf (sectionFaces G u v) T) :
    let S := discard u T
    ¬packed (folded G u v) S ∨ (0<square T (xi u) ∧ hasY G u v S ∧
      (meets G u v S ∨ ¬packed (augmented G u v) S)) := by
  dsimp only
  rw [section_face] at bad
  by_cases hp : packed (folded G u v) (discard u T)
  · right
    have hn := not_and.mp bad hp
    by_cases hx : xi u∈T
    · by_cases hy : hasY G u v (discard u T)
      · refine ⟨by rw [square_apply,if_pos hx]; exact Nat.zero_lt_one,hy,?_⟩
        by_cases hm : meets G u v (discard u T)
        · exact Or.inl hm
        · exact Or.inr (fun ht => hn (fun _ _ => ⟨hm,ht⟩))
      · exact (hn (fun _ hh => (hy hh).elim)).elim
    · exact (hn (fun hh => (hx hh).elim)).elim
  · exact Or.inl hp

lemma earlier_translate (w : Slot n → ℕ) (d l : Slot n) (t e b : Exponent n) (h : Earlier w d l e b) :
    Earlier w d l (t+e) (t+b) := by
  simpa only [Earlier,Finsupp.add_apply,cost_add,add_lt_add_iff_left,add_right_inj] using h

lemma section_square (G : SimpleGraph (Fin n)) {u v : Fin n} (hn : u≠v) (hm : ¬G.Adj u v) (hs : Simplicial G u)
    (T : Finset (Slot n)) (bad : ¬faceOf (sectionFaces G u v) T) :
    LowerRep (moved (K := K) G u v) (square T) (Earlier (wt n) (xi u) (yi u) (square T)) := by
  let e := square (discard u T)
  let a := Finsupp.single (xi u) (square T (xi u))+e
  let s := Finsupp.single (yi u) (square T (yi u))
  have hu : ¬present e.support u := by
    rw [show e=square (discard u T) from rfl,support_square,present_discard]
    exact fun hh => hh.2 rfl
  have hbase := first_reduced (K := K) G hn hm hs e hu (square T (xi u)) (by
    simp only [e,support_square]
    exact base_bad G u v T bad)
  have himage : LowerRep ((moved (K := K) G u v).map (drop (yi u)).toRingHom) a (dEarlier u a) := by
    rw [drop_first G hn]; exact hbase
  have h := lower_lift _ _ (moved_total G u v) a _ himage
  have ha : a (yi u)=0 := by simp only [a,e,Finsupp.add_apply,Finsupp.single_apply,
    if_neg (x_ne_y u u),square_without u T _ (owner_y u),add_zero]
  rw [← square_split u T]
  apply lower_translate _ s a _ _ h
  intro b hb
  apply earlier_translate
  by_cases hy : b (yi u)=0
  · refine Or.inr ⟨ha.trans hy.symm,?_⟩
    have hd := hb.resolve_left (by rw [hy]; exact Nat.lt_irrefl _)
    exact hd.imp_right (fun hh => ⟨hh.1,by simpa only [cost_score] using hh.2⟩)
  · exact Or.inl (ha ▸ Nat.pos_of_ne_zero hy)

theorem section_initial [Infinite K] (G : SimpleGraph (Fin n)) {u v : Fin n}
    (hn : u≠v) (hm : ¬G.Adj u v) (hs : Simplicial G u) :
    WeightedInitial (moved (K := K) G u v) (sectionFaces G u v) (blockWeight (wt n) (xi u) (yi u)) := by
  apply weighted_of_straightening
  refine ⟨section_independent_of_regular G hn hm hs (moved_regular G hn hs),?_,moved_total G u v⟩
  apply lower_from_square
  intro T hT
  obtain ⟨p,hp,hb⟩ := section_square (K := K) G hn hm hs T hT
  exact ⟨p,hp,fun b h => ⟨(hb b h).1.trans (len_square T),(hb b h).2⟩⟩

end LaClairMoves

namespace LaClairMoves

open LaClairGraph LaClairFaces LaClairInitial LaClairPower
open scoped BigOperators Classical
variable {K : Type} [Field K] {n : ℕ}

lemma iso_conn (F : SimpleGraph (Fin n)) (u : Fin n) (hi : ∀ i,¬F.Adj u i)
    (T : Finset (Slot n)) {i j : Fin n} (h : connectedOn F T i j) : (i=u ↔ j=u) := by
  have he := const_of_conn F T (fun a => a=u) (fun a b hab _ _ => propext (iff_of_false
    (fun hh => hi b (hh ▸ hab)) (fun hh => hi a (hh ▸ hab.symm)))) h
  exact Iff.of_eq he

lemma isolated_ordinary (F : SimpleGraph (Fin n)) (u : Fin n) (hi : ∀ i,¬F.Adj u i)
    (s : Slot n) (hs : owner s=u) : Cone (faces F (0 : Fin n → K)) s := by
  intro T ht
  rw [← packed_field,packed_iff] at ht ⊢
  intro i j hx hy hij hc
  have he := iso_conn F u hi _ hc
  have hui : i≠u := fun h => hij.ne (h.trans (he.mp h).symm)
  have huj : j≠u := fun h => hui (he.mpr h)
  have old (k : Fin n) (hk : k≠u) {t : Slot n} (hown : owner t=k) (hh : t∈insert s T) : t∈T :=
    (Finset.mem_insert.mp hh).resolve_left (fun eqn => hk (hown.symm.trans (eqn ▸ hs)))
  apply ht i j (old i hui (owner_x i) hx) (old j huj (owner_y j) hy) hij
  apply conn_within F hc
  intro k hk
  have hu' : k≠u := fun h => hui ((iso_conn F u hi _ hk).mpr h)
  exact hk.2.1.imp (old k hu' (owner_x k)) (old k hu' (owner_y k))

lemma section_off (G : SimpleGraph (Fin n)) (u v : Fin n) (T : Finset (Slot n)) (hu : ¬present T u) :
    only (faces (folded G u v) (0 : Fin n → K)) T=only (sectionFaces G u v) T := by
  apply faces_equal_of_faceOf
  intro W
  rw [only_face,only_face]
  apply and_congr_right
  intro hw
  have hW : ¬present W u := fun hh => hu (present_mono hw hh)
  rw [← packed_field,section_face,sectionAllows,discard_away u W hW]
  exact ⟨fun hp => ⟨hp,fun hh => (hW (Or.inl hh)).elim⟩,And.left⟩

theorem simplicial_bound [Infinite K] : SimplicialBound K n := by
  intro G u v hn hm hs
  have h := (squarefree_regularity (section_initial (K := K) G hn hm hs) (reg G K)).mp
    ((moved_bound G hn _).mp (reg_bound G K))
  rw [graph_reg_eq_number _ (0 : Fin n → K)]
  apply number_le
  intro X k hk
  let T := Xᶜ
  have he (P : Faces (Slot n)) : avoid P X=only P T := by simp only [only,T,compl_compl]
  rw [he]
  by_cases a : present T u
  · rcases a with ha|ha
    · exact cone_exact (only_cone (isolated_ordinary _ u (folded_isolated G hn) _ (owner_x u)) T ha) _
    · exact cone_exact (only_cone (isolated_ordinary _ u (folded_isolated G hn) _ (owner_y u)) T ha) _
  · rw [section_off G u v T a]
    exact h Tᶜ k hk

end LaClairMoves

/- Disjoint unions and the final identification. -/

namespace LaClairProduct

open LaClairPower LaClairKoszul LaClairFaces
open scoped BigOperators Classical
variable {V K : Type*} [Fintype V] [LinearOrder V] [Field K]

noncomputable def derivative (D : Faces V) : Module.End K (Cube V K) := (mask D).comp (diff 1)

lemma derivative_level (D : Faces V) {i : ℤ} {z : Cube V K} (h : z∈levels D K i) :
    derivative D z∈levels D K (i-1) := (cochains D K).degree h

lemma derivative_sq (D : Faces V) (z : Cube V K) : derivative D (derivative D z)=0 := (cochains D K).square z

noncomputable def cut (D : Faces V) (i : ℤ) : Module.End K (Cube V K) where
  toFun z S := if D.allow S ∧ (S.card : ℤ)=i then z S else 0
  map_add' z y := by ext S; by_cases h : D.allow S ∧ (S.card : ℤ)=i <;> simp [h]
  map_smul' a z := by ext S; by_cases h : D.allow S ∧ (S.card : ℤ)=i <;> simp [h]

lemma cut_apply (D : Faces V) (i : ℤ) (z : Cube V K) (S : Finset V) :
    cut D i z S=if D.allow S ∧ (S.card : ℤ)=i then z S else 0 := rfl

lemma cut_mem (D : Faces V) (i : ℤ) (z : Cube V K) : cut D i z∈levels D K i :=
  ⟨fun S h => if_neg (fun hh => h hh.1),fun S h => if_neg (fun hh => h hh.2)⟩

lemma cut_fixed (D : Faces V) {i : ℤ} {z : Cube V K} (h : z∈levels D K i) : cut D i z=z := by
  funext S
  by_cases ha : D.allow S <;> by_cases hc : (S.card : ℤ)=i
  · exact if_pos ⟨ha,hc⟩
  · rw [cut_apply,if_neg (fun hh => hc hh.2),h.2 S hc]
  · rw [cut_apply,if_neg (fun hh => ha hh.1),h.1 S ha]
  · rw [cut_apply,if_neg (fun hh => ha hh.1),h.1 S ha]

lemma cut_other (D : Faces V) {i j : ℤ} {z : Cube V K} (h : Pure i z) (hn : j≠i) : cut D j z=0 := by
  funext S
  rw [cut_apply]
  split
  · next he => exact h S (fun hh => hn (he.2.symm.trans hh))
  · rfl

lemma derivative_cut (D : Faces V) (i : ℤ) (z : Cube V K) :
    derivative D (cut D i z)=cut D (i-1) (derivative D z) := by
  funext S
  by_cases ha : D.allow S
  · change mask D (diff 1 (cut D i z)) S=_
    rw [mask_on _ _ ha,cut_apply]
    by_cases hc : (S.card : ℤ)=i-1
    · rw [if_pos ⟨ha,hc⟩]
      change boundary 1 (cut D i z) S=mask D (diff 1 z) S
      rw [mask_on _ _ ha]
      apply Finset.sum_congr rfl
      intro t ht
      have hh : t∉S := (Finset.mem_filter.mp ht).2
      rw [cut_apply,if_pos ⟨D.up (Finset.subset_insert _ _) ha,by rw [Finset.card_insert_of_notMem hh]; push_cast; omega⟩]
    · rw [if_neg (fun hh => hc hh.2)]
      apply Finset.sum_eq_zero
      intro t ht
      have hh : t∉S := (Finset.mem_filter.mp ht).2
      rw [cut_apply,if_neg (fun he => hc (by rw [Finset.card_insert_of_notMem hh] at he; push_cast at he; omega)),mul_zero]
  · change mask D (diff 1 (cut D i z)) S=_
    rw [mask_off _ _ ha,cut_apply,if_neg (fun hh => ha hh.1)]

lemma inner_inverse {E : Type*} [AddCommGroup E] [Module K E] (f : Module.End K E) :
    ∃ g : Module.End K E,∀ x,f (g (f x))=f x := by
  obtain ⟨h,hh⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g,hg⟩ := h.exists_extend
  refine ⟨g,fun x => ?_⟩
  have he : g (f x)=h (f.rangeRestrict x) := LinearMap.congr_fun hg (f.rangeRestrict x)
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hh (f.rangeRestrict x))

noncomputable def sliceUp (D : Faces V) (t : Module.End K (Cube V K)) : Module.End K (Cube V K) where
  toFun z S := if D.allow S then t (cut D ((S.card : ℤ)-1) z) S else 0
  map_add' z y := by ext S; by_cases h : D.allow S <;> simp [h]
  map_smul' a z := by ext S; by_cases h : D.allow S <;> simp [h]

lemma slice_on (D : Faces V) (t : Module.End K (Cube V K)) {i : ℤ} {z : Cube V K}
    (hz : z∈levels D K i) : sliceUp D t z=cut D (i+1) (t z) := by
  funext S
  change (if D.allow S then t (cut D ((S.card : ℤ)-1) z) S else 0)=_
  rw [cut_apply]
  by_cases ha : D.allow S <;> by_cases hc : (S.card : ℤ)=i+1
  · rw [if_pos ha,if_pos ⟨ha,hc⟩,show (S.card : ℤ)-1=i by omega,cut_fixed D hz]
  · rw [if_pos ha,if_neg (fun hh => hc hh.2),cut_other D hz.2 (by omega),map_zero]; rfl
  · rw [if_neg ha,if_neg (fun hh => ha hh.1)]
  · rw [if_neg ha,if_neg (fun hh => ha hh.1)]

noncomputable def lift (D : Faces V) : Module.End K (Cube V K) :=
  sliceUp D (inner_inverse (derivative (K := K) D)).choose

lemma lift_level (D : Faces V) {i : ℤ} {z : Cube V K} (hz : z∈levels D K i) : lift D z∈levels D K (i+1) := by
  rw [lift,slice_on D _ hz]
  exact cut_mem _ _ _

lemma lift_inverse (D : Faces V) {i : ℤ} {z : Cube V K} (hz : z∈levels D K i) :
    derivative D (lift D (derivative D z))=derivative D z := by
  have hd := derivative_level D hz
  rw [lift,slice_on D _ hd,show i-1+1=i by omega,derivative_cut,
    (inner_inverse (derivative (K := K) D)).choose_spec z,cut_fixed D hd]

noncomputable def homotopy (D : Faces V) : Module.End K (Cube V K) :=
  (lift D).comp (LinearMap.id-(lift D).comp (derivative D))

lemma homotopy_eq (D : Faces V) (z : Cube V K) : homotopy D z=lift D (z-lift D (derivative D z)) := rfl

lemma homotopy_level (D : Faces V) {i : ℤ} {z : Cube V K} (hz : z∈levels D K i) :
    homotopy D z∈levels D K (i+1) := by
  rw [homotopy_eq]
  apply lift_level
  exact (levels D K i).sub_mem hz (by simpa only [sub_add_cancel] using lift_level D (derivative_level D hz))

noncomputable def homology (D : Faces V) : Module.End K (Cube V K) :=
  LinearMap.id-(derivative D).comp (homotopy D)-(homotopy D).comp (derivative D)

lemma homology_eq (D : Faces V) (z : Cube V K) :
    homology D z=z-derivative D (homotopy D z)-homotopy D (derivative D z) := rfl

lemma homology_level (D : Faces V) {i : ℤ} {z : Cube V K} (hz : z∈levels D K i) :
    homology D z∈levels D K i := by
  rw [homology_eq]
  have hd := derivative_level D (homotopy_level D hz)
  have hh := homotopy_level D (derivative_level D hz)
  rw [add_sub_cancel_right] at hd
  rw [sub_add_cancel] at hh
  exact (levels D K i).sub_mem ((levels D K i).sub_mem hz hd) hh

lemma homology_comm (D : Faces V) (z : Cube V K) : derivative D (homology D z)=homology D (derivative D z) := by
  simp only [homology_eq,map_sub,derivative_sq,map_zero,sub_zero]

lemma homology_vanish (D : Faces V) {i : ℤ} (he : (cochains D K).ExactAt i)
    {z : Cube V K} (hz : z∈levels D K i) : homology D z=0 := by
  let q := z-lift D (derivative D z)
  have hq : q∈levels D K i := (levels D K i).sub_mem hz (by
    simpa only [sub_add_cancel] using lift_level D (derivative_level D hz))
  have hd : derivative D q=0 := by simp only [q,map_sub,lift_inverse D hz,sub_self]
  obtain ⟨b,hb,hdb⟩ := he q hq hd
  change derivative D b=q at hdb
  have hinv : derivative D (lift D q)=q := by rw [←hdb,lift_inverse D hb]
  have heq : derivative D (homotopy D z)=q := hinv
  rw [homology_eq,heq,homotopy_eq,derivative_sq,map_zero,sub_zero]
  unfold q
  abel

end LaClairProduct

namespace LaClairProduct

open LaClairPower LaClairFaces
open scoped BigOperators Classical
variable {V W K : Type*} [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W] [Field K]

abbrev Bi (V W K : Type*) := Finset V → Finset W → K
def ten (x : Cube V K) (y : Cube W K) : Bi V W K := fun A B => x A*y B

def bidegree (D : Faces V) (E : Faces W) (i : ℤ) (A : Finset V) (B : Finset W) :=
  D.allow A ∧ E.allow B ∧ (A.card : ℤ)+B.card=i

def biLevel (D : Faces V) (E : Faces W) (K : Type*) [Field K] (i : ℤ) : Submodule K (Bi V W K) where
  carrier := {z | ∀ A B,¬bidegree D E i A B → z A B=0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by intro x y hx hy A B h; simp [hx A B h,hy A B h]
  smul_mem' := by intro a z hz A B h; simp [hz A B h]

noncomputable def left (f : Module.End K (Cube V K)) : Module.End K (Bi V W K) where
  toFun z A B := f (fun S => z S B) A
  map_add' z y := by funext A B; exact congrFun (f.map_add (fun S => z S B) (fun S => y S B)) A
  map_smul' a z := by funext A B; exact congrFun (f.map_smul a (fun S => z S B)) A

noncomputable def right (f : Module.End K (Cube W K)) : Module.End K (Bi V W K) where
  toFun z A := f (z A)
  map_add' z y := funext (fun A => f.map_add (z A) (y A))
  map_smul' a z := funext (fun A => f.map_smul a (z A))

lemma left_ten (f : Module.End K (Cube V K)) (x : Cube V K) (y : Cube W K) : left f (ten x y)=ten (f x) y := by
  funext A B
  have hh : (fun S => ten x y S B)=y B • x := funext (fun S => mul_comm (x S) (y B))
  change f (fun S => ten x y S B) A=f x A*y B
  rw [hh,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

lemma right_ten (f : Module.End K (Cube W K)) (x : Cube V K) (y : Cube W K) : right f (ten x y)=ten x (f y) := by
  funext A
  exact f.map_smul (x A) y

lemma ten_scalar (c : K) (x : Cube V K) (y : Cube W K) : ten (c • x) y=c • ten x y := by
  funext A B
  exact mul_assoc _ _ _

lemma ten_level (D : Faces V) (E : Faces W) {i j : ℤ} {x : Cube V K} {y : Cube W K}
    (hx : x∈levels D K i) (hy : y∈levels E K j) : ten x y∈biLevel D E K (i+j) := by
  intro A B h
  by_contra hn
  have hab : x A≠0 ∧ y B≠0 := mul_ne_zero_iff.mp hn
  apply h
  have ha : (A.card : ℤ)=i := by_contra (fun he => hab.1 (hx.2 A he))
  have hb : (B.card : ℤ)=j := by_contra (fun he => hab.2 (hy.2 B he))
  exact ⟨by_contra (fun he => hab.1 (hx.1 A he)),by_contra (fun he => hab.2 (hy.1 B he)),by rw [ha,hb]⟩

noncomputable def phase (i : ℤ) : K := (-1 : K)^i

lemma phase_sq (i : ℤ) : phase (K := K) i*phase i=1 := by simp [phase,← mul_zpow]
lemma phase_next (i : ℤ) : phase (K := K) (i+1) = -phase i := by simp [phase,zpow_add₀]
lemma phase_prev (i : ℤ) : phase (K := K) (i-1) = -phase i := by
  have h := phase_next (K := K) (i-1)
  rw [sub_add_cancel] at h
  rw [h,neg_neg]

noncomputable def parity : Module.End K (Cube V K) where
  toFun z A := phase (A.card : ℤ)*z A
  map_add' z y := by funext A; exact mul_add _ _ _
  map_smul' a z := by funext A; exact mul_left_comm _ _ _

lemma parity_on {i : ℤ} {x : Cube V K} (h : Pure i x) : parity x=phase (K := K) i • x := by
  funext A
  change phase (A.card : ℤ)*x A=phase i*x A
  by_cases he : (A.card : ℤ)=i
  · rw [he]
  · rw [h A he,mul_zero,mul_zero]

noncomputable def totalD (D : Faces V) (E : Faces W) : Module.End K (Bi V W K) :=
  left (derivative D)+(left parity).comp (right (derivative E))

noncomputable def totalH (D : Faces V) (E : Faces W) : Module.End K (Bi V W K) :=
  left (homotopy D)+(left parity).comp ((left (homology D)).comp (right (homotopy E)))

lemma totalD_ten (D : Faces V) (E : Faces W) {i : ℤ} {x : Cube V K} (hx : x∈levels D K i)
    (y : Cube W K) : totalD D E (ten x y)=ten (derivative D x) y+phase (K := K) i • ten x (derivative E y) := by
  simp only [totalD,LinearMap.add_apply,LinearMap.comp_apply,left_ten,right_ten,parity_on hx.2,ten_scalar]

lemma totalH_ten (D : Faces V) (E : Faces W) {i : ℤ} {x : Cube V K} (hx : x∈levels D K i)
    (y : Cube W K) : totalH D E (ten x y)=ten (homotopy D x) y+phase (K := K) i • ten (homology D x) (homotopy E y) := by
  simp only [totalH,LinearMap.add_apply,LinearMap.comp_apply,left_ten,right_ten,
    parity_on (homology_level D hx).2,ten_scalar]

lemma tensor_identity (D : Faces V) (E : Faces W) {i : ℤ} {x : Cube V K} (hx : x∈levels D K i)
    (y : Cube W K) : totalD D E (totalH D E (ten x y))+totalH D E (totalD D E (ten x y))+
      ten (homology D x) (homology E y)=ten x y := by
  have dh := congrArg (totalD D E) (totalH_ten D E hx y)
  rw [map_add,map_smul,totalD_ten D E (homotopy_level D hx),totalD_ten D E (homology_level D hx),
    smul_add,smul_smul,phase_sq,one_smul,phase_next,homology_comm] at dh
  have hd := congrArg (totalH D E) (totalD_ten D E hx y)
  rw [map_add,map_smul,totalH_ten D E (derivative_level D hx),totalH_ten D E hx,
    smul_add,smul_smul,phase_sq,one_smul,phase_prev] at hd
  rw [dh,hd]
  funext A B
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,ten,homology_eq,Pi.sub_apply]
  ring

noncomputable def point (S : Finset V) : Cube V K := Pi.single S 1

lemma point_level (D : Faces V) (S : Finset V) (h : D.allow S) : point (K := K) S∈levels D K S.card := by
  constructor
  · intro A hn
    have hne : A≠S := fun he => hn (he ▸ h)
    exact Pi.single_eq_of_ne hne _
  · intro A hn
    have hne : A≠S := fun he => hn (he ▸ rfl)
    exact Pi.single_eq_of_ne hne _

lemma expand_bi (z : Bi V W K) : z=∑ A,∑ B,z A B • ten (point A) (point B) := by
  funext A B
  simp [ten,point,Pi.single_apply,Finset.sum_apply,ite_mul,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq]

lemma bi_spanning (D : Faces V) (E : Faces W) (k : ℤ) (U : Submodule K (Bi V W K))
    (hu : ∀ A B,bidegree D E k A B → ten (point A) (point B)∈U) : biLevel D E K k ≤ U := by
  intro z hz
  rw [expand_bi z]
  apply U.sum_mem
  intro A _
  apply U.sum_mem
  intro B _
  by_cases h : bidegree D E k A B
  · exact U.smul_mem _ (hu A B h)
  · rw [hz A B h,zero_smul]; exact U.zero_mem

def BiExact (D : Faces V) (E : Faces W) (K : Type*) [Field K] (k : ℤ) :=
  ∀ z∈biLevel D E K k,totalD D E z=0 → ∃ b∈biLevel D E K (k+1),totalD D E b=z

theorem product_exact (D : Faces V) (E : Faces W) (k : ℤ)
    (h : ∀ a b : ℕ,(a : ℤ)+b=k → (cochains D K).ExactAt a ∨ (cochains E K).ExactAt b) :
    BiExact D E K k := by
  let d := totalD (K := K) D E
  let s := totalH (K := K) D E
  have hfill : biLevel D E K k ≤ (biLevel D E K (k+1)).comap s := by
    apply bi_spanning
    rintro A B ⟨ha,hb,hd⟩
    change totalH (K := K) D E (ten (point A) (point B))∈biLevel D E K (k+1)
    have hx := point_level (K := K) D A ha
    have hy := point_level (K := K) E B hb
    rw [totalH_ten D E hx]
    apply Submodule.add_mem
    · have hh := ten_level D E (homotopy_level D hx) hy
      convert hh using 2 <;> omega
    · apply Submodule.smul_mem
      have hh := ten_level D E (homology_level D hx) (homotopy_level E hy)
      convert hh using 2 <;> omega
  have hid : biLevel D E K k ≤ LinearMap.ker (d.comp s+s.comp d-LinearMap.id) := by
    apply bi_spanning
    rintro A B ⟨ha,hb,hd⟩
    have hx := point_level (K := K) D A ha
    have hy := point_level (K := K) E B hb
    have heq := tensor_identity D E hx (point B)
    have hzero : ten (homology D (point A : Cube V K)) (homology E (point B : Cube W K))=0 := by
      rcases h A.card B.card hd with hA|hB
      · rw [homology_vanish D hA hx]; funext a b; exact zero_mul _
      · rw [homology_vanish E hB hy]; funext a b; exact mul_zero _
    change d (s (ten (point A) (point B)))+s (d (ten (point A) (point B)))-ten (point A) (point B)=0
    exact sub_eq_zero.mpr (by simpa only [hzero,add_zero] using heq)
  intro z hz hdz
  refine ⟨s z,hfill hz,?_⟩
  have heq : d (s z)+s (d z)-z=0 := hid hz
  change d z=0 at hdz
  simpa only [hdz,map_zero,add_zero,sub_eq_zero] using heq

end LaClairProduct

namespace LaClairProduct

open LaClairPower LaClairFaces LaClairKoszul
open scoped BigOperators Classical
variable {V W U K : Type*} [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W]
  [Fintype U] [LinearOrder U] [Field K]

structure SplitIndex (V W U : Type*) [LinearOrder V] [LinearOrder W] [LinearOrder U] where
  l : V ↪o U
  r : W ↪o U
  disj : ∀ i j,l i≠r j
  covers : ∀ u,(∃ i,l i=u) ∨ (∃ j,r j=u)

noncomputable def ls (I : SplitIndex V W U) (S : Finset U) := Finset.univ.filter (fun i => I.l i∈S)
noncomputable def rs (I : SplitIndex V W U) (S : Finset U) := Finset.univ.filter (fun j => I.r j∈S)
noncomputable def mix (I : SplitIndex V W U) (A : Finset V) (B : Finset W) :=
  A.map I.l.toEmbedding ∪ B.map I.r.toEmbedding

@[simp] lemma mem_ls (I : SplitIndex V W U) (S : Finset U) (i : V) : i∈ls I S ↔ I.l i∈S := by simp [ls]
@[simp] lemma mem_rs (I : SplitIndex V W U) (S : Finset U) (j : W) : j∈rs I S ↔ I.r j∈S := by simp [rs]

lemma side_disjoint (I : SplitIndex V W U) (A : Finset V) (B : Finset W) :
    Disjoint (A.map I.l.toEmbedding) (B.map I.r.toEmbedding) := by
  apply Finset.disjoint_left.mpr
  intro u ha hb
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hb
  exact I.disj i j hj.symm

@[simp] lemma mix_l (I : SplitIndex V W U) (A : Finset V) (B : Finset W) (i : V) :
    I.l i∈mix I A B ↔ i∈A := by
  rw [mix,Finset.mem_union]
  refine ⟨fun h => h.elim ?_ ?_,fun hi => Or.inl (Finset.mem_map.mpr ⟨i,hi,rfl⟩)⟩
  · intro hh; obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hh; exact I.l.injective he ▸ ha
  · intro hh; obtain ⟨b,_,he⟩ := Finset.mem_map.mp hh; exact (I.disj i b he.symm).elim

@[simp] lemma mix_r (I : SplitIndex V W U) (A : Finset V) (B : Finset W) (j : W) :
    I.r j∈mix I A B ↔ j∈B := by
  rw [mix,Finset.mem_union]
  refine ⟨fun h => h.elim ?_ ?_,fun hj => Or.inr (Finset.mem_map.mpr ⟨j,hj,rfl⟩)⟩
  · intro hh; obtain ⟨a,_,he⟩ := Finset.mem_map.mp hh; exact (I.disj a j he).elim
  · intro hh; obtain ⟨b,hb,he⟩ := Finset.mem_map.mp hh; exact I.r.injective he ▸ hb

@[simp] lemma ls_mix (I : SplitIndex V W U) (A : Finset V) (B : Finset W) : ls I (mix I A B)=A := by ext i; simp
@[simp] lemma rs_mix (I : SplitIndex V W U) (A : Finset V) (B : Finset W) : rs I (mix I A B)=B := by ext i; simp

lemma mix_sides (I : SplitIndex V W U) (S : Finset U) : mix I (ls I S) (rs I S)=S := by
  ext u
  obtain ⟨i,rfl⟩|⟨j,rfl⟩ := I.covers u <;> simp

lemma mix_univ (I : SplitIndex V W U) : mix I Finset.univ Finset.univ=Finset.univ := by
  ext u
  obtain ⟨i,rfl⟩|⟨j,rfl⟩ := I.covers u <;> simp

lemma mix_card (I : SplitIndex V W U) (A : Finset V) (B : Finset W) : (mix I A B).card=A.card+B.card := by
  rw [mix,Finset.card_union_of_disjoint (side_disjoint I A B),Finset.card_map,Finset.card_map]

lemma split_card (I : SplitIndex V W U) : Fintype.card U=Fintype.card V+Fintype.card W := by
  simpa only [mix_univ,Finset.card_univ] using mix_card I Finset.univ Finset.univ

lemma split_sum {R : Type*} [AddCommMonoid R] (I : SplitIndex V W U) (f : U → R) :
    ∑ u,f u=(∑ i,f (I.l i))+∑ j,f (I.r j) := by
  conv_lhs => rw [← mix_univ I,mix,Finset.sum_union (side_disjoint I _ _),Finset.sum_map,Finset.sum_map]
  rfl

lemma mix_ins_l (I : SplitIndex V W U) (A : Finset V) (B : Finset W) (i : V) :
    mix I (insert i A) B=insert (I.l i) (mix I A B) := by rw [mix,Finset.map_insert,Finset.insert_union]; rfl

lemma mix_ins_r (I : SplitIndex V W U) (A : Finset V) (B : Finset W) (j : W) :
    mix I A (insert j B)=insert (I.r j) (mix I A B) := by rw [mix,Finset.map_insert,Finset.union_insert]; rfl

lemma subset_sides (I : SplitIndex V W U) (S T : Finset U) :
    S⊆T ↔ ls I S⊆ls I T ∧ rs I S⊆rs I T := by
  refine ⟨fun h => ⟨fun i hi => (mem_ls _ _ _).mpr (h ((mem_ls _ _ _).mp hi)),
    fun j hj => (mem_rs _ _ _).mpr (h ((mem_rs _ _ _).mp hj))⟩,?_⟩
  rintro ⟨hl,hr⟩ u hu
  obtain ⟨i,rfl⟩|⟨j,rfl⟩ := I.covers u
  · exact (mem_ls _ _ _).mp (hl ((mem_ls _ _ _).mpr hu))
  · exact (mem_rs _ _ _).mp (hr ((mem_rs _ _ _).mpr hu))

noncomputable def joined (I : SplitIndex V W U) (D : Faces V) (E : Faces W) : Faces U where
  allow S := D.allow (ls I S) ∧ E.allow (rs I S)
  up := fun h hh => ⟨D.up ((subset_sides I _ _).mp h).1 hh.1,E.up ((subset_sides I _ _).mp h).2 hh.2⟩

lemma join_mix (I : SplitIndex V W U) (D : Faces V) (E : Faces W) (A : Finset V) (B : Finset W) :
    (joined I D E).allow (mix I A B) ↔ D.allow A ∧ E.allow B := by simp only [joined,ls_mix,rs_mix]

lemma join_avoid (I : SplitIndex V W U) (D : Faces V) (E : Faces W) (X : Finset U) :
    avoid (joined I D E) X=joined I (avoid D (ls I X)) (avoid E (rs I X)) := by
  apply faces_ext
  intro S
  change X⊆S ∧ (D.allow (ls I S) ∧ E.allow (rs I S)) ↔
    (ls I X⊆ls I S ∧ D.allow (ls I S)) ∧ (rs I X⊆rs I S ∧ E.allow (rs I S))
  rw [subset_sides I X S]
  tauto

lemma sign_emb {T : Type*} [Fintype T] [LinearOrder T] (f : T ↪o U) (A : Finset T) (i : T) :
    sign (R := K) (A.map f.toEmbedding) (f i)=sign A i := by
  simp only [sign,Finset.filter_map,Finset.card_map]
  congr 2
  apply Finset.filter_congr
  intro j _
  exact f.lt_iff_lt

noncomputable def shuffle (I : SplitIndex V W U) (A : Finset V) (B : Finset W) : K :=
  ∏ i∈A,sign (B.map I.r.toEmbedding) (I.l i)

lemma shuffle_sq (I : SplitIndex V W U) (A : Finset V) (B : Finset W) : shuffle (K := K) I A B*shuffle I A B=1 := by
  simp only [shuffle,← Finset.prod_mul_distrib,sign_square,Finset.prod_const_one]

lemma shuffle_l (I : SplitIndex V W U) (A : Finset V) (B : Finset W) (i : V) (hi : i∉A) :
    shuffle (K := K) I (insert i A) B=sign (B.map I.r.toEmbedding) (I.l i)*shuffle I A B := Finset.prod_insert hi

lemma shuffle_r (I : SplitIndex V W U) (A : Finset V) (B : Finset W) (j : W) (hj : j∉B) :
    shuffle (K := K) I A (insert j B)=phase (A.card : ℤ)*sign (A.map I.l.toEmbedding) (I.r j)*shuffle I A B := by
  induction A using Finset.induction_on with
  | empty => simp [shuffle,phase,sign]
  | insert i A hi ih =>
    have hn : I.r j∉B.map I.r.toEmbedding := fun h => hj (by simpa using h)
    have hm : I.l i∉A.map I.l.toEmbedding := fun h => hi (by simpa using h)
    rw [shuffle_l _ _ _ _ hi,shuffle_l _ _ _ _ hi,ih,Finset.map_insert,Finset.map_insert,
      show I.r.toEmbedding j=I.r j from rfl,show I.l.toEmbedding i=I.l i from rfl,
      sign_insert _ hn,sign_insert _ hm,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,phase_next]
    rcases lt_or_gt_of_ne (I.disj i j) with h|h
    · rw [if_pos h,if_neg (not_lt.mpr h.le)]; ring
    · rw [if_pos h,if_neg (not_lt.mpr h.le)]; ring

lemma joined_sign (I : SplitIndex V W U) (A : Finset V) (B : Finset W) (u : U) :
    sign (R := K) (mix I A B) u=sign (A.map I.l.toEmbedding) u*sign (B.map I.r.toEmbedding) u := by
  rw [mix,sign,Finset.filter_union,Finset.card_union_of_disjoint ((side_disjoint I A B).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)),pow_add]
  rfl

lemma boundary_sign_l (I : SplitIndex V W U) (A : Finset V) (B : Finset W) (i : V) (hi : i∉A) :
    shuffle (K := K) I A B*sign (mix I A B) (I.l i)=sign A i*shuffle I (insert i A) B := by
  rw [joined_sign,sign_emb,shuffle_l I A B i hi]; ring

lemma boundary_sign_r (I : SplitIndex V W U) (A : Finset V) (B : Finset W) (j : W) (hj : j∉B) :
    shuffle (K := K) I A B*sign (mix I A B) (I.r j)=phase (A.card : ℤ)*(sign B j*shuffle I A (insert j B)) := by
  rw [joined_sign,sign_emb,shuffle_r I A B j hj]
  linear_combination -(sign (A.map I.l.toEmbedding) (I.r j)*sign B j*shuffle I A B)*phase_sq (K := K) (A.card : ℤ)

end LaClairProduct

namespace LaClairProduct

open LaClairPower LaClairFaces LaClairKoszul
open scoped BigOperators Classical
variable {V W U K : Type*} [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W]
  [Fintype U] [LinearOrder U] [Field K]

noncomputable def unpack (I : SplitIndex V W U) (z : Cube U K) : Bi V W K :=
  fun A B => shuffle I A B*z (mix I A B)

noncomputable def pack (I : SplitIndex V W U) (z : Bi V W K) : Cube U K :=
  fun S => shuffle I (ls I S) (rs I S)*z (ls I S) (rs I S)

lemma pack_unpack (I : SplitIndex V W U) (z : Cube U K) : pack I (unpack I z)=z := by
  funext S
  simp only [pack,unpack,mix_sides,← mul_assoc,shuffle_sq,one_mul]

lemma unpack_pack (I : SplitIndex V W U) (z : Bi V W K) : unpack I (pack I z)=z := by
  funext A B
  simp only [pack,unpack,ls_mix,rs_mix,← mul_assoc,shuffle_sq,one_mul]

lemma unpack_zero (I : SplitIndex V W U) : unpack I (0 : Cube U K)=0 := by funext A B; exact mul_zero _

lemma unpack_inj (I : SplitIndex V W U) : Function.Injective (unpack (K := K) I) :=
  (show Function.LeftInverse (pack I) (unpack (K := K) I) from pack_unpack I).injective

lemma level_off (D : Faces V) (k : ℤ) (z : Cube V K) :
    z∈levels D K k ↔ ∀ A,¬(D.allow A ∧ (A.card : ℤ)=k) → z A=0 := by
  constructor
  · intro h A ha
    by_cases hd : D.allow A
    · exact h.2 A (fun hh => ha ⟨hd,hh⟩)
    · exact h.1 A hd
  · intro h
    exact ⟨fun A hh => h A (fun ha => hh ha.1),fun A hh => h A (fun ha => hh ha.2)⟩

lemma unpack_level (I : SplitIndex V W U) (D : Faces V) (E : Faces W) {k : ℤ} {z : Cube U K}
    (hz : z∈levels (joined I D E) K k) : unpack I z∈biLevel D E K k := by
  intro A B hn
  have h : z (mix I A B)=0 := (level_off _ _ _).mp hz _ (fun ⟨ha,hc⟩ => hn
    ⟨((join_mix _ _ _ _ _).mp ha).1,((join_mix _ _ _ _ _).mp ha).2,by simpa only [mix_card,Nat.cast_add] using hc⟩)
  simp only [unpack,h,mul_zero]

lemma pack_level (I : SplitIndex V W U) (D : Faces V) (E : Faces W) {k : ℤ} {z : Bi V W K}
    (hz : z∈biLevel D E K k) : pack I z∈levels (joined I D E) K k := by
  apply (level_off _ _ _).mpr
  intro S hn
  have hc := mix_card I (ls I S) (rs I S)
  rw [mix_sides] at hc
  have h : z (ls I S) (rs I S)=0 := hz _ _ (fun ⟨ha,hb,hd⟩ => hn ⟨⟨ha,hb⟩,by rw [hc,Nat.cast_add,hd]⟩)
  simp only [pack,h,mul_zero]

lemma raw_mix (I : SplitIndex V W U) (z : Cube U K) (A : Finset V) (B : Finset W) :
    shuffle I A B*boundary 1 z (mix I A B)=boundary 1 (fun a => unpack I z a B) A+
      phase (A.card : ℤ)*boundary 1 (unpack I z A) B := by
  simp only [boundary_univ,Pi.one_apply,mul_one]
  rw [split_sum I,mul_add]
  simp only [Finset.mul_sum]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : i∈A
    · simp only [mix_l,h,ite_true,mul_zero]
    · simp only [mix_l,h,ite_false,unpack,mix_ins_l]
      linear_combination z (insert (I.l i) (mix I A B))*boundary_sign_l (K := K) I A B i h
  · apply Finset.sum_congr rfl
    intro j _
    by_cases h : j∈B
    · simp only [mix_r,h,ite_true,mul_zero]
    · simp only [mix_r,h,ite_false,unpack,mix_ins_r]
      linear_combination z (insert (I.r j) (mix I A B))*boundary_sign_r (K := K) I A B j h

lemma derivative_on (D : Faces V) (z : Cube V K) {A : Finset V} (h : D.allow A) :
    derivative D z A=boundary 1 z A := mask_on _ _ h

lemma derivative_off (D : Faces V) (z : Cube V K) {A : Finset V} (h : ¬D.allow A) :
    derivative D z A=0 := mask_off _ _ h

lemma total_apply (D : Faces V) (E : Faces W) (z : Bi V W K) (A : Finset V) (B : Finset W) :
    totalD D E z A B=derivative D (fun a => z a B) A+phase (A.card : ℤ)*derivative E (z A) B := rfl

lemma unpack_derivative (I : SplitIndex V W U) (D : Faces V) (E : Faces W) (z : Cube U K)
    (hz : Supported (joined I D E) z) :
    unpack I (derivative (joined I D E) z)=totalD D E (unpack I z) := by
  funext A B
  rw [total_apply]
  change shuffle I A B*derivative _ z (mix I A B)=_
  have hoff (a : Finset V) (b : Finset W) (h : ¬(D.allow a ∧ E.allow b)) : unpack I z a b=0 := by
    rw [unpack,hz _ (fun hh => h ((join_mix _ _ _ _ _).mp hh)),mul_zero]
  by_cases ha : D.allow A
  · by_cases hb : E.allow B
    · rw [derivative_on _ _ ((join_mix _ _ _ _ _).mpr ⟨ha,hb⟩),derivative_on _ _ ha,derivative_on _ _ hb]
      exact raw_mix I z A B
    · have he : (fun a => unpack I z a B)=0 := funext (fun a => hoff a B (fun hh => hb hh.2))
      rw [derivative_off _ _ (fun hh => hb ((join_mix _ _ _ _ _).mp hh).2),derivative_off _ _ hb,he,map_zero]
      simp
  · have he : unpack I z A=0 := funext (fun b => hoff A b (fun hh => ha hh.1))
    rw [derivative_off _ _ (fun hh => ha ((join_mix _ _ _ _ _).mp hh).1),derivative_off _ _ ha,he,map_zero]
    simp

lemma exact_join_iff (I : SplitIndex V W U) (D : Faces V) (E : Faces W) (k : ℤ) :
    (cochains (joined I D E) K).ExactAt k ↔ BiExact D E K k := by
  constructor
  · intro h z hz hd
    have hlevel := pack_level I D E hz
    have hdz : derivative (joined I D E) (pack I z)=0 := unpack_inj I (by
      rw [unpack_derivative I D E _ hlevel.1,unpack_pack,hd,unpack_zero])
    obtain ⟨b,hb,he⟩ := h _ hlevel hdz
    change derivative _ b=pack I z at he
    exact ⟨unpack I b,unpack_level I D E hb,by rw [← unpack_derivative I D E b hb.1,he,unpack_pack]⟩
  · intro h z hz hd
    change derivative (joined I D E) z=0 at hd
    have hdz : totalD D E (unpack I z)=0 := by rw [← unpack_derivative I D E z hz.1,hd,unpack_zero]
    obtain ⟨b,hb,he⟩ := h _ (unpack_level I D E hz) hdz
    refine ⟨pack I b,pack_level I D E hb,unpack_inj I ?_⟩
    change unpack I (derivative _ (pack I b))=unpack I z
    rw [unpack_derivative I D E _ (pack_level I D E hb).1,unpack_pack,he]

theorem leray_join (I : SplitIndex V W U) (D : Faces V) (E : Faces W) (r s : ℤ)
    (hd : Leray D K r) (he : Leray E K s) : Leray (joined I D E) K (r+s) := by
  intro X k hk
  rw [join_avoid,exact_join_iff]
  apply product_exact
  intro a b hab
  have hc : (Fintype.card U : ℤ)=Fintype.card V+Fintype.card W := by exact_mod_cast split_card I
  by_cases hal : r≤(Fintype.card V : ℤ)-a-1
  · left
    convert hd (ls I X) ((Fintype.card V : ℤ)-a-1) hal using 1 <;> omega
  · right
    convert he (rs I X) ((Fintype.card W : ℤ)-b-1) (by omega) using 1 <;> omega

end LaClairProduct

namespace LaClairProduct

open LaClairPower LaClairFaces LaClairKoszul
open scoped BigOperators Classical
variable {V W U K : Type*} [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W]
  [Fintype U] [LinearOrder U] [Field K]

lemma full_derivative (E : Faces W) (y : Cube W K) : derivative (avoid E Finset.univ) y=0 := by
  funext B
  by_cases hb : (avoid E Finset.univ).allow B
  · have he : B=Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) hb.1
    rw [derivative_on _ _ hb,he]
    simp [boundary]
  · exact derivative_off _ _ hb

lemma left_of_top (D : Faces V) (E : Faces W) (hE : E.allow Finset.univ) (k : ℤ)
    (h : BiExact D (avoid E Finset.univ) K (k+Fintype.card W)) : (cochains D K).ExactAt k := by
  let B : Finset W := Finset.univ
  have hb : (avoid E Finset.univ).allow B := ⟨Finset.Subset.refl _,hE⟩
  have hpoint := point_level (K := K) (avoid E Finset.univ) B hb
  intro z hz hd
  change derivative D z=0 at hd
  let y := ten z (point (K := K) B)
  have hy : y∈biLevel D (avoid E Finset.univ) K (k+Fintype.card W) := by
    simpa only [B,Finset.card_univ] using ten_level D _ hz hpoint
  have hdy : totalD D (avoid E Finset.univ) y=0 := by
    rw [show y=ten z (point B) from rfl,totalD_ten D _ hz,hd,full_derivative]
    funext a b
    simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,ten,zero_mul,mul_zero,smul_zero,add_zero]
  obtain ⟨t,ht,he⟩ := h y hy hdy
  let x := fun A => t A B
  have hx : x∈levels D K (k+1) := by
    apply (level_off _ _ _).mpr
    intro A hn
    exact ht A B (fun ⟨ha,_,hg⟩ => hn ⟨ha,by simp only [B,Finset.card_univ] at hg; omega⟩)
  refine ⟨x,hx,?_⟩
  funext A
  change derivative D x A=z A
  have hh := congrFun (congrFun he A) B
  simpa only [total_apply,full_derivative,Pi.zero_apply,mul_zero,add_zero,y,ten,point,Pi.single_eq_same,mul_one] using hh

theorem leray_summand (I : SplitIndex V W U) (D : Faces V) (E : Faces W) (hE : E.allow Finset.univ)
    (r : ℤ) (h : Leray (joined I D E) K r) : Leray D K r := by
  intro X k hk
  have hh := h (mix I X Finset.univ) k hk
  rw [join_avoid,ls_mix,rs_mix,exact_join_iff] at hh
  apply left_of_top _ E hE _
  have he : (Fintype.card U : ℤ)=Fintype.card V+Fintype.card W := by exact_mod_cast split_card I
  convert hh using 1 <;> omega

end LaClairProduct

namespace LaClairUnion

open LaClairGraph LaClairMoves LaClairProduct LaClairFaces
open scoped BigOperators Classical
variable {K : Type} [Field K] {A : Type*} {m n : ℕ}

def slots (f : Fin n → Fin m) : Slot n → Slot m := Fin.addCases (fun i => xi (f i)) (fun i => yi (f i))

@[simp] lemma slots_x (f : Fin n → Fin m) (i : Fin n) : slots f (xi i)=xi (f i) := by
  simp only [slots,xi,Fin.addCases_left]

@[simp] lemma slots_y (f : Fin n → Fin m) (i : Fin n) : slots f (yi i)=yi (f i) := by
  simp only [slots,yi,Fin.addCases_right]

lemma halves (j : Slot n) : (∃ i,j=xi i) ∨ (∃ i,j=yi i) :=
  (owner_cases j).imp (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)

lemma xy_lt (i j : Fin n) : xi i<yi j := by change i.val<n+j.val; have h := i.isLt; omega

lemma slots_order (f : Fin n ↪o Fin m) : StrictMono (slots f) := by
  intro a b
  obtain ⟨i,rfl⟩|⟨i,rfl⟩ := halves a <;> obtain ⟨j,rfl⟩|⟨j,rfl⟩ := halves b
  · intro h; rw [slots_x,slots_x]; exact f.strictMono (show i<j from h)
  · intro _; rw [slots_x,slots_y]; exact xy_lt _ _
  · intro h; exact (not_lt_of_gt (xy_lt j i) h).elim
  · intro h; rw [slots_y,slots_y]
    exact (Fin.natAdd_lt_natAdd_iff _).mpr (f.strictMono ((Fin.natAdd_lt_natAdd_iff _).mp h))

@[simp] lemma owner_slots (f : Fin n → Fin m) (s : Slot n) : owner (slots f s)=f (owner s) := by
  obtain ⟨i,rfl⟩|⟨i,rfl⟩ := halves s <;> simp only [slots_x,slots_y,owner_x,owner_y]

def splitSlots (n : ℕ) : SplitIndex (Slot n) (Slot n) (Slot (n+n)) where
  l := OrderEmbedding.ofStrictMono (slots xi) (slots_order (Fin.castAddOrderEmb n))
  r := OrderEmbedding.ofStrictMono (slots yi) (slots_order (Fin.natAddOrderEmb n))
  disj := by
    intro i j he
    change slots xi i=slots yi j at he
    have h := congrArg owner he
    rw [owner_slots,owner_slots] at h
    exact x_ne_y _ _ h
  covers := by
    intro a
    obtain ⟨k,rfl⟩|⟨k,rfl⟩ := halves a <;> obtain ⟨i,rfl⟩|⟨i,rfl⟩ := halves k
    · exact Or.inl ⟨xi i,slots_x _ _⟩
    · exact Or.inr ⟨xi i,slots_x _ _⟩
    · exact Or.inl ⟨yi i,slots_y _ _⟩
    · exact Or.inr ⟨yi i,slots_y _ _⟩

@[simp] lemma l_slots (s : Slot n) : (splitSlots n).l s=slots xi s := rfl
@[simp] lemma r_slots (s : Slot n) : (splitSlots n).r s=slots yi s := rfl

def pushGraph {V W : Type*} (f : V → W) (G : SimpleGraph V) : SimpleGraph W where
  Adj i j := i≠j ∧ ∃ a b,G.Adj a b ∧ f a=i ∧ f b=j
  symm := ⟨fun _ _ ⟨h,a,b,hab,ha,hb⟩ => ⟨h.symm,b,a,hab.symm,hb,ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def sumGraph (G H : SimpleGraph (Fin n)) : SimpleGraph (Fin (n+n)) :=
  pushGraph xi G ⊔ pushGraph yi H

lemma xinj (n : ℕ) : Function.Injective (@xi n) := fun i j h => by simpa only [owner_x] using congrArg owner h
lemma yinj (n : ℕ) : Function.Injective (@yi n) := fun i j h => by simpa only [owner_y] using congrArg owner h

lemma sum_marks (G H : SimpleGraph (Fin n)) (α : Fin (n+n) → A) (M T : Fin (n+n) → Prop) :
    Marks (sumGraph G H) α M T ↔ Marks G (α ∘ xi) (M ∘ xi) (T ∘ xi) ∧ Marks H (α ∘ yi) (M ∘ yi) (T ∘ yi) := by
  constructor
  · rintro ⟨f,hf,he⟩
    exact ⟨⟨f ∘ xi,fun i hi => hf _ hi,fun a b hab => he _ _
      (Or.inl ⟨fun h => hab.ne (xinj n h),a,b,hab,rfl,rfl⟩)⟩,
      ⟨f ∘ yi,fun i hi => hf _ hi,fun a b hab => he _ _ (Or.inr ⟨fun h => hab.ne (yinj n h),a,b,hab,rfl,rfl⟩)⟩⟩
  · rintro ⟨⟨f,hf,he⟩,g,hg,hg'⟩
    refine ⟨Fin.addCases f g,?_,?_⟩
    · intro j hj
      obtain ⟨i,rfl⟩|⟨i,rfl⟩ := halves j
      · simpa only [Function.comp_apply,xi,Fin.addCases_left] using hf i hj
      · simpa only [Function.comp_apply,yi,Fin.addCases_right] using hg i hj
    · rintro i j (⟨_,a,b,hab,rfl,rfl⟩|⟨_,a,b,hab,rfl,rfl⟩) ha hb
      · simpa only [xi,Fin.addCases_left] using he a b hab ha hb
      · simpa only [yi,Fin.addCases_right] using hg' a b hab ha hb

lemma joined_rooted (G H : SimpleGraph (Fin n)) (α : Fin (n+n) → A) :
    rooted (sumGraph G H) α=joined (splitSlots n) (rooted G (α ∘ xi)) (rooted H (α ∘ yi)) := by
  apply faces_ext
  intro S
  have hl : present (ls (splitSlots n) S)ᶜ = fun i => present Sᶜ (xi i) := by
    funext i
    simp only [present,Finset.mem_compl,mem_ls,l_slots,slots_x,slots_y]
  have hr : present (rs (splitSlots n) S)ᶜ = fun i => present Sᶜ (yi i) := by
    funext i
    simp only [present,Finset.mem_compl,mem_rs,r_slots,slots_x,slots_y]
  change Marks (sumGraph G H) α (fun i => xi i∈Sᶜ) (present Sᶜ) ↔ _
  rw [sum_marks]
  simp only [joined,rooted,Function.comp_def,hl,hr,Finset.mem_compl,mem_ls,mem_rs,l_slots,r_slots,slots_x]

lemma empty_face (G : SimpleGraph (Fin n)) (α : Fin n → A) : (rooted G α).allow Finset.univ := by
  refine ⟨fun _ => none,fun i hi => ?_,fun _ _ _ _ _ => rfl⟩
  simpa only [Finset.compl_univ,Finset.notMem_empty] using hi

theorem sum_le [Infinite K] (G H : SimpleGraph (Fin n)) : reg (sumGraph G H) K≤reg G K+reg H K := by
  let α := distinct K (n+n)
  have hi := distinct_inj K (n+n)
  rw [graph_reg_eq_number _ α,injective_faces _ _ hi,joined_rooted]
  apply number_le
  simpa only [Nat.cast_add] using leray_join (splitSlots n) _ _ (reg G K) (reg H K)
    (rooted_reg G (α ∘ xi) (hi.comp (xinj n))) (rooted_reg H (α ∘ yi) (hi.comp (yinj n)))

theorem left_le [Infinite K] (G H : SimpleGraph (Fin n)) : reg G K≤reg (sumGraph G H) K := by
  let α := distinct K (n+n)
  have hi := distinct_inj K (n+n)
  rw [graph_reg_eq_number G (α ∘ xi),injective_faces _ _ (hi.comp (xinj n))]
  have hh := rooted_reg (sumGraph G H) α hi
  rw [joined_rooted] at hh
  exact number_le (leray_summand (splitSlots n) _ _ (empty_face H (α ∘ yi)) _ hh)

end LaClairUnion

namespace LaClairUnion

open LaClairGraph LaClairMoves
open scoped Classical
variable {K : Type} [Field K] {n : ℕ}

lemma push_comp {V W U : Type*} (f : V → W) (g : W → U) (D : SimpleGraph V) :
    pushGraph g (pushGraph f D)=pushGraph (g ∘ f) D := by
  ext i j
  constructor
  · rintro ⟨h,_,_,⟨_,a,b,hab,rfl,rfl⟩,rfl,rfl⟩
    exact ⟨h,a,b,hab,rfl,rfl⟩
  · rintro ⟨h,a,b,hab,rfl,rfl⟩
    exact ⟨h,f a,f b,⟨fun he => h (congrArg g he),a,b,hab,rfl,rfl⟩,rfl,rfl⟩

lemma push_sup {V W : Type*} (f : V → W) (G H : SimpleGraph V) :
    pushGraph f (G⊔H)=pushGraph f G ⊔ pushGraph f H := by
  ext i j
  constructor
  · rintro ⟨h,a,b,(hg|hh),rfl,rfl⟩
    · exact Or.inl ⟨h,a,b,hg,rfl,rfl⟩
    · exact Or.inr ⟨h,a,b,hh,rfl,rfl⟩
  · rintro (⟨h,a,b,hg,rfl,rfl⟩|⟨h,a,b,hh,rfl,rfl⟩)
    · exact ⟨h,a,b,Or.inl hg,rfl,rfl⟩
    · exact ⟨h,a,b,Or.inr hh,rfl,rfl⟩

lemma push_empty {V W : Type*} (f : V → W) : pushGraph f ⊥=⊥ := by
  ext i j
  exact ⟨fun ⟨_,_,_,h,_,_⟩ => h,False.elim⟩

def place (s : Finset (Fin n)) (i : Fin n) := if i∈s then xi i else yi i

lemma place_owner (s : Finset (Fin n)) (i : Fin n) : owner (place s i)=i := by
  unfold place
  split <;> simp only [owner_x,owner_y]

def blend (G H : SimpleGraph (Fin n)) (s : Finset (Fin n)) : SimpleGraph (Fin (n+n)) :=
  pushGraph xi G ⊔ pushGraph (place s) H

lemma missing (G H : SimpleGraph (Fin n)) (s : Finset (Fin n)) (i : Fin n) :
    ¬(blend G H s).Adj (yi i) (xi i) := by
  rintro (⟨_,a,b,hab,ha,hb⟩|⟨_,a,b,hab,ha,hb⟩)
  · exact x_ne_y a i ha
  · have ea : a=i := by simpa only [place_owner,owner_y] using congrArg owner ha
    have eb : b=i := by simpa only [place_owner,owner_x] using congrArg owner hb
    exact hab.ne (ea.trans eb.symm)

lemma fixed_left (i : Fin n) : merge (yi i) (xi i) ∘ xi=xi := by
  funext a
  exact merge_other _ _ _ (x_ne_y _ _)

lemma advance_place (s : Finset (Fin n)) (i : Fin n) : merge (yi i) (xi i) ∘ place s=place (insert i s) := by
  funext a
  by_cases ha : a=i
  · subst a
    by_cases hi : i∈s <;> simp only [Function.comp_apply,place,hi,Finset.mem_insert_self,ite_true,ite_false,
      merge_u,merge_other _ _ _ (x_ne_y i i)]
  · have hne : yi a≠yi i := fun hh => ha (yinj n hh)
    by_cases hs : a∈s <;> simp only [Function.comp_apply,place,Finset.mem_insert,ha,false_or,hs,
      ite_true,ite_false,merge_other _ _ _ (x_ne_y a i),merge_other _ _ _ hne]

lemma advance (G H : SimpleGraph (Fin n)) (s : Finset (Fin n)) (i : Fin n) :
    folded (blend G H s) (yi i) (xi i)=blend G H (insert i s) := by
  change pushGraph (merge (yi i) (xi i)) (blend G H s)=_
  simp only [blend,push_sup,push_comp,fixed_left,advance_place]

lemma start (G H : SimpleGraph (Fin n)) : blend G H ∅=sumGraph G H := by
  have h : place (∅ : Finset (Fin n))=yi := by funext a; simp only [place,Finset.notMem_empty,ite_false]
  rw [blend,h,sumGraph]

lemma finish (G H : SimpleGraph (Fin n)) : blend G H Finset.univ=sumGraph (G⊔H) ⊥ := by
  have h : place (Finset.univ : Finset (Fin n))=xi := by funext a; simp only [place,Finset.mem_univ,ite_true]
  rw [blend,h,sumGraph,push_sup,push_empty,sup_bot_eq]

theorem infinite_union [Infinite K] (G H : SimpleGraph (Fin n)) : reg (G⊔H) K≤reg G K+reg H K := by
  have all_steps (s : Finset (Fin n)) : reg (blend G H s) K≤reg (blend G H ∅) K := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih =>
      rw [← advance G H s i]
      exact (folded_le simplicial_bound _ (x_ne_y i i).symm (missing G H s i)).trans ih
  have hh := all_steps Finset.univ
  rw [finish,start] at hh
  exact (left_le (K := K) (G⊔H) ⊥).trans (hh.trans (sum_le G H))

theorem all_fields (G H : SimpleGraph (Fin n)) : reg (G⊔H) K≤reg G K+reg H K := by
  letI : Infinite (RatFunc K) := Infinite.of_injective (algebraMap (Polynomial K) (RatFunc K))
    (RatFunc.algebraMap_injective K)
  rw [reg_extension (K := K) (L := RatFunc K) (G⊔H),reg_extension (K := K) (L := RatFunc K) G,
    reg_extension (K := K) (L := RatFunc K) H]
  exact infinite_union G H

theorem edge_union (K : Type) [Field K] (n : ℕ) (G H₁ H₂ : SimpleGraph (Fin n))
    (h : ∀ i j,G.Adj i j ↔ H₁.Adj i j ∨ H₂.Adj i j) :
    reg G K≤reg H₁ K+reg H₂ K := by
  have he : G=H₁⊔H₂ := by ext i j; exact h i j
  rw [he]
  exact all_fields H₁ H₂

end LaClairUnion

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_14833.main := by
  exact LaClairUnion.edge_union
