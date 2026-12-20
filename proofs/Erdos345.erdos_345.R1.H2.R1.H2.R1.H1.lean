import OMAReductions.R_Erdos345_erdos_345_R1_H2_R1_H2_R1
import Mathlib

/-! The analytic half of the Erdős 345 construction: the Belov–Konyagin cosine input gives a degree
in every dyadic interval whose Weyl sums have large energy at every relevant denominator.
Ported from the formalization of Howe, Huffman, Kohlmeyer and Kruer, "Infinitely many decreases in the
thresholds for sums of distinct powers" (2026), at Ghuffy1/erdos345, commit
78012848fd02d20ffd2d2dec70fdc7408483f201, adapted to this Mathlib; unused declarations and comments removed. -/
section
theorem ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h
theorem ite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h
theorem dite_eq_left {α : Sort*} {p : Prop} [Decidable p] {x : p → α} {y : ¬p → α}
    (h : p) : (if h : p then x h else y h) = x h := dif_pos h
theorem dite_eq_right {α : Sort*} {p : Prop} [Decidable p] {x : p → α} {y : ¬p → α}
    (h : ¬p) : (if h : p then x h else y h) = y h := dif_neg h
theorem Polynomial.Monic.natDegree_le_of_dvd {R : Type*} [Semiring R] [NoZeroDivisors R]
    {p q : Polynomial R} (_hp : p.Monic) (hq : q ≠ 0) (h : p ∣ q) :
    p.natDegree ≤ q.natDegree := Polynomial.natDegree_le_of_dvd h hq
theorem Nat.descFactorial_mul_self (n j : ℕ) :
    n.descFactorial j * n = n.descFactorial (j + 1) + j * n.descFactorial j := by
  rcases le_or_gt j n with h | h
  · rw [Nat.descFactorial_succ, ← Nat.add_mul, Nat.sub_add_cancel h, Nat.mul_comm]
  · simp [Nat.descFactorial_of_lt h]
theorem Nat.pow_eq_sum_stirlingSecond_mul_descFactorial (n k : ℕ) :
    n ^ k = ∑ j ∈ Finset.range (k + 1), Nat.stirlingSecond k j * n.descFactorial j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : ∑ j ∈ Finset.range (k + 1), Nat.stirlingSecond k j * (j * n.descFactorial j)
        = ∑ j ∈ Finset.range (k + 1),
            (j + 1) * (Nat.stirlingSecond k (j + 1) * n.descFactorial (j + 1)) := by
      rw [Finset.sum_range_succ' (fun j ↦ Nat.stirlingSecond k j * (j * n.descFactorial j)) k,
        Finset.sum_range_succ (fun j ↦ (j + 1) * (Nat.stirlingSecond k (j + 1) *
          n.descFactorial (j + 1))) k,
        Nat.stirlingSecond_eq_zero_of_lt k.lt_add_one]
      simp [mul_left_comm]
    rw [pow_succ, ih, Finset.sum_mul,
      Finset.sum_range_succ' (fun j ↦ Nat.stirlingSecond (k + 1) j * n.descFactorial j) (k + 1)]
    simp only [mul_assoc, Nat.descFactorial_mul_self, mul_add, Finset.sum_add_distrib, this,
      Nat.stirlingSecond_succ_succ, add_mul, Nat.stirlingSecond_succ_zero, zero_mul, add_zero]
    exact add_comm _ _
end
section
namespace E345Port
noncomputable def oddSineSum (M : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range M, Real.sin ((2 * (i : ℝ) + 1) * x)
end E345Port
end
section
namespace E345Port
open Finset
def weightMass (N : ℕ) (a : ℕ → ℕ) : ℕ := ∑ i ∈ range N, a i
def weightLayer (N : ℕ) (a : ℕ → ℕ) (r : ℕ) : Finset ℕ :=
  (range N).filter fun i => r < a i
def layerHeight (N : ℕ) (a : ℕ → ℕ) (r : ℕ) : ℕ := (weightLayer N a r).card
theorem weight_le_mass {N : ℕ} (a : ℕ → ℕ) {i : ℕ} (hi : i < N) :
    a i ≤ weightMass N a :=
  single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
theorem initial_finset_eq_range_card (S : Finset ℕ)
    (hS : ∀ i ∈ S, ∀ j ≤ i, j ∈ S) : S = range S.card := by
  apply eq_of_subset_of_card_le
  · intro i hi
    apply mem_range.mpr
    have hsub : range (i + 1) ⊆ S := by
      intro j hj
      exact hS i hi j (by have := mem_range.mp hj; omega)
    have hcard := card_le_card hsub
    rw [card_range] at hcard
    omega
  · simp
theorem weightLayer_eq_range {N : ℕ} {a : ℕ → ℕ}
    (ha : AntitoneOn a (Set.Iio N)) (r : ℕ) :
    weightLayer N a r = range (layerHeight N a r) := by
  apply initial_finset_eq_range_card
  intro i hi j hji
  obtain ⟨hiN, hra⟩ := mem_filter.mp hi
  have hiN' := mem_range.mp hiN
  have hjN : j < N := hji.trans_lt hiN'
  exact mem_filter.mpr ⟨mem_range.mpr hjN, hra.trans_le (ha hjN hiN' hji)⟩
theorem layer_index_count {N : ℕ} (a : ℕ → ℕ) {i : ℕ} (hi : i < N) :
    ((range (weightMass N a)).filter fun r => r < a i).card = a i := by
  have heq : (range (weightMass N a)).filter (fun r => r < a i) = range (a i) := by
    ext r
    simp only [mem_filter, mem_range]
    constructor
    · exact And.right
    · intro hr
      exact ⟨hr.trans_le (weight_le_mass a hi), hr⟩
  rw [heq, card_range]
theorem layer_weighted_sum (N : ℕ) (a f : ℕ → ℕ) :
    (∑ r ∈ range (weightMass N a), ∑ i ∈ weightLayer N a r, f i) =
      ∑ i ∈ range N, a i * f i := by
  simp only [weightLayer, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter, sum_const, layer_index_count a (mem_range.mp hi), nsmul_eq_mul]
  simp only [Nat.cast_id]
theorem sum_layerHeight (N : ℕ) (a : ℕ → ℕ) :
    (∑ r ∈ range (weightMass N a), layerHeight N a r) = weightMass N a := by
  have h := layer_weighted_sum N a (fun _ => 1)
  simpa only [sum_const, one_mul, mul_one, nsmul_eq_mul, Nat.cast_id,
    layerHeight, weightMass] using h
theorem layer_weighted_product {R : Type*} [CommMonoid R]
    (N : ℕ) (a : ℕ → ℕ) (f : ℕ → R) :
    (∏ r ∈ range (weightMass N a), ∏ i ∈ weightLayer N a r, f i) =
      ∏ i ∈ range N, f i ^ a i := by
  simp only [weightLayer, prod_filter]
  rw [prod_comm]
  apply prod_congr rfl
  intro i hi
  rw [← prod_filter, prod_const, layer_index_count a (mem_range.mp hi)]
def normalizedMoment (N : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∏ i ∈ range N, (i + 1) ^ a i
theorem normalizedMoment_eq_layer_factorials {N : ℕ} {a : ℕ → ℕ}
    (ha : AntitoneOn a (Set.Iio N)) :
    normalizedMoment N a = ∏ r ∈ range (weightMass N a), (layerHeight N a r).factorial := by
  rw [normalizedMoment, ← layer_weighted_product N a (fun i : ℕ => i + 1)]
  apply prod_congr rfl
  intro r _
  rw [weightLayer_eq_range ha, prod_range_add_one_eq_factorial]
theorem normalizedMoment_dvd_factorial {N : ℕ} {a : ℕ → ℕ}
    (ha : AntitoneOn a (Set.Iio N)) :
    normalizedMoment N a ∣ (weightMass N a).factorial := by
  rw [normalizedMoment_eq_layer_factorials ha]
  have h := Nat.prod_factorial_dvd_factorial_sum (range (weightMass N a)) (layerHeight N a)
  simpa only [sum_layerHeight] using h
def rootSlots (N : ℕ) (a : ℕ → ℕ) (v : ℕ) : ℕ :=
  ∑ i ∈ range N, if v ∣ i + 1 then a i else 0
theorem rootSlots_eq_layer_quotients {N : ℕ} {a : ℕ → ℕ}
    (ha : AntitoneOn a (Set.Iio N)) (v : ℕ) :
    rootSlots N a v = ∑ r ∈ range (weightMass N a), layerHeight N a r / v := by
  have h := layer_weighted_sum N a (fun i => if v ∣ i + 1 then 1 else 0)
  have hright : (∑ i ∈ range N, a i * if v ∣ i + 1 then 1 else 0) = rootSlots N a v := by
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [hright] at h
  rw [← h]
  apply sum_congr rfl
  intro r _
  rw [weightLayer_eq_range ha, ← card_filter, Nat.card_multiples]
theorem rootSlots_mul_le_mass {N : ℕ} {a : ℕ → ℕ}
    (ha : AntitoneOn a (Set.Iio N)) (v : ℕ) :
    v * rootSlots N a v ≤ weightMass N a := by
  calc
    v * rootSlots N a v =
        ∑ r ∈ range (weightMass N a), v * (layerHeight N a r / v) := by
      rw [rootSlots_eq_layer_quotients ha, mul_sum]
    _ ≤ ∑ r ∈ range (weightMass N a), layerHeight N a r := by
      apply sum_le_sum
      intro r _
      simpa only [Nat.mul_comm] using Nat.div_mul_le_self (layerHeight N a r) v
    _ = weightMass N a := sum_layerHeight N a
end E345Port
end
section
namespace E345Port
def powerCoefficient (k j : ℕ) : ℕ :=
  j.factorial * Nat.stirlingSecond k j
theorem powerCoefficient_eq_zero {k j : ℕ} (h : k < j) :
    powerCoefficient k j = 0 := by
  simp [powerCoefficient, Nat.stirlingSecond_eq_zero_of_lt h]
theorem pow_newton_expansion (n k : ℕ) :
    n ^ k = ∑ j ∈ Finset.range (k + 1), powerCoefficient k j * n.choose j := by
  rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial]
  apply Finset.sum_congr rfl
  intro j _
  simp only [powerCoefficient, Nat.descFactorial_eq_factorial_mul_choose]
  ac_rfl
def newtonEval {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) : R :=
  ∑ j ∈ Finset.range (n + 1), a j * (n.choose j : R)
theorem newtonEval_injective {R : Type*} [Ring R] :
    Function.Injective (newtonEval (R := R)) := by
  intro a b hab
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := congrFun hab n
    simp only [newtonEval, Finset.sum_range_succ, Nat.choose_self,
      Nat.cast_one, mul_one] at he
    have hs : (∑ j ∈ Finset.range n, a j * (n.choose j : R)) =
        ∑ j ∈ Finset.range n, b j * (n.choose j : R) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih j (Finset.mem_range.mp hj)]
    rw [hs] at he
    exact add_left_cancel he
theorem newtonEval_powerCoefficient {R : Type*} [Semiring R] (k n : ℕ) :
    newtonEval (fun j => (powerCoefficient k j : R)) n = (n : R) ^ k := by
  have hexpand : (n : R) ^ k =
      ∑ j ∈ Finset.range (k + 1), (powerCoefficient k j : R) * (n.choose j : R) := by
    have hc := congrArg (fun a : ℕ => (a : R)) (pow_newton_expansion n k)
    simpa only [Nat.cast_pow, Nat.cast_sum, Nat.cast_mul] using hc
  rw [newtonEval, hexpand]
  by_cases hnk : n ≤ k
  · apply Finset.sum_subset
    · exact Finset.range_mono (Nat.succ_le_succ hnk)
    · intro j _ hj
      have hnj : n < j := by
        have : ¬ j < n + 1 := fun h => hj (Finset.mem_range.mpr h)
        omega
      simp [Nat.choose_eq_zero_of_lt hnj]
  · symm
    apply Finset.sum_subset
    · exact Finset.range_mono (Nat.succ_le_succ (Nat.le_of_not_ge hnk))
    · intro j _ hj
      have hkj : k < j := by
        have : ¬ j < k + 1 := fun h => hj (Finset.mem_range.mpr h)
        omega
      simp [powerCoefficient_eq_zero hkj]
end E345Port
end
section
namespace E345Port
def difference {R : Type*} [Sub R] (f : ℕ → R) (n : ℕ) : R :=
  f (n + 1) - f n
def iteratedDifference {R : Type*} [Sub R] : ℕ → (ℕ → R) → (ℕ → R)
  | 0, f => f
  | s + 1, f => difference (iteratedDifference s f)
theorem map_iteratedDifference {R S : Type*} [Ring R] [Ring S]
    (φ : R →+* S) (f : ℕ → R) (s n : ℕ) :
    φ (iteratedDifference s f n) =
      iteratedDifference s (fun j => φ (f j)) n := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih =>
    simp only [iteratedDifference, difference, map_sub, ih]
theorem dvd_iteratedDifference (q : ℤ) (f : ℕ → ℤ)
    (h : ∀ n : ℕ, q ∣ f n) (s n : ℕ) :
    q ∣ iteratedDifference s f n := by
  induction s generalizing n with
  | zero => exact h n
  | succ s ih => exact dvd_sub (ih (n + 1)) (ih n)
theorem iteratedDifference_sub {R : Type*} [Ring R]
    (f g : ℕ → R) (s n : ℕ) :
    iteratedDifference s (fun j => f j - g j) n =
      iteratedDifference s f n - iteratedDifference s g n := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih =>
    simp only [iteratedDifference, difference, ih]
    exact sub_sub_sub_comm _ _ _ _
theorem iteratedDifference_zero_of_prefix {R : Type*} [Ring R]
    (f : ℕ → R) (s n : ℕ) (h : ∀ i : ℕ, i ≤ s → f (n + i) = 0) :
    iteratedDifference s f n = 0 := by
  induction s generalizing n with
  | zero => simpa only [iteratedDifference, Nat.add_zero] using h 0 le_rfl
  | succ s ih =>
    have h0 : iteratedDifference s f n = 0 :=
      ih n (fun i hi => h i (by omega))
    have h1 : iteratedDifference s f (n + 1) = 0 := by
      apply ih (n + 1)
      intro i hi
      have he : n + 1 + i = n + (i + 1) := by omega
      rw [he]
      exact h (i + 1) (by omega)
    simp only [iteratedDifference, difference, h0, h1, sub_self]
theorem newtonEval_zero {R : Type*} [Semiring R] (a : ℕ → R) :
    newtonEval a 0 = a 0 := by
  simp [newtonEval]
theorem newtonEval_succ {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) :
    newtonEval a (n + 1) = newtonEval a n + newtonEval (fun j => a (j + 1)) n := by
  have hext :
      (∑ j ∈ Finset.range (n + 2), a j * (n.choose j : R)) =
      ∑ j ∈ Finset.range (n + 1), a j * (n.choose j : R) := by
    rw [Finset.sum_range_succ]
    simp
  have hsplit :
      (∑ j ∈ Finset.range (n + 2), a j * (n.choose j : R)) =
      a 0 + ∑ j ∈ Finset.range (n + 1), a (j + 1) * (n.choose (j + 1) : R) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
    ac_rfl
  calc
    newtonEval a (n + 1) =
        a 0 + ∑ j ∈ Finset.range (n + 1), a (j + 1) * ((n + 1).choose (j + 1) : R) := by
      rw [newtonEval, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
      ac_rfl
    _ = a 0 + ∑ j ∈ Finset.range (n + 1),
        (a (j + 1) * (n.choose j : R) + a (j + 1) * (n.choose (j + 1) : R)) := by
      simp only [Nat.choose_succ_succ, Nat.cast_add, mul_add]
    _ = (a 0 + ∑ j ∈ Finset.range (n + 1), a (j + 1) * (n.choose (j + 1) : R)) +
        ∑ j ∈ Finset.range (n + 1), a (j + 1) * (n.choose j : R) := by
      rw [Finset.sum_add_distrib]
      ac_rfl
    _ = (∑ j ∈ Finset.range (n + 2), a j * (n.choose j : R)) +
        ∑ j ∈ Finset.range (n + 1), a (j + 1) * (n.choose j : R) := by
      rw [hsplit]
    _ = newtonEval a n + newtonEval (fun j => a (j + 1)) n := by
      rw [hext]
      rfl
theorem difference_newtonEval {R : Type*} [Ring R] (a : ℕ → R) :
    difference (newtonEval a) = newtonEval (fun j => a (j + 1)) := by
  funext n
  simp only [difference, newtonEval_succ, add_sub_cancel_left]
theorem iteratedDifference_newtonEval {R : Type*} [Ring R] (a : ℕ → R) (s : ℕ) :
    iteratedDifference s (newtonEval a) = newtonEval (fun j => a (j + s)) := by
  induction s with
  | zero => simp [iteratedDifference]
  | succ s ih =>
    rw [iteratedDifference, ih, difference_newtonEval]
    congr 1
    funext j
    congr 1
    omega
theorem iteratedDifference_newtonEval_zero {R : Type*} [Ring R] (a : ℕ → R) (s : ℕ) :
    iteratedDifference s (newtonEval a) 0 = a s := by
  rw [iteratedDifference_newtonEval, newtonEval_zero, Nat.zero_add]
theorem iteratedDifference_power_zero {R : Type*} [Ring R] (k s : ℕ) :
    iteratedDifference s (fun n : ℕ => (n : R) ^ k) 0 = (powerCoefficient k s : R) := by
  have heq : (fun n : ℕ => (n : R) ^ k) =
      newtonEval (fun j => (powerCoefficient k j : R)) := by
    funext n
    exact (newtonEval_powerCoefficient k n).symm
  rw [heq, iteratedDifference_newtonEval_zero]
theorem iteratedDifference_difference {R : Type*} [Sub R]
    (f : ℕ → R) (s : ℕ) :
    iteratedDifference s (difference f) = iteratedDifference (s + 1) f := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [iteratedDifference, ih]
theorem newton_forward_formula {R : Type*} [Ring R] (f : ℕ → R) (n : ℕ) :
    newtonEval (fun j => iteratedDifference j f 0) n = f n := by
  induction n generalizing f with
  | zero => simp [newtonEval_zero, iteratedDifference]
  | succ n ih =>
    rw [newtonEval_succ, ih f]
    have hshift :
        (fun j => iteratedDifference (j + 1) f 0) =
        (fun j => iteratedDifference j (difference f) 0) := by
      funext j
      rw [iteratedDifference_difference]
    rw [hshift, ih (difference f)]
    simp only [difference, add_sub_cancel]
end E345Port
end
section
namespace E345Port
open Polynomial
noncomputable def binomialPolynomial (j : ℕ) : ℚ[X] :=
  C ((j.factorial : ℚ)⁻¹) * descPochhammer ℚ j
theorem binomialPolynomial_eval_nat (j n : ℕ) :
    (binomialPolynomial j).eval (n : ℚ) = (n.choose j : ℚ) := by
  have hj : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  simp only [binomialPolynomial, eval_mul, eval_C,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  exact inv_mul_cancel_left₀ hj _
theorem binomialPolynomial_eval_int (j : ℕ) (z : ℤ) :
    (binomialPolynomial j).eval (z : ℚ) = ((Ring.choose z j : ℤ) : ℚ) := by
  have hfac : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hi : (descPochhammer ℤ j).eval z = (j.factorial : ℤ) * Ring.choose z j := by
    simpa only [Polynomial.eval_eq_smeval, nsmul_eq_mul] using
      (Ring.descPochhammer_eq_factorial_smul_choose z j)
  have hq : (descPochhammer ℚ j).eval (z : ℚ) =
      (j.factorial : ℚ) * ((Ring.choose z j : ℤ) : ℚ) := by
    have hc := congrArg (fun m : ℤ => (m : ℚ)) hi
    simpa only [descPochhammer_eval_cast, Int.cast_mul, Int.cast_natCast] using hc
  simp only [binomialPolynomial, eval_mul, eval_C, hq]
  exact inv_mul_cancel_left₀ hfac _
theorem binomialPolynomial_natDegree_le (j : ℕ) :
    (binomialPolynomial j).natDegree ≤ j := by
  exact (natDegree_C_mul_le _ _).trans (by simp)
theorem binomialPolynomial_coeff_self (j : ℕ) :
    (binomialPolynomial j).coeff j = (j.factorial : ℚ)⁻¹ := by
  have hc : (descPochhammer ℚ j).coeff j = 1 := by
    simpa only [descPochhammer_natDegree] using (monic_descPochhammer ℚ j).coeff_natDegree
  simp only [binomialPolynomial, coeff_C_mul, hc, mul_one]
noncomputable def newtonPolynomial (a : ℕ → ℚ) (d : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (d + 1), C (a j) * binomialPolynomial j
def integerValuedPolynomial (p : ℚ[X]) : Prop :=
  ∀ z : ℤ, ∃ m : ℤ, p.eval (z : ℚ) = (m : ℚ)
theorem newtonPolynomial_integerValued (a : ℕ → ℤ) (d : ℕ) :
    integerValuedPolynomial (newtonPolynomial (fun j => (a j : ℚ)) d) := by
  intro z
  refine ⟨∑ j ∈ Finset.range (d + 1), a j * Ring.choose z j, ?_⟩
  simp only [newtonPolynomial, eval_finsetSum, eval_mul, eval_C,
    binomialPolynomial_eval_int, Int.cast_sum, Int.cast_mul]
theorem newtonPolynomial_eval_nat (a : ℕ → ℚ) (d n : ℕ) :
    (newtonPolynomial a d).eval (n : ℚ) =
      ∑ j ∈ Finset.range (d + 1), a j * (n.choose j : ℚ) := by
  simp only [newtonPolynomial, eval_finsetSum, eval_mul, eval_C,
    binomialPolynomial_eval_nat]
theorem newtonPolynomial_natDegree_le (a : ℕ → ℚ) (d : ℕ) :
    (newtonPolynomial a d).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le _ _).trans
    ((binomialPolynomial_natDegree_le j).trans (by
      have := Finset.mem_range.mp hj
      omega))
theorem newtonPolynomial_coeff_top (a : ℕ → ℚ) (d : ℕ) :
    (newtonPolynomial a d).coeff d = a d * (d.factorial : ℚ)⁻¹ := by
  rw [newtonPolynomial, finsetSum_coeff, Finset.sum_range_succ]
  simp only [coeff_C_mul]
  have hzero : (∑ j ∈ Finset.range d, a j * (binomialPolynomial j).coeff d) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hdj : (binomialPolynomial j).natDegree < d :=
      (binomialPolynomial_natDegree_le j).trans_lt (Finset.mem_range.mp hj)
    rw [coeff_eq_zero_of_natDegree_lt hdj, mul_zero]
  rw [hzero, zero_add, binomialPolynomial_coeff_self]
theorem newtonPolynomial_eval_initial (a : ℕ → ℚ) {d n : ℕ} (hn : n ≤ d) :
    (newtonPolynomial a d).eval (n : ℚ) = newtonEval a n := by
  rw [newtonPolynomial_eval_nat, newtonEval]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
  intro j _ hj
  have hnj : n < j := by
    have : ¬j < n + 1 := fun h => hj (Finset.mem_range.mpr h)
    omega
  simp [Nat.choose_eq_zero_of_lt hnj]
theorem polynomial_eq_of_eval_range {p q : ℚ[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (he : ∀ n : ℕ, n ≤ d → p.eval (n : ℚ) = q.eval (n : ℚ)) : p = q := by
  classical
  by_contra hne
  have hr : p - q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℚ := (Finset.range (d + 1)).image (fun n : ℕ => (n : ℚ))
  have hcard : S.card = d + 1 := by
    dsimp only [S]
    rw [Finset.card_image_of_injective, Finset.card_range]
    exact Nat.cast_injective
  have hroots : S.val ⊆ (p - q).roots := by
    intro x hx
    change x ∈ (Finset.range (d + 1)).image (fun n : ℕ => (n : ℚ)) at hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    apply (Polynomial.mem_roots hr).mpr
    rw [Polynomial.IsRoot, eval_sub, he n (by
      have := Finset.mem_range.mp hn
      omega), sub_self]
  have hsize := Polynomial.card_le_degree_of_subset_roots hroots
  have hdegree : (p - q).natDegree ≤ d :=
    (natDegree_sub_le p q).trans (max_le hp hq)
  rw [hcard] at hsize
  omega
theorem polynomial_eq_newtonPolynomial (p : ℚ[X]) {d : ℕ} (hp : p.natDegree ≤ d) :
    p = newtonPolynomial
      (fun j => iteratedDifference j (fun n : ℕ => p.eval (n : ℚ)) 0) d := by
  apply polynomial_eq_of_eval_range hp (newtonPolynomial_natDegree_le _ _)
  intro n hn
  rw [newtonPolynomial_eval_initial _ hn, newton_forward_formula]
theorem polynomial_top_difference (p : ℚ[X]) {d : ℕ} (hp : p.natDegree ≤ d) :
    iteratedDifference d (fun n : ℕ => p.eval (n : ℚ)) 0 =
      (d.factorial : ℚ) * p.coeff d := by
  have hc := congrArg (fun r : ℚ[X] => r.coeff d) (polynomial_eq_newtonPolynomial p hp)
  rw [newtonPolynomial_coeff_top] at hc
  have hfac : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [hc]
  field_simp
def truncateCoefficients {R : Type*} [Zero R] (a : ℕ → R) (d j : ℕ) : R :=
  if j ≤ d then a j else 0
theorem newtonEval_truncate_eq_sum {R : Type*} [Semiring R]
    (a : ℕ → R) (d n : ℕ) :
    newtonEval (truncateCoefficients a d) n =
      ∑ j ∈ Finset.range (d + 1), a j * (n.choose j : R) := by
  unfold newtonEval
  by_cases hn : n ≤ d
  · trans ∑ j ∈ Finset.range (n + 1), a j * (n.choose j : R)
    · apply Finset.sum_congr rfl
      intro j hj
      have hjd : j ≤ d := by
        have := Finset.mem_range.mp hj
        omega
      simp [truncateCoefficients, hjd]
    · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
      intro j _ hj
      have hnj : n < j := by
        have : ¬j < n + 1 := fun h => hj (Finset.mem_range.mpr h)
        omega
      simp [Nat.choose_eq_zero_of_lt hnj]
  · symm
    trans ∑ j ∈ Finset.range (d + 1), truncateCoefficients a d j * (n.choose j : R)
    · apply Finset.sum_congr rfl
      intro j hj
      simp [truncateCoefficients, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
    · apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj
      have hjd : ¬j ≤ d := by
        intro hle
        exact hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      simp [truncateCoefficients, hjd]
theorem newtonPolynomial_eval_truncate (a : ℕ → ℚ) (d n : ℕ) :
    (newtonPolynomial a d).eval (n : ℚ) =
      newtonEval (truncateCoefficients a d) n := by
  by_cases hn : n ≤ d
  · rw [newtonPolynomial_eval_initial a hn]
    apply Finset.sum_congr rfl
    intro j hj
    have hjd : j ≤ d := by
      have := Finset.mem_range.mp hj
      omega
    simp [truncateCoefficients, hjd]
  · rw [newtonPolynomial_eval_nat, newtonEval]
    trans ∑ j ∈ Finset.range (d + 1), truncateCoefficients a d j * (n.choose j : ℚ)
    · apply Finset.sum_congr rfl
      intro j hj
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [truncateCoefficients, hjd]
    · apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj
      have hjd : ¬j ≤ d := by
        intro hle
        exact hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      simp [truncateCoefficients, hjd]
theorem polynomial_difference_coefficient_zero (p : ℚ[X]) {d j : ℕ}
    (hp : p.natDegree ≤ d) (hj : d < j) :
    iteratedDifference j (fun n : ℕ => p.eval (n : ℚ)) 0 = 0 := by
  let a : ℕ → ℚ := fun i => iteratedDifference i (fun n : ℕ => p.eval (n : ℚ)) 0
  have heq : newtonEval a = newtonEval (truncateCoefficients a d) := by
    funext n
    calc
      newtonEval a n = p.eval (n : ℚ) := newton_forward_formula _ _
      _ = (newtonPolynomial a d).eval (n : ℚ) :=
        congrArg (fun r : ℚ[X] => r.eval (n : ℚ)) (polynomial_eq_newtonPolynomial p hp)
      _ = newtonEval (truncateCoefficients a d) n := newtonPolynomial_eval_truncate a d n
  have hc := congrFun (newtonEval_injective heq) j
  simpa [a, truncateCoefficients, Nat.not_le_of_gt hj] using hc
theorem polynomial_iteratedDifference_zero (p : ℚ[X]) {d s : ℕ}
    (hp : p.natDegree ≤ d) (hs : d < s) (n : ℕ) :
    iteratedDifference s (fun m : ℕ => p.eval (m : ℚ)) n = 0 := by
  have hseq : (fun m : ℕ => p.eval (m : ℚ)) =
      newtonEval (fun j => iteratedDifference j (fun m : ℕ => p.eval (m : ℚ)) 0) := by
    funext m
    exact (newton_forward_formula (R := ℚ) (fun r : ℕ => p.eval (r : ℚ)) m).symm
  rw [hseq, iteratedDifference_newtonEval]
  apply Finset.sum_eq_zero
  intro j _
  dsimp only
  rw [polynomial_difference_coefficient_zero p hp (by omega), zero_mul]
end E345Port
end
section
namespace E345Port
def reductionIndices (k d : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).filter (fun j => d < j)
def reductionModulus (k d : ℕ) : ℕ :=
  (reductionIndices k d).gcd (powerCoefficient k)
theorem dvd_reductionModulus_iff (q k d : ℕ) :
    q ∣ reductionModulus k d ↔
      ∀ j : ℕ, d < j → q ∣ powerCoefficient k j := by
  rw [reductionModulus, Finset.dvd_gcd_iff]
  constructor
  · intro h j hj
    by_cases hjk : j ≤ k
    · exact h j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj⟩)
    · rw [powerCoefficient_eq_zero (by omega)]
      exact dvd_zero q
  · intro h j hj
    exact h j (Finset.mem_filter.mp hj).2
theorem factorial_dvd_reductionModulus (k d : ℕ) :
    d.factorial ∣ reductionModulus k d := by
  rw [dvd_reductionModulus_iff]
  intro j hj
  exact (Nat.factorial_dvd_factorial (Nat.le_of_lt hj)).trans
    (dvd_mul_right j.factorial (Nat.stirlingSecond k j))
theorem reductionModulus_mono_dvd (k : ℕ) {d e : ℕ} (hde : d ≤ e) :
    reductionModulus k d ∣ reductionModulus k e := by
  rw [dvd_reductionModulus_iff]
  intro j hj
  exact (dvd_reductionModulus_iff _ _ _).mp dvd_rfl j (hde.trans_lt hj)
theorem powerCoefficient_one {k : ℕ} (hk : 0 < k) : powerCoefficient k 1 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simp [powerCoefficient, Nat.stirlingSecond_one_right]
theorem reductionModulus_zero {k : ℕ} (hk : 0 < k) :
    reductionModulus k 0 = 1 := by
  apply Nat.dvd_one.mp
  have h : reductionModulus k 0 ∣ powerCoefficient k 1 :=
    (dvd_reductionModulus_iff _ _ _).mp dvd_rfl 1 (by omega)
  simpa [powerCoefficient_one hk] using h
theorem reductionModulus_step (k d : ℕ) :
    reductionModulus k d =
      Nat.gcd (powerCoefficient k (d + 1)) (reductionModulus k (d + 1)) := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · exact (dvd_reductionModulus_iff _ _ _).mp dvd_rfl (d + 1) (by omega)
    · exact reductionModulus_mono_dvd k (by omega)
  · rw [dvd_reductionModulus_iff]
    intro j hj
    by_cases he : j = d + 1
    · rw [he]
      exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans
        ((dvd_reductionModulus_iff _ _ _).mp dvd_rfl j (by omega))
end E345Port
end
section
namespace E345Port
open Polynomial
def hasIntegerPolynomialReduction (q k d : ℕ) : Prop :=
  ∃ p : ℚ[X], p.natDegree ≤ d ∧ integerValuedPolynomial p ∧
    ∀ n : ℕ, ∃ z : ℤ, p.eval (n : ℚ) = (z : ℚ) ∧
      (q : ℤ) ∣ (n : ℤ) ^ k - z
theorem polynomialReduction_tail_divisibility {q k d : ℕ}
    (h : hasIntegerPolynomialReduction q k d) :
    ∀ j : ℕ, d < j → q ∣ powerCoefficient k j := by
  classical
  obtain ⟨p, hp, _hInteger, hmod⟩ := h
  let f : ℕ → ℤ := fun n => Classical.choose (hmod n)
  have hf : ∀ n : ℕ, p.eval (n : ℚ) = (f n : ℚ) ∧
      (q : ℤ) ∣ (n : ℤ) ^ k - f n := by
    intro n
    exact Classical.choose_spec (hmod n)
  have hQ : (fun n : ℕ => (f n : ℚ)) = (fun n : ℕ => p.eval (n : ℚ)) := by
    funext n
    exact (hf n).1.symm
  have hM : (fun n : ℕ => (f n : ZMod q)) = (fun n : ℕ => (n : ZMod q) ^ k) := by
    funext n
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) ^ k - f n) q).mpr (hf n).2
    have hz' : (n : ZMod q) ^ k - (f n : ZMod q) = 0 := by
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast] using hz
    exact (sub_eq_zero.mp hz').symm
  intro j hj
  have hmapQ := map_iteratedDifference (Int.castRingHom ℚ) f j 0
  change ((iteratedDifference j f 0 : ℤ) : ℚ) =
    iteratedDifference j (fun n : ℕ => (f n : ℚ)) 0 at hmapQ
  rw [hQ, polynomial_difference_coefficient_zero p hp hj] at hmapQ
  have hzero : iteratedDifference j f 0 = 0 := by exact_mod_cast hmapQ
  have hmapM := map_iteratedDifference (Int.castRingHom (ZMod q)) f j 0
  change ((iteratedDifference j f 0 : ℤ) : ZMod q) =
    iteratedDifference j (fun n : ℕ => (f n : ZMod q)) 0 at hmapM
  rw [hzero, Int.cast_zero, hM, iteratedDifference_power_zero] at hmapM
  exact (ZMod.natCast_eq_zero_iff (powerCoefficient k j) q).mp hmapM.symm
theorem polynomialReduction_of_tail_divisibility {q k d : ℕ}
    (htail : ∀ j : ℕ, d < j → q ∣ powerCoefficient k j) :
    hasIntegerPolynomialReduction q k d := by
  let a : ℕ → ℤ := fun j => (powerCoefficient k j : ℤ)
  let p : ℚ[X] := newtonPolynomial (fun j => (a j : ℚ)) d
  refine ⟨p, newtonPolynomial_natDegree_le _ _, newtonPolynomial_integerValued a d, ?_⟩
  intro n
  let z : ℤ := ∑ j ∈ Finset.range (d + 1), a j * (n.choose j : ℤ)
  refine ⟨z, ?_, ?_⟩
  · simp only [p, z, newtonPolynomial_eval_nat, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  · let c : ℕ → ZMod q := fun j => (powerCoefficient k j : ZMod q)
    have htrunc : truncateCoefficients c d = c := by
      funext j
      by_cases hj : j ≤ d
      · simp [truncateCoefficients, hj]
      · have hz : c j = 0 :=
          (ZMod.natCast_eq_zero_iff (powerCoefficient k j) q).mpr (htail j (by omega))
        simp [truncateCoefficients, hj, hz]
    have hzmod : (z : ZMod q) = (n : ZMod q) ^ k := by
      calc
        (z : ZMod q) = ∑ j ∈ Finset.range (d + 1), c j * (n.choose j : ZMod q) := by
          simp only [z, a, c, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
        _ = newtonEval (truncateCoefficients c d) n :=
          (newtonEval_truncate_eq_sum c d n).symm
        _ = newtonEval c n := by rw [htrunc]
        _ = (n : ZMod q) ^ k := newtonEval_powerCoefficient k n
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub z ((n : ℤ) ^ k) q).mp
    simpa only [Int.cast_pow, Int.cast_natCast] using hzmod
theorem hasIntegerPolynomialReduction_iff_dvd (q k d : ℕ) :
    hasIntegerPolynomialReduction q k d ↔ q ∣ reductionModulus k d :=
  ⟨fun h => (dvd_reductionModulus_iff q k d).mpr (polynomialReduction_tail_divisibility h),
    fun h => polynomialReduction_of_tail_divisibility
      ((dvd_reductionModulus_iff q k d).mp h)⟩
theorem X_pow_eq_newtonPolynomial (k : ℕ) :
    (X : ℚ[X]) ^ k = newtonPolynomial (fun j => (powerCoefficient k j : ℚ)) k := by
  apply polynomial_eq_of_eval_range (by simp) (newtonPolynomial_natDegree_le _ _)
  intro n _
  rw [eval_pow, eval_X, newtonPolynomial_eval_nat]
  have h := congrArg (fun x : ℕ => (x : ℚ)) (pow_newton_expansion n k)
  simpa only [Nat.cast_pow, Nat.cast_sum, Nat.cast_mul] using h
theorem integer_power_newton_expansion (k : ℕ) (n : ℤ) :
    n ^ k = ∑ j ∈ Finset.range (k + 1),
      (powerCoefficient k j : ℤ) * Ring.choose n j := by
  have h := congrArg (fun p : ℚ[X] => p.eval (n : ℚ)) (X_pow_eq_newtonPolynomial k)
  simp only [eval_pow, eval_X, newtonPolynomial, eval_finsetSum, eval_mul, eval_C,
    binomialPolynomial_eval_int] at h
  exact_mod_cast h
def hasGlobalIntegerPolynomialReduction (q k d : ℕ) : Prop :=
  ∃ p : ℚ[X], p.natDegree ≤ d ∧ integerValuedPolynomial p ∧
    ∀ n : ℤ, ∃ z : ℤ, p.eval (n : ℚ) = (z : ℚ) ∧ (q : ℤ) ∣ n ^ k - z
theorem globalPolynomialReduction_to_nat {q k d : ℕ}
    (h : hasGlobalIntegerPolynomialReduction q k d) :
    hasIntegerPolynomialReduction q k d := by
  obtain ⟨p, hp, hInt, hmod⟩ := h
  refine ⟨p, hp, hInt, ?_⟩
  intro n
  simpa only [Int.cast_natCast] using hmod (n : ℤ)
theorem globalPolynomialReduction_of_tail_divisibility {q k d : ℕ}
    (htail : ∀ j : ℕ, d < j → q ∣ powerCoefficient k j) :
    hasGlobalIntegerPolynomialReduction q k d := by
  classical
  by_cases hkd : k ≤ d
  · refine ⟨(X : ℚ[X]) ^ k, by simpa using hkd, ?_, ?_⟩
    · intro n
      exact ⟨n ^ k, by simp⟩
    · intro n
      exact ⟨n ^ k, by simp, by simp⟩
  · have hdk : d ≤ k := by omega
    let a : ℕ → ℤ := fun j => (powerCoefficient k j : ℤ)
    let p : ℚ[X] := newtonPolynomial (fun j => (a j : ℚ)) d
    refine ⟨p, newtonPolynomial_natDegree_le _ _, newtonPolynomial_integerValued a d, ?_⟩
    intro n
    let z : ℤ := ∑ j ∈ Finset.range (d + 1), a j * Ring.choose n j
    refine ⟨z, ?_, ?_⟩
    · simp only [p, z, newtonPolynomial, eval_finsetSum, eval_mul, eval_C,
        binomialPolynomial_eval_int, Int.cast_sum, Int.cast_mul]
    · have hprefix :
          (∑ j ∈ Finset.range (d + 1),
            (powerCoefficient k j : ZMod q) * (Ring.choose n j : ℤ)) =
          ∑ j ∈ Finset.range (k + 1),
            (powerCoefficient k j : ZMod q) * (Ring.choose n j : ℤ) := by
        apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdk))
        intro j _ hj
        have hjd : d < j := by
          have : ¬j < d + 1 := fun hh => hj (Finset.mem_range.mpr hh)
          omega
        have hzj : (powerCoefficient k j : ZMod q) = 0 :=
          (ZMod.natCast_eq_zero_iff (powerCoefficient k j) q).mpr (htail j hjd)
        simp [hzj]
      have hfull :
          (∑ j ∈ Finset.range (k + 1),
            (powerCoefficient k j : ZMod q) * (Ring.choose n j : ℤ)) =
          (n : ZMod q) ^ k := by
        have h := congrArg (fun z : ℤ => (z : ZMod q)) (integer_power_newton_expansion k n)
        simpa only [Int.cast_pow, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using h.symm
      have hzmod : (z : ZMod q) = ((n ^ k : ℤ) : ZMod q) := by
        simp only [z, a, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
        exact hprefix.trans hfull
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub z (n ^ k) q).mp hzmod
theorem hasGlobalIntegerPolynomialReduction_iff_dvd (q k d : ℕ) :
    hasGlobalIntegerPolynomialReduction q k d ↔ q ∣ reductionModulus k d :=
  ⟨fun h => (hasIntegerPolynomialReduction_iff_dvd q k d).mp
      (globalPolynomialReduction_to_nat h),
    fun h => globalPolynomialReduction_of_tail_divisibility
      ((dvd_reductionModulus_iff q k d).mp h)⟩
end E345Port
end
section
namespace E345Port
open Polynomial
theorem reduction_scaling_difference {q k j : ℕ}
    (h : hasIntegerPolynomialReduction q k j) (a : ℕ) :
    (q : ℤ) ∣ (powerCoefficient k j : ℤ) * ((a : ℤ) ^ j - (a : ℤ) ^ k) := by
  classical
  obtain ⟨p, hp, _hInt, hmod⟩ := h
  let f : ℕ → ℤ := fun n => Classical.choose (hmod n)
  have hf : ∀ n : ℕ, p.eval (n : ℚ) = (f n : ℚ) ∧
      (q : ℤ) ∣ (n : ℤ) ^ k - f n := by
    intro n
    exact Classical.choose_spec (hmod n)
  let r : ℕ → ℤ := fun n => f (a * n) - (a : ℤ) ^ k * f n
  let R : ℚ[X] := p.comp (C (a : ℚ) * X) - C ((a : ℚ) ^ k) * p
  have hdivr : ∀ n : ℕ, (q : ℤ) ∣ r n := by
    intro n
    have hm := dvd_mul_of_dvd_right (hf n).2 ((a : ℤ) ^ k)
    have hs := dvd_sub hm (hf (a * n)).2
    have he :
        (a : ℤ) ^ k * ((n : ℤ) ^ k - f n) -
          (((a * n : ℕ) : ℤ) ^ k - f (a * n)) = r n := by
      dsimp [r]
      ring
    rwa [he] at hs
  have hlin : (C (a : ℚ) * X).natDegree ≤ 1 := by
    simpa using natDegree_C_mul_le (a : ℚ) (X : ℚ[X])
  have hcomp : (p.comp (C (a : ℚ) * X)).natDegree ≤ j := by
    have hc := (natDegree_comp_le (p := p) (q := C (a : ℚ) * X)).trans
      (Nat.mul_le_mul hp hlin)
    simpa only [Nat.mul_one] using hc
  have hRdeg : R.natDegree ≤ j :=
    (natDegree_sub_le _ _).trans (max_le hcomp ((natDegree_C_mul_le _ p).trans hp))
  have hRval : ∀ n : ℕ, R.eval (n : ℚ) = (r n : ℚ) := by
    intro n
    calc
      R.eval (n : ℚ) =
          p.eval ((a * n : ℕ) : ℚ) - (a : ℚ) ^ k * p.eval (n : ℚ) := by
        simp only [R, eval_sub, eval_comp, eval_mul, eval_C, eval_X, Nat.cast_mul]
      _ = (f (a * n) : ℚ) - (a : ℚ) ^ k * (f n : ℚ) := by
        rw [(hf (a * n)).1, (hf n).1]
      _ = (r n : ℚ) := by simp only [r, Int.cast_sub, Int.cast_mul, Int.cast_pow,
          Int.cast_natCast]
  have hQ : (fun n : ℕ => (f n : ℚ)) = (fun n : ℕ => p.eval (n : ℚ)) := by
    funext n
    exact (hf n).1.symm
  have hQR : (fun n : ℕ => (r n : ℚ)) = (fun n : ℕ => R.eval (n : ℚ)) := by
    funext n
    exact (hRval n).symm
  have htop :
      ((iteratedDifference j f 0 : ℤ) : ℚ) = (j.factorial : ℚ) * p.coeff j := by
    have hm := map_iteratedDifference (Int.castRingHom ℚ) f j 0
    change ((iteratedDifference j f 0 : ℤ) : ℚ) =
      iteratedDifference j (fun n : ℕ => (f n : ℚ)) 0 at hm
    rw [hQ, polynomial_top_difference p hp] at hm
    exact hm
  have htopR :
      ((iteratedDifference j r 0 : ℤ) : ℚ) =
        ((iteratedDifference j f 0 : ℤ) : ℚ) * ((a : ℚ) ^ j - (a : ℚ) ^ k) := by
    have hm := map_iteratedDifference (Int.castRingHom ℚ) r j 0
    change ((iteratedDifference j r 0 : ℤ) : ℚ) =
      iteratedDifference j (fun n : ℕ => (r n : ℚ)) 0 at hm
    rw [hQR, polynomial_top_difference R hRdeg] at hm
    rw [hm, htop]
    simp only [R, coeff_sub, comp_C_mul_X_coeff, coeff_C_mul]
    ring
  have htopRint :
      iteratedDifference j r 0 =
        iteratedDifference j f 0 * ((a : ℤ) ^ j - (a : ℤ) ^ k) := by
    exact_mod_cast htopR
  have hr := dvd_iteratedDifference (q : ℤ) r hdivr j 0
  rw [htopRint] at hr
  have ha := dvd_iteratedDifference (q : ℤ)
    (fun n : ℕ => (n : ℤ) ^ k - f n) (fun n => (hf n).2) j 0
  rw [iteratedDifference_sub, iteratedDifference_power_zero] at ha
  have hm := dvd_mul_of_dvd_left ha ((a : ℤ) ^ j - (a : ℤ) ^ k)
  have hs := dvd_add hm hr
  have he :
      ((powerCoefficient k j : ℤ) - iteratedDifference j f 0) *
          ((a : ℤ) ^ j - (a : ℤ) ^ k) +
        iteratedDifference j f 0 * ((a : ℤ) ^ j - (a : ℤ) ^ k) =
      (powerCoefficient k j : ℤ) * ((a : ℤ) ^ j - (a : ℤ) ^ k) := by ring
  rwa [he] at hs
theorem reductionModulus_scaling_difference {q k j : ℕ}
    (h : q ∣ reductionModulus k j) (a : ℕ) :
    (q : ℤ) ∣ (powerCoefficient k j : ℤ) * ((a : ℤ) ^ j - (a : ℤ) ^ k) :=
  reduction_scaling_difference ((hasIntegerPolynomialReduction_iff_dvd q k j).mpr h) a
end E345Port
end
section
namespace E345Port
def fixedDifference (k j a : ℕ) : ℕ :=
  Int.natAbs ((a : ℤ) ^ k - (a : ℤ) ^ j)
def fixedDifferenceDivisor (k j : ℕ) : ℕ :=
  (Finset.range (k + 3)).gcd (fixedDifference k j)
theorem dvd_fixedDifferenceDivisor_iff (q k j : ℕ) (hjk : j ≤ k) :
    q ∣ fixedDifferenceDivisor k j ↔ ∀ a : ℕ, q ∣ fixedDifference k j a := by
  constructor
  · intro h
    have hsample : ∀ a : ℕ, a ≤ k → (a : ZMod q) ^ k - (a : ZMod q) ^ j = 0 := by
      intro a ha
      have hd : q ∣ fixedDifference k j a :=
        (Finset.dvd_gcd_iff.mp h) a (Finset.mem_range.mpr (by omega))
      have hz : (q : ℤ) ∣ (a : ℤ) ^ k - (a : ℤ) ^ j :=
        Int.natCast_dvd.mpr hd
      have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) ^ k - (a : ℤ) ^ j) q).mpr hz
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast] using hc
    let f : ℕ → ZMod q := fun a => (a : ZMod q) ^ k - (a : ZMod q) ^ j
    have hcoeff : ∀ s : ℕ, iteratedDifference s f 0 = 0 := by
      intro s
      by_cases hs : s ≤ k
      · apply iteratedDifference_zero_of_prefix
        intro i hi
        simpa only [f, Nat.zero_add] using hsample i (hi.trans hs)
      · dsimp only [f]
        rw [iteratedDifference_sub, iteratedDifference_power_zero, iteratedDifference_power_zero]
        simp only [powerCoefficient_eq_zero (by omega : k < s),
          powerCoefficient_eq_zero (by omega : j < s), Nat.cast_zero, sub_self]
    have hvalue : ∀ a : ℕ, f a = 0 := by
      intro a
      rw [← newton_forward_formula f a]
      apply Finset.sum_eq_zero
      intro s _
      dsimp only
      rw [hcoeff, zero_mul]
    intro a
    apply Int.natCast_dvd.mp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) ^ k - (a : ℤ) ^ j) q).mp
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast] using hvalue a
  · intro h
    exact Finset.dvd_gcd_iff.mpr (fun a _ => h a)
theorem fixedDifferenceDivisor_pos {k j : ℕ} (hjk : j < k) :
    0 < fixedDifferenceDivisor k j := by
  apply Nat.pos_of_ne_zero
  intro hz
  have hd : fixedDifferenceDivisor k j ∣ fixedDifference k j 2 :=
    (dvd_fixedDifferenceDivisor_iff _ _ _ hjk.le).mp dvd_rfl 2
  rw [hz] at hd
  have heq : fixedDifference k j 2 = 0 := (zero_dvd_iff.mp hd)
  have hpow : (2 : ℤ) ^ j < (2 : ℤ) ^ k := pow_lt_pow_right₀ (by decide) hjk
  have hne : (2 : ℤ) ^ k - (2 : ℤ) ^ j ≠ 0 := sub_ne_zero.mpr hpow.ne'
  exact hne (Int.natAbs_eq_zero.mp heq)
theorem reduction_quotient_dvd_fixedDifference {q k j : ℕ}
    (hq : 0 < q) (h : q ∣ reductionModulus k j) (a : ℕ) :
    q / Nat.gcd q (powerCoefficient k j) ∣ fixedDifference k j a := by
  have hi := reductionModulus_scaling_difference h a
  have hn : q ∣ powerCoefficient k j * fixedDifference k j a := by
    have ha := Int.natCast_dvd.mp hi
    have he : (a : ℤ) ^ j - (a : ℤ) ^ k = -((a : ℤ) ^ k - (a : ℤ) ^ j) := by ring
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, he, Int.natAbs_neg,
      fixedDifference] using ha
  apply (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left q (powerCoefficient k j))
    (Nat.gcd_pos_of_pos_left _ hq)).mpr
  exact dvd_gcd_mul_of_dvd_mul hn
theorem reduction_quotient_dvd_fixedDivisor {q k j : ℕ}
    (hq : 0 < q) (h : q ∣ reductionModulus k j) :
    q / Nat.gcd q (powerCoefficient k j) ∣ fixedDifferenceDivisor k j := by
  apply Finset.dvd_gcd_iff.mpr
  intro a _
  exact reduction_quotient_dvd_fixedDifference hq h a
theorem reductionModulus_pos {k d : ℕ} (hd : d < k) :
    0 < reductionModulus k d := by
  apply Nat.pos_of_ne_zero
  intro hzero
  have hdiv := (dvd_reductionModulus_iff _ _ _).mp
    (dvd_rfl : reductionModulus k d ∣ reductionModulus k d) k hd
  exact Nat.factorial_ne_zero k (by
    simpa [hzero, powerCoefficient, Nat.stirlingSecond_self] using hdiv)
theorem reductionModulus_dvd_fixedProduct (k d : ℕ) (hd : d < k) :
    reductionModulus k d ∣ ∏ i ∈ Finset.range d, fixedDifferenceDivisor k (i + 1) := by
  revert hd
  induction d with
  | zero =>
    intro hk
    simp [reductionModulus_zero (by omega : 0 < k)]
  | succ d ih =>
    intro hdk
    have ihd := ih (by omega : d < k)
    let q := reductionModulus k (d + 1)
    have hq : 0 < q := reductionModulus_pos hdk
    have hquot := reduction_quotient_dvd_fixedDivisor hq
      (dvd_rfl : q ∣ reductionModulus k (d + 1))
    have hgcd : Nat.gcd q (powerCoefficient k (d + 1)) = reductionModulus k d := by
      rw [reductionModulus_step k d, Nat.gcd_comm]
    rw [hgcd] at hquot
    have hdiv : reductionModulus k d ∣ q :=
      reductionModulus_mono_dvd k (Nat.le_succ d)
    have hmul := Nat.mul_dvd_mul ihd hquot
    rw [Nat.mul_div_cancel' hdiv] at hmul
    simpa only [Finset.prod_range_succ] using hmul
end E345Port
end
section
namespace E345Port
theorem prime_sub_one_dvd_of_fixedDifferenceDivisor {p k j : ℕ}
    (hp : p.Prime) (hjk : j ≤ k) (h : p ∣ fixedDifferenceDivisor k j) :
    p - 1 ∣ k - j := by
  let : Fact p.Prime := ⟨hp⟩
  have hvalues : ∀ n : ℕ, (n : ZMod p) ^ k = (n : ZMod p) ^ j := by
    intro n
    have hn := (dvd_fixedDifferenceDivisor_iff p k j hjk).mp h n
    have hz : (p : ℤ) ∣ (n : ℤ) ^ k - (n : ℤ) ^ j := Int.natCast_dvd.mpr hn
    have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) ^ k - (n : ℤ) ^ j) p).mpr hz
    apply sub_eq_zero.mp
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast] using hc
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have horder : orderOf g = p - 1 := by
    have ho := orderOf_eq_card_of_forall_mem_zpowers hg
    simpa only [Nat.card_units, Nat.card_zmod] using ho
  have hkg : g ^ k = g ^ j := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, ZMod.natCast_zmod_val] using
      hvalues (g : ZMod p).val
  have hpow : g ^ (k - j) = 1 := by
    apply mul_right_cancel (b := g ^ j)
    rw [← pow_add, Nat.sub_add_cancel hjk, one_mul]
    exact hkg
  rw [← horder]
  exact orderOf_dvd_iff_pow_eq_one.mpr hpow
end E345Port
end
section
namespace E345Port
theorem fixedDifference_eq_nat_sub {k j a : ℕ} (ha : 1 ≤ a) (hjk : j ≤ k) :
    fixedDifference k j a = a ^ k - a ^ j := by
  have hpow : a ^ j ≤ a ^ k := Nat.pow_le_pow_right ha hjk
  have he : ((a ^ k - a ^ j : ℕ) : ℤ) = (a : ℤ) ^ k - (a : ℤ) ^ j := by
    rw [Int.natCast_sub hpow]
    simp only [Int.natCast_pow]
  rw [fixedDifference, ← he]
  exact Int.natAbs_natCast _
theorem nat_power_difference_factor (a : ℕ) {k j : ℕ} (hjk : j ≤ k) :
    a ^ k - a ^ j = a ^ j * (a ^ (k - j) - 1) := by
  rw [Nat.mul_sub_left_distrib, ← pow_add, mul_one]
  have he : j + (k - j) = k := by omega
  rw [he]
theorem prime_not_dvd_self_add_one {p : ℕ} (hp : p.Prime) : ¬p ∣ p + 1 := by
  intro h
  have hm := Nat.mod_eq_zero_of_dvd h
  simp only [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hp.one_lt] at hm
  omega
theorem fixedDifferenceDivisor_dvd_factored_value (a : ℕ) {k j : ℕ}
    (ha : 1 ≤ a) (hjk : j ≤ k) :
    fixedDifferenceDivisor k j ∣ a ^ j * (a ^ (k - j) - 1) := by
  have hd := (dvd_fixedDifferenceDivisor_iff _ _ _ hjk).mp
    (dvd_rfl : fixedDifferenceDivisor k j ∣ fixedDifferenceDivisor k j) a
  rwa [fixedDifference_eq_nat_sub ha hjk, nat_power_difference_factor a hjk] at hd
theorem fixedDifferenceDivisor_odd_multiplicity {p k j : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hjk : j ≤ k) :
    emultiplicity p (fixedDifferenceDivisor k j) ≤
      1 + emultiplicity p (k - j) := by
  have hn := prime_not_dvd_self_add_one hp
  have hmult := emultiplicity_le_emultiplicity_of_dvd_right
    (a := p) (fixedDifferenceDivisor_dvd_factored_value (p + 1) (by omega) hjk)
  rw [hp.emultiplicity_mul, hp.emultiplicity_pow, emultiplicity_eq_zero.mpr hn,
    mul_zero, zero_add] at hmult
  have hlift := Nat.emultiplicity_pow_sub_pow hp hodd
    (x := p + 1) (y := 1) (by simp) hn (k - j)
  simp only [one_pow, Nat.add_sub_cancel, hp.emultiplicity_self] at hlift
  rwa [hlift] at hmult
theorem five_power_sub_one_multiplicity (h : ℕ) :
    emultiplicity 2 (5 ^ h - 1 : ℕ) = 2 + emultiplicity 2 h := by
  have hpos : 0 < (5 : ℕ) ^ h := pow_pos (by decide) h
  have hlift := Int.two_pow_sub_pow' (x := 5) (y := 1) h (by decide) (by decide)
  have hfour : emultiplicity (2 : ℤ) (4 : ℤ) = 2 := by
    simpa using
      (emultiplicity_pow_self_of_prime Int.prime_two 2)
  have hnat : emultiplicity (2 : ℤ) (h : ℤ) = emultiplicity (2 : ℕ) h :=
    Int.natCast_emultiplicity 2 h
  have hleft :
      emultiplicity (2 : ℤ) ((5 : ℤ) ^ h - 1) =
        emultiplicity 2 (5 ^ h - 1 : ℕ) := by
    rw [← Int.natCast_emultiplicity 2 (5 ^ h - 1)]
    congr 1
    rw [Int.natCast_sub (by omega : 1 ≤ (5 : ℕ) ^ h), Int.natCast_pow]
    rfl
  rw [one_pow, show (5 : ℤ) - 1 = 4 by decide, hfour,
    hnat, hleft] at hlift
  exact hlift
theorem fixedDifferenceDivisor_two_multiplicity {k j : ℕ} (hjk : j ≤ k) :
    emultiplicity 2 (fixedDifferenceDivisor k j) ≤
      2 + emultiplicity 2 (k - j) := by
  have hmult := emultiplicity_le_emultiplicity_of_dvd_right
    (a := (2 : ℕ)) (fixedDifferenceDivisor_dvd_factored_value 5 (by decide) hjk)
  rw [Nat.prime_two.emultiplicity_mul, Nat.prime_two.emultiplicity_pow,
    emultiplicity_eq_zero.mpr (by decide : ¬(2 : ℕ) ∣ 5), mul_zero, zero_add,
    five_power_sub_one_multiplicity] at hmult
  exact hmult
theorem factorization_cast_eq_emultiplicity {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    (n.factorization p : ℕ∞) = emultiplicity p n := by
  rw [Nat.factorization_def n hp]
  exact padicValNat_eq_emultiplicity_of_ne_one hp.ne_one hn
theorem fixedDifferenceDivisor_factorization_le {p k j : ℕ}
    (hp : p.Prime) (hjk : j < k) :
    (fixedDifferenceDivisor k j).factorization p ≤
      (if p = 2 then 2 else 1) + (k - j).factorization p := by
  have hF := factorization_cast_eq_emultiplicity hp
    (Nat.ne_of_gt (fixedDifferenceDivisor_pos hjk))
  have hH := factorization_cast_eq_emultiplicity hp
    (by omega : k - j ≠ 0)
  by_cases ht : p = 2
  · subst p
    have hb := fixedDifferenceDivisor_two_multiplicity hjk.le
    rw [← hF, ← hH] at hb
    exact_mod_cast hb
  · have hodd : Odd p := Nat.odd_iff.mpr ((hp.eq_two_or_odd).resolve_left ht)
    have hb := fixedDifferenceDivisor_odd_multiplicity hp hodd hjk.le
    rw [← hF, ← hH] at hb
    simp only [ite_eq_right ht]
    exact_mod_cast hb
end E345Port
end
section
namespace E345Port
def shiftedPrimes (h : ℕ) : Finset ℕ :=
  (Finset.range (h + 2)).filter (fun p => p.Prime ∧ p - 1 ∣ h)
def shiftedPrimeProduct (h : ℕ) : ℕ :=
  ∏ p ∈ shiftedPrimes h, p
theorem shiftedPrimeProduct_pos (h : ℕ) : 0 < shiftedPrimeProduct h := by
  apply Finset.prod_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2.1.pos
theorem prime_dvd_shiftedPrimeProduct {p h : ℕ}
    (hp : p.Prime) (hh : 0 < h) (hdiv : p - 1 ∣ h) :
    p ∣ shiftedPrimeProduct h := by
  have hle : p - 1 ≤ h := Nat.le_of_dvd hh hdiv
  have hmem : p ∈ shiftedPrimes h :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hp.two_le; omega), hp, hdiv⟩
  exact Finset.dvd_prod_of_mem (fun p => p) hmem
theorem fixedDifferenceDivisor_dvd_shiftedPrimeBound {k j : ℕ} (hjk : j < k) :
    fixedDifferenceDivisor k j ∣
      2 * shiftedPrimeProduct (k - j) * (k - j) := by
  have hF : fixedDifferenceDivisor k j ≠ 0 := Nat.ne_of_gt (fixedDifferenceDivisor_pos hjk)
  have hH : k - j ≠ 0 := by omega
  have hD : shiftedPrimeProduct (k - j) ≠ 0 :=
    Nat.ne_of_gt (shiftedPrimeProduct_pos _)
  have h2D : 2 * shiftedPrimeProduct (k - j) ≠ 0 := mul_ne_zero (by decide) hD
  apply (Nat.factorization_le_iff_dvd hF (mul_ne_zero h2D hH)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hpf : p ∣ fixedDifferenceDivisor k j
    · have hpd : p ∣ shiftedPrimeProduct (k - j) :=
        prime_dvd_shiftedPrimeProduct hp (by omega)
          (prime_sub_one_dvd_of_fixedDifferenceDivisor hp hjk.le hpf)
      have hDp : 1 ≤ (shiftedPrimeProduct (k - j)).factorization p :=
        Nat.succ_le_of_lt (hp.factorization_pos_of_dvd hD hpd)
      have hb := fixedDifferenceDivisor_factorization_le hp hjk
      have hprod :
          (2 * shiftedPrimeProduct (k - j) * (k - j)).factorization p =
          (2 : ℕ).factorization p + (shiftedPrimeProduct (k - j)).factorization p +
            (k - j).factorization p := by
        simp only [Nat.factorization_mul h2D hH,
          Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hD, Finsupp.add_apply]
      rw [hprod]
      by_cases hp2 : p = 2
      · subst p
        rw [Nat.prime_two.factorization_self]
        change (fixedDifferenceDivisor k j).factorization 2 ≤
          2 + (k - j).factorization 2 at hb
        omega
      · simp only [ite_eq_right hp2] at hb
        omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpf]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _
theorem reductionModulus_dvd_shiftedPrimeBound (k d : ℕ) (hd : d < k) :
    reductionModulus k d ∣
      ∏ i ∈ Finset.range d,
        2 * shiftedPrimeProduct (k - (i + 1)) * (k - (i + 1)) := by
  apply (reductionModulus_dvd_fixedProduct k d hd).trans
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  exact fixedDifferenceDivisor_dvd_shiftedPrimeBound (by
    have := Finset.mem_range.mp hi
    omega)
end E345Port
end
section
namespace E345Port
open Finset Polynomial
noncomputable def geometricNat (n : ℕ) : ℕ[X] := ∑ j ∈ range n, X ^ j
noncomputable def flatQuotientNat (N : ℕ) (a : ℕ → ℕ) : ℕ[X] :=
  ∏ i ∈ range N, geometricNat (i + 1) ^ a i
noncomputable def flatQuotient (N : ℕ) (a : ℕ → ℕ) : ℤ[X] :=
  (flatQuotientNat N a).map (Nat.castRingHom ℤ)
noncomputable def flatPolynomial (N : ℕ) (a : ℕ → ℕ) : ℤ[X] :=
  ∏ i ∈ range N, (1 - X ^ (i + 1)) ^ a i
theorem geometricNat_map (n : ℕ) :
    (geometricNat n).map (Nat.castRingHom ℤ) = ∑ j ∈ range n, (X : ℤ[X]) ^ j := by
  simp [geometricNat, Polynomial.map_sum]
theorem flatQuotient_eq_product (N : ℕ) (a : ℕ → ℕ) :
    flatQuotient N a = ∏ i ∈ range N, (∑ j ∈ range (i + 1), (X : ℤ[X]) ^ j) ^ a i := by
  simp [flatQuotient, flatQuotientNat, Polynomial.map_prod, geometricNat_map]
theorem flatPolynomial_factor (N : ℕ) (a : ℕ → ℕ) :
    flatPolynomial N a = (1 - X) ^ weightMass N a * flatQuotient N a := by
  rw [flatPolynomial, flatQuotient_eq_product]
  calc
    (∏ i ∈ range N, (1 - (X : ℤ[X]) ^ (i + 1)) ^ a i) =
        ∏ i ∈ range N, ((1 - X) * ∑ j ∈ range (i + 1), X ^ j) ^ a i := by
      apply prod_congr rfl
      intro i _
      rw [mul_neg_geom_sum]
    _ = (∏ i ∈ range N, (1 - X) ^ a i) *
        ∏ i ∈ range N, (∑ j ∈ range (i + 1), X ^ j) ^ a i := by
      simp only [mul_pow, prod_mul_distrib]
    _ = _ := by rw [prod_pow_eq_pow_sum]; rfl
theorem flatPolynomial_coeff_zero (N : ℕ) (a : ℕ → ℕ) :
    (flatPolynomial N a).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [flatPolynomial, eval_prod]
theorem one_sub_X_pow_natDegree (i : ℕ) :
    (1 - (X : ℤ[X]) ^ (i + 1)).natDegree = i + 1 := by
  have heq : (1 - (X : ℤ[X]) ^ (i + 1)) = -(X ^ (i + 1) - C 1) := by simp
  rw [heq, natDegree_neg, natDegree_X_pow_sub_C]
theorem one_sub_X_pow_leadingCoeff (i : ℕ) :
    (1 - (X : ℤ[X]) ^ (i + 1)).leadingCoeff = -1 := by
  have heq : (1 - (X : ℤ[X]) ^ (i + 1)) = -(X ^ (i + 1) - C 1) := by simp
  rw [heq, leadingCoeff_neg, leadingCoeff_X_pow_sub_C (by omega)]
theorem flatPolynomial_leadingCoeff (N : ℕ) (a : ℕ → ℕ) :
    (flatPolynomial N a).leadingCoeff = (-1 : ℤ) ^ weightMass N a := by
  simp only [flatPolynomial, leadingCoeff_prod, leadingCoeff_pow,
    one_sub_X_pow_leadingCoeff, prod_pow_eq_pow_sum, weightMass]
theorem flatPolynomial_natDegree (N : ℕ) (a : ℕ → ℕ) :
    (flatPolynomial N a).natDegree = ∑ i ∈ range N, (i + 1) * a i := by
  rw [flatPolynomial, natDegree_prod]
  · apply sum_congr rfl
    intro i _
    rw [natDegree_pow, one_sub_X_pow_natDegree, Nat.mul_comm]
  · intro i _
    apply pow_ne_zero
    intro h
    have hc : (1 - (X : ℤ[X]) ^ (i + 1)).coeff 0 = 1 := by simp
    rw [h, coeff_zero] at hc
    exact zero_ne_one hc
theorem flatPolynomial_natDegree_le (N : ℕ) (a : ℕ → ℕ) :
    (flatPolynomial N a).natDegree ≤ N * weightMass N a := by
  rw [flatPolynomial_natDegree, weightMass, mul_sum]
  apply sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_right (a i) (mem_range.mp hi)
end E345Port
end
section
namespace E345Port
open Finset Polynomial
noncomputable def sequenceShift (R : Type*) [CommRing R] : Module.End R (ℕ → R) where
  toFun f n := f (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
noncomputable def shiftAction {R : Type*} [CommRing R] (p : R[X]) :
    Module.End R (ℕ → R) := aeval (sequenceShift R) p
theorem sequenceShift_pow {R : Type*} [CommRing R] (f : ℕ → R) (h n : ℕ) :
    ((sequenceShift R) ^ h) f n = f (n + h) := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((sequenceShift R) ^ h) f (n + 1) = f (n + (h + 1))
    rw [ih]
    congr 1
    omega
theorem shiftAction_mul {R : Type*} [CommRing R] (p q : R[X]) (f : ℕ → R) :
    shiftAction (p * q) f = shiftAction p (shiftAction q f) := by
  simp only [shiftAction, map_mul, Module.End.mul_apply]
theorem shiftAction_add {R : Type*} [CommRing R] (p q : R[X]) (f : ℕ → R) :
    shiftAction (p + q) f = shiftAction p f + shiftAction q f := by
  simp only [shiftAction, map_add, LinearMap.add_apply]
theorem shiftAction_sum {R : Type*} [CommRing R] (p : R[X]) (f : ℕ → R) (n : ℕ) :
    shiftAction p f n = ∑ i ∈ range (p.natDegree + 1), p.coeff i * f (n + i) := by
  rw [shiftAction, aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, sequenceShift_pow]
theorem shiftAction_sum_of_degree_lt {R : Type*} [CommRing R] (p : R[X])
    (f : ℕ → R) {D : ℕ} (hD : p.natDegree < D) (n : ℕ) :
    shiftAction p f n = ∑ i ∈ range D, p.coeff i * f (n + i) := by
  rw [shiftAction, aeval_eq_sum_range' hD]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, sequenceShift_pow]
theorem shiftAction_zero_sequence {R : Type*} [CommRing R] (p : R[X]) :
    shiftAction p (0 : ℕ → R) = 0 := map_zero _
theorem shiftAction_X_sub_one {R : Type*} [CommRing R] (f : ℕ → R) :
    shiftAction (X - 1 : R[X]) f = difference f := by
  funext n
  simp only [shiftAction, map_sub, aeval_X, map_one, LinearMap.sub_apply,
    Module.End.one_apply, Pi.sub_apply, difference]
  rfl
theorem shiftAction_difference_power {R : Type*} [CommRing R] (f : ℕ → R) (s : ℕ) :
    shiftAction ((X - 1 : R[X]) ^ s) f = iteratedDifference s f := by
  induction s with
  | zero => simp [shiftAction, iteratedDifference]
  | succ s ih =>
    rw [pow_succ', shiftAction_mul, shiftAction_X_sub_one, ih]
    rfl
theorem shiftAction_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (p : R[X]) (f : ℕ → R) (n : ℕ) :
    shiftAction (p.map φ) (fun i => φ (f i)) n = φ (shiftAction p f n) := by
  rw [shiftAction_sum_of_degree_lt (p.map φ) _
      ((natDegree_map_le).trans_lt (Nat.lt_succ_self p.natDegree)),
    shiftAction_sum, map_sum]
  apply sum_congr rfl
  intro i _
  rw [coeff_map, map_mul]
theorem shiftAction_annihilates_polynomial {p g : ℚ[X]} {s : ℕ}
    (hdiv : (X - 1 : ℚ[X]) ^ s ∣ p) (hg : g.natDegree < s) :
    shiftAction p (fun n : ℕ => g.eval (n : ℚ)) = 0 := by
  have hdiff : shiftAction ((X - 1 : ℚ[X]) ^ s) (fun n : ℕ => g.eval (n : ℚ)) = 0 := by
    rw [shiftAction_difference_power]
    funext n
    exact polynomial_iteratedDifference_zero g le_rfl hg n
  obtain ⟨Q, hQ⟩ := hdiv
  rw [hQ, mul_comm, shiftAction_mul, hdiff, shiftAction_zero_sequence]
theorem X_sub_one_power_dvd_flatPolynomial (N : ℕ) (a : ℕ → ℕ) :
    ((X - 1 : ℤ[X]) ^ weightMass N a) ∣ flatPolynomial N a := by
  refine ⟨(C (-1)) ^ weightMass N a * flatQuotient N a, ?_⟩
  rw [flatPolynomial_factor]
  have heq : (1 - X : ℤ[X]) = C (-1) * (X - 1) := by simp
  rw [heq, mul_pow]
  ring
theorem flatPolynomial_annihilates (N : ℕ) (a : ℕ → ℕ) (g : ℚ[X])
    (hg : g.natDegree < weightMass N a) :
    shiftAction ((flatPolynomial N a).map (Int.castRingHom ℚ))
      (fun n : ℕ => g.eval (n : ℚ)) = 0 := by
  apply shiftAction_annihilates_polynomial (s := weightMass N a) _ hg
  have h := Polynomial.map_dvd (Int.castRingHom ℚ) (X_sub_one_power_dvd_flatPolynomial N a)
  simpa using h
theorem iteratedDifference_power_vanish {R : Type*} [Ring R] (k s : ℕ) (hks : k < s) :
    iteratedDifference s (fun n : ℕ => (n : R) ^ k) = 0 := by
  have heq : (fun n : ℕ => (n : R) ^ k) =
      newtonEval (fun j => (powerCoefficient k j : R)) := by
    funext n
    exact (newtonEval_powerCoefficient k n).symm
  rw [heq, iteratedDifference_newtonEval]
  funext n
  apply Finset.sum_eq_zero
  intro j _
  dsimp only
  rw [powerCoefficient_eq_zero (by omega), Nat.cast_zero, zero_mul]
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem weighted_sum_square_le {ι : Type*} (S : Finset ι) (w e : ι → ℝ) :
    (∑ i ∈ S, w i * e i) ^ 2 ≤
      (∑ i ∈ S, |w i|) * ∑ i ∈ S, |w i| * e i ^ 2 := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (fun i _ => abs_nonneg (w i))
    (fun i _ => mul_nonneg (abs_nonneg (w i)) (sq_nonneg (e i)))
  intro i _
  rw [mul_pow, ← sq_abs (w i)]
  ring_nf
  exact le_rfl
theorem shifted_nonnegative_sum_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    {T X h : ℕ} (hTX : T + h ≤ X) :
    (∑ n ∈ range T, f (n + h)) ≤ ∑ n ∈ range X, f n := by
  classical
  let S := (range T).image (fun n => n + h)
  have hsub : S ⊆ range X := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    apply mem_range.mpr
    have := mem_range.mp hj
    omega
  calc
    (∑ n ∈ range T, f (n + h)) = ∑ n ∈ S, f n := by
      rw [show S = (range T).image (fun n => n + h) from rfl, sum_image]
      intro a _ b _ hab
      exact Nat.add_right_cancel hab
    _ ≤ ∑ n ∈ range X, f n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)
theorem convolution_energy_le (w e : ℕ → ℝ) (D T X : ℕ) (hTX : T + D ≤ X) :
    (∑ n ∈ range T, (∑ h ∈ range (D + 1), w h * e (n + h)) ^ 2) ≤
      (∑ h ∈ range (D + 1), |w h|) ^ 2 * ∑ n ∈ range X, e n ^ 2 := by
  let W := ∑ h ∈ range (D + 1), |w h|
  have hW : 0 ≤ W := sum_nonneg (fun h _ => abs_nonneg (w h))
  calc
    (∑ n ∈ range T, (∑ h ∈ range (D + 1), w h * e (n + h)) ^ 2) ≤
        ∑ n ∈ range T, W * ∑ h ∈ range (D + 1), |w h| * e (n + h) ^ 2 := by
      apply sum_le_sum
      intro n _
      exact weighted_sum_square_le _ _ _
    _ = W * ∑ h ∈ range (D + 1), |w h| * ∑ n ∈ range T, e (n + h) ^ 2 := by
      rw [← mul_sum, sum_comm]
      congr 1
      apply sum_congr rfl
      intro h _
      rw [mul_sum]
    _ ≤ W * ∑ h ∈ range (D + 1), |w h| * ∑ n ∈ range X, e n ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hW
      apply sum_le_sum
      intro h hh
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact shifted_nonnegative_sum_le (fun n => e n ^ 2) (fun n => sq_nonneg _)
        (by have := mem_range.mp hh; omega)
    _ = _ := by rw [← sum_mul]; dsimp only [W]; ring
theorem integer_nonzero_count_le_energy (r : ℕ → ℤ) (T : ℕ) :
    (((range T).filter (fun n => r n ≠ 0)).card : ℝ) ≤
      ∑ n ∈ range T, (r n : ℝ) ^ 2 := by
  classical
  let B := (range T).filter (fun n => r n ≠ 0)
  calc
    (B.card : ℝ) = ∑ _n ∈ B, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ B, (r n : ℝ) ^ 2 := by
      apply sum_le_sum
      intro n hn
      have hr : r n ≠ 0 := (mem_filter.mp hn).2
      have hs : (1 : ℤ) ≤ r n ^ 2 := by
        have := sq_pos_of_ne_zero hr
        omega
      exact_mod_cast hs
    _ ≤ ∑ n ∈ range T, (r n : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => sq_nonneg _)
noncomputable def coefficientL1 (p : ℤ[X]) : ℝ :=
  ∑ h ∈ range (p.natDegree + 1), |(p.coeff h : ℝ)|
theorem coefficientL1_nonneg (p : ℤ[X]) : 0 ≤ coefficientL1 p :=
  sum_nonneg (fun _ _ => abs_nonneg _)
theorem shiftAction_error (p : ℤ[X]) (f : ℕ → ℝ) (m : ℕ → ℤ) (n : ℕ)
    (han : shiftAction (p.map (Int.castRingHom ℝ)) f n = 0) :
    shiftAction (p.map (Int.castRingHom ℝ)) (fun j => f j - (m j : ℝ)) n =
      -(shiftAction p m n : ℝ) := by
  have heq := congrArg (fun g : ℕ → ℝ => g n)
    ((shiftAction (p.map (Int.castRingHom ℝ))).map_sub f (fun j => (m j : ℝ)))
  change shiftAction (p.map (Int.castRingHom ℝ)) (fun j => f j - (m j : ℝ)) n =
    shiftAction (p.map (Int.castRingHom ℝ)) f n -
      shiftAction (p.map (Int.castRingHom ℝ)) (fun j => (m j : ℝ)) n at heq
  have hmap : shiftAction (p.map (Int.castRingHom ℝ)) (fun j => (m j : ℝ)) n =
      (shiftAction p m n : ℝ) := shiftAction_map (Int.castRingHom ℝ) p m n
  rw [han, hmap, zero_sub] at heq
  exact heq
theorem recurrence_residual_count_bound (p : ℤ[X]) (f : ℕ → ℝ) (m : ℕ → ℤ)
    (T X : ℕ) (hTX : T + p.natDegree ≤ X)
    (han : ∀ n < T, shiftAction (p.map (Int.castRingHom ℝ)) f n = 0) :
    (((range T).filter (fun n => shiftAction p m n ≠ 0)).card : ℝ) ≤
      coefficientL1 p ^ 2 * ∑ n ∈ range X, (f n - (m n : ℝ)) ^ 2 := by
  let e := fun n => f n - (m n : ℝ)
  have hres (n : ℕ) (hn : n < T) :
      (shiftAction p m n : ℝ) ^ 2 =
        (∑ h ∈ range (p.natDegree + 1), (p.coeff h : ℝ) * e (n + h)) ^ 2 := by
    have he := shiftAction_error p f m n (han n hn)
    rw [shiftAction_sum_of_degree_lt (p.map (Int.castRingHom ℝ)) _
      ((natDegree_map_le).trans_lt (Nat.lt_succ_self p.natDegree))] at he
    simp only [coeff_map, Int.coe_castRingHom] at he
    have hs := congrArg (fun x : ℝ => x ^ 2) he
    simpa only [neg_sq] using hs.symm
  calc
    (((range T).filter (fun n => shiftAction p m n ≠ 0)).card : ℝ) ≤
        ∑ n ∈ range T, (shiftAction p m n : ℝ) ^ 2 := integer_nonzero_count_le_energy _ _
    _ = ∑ n ∈ range T,
        (∑ h ∈ range (p.natDegree + 1), (p.coeff h : ℝ) * e (n + h)) ^ 2 := by
      apply sum_congr rfl
      intro n hn
      exact hres n (mem_range.mp hn)
    _ ≤ coefficientL1 p ^ 2 * ∑ n ∈ range X, e n ^ 2 :=
      convolution_energy_le _ _ _ _ _ hTX
end E345Port
end
section
namespace E345Port
open Finset Complex
open scoped ComplexConjugate
noncomputable def discreteGram {I A : Type*} (S : Finset A)
    (v : I → A → ℂ) (i j : I) : ℂ :=
  ∑ n ∈ S, conj (v i n) * v j n
theorem complex_sq_norm_re (z : ℂ) : ‖z‖ ^ 2 = (conj z * z).re := by
  rw [Complex.conj_mul']
  simp only [← ofReal_pow, ofReal_re]
theorem discrete_energy_gram_identity {I A : Type*} [Fintype I]
    (S : Finset A) (v : I → A → ℂ) (c : I → ℂ) :
    (∑ n ∈ S, ‖∑ i, c i * v i n‖ ^ 2) =
      ∑ i, ∑ j, (conj (c i) * c j * discreteGram S v i j).re := by
  simp_rw [complex_sq_norm_re, map_sum, map_mul, sum_mul, mul_sum, re_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  unfold discreteGram
  rw [mul_sum, re_sum]
  apply sum_congr rfl
  intro n _
  congr 1
  ring
end E345Port
end
section
namespace E345Port
open Finset
theorem unit_geometric_sum_norm_le (z : ℂ) (hz : ‖z‖ = 1)
    (δ : ℝ) (hδ : 0 < δ) (hsep : δ ≤ ‖z - 1‖) (L : ℕ) :
    ‖∑ n ∈ range L, z ^ n‖ ≤ 2 / δ := by
  have hne : z ≠ 1 := by
    intro heq
    rw [heq, sub_self, norm_zero] at hsep
    linarith
  rw [geom_sum_eq hne, norm_div]
  have hnum : ‖z ^ L - 1‖ ≤ 2 := by
    have h := norm_sub_le (z ^ L) (1 : ℂ)
    simpa only [norm_pow, hz, one_pow, norm_one, one_add_one_eq_two] using h
  exact div_le_div₀ (by positivity) hnum hδ hsep
theorem oscillatory_sum_norm_le_variation (a : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ = 1)
    (δ : ℝ) (hδ : 0 < δ) (hsep : δ ≤ ‖z - 1‖) (L : ℕ) :
    ‖∑ n ∈ range L, a n * z ^ n‖ ≤
      (‖a (L - 1)‖ + ∑ n ∈ range (L - 1), ‖a (n + 1) - a n‖) * (2 / δ) := by
  have hAbel := sum_range_by_parts a (fun n => z ^ n) L
  simp only [smul_eq_mul] at hAbel
  rw [hAbel]
  calc
    _ ≤ ‖a (L - 1) * ∑ n ∈ range L, z ^ n‖ +
        ‖∑ n ∈ range (L - 1), (a (n + 1) - a n) * ∑ j ∈ range (n + 1), z ^ j‖ :=
      norm_sub_le _ _
    _ ≤ ‖a (L - 1)‖ * (2 / δ) +
        ∑ n ∈ range (L - 1), ‖a (n + 1) - a n‖ * (2 / δ) := by
      apply add_le_add
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (unit_geometric_sum_norm_le z hz δ hδ hsep L) (norm_nonneg _)
      · refine (norm_sum_le _ _).trans ?_
        apply sum_le_sum
        intro n _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (unit_geometric_sum_norm_le z hz δ hδ hsep (n + 1))
          (norm_nonneg _)
    _ = _ := by rw [← sum_mul, add_mul]
theorem oscillatory_sum_norm_le_of_step_bound (a : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ = 1)
    (δ : ℝ) (hδ : 0 < δ) (hsep : δ ≤ ‖z - 1‖)
    (L : ℕ) (hL : 0 < L) (B V : ℝ) (hV : 0 ≤ V)
    (hB : ‖a (L - 1)‖ ≤ B)
    (hstep : ∀ n < L - 1, ‖a (n + 1) - a n‖ ≤ V / L) :
    ‖∑ n ∈ range L, a n * z ^ n‖ ≤ (B + V) * (2 / δ) := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hsum : (∑ n ∈ range (L - 1), ‖a (n + 1) - a n‖) ≤ V := by
    calc
      _ ≤ ∑ _n ∈ range (L - 1), V / L :=
        sum_le_sum (fun n hn => hstep n (mem_range.mp hn))
      _ = ((L - 1 : ℕ) : ℝ) * (V / L) := by simp
      _ ≤ (L : ℝ) * (V / L) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hV hLR.le)
        exact_mod_cast Nat.sub_le L 1
      _ = V := by field_simp
  exact (oscillatory_sum_norm_le_variation a z hz δ hδ hsep L).trans
    (mul_le_mul_of_nonneg_right (add_le_add hB hsum) (div_nonneg (by norm_num) hδ.le))
theorem product_step_norm_le (a b : ℕ → ℂ) (n : ℕ) :
    ‖a (n + 1) * b (n + 1) - a n * b n‖ ≤
      ‖a (n + 1)‖ * ‖b (n + 1) - b n‖ + ‖b n‖ * ‖a (n + 1) - a n‖ := by
  have heq : a (n + 1) * b (n + 1) - a n * b n =
      a (n + 1) * (b (n + 1) - b n) + b n * (a (n + 1) - a n) := by ring
  rw [heq]
  simpa only [norm_mul] using norm_add_le
    (a (n + 1) * (b (n + 1) - b n)) (b n * (a (n + 1) - a n))
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem exists_block_avoiding (B : Finset ℕ) (T : ℕ) :
    ∃ a : ℕ, a + T / (B.card + 1) ≤ T ∧
      ∀ j < T / (B.card + 1), a + j ∉ B := by
  classical
  let L := T / (B.card + 1)
  by_cases hL : L = 0
  · refine ⟨0, ?_, ?_⟩
    · change 0 + L ≤ T
      omega
    · intro j hj
      change j < L at hj
      omega
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL
  have hex : ∃ i ∈ range (B.card + 1), ∀ j < L, i * L + j ∉ B := by
    by_contra h
    push Not at h
    have hsub : range (B.card + 1) ⊆ B.image (fun n => n / L) := by
      intro i hi
      obtain ⟨j, hj, hB⟩ := h i hi
      apply mem_image.mpr
      refine ⟨i * L + j, hB, ?_⟩
      rw [Nat.mul_comm i L, Nat.mul_add_div hLpos,
        Nat.div_eq_of_lt hj, Nat.add_zero]
    have hc := card_le_card hsub
    have hi := card_image_le (s := B) (f := fun n => n / L)
    rw [card_range] at hc
    omega
  obtain ⟨i, hi, hfree⟩ := hex
  refine ⟨i * L, ?_, hfree⟩
  have hi' : i + 1 ≤ B.card + 1 := mem_range.mp hi
  have hm := Nat.mul_le_mul_right L hi'
  have ht := Nat.div_mul_le_self T (B.card + 1)
  change L * (B.card + 1) ≤ T at ht
  change i * L + L ≤ T
  nlinarith
theorem real_div_badcount_lower (T b : ℕ) (E : ℝ) (hb : (b : ℝ) ≤ E) :
    (T : ℝ) / (E + 1) - 1 ≤ ((T / (b + 1) : ℕ) : ℝ) := by
  have hE : 0 < E + 1 := by
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    linarith
  have hrem := Nat.mod_lt T (by omega : 0 < b + 1)
  have hsplit := Nat.mod_add_div T (b + 1)
  have hTnat : T < (b + 1) * (T / (b + 1) + 1) := by nlinarith
  have hTR : (T : ℝ) < ((b : ℝ) + 1) * (((T / (b + 1) : ℕ) : ℝ) + 1) := by
    exact_mod_cast hTnat
  have hmul : ((b : ℝ) + 1) * (((T / (b + 1) : ℕ) : ℝ) + 1) ≤
      (E + 1) * (((T / (b + 1) : ℕ) : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hdiv : (T : ℝ) / (E + 1) < ((T / (b + 1) : ℕ) : ℝ) + 1 :=
    (div_lt_iff₀ hE).mpr (by nlinarith)
  linarith
theorem exists_zero_run_of_badcount (r : ℕ → ℤ) (T : ℕ) (E : ℝ)
    (hB : (((range T).filter (fun n => r n ≠ 0)).card : ℝ) ≤ E) :
    ∃ a L : ℕ, a + L ≤ T ∧ (T : ℝ) / (E + 1) - 1 ≤ (L : ℝ) ∧
      ∀ j < L, r (a + j) = 0 := by
  classical
  let B := (range T).filter (fun n => r n ≠ 0)
  obtain ⟨a, hbound, hfree⟩ := exists_block_avoiding B T
  refine ⟨a, T / (B.card + 1), hbound, real_div_badcount_lower T B.card E hB, ?_⟩
  intro j hj
  by_contra hr
  apply hfree j hj
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), hr⟩
end E345Port
end
section
namespace E345Port
open Finset Polynomial
noncomputable def polynomialRecurrence (p : ℤ[X]) : LinearRecurrence ℤ where
  order := p.natDegree
  coeffs i := -p.leadingCoeff * p.coeff i
theorem polynomialRecurrence_sum (p : ℤ[X]) (f : ℕ → ℤ) (n : ℕ) :
    (∑ i : Fin (polynomialRecurrence p).order, (polynomialRecurrence p).coeffs i * f (n + i)) =
      -p.leadingCoeff * ∑ i ∈ range p.natDegree, p.coeff i * f (n + i) := by
  change (∑ i : Fin p.natDegree, (-p.leadingCoeff * p.coeff i) * f (n + i)) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => (-p.leadingCoeff * p.coeff i) * f (n + i))]
  simp only [mul_assoc, mul_sum]
theorem shiftAction_last (p : ℤ[X]) (f : ℕ → ℤ) (n : ℕ) :
    shiftAction p f n =
      (∑ i ∈ range p.natDegree, p.coeff i * f (n + i)) + p.leadingCoeff * f (n + p.natDegree) := by
  rw [shiftAction_sum, sum_range_succ, coeff_natDegree]
theorem polynomialRecurrence_iff (p : ℤ[X]) (hp : p.leadingCoeff ^ 2 = 1)
    (f : ℕ → ℤ) :
    (polynomialRecurrence p).IsSolution f ↔ shiftAction p f = 0 := by
  constructor
  · intro h
    funext n
    rw [shiftAction_last]
    have hn := h n
    rw [polynomialRecurrence_sum] at hn
    change f (n + p.natDegree) = _ at hn
    rw [hn]
    dsimp only [Pi.zero_apply]
    linear_combination -(∑ i ∈ range p.natDegree, p.coeff i * f (n + i)) * hp
  · intro h n
    rw [polynomialRecurrence_sum]
    change f (n + p.natDegree) = _
    have hn := congrFun h n
    rw [shiftAction_last] at hn
    dsimp only [Pi.zero_apply] at hn
    linear_combination p.leadingCoeff * hn - f (n + p.natDegree) * hp
theorem shiftAction_translate (p : ℤ[X]) (f : ℕ → ℤ) (a n : ℕ) :
    shiftAction p (fun j => f (a + j)) n = shiftAction p f (a + n) := by
  simp only [shiftAction_sum, Nat.add_assoc]
theorem local_solution_agrees_mkSol (p : ℤ[X]) (hp : p.leadingCoeff ^ 2 = 1)
    (m : ℕ → ℤ) (L : ℕ) (hrec : ∀ n < L, shiftAction p m n = 0) :
    ∀ j < p.natDegree + L,
      (polynomialRecurrence p).mkSol (fun i => m i) j = m j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases hsmall : j < p.natDegree
    · exact (polynomialRecurrence p).mkSol_eq_init (fun i => m i) ⟨j, hsmall⟩
    have hD : p.natDegree ≤ j := Nat.le_of_not_gt hsmall
    have hstart : j - p.natDegree < L := by omega
    have hm := hrec (j - p.natDegree) hstart
    rw [shiftAction_last, Nat.sub_add_cancel hD] at hm
    have hvalue : m j = -p.leadingCoeff *
        ∑ i ∈ range p.natDegree, p.coeff i * m (j - p.natDegree + i) := by
      linear_combination p.leadingCoeff * hm - m j * hp
    have hf := (polynomialRecurrence p).is_sol_mkSol (fun i => m i) (j - p.natDegree)
    rw [polynomialRecurrence_sum] at hf
    simp only [polynomialRecurrence, Nat.sub_add_cancel hD] at hf
    have hf' : (polynomialRecurrence p).mkSol (fun i => m i) j =
        -p.leadingCoeff * ∑ i ∈ range p.natDegree,
          p.coeff i * (polynomialRecurrence p).mkSol (fun i => m i) (j - p.natDegree + i) := hf
    rw [hf', hvalue]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hij : j - p.natDegree + i < j := by
      have := mem_range.mp hi
      omega
    rw [ih _ hij (by omega)]
noncomputable def prependRecurrence (p : ℤ[X]) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => -(∑ i ∈ range p.natDegree, p.coeff (i + 1) * f i)
  | n + 1 => f n
theorem prependRecurrence_solution (p : ℤ[X]) (hp : p.coeff 0 = 1)
    (f : ℕ → ℤ) (hf : shiftAction p f = 0) :
    shiftAction p (prependRecurrence p f) = 0 := by
  funext n
  cases n with
  | zero =>
    rw [shiftAction_sum, sum_range_succ']
    simp [hp, prependRecurrence]
  | succ n =>
    have hn := congrFun hf n
    simpa only [shiftAction_sum, Nat.succ_add, prependRecurrence, Pi.zero_apply] using hn
theorem exists_unshifted_recurrence (p : ℤ[X]) (hp : p.coeff 0 = 1)
    (f : ℕ → ℤ) (hf : shiftAction p f = 0) (a : ℕ) :
    ∃ g : ℕ → ℤ, shiftAction p g = 0 ∧ ∀ n, g (a + n) = f n := by
  induction a with
  | zero => exact ⟨f, hf, fun n => by simp⟩
  | succ a ih =>
    obtain ⟨g, hg, hmatch⟩ := ih
    refine ⟨prependRecurrence p g, prependRecurrence_solution p hp g hg, ?_⟩
    intro n
    simpa only [Nat.succ_add, prependRecurrence] using hmatch n
theorem exists_integral_recurrence_extension (p : ℤ[X])
    (hp0 : p.coeff 0 = 1) (hpD : p.leadingCoeff ^ 2 = 1)
    (m : ℕ → ℤ) (a L : ℕ) (hrec : ∀ n < L, shiftAction p m (a + n) = 0) :
    ∃ g : ℕ → ℤ, shiftAction p g = 0 ∧
      ∀ j < p.natDegree + L, g (a + j) = m (a + j) := by
  let init : Fin (polynomialRecurrence p).order → ℤ := fun i => m (a + i)
  let f := (polynomialRecurrence p).mkSol init
  have hf : shiftAction p f = 0 :=
    (polynomialRecurrence_iff p hpD f).mp ((polynomialRecurrence p).is_sol_mkSol init)
  obtain ⟨g, hg, hmatch⟩ := exists_unshifted_recurrence p hp0 f hf a
  refine ⟨g, hg, ?_⟩
  intro j hj
  rw [hmatch]
  exact local_solution_agrees_mkSol p hpD (fun n => m (a + n)) L
    (fun n hn => by rw [shiftAction_translate]; exact hrec n hn) j hj
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem zero_of_recurrence_initial {R : Type*} [CommRing R]
    (p : R[X]) (D : ℕ) (hdegree : p.natDegree ≤ D) (hunit : p.coeff D ^ 2 = 1)
    (f : ℕ → R) (hrec : shiftAction p f = 0) (hinit : ∀ n < D, f n = 0) :
    f = 0 := by
  funext n
  change f n = 0
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < D
    · exact hinit n hn
    have hDn : D ≤ n := Nat.le_of_not_gt hn
    have hr := congrFun hrec (n - D)
    rw [shiftAction_sum_of_degree_lt p f (by omega : p.natDegree < D + 1),
      sum_range_succ, Nat.sub_add_cancel hDn] at hr
    have hs : (∑ i ∈ range D, p.coeff i * f (n - D + i)) = 0 := by
      apply sum_eq_zero
      intro i hi
      have hij : n - D + i < n := by have := mem_range.mp hi; omega
      rw [ih _ hij, mul_zero]
    rw [hs, zero_add] at hr
    change p.coeff D * f n = 0 at hr
    calc
      f n = p.coeff D ^ 2 * f n := by rw [hunit, one_mul]
      _ = p.coeff D * (p.coeff D * f n) := by ring
      _ = 0 := by rw [hr, mul_zero]
theorem eq_of_recurrence_initial {R : Type*} [CommRing R]
    (p : R[X]) (D : ℕ) (hdegree : p.natDegree ≤ D) (hunit : p.coeff D ^ 2 = 1)
    (f g : ℕ → R) (hf : shiftAction p f = 0) (hg : shiftAction p g = 0)
    (hinit : ∀ n < D, f n = g n) : f = g := by
  have hr : shiftAction p (f - g) = 0 := by rw [map_sub, hf, hg, sub_self]
  have hz := zero_of_recurrence_initial p D hdegree hunit (f - g) hr
    (fun n hn => by simp [hinit n hn])
  exact sub_eq_zero.mp hz
theorem recurrence_congruence (p : ℤ[X]) (hunit : p.leadingCoeff ^ 2 = 1)
    (q : ℕ) (f g : ℕ → ℤ) (hf : shiftAction p f = 0)
    (hg : ∀ n, (q : ℤ) ∣ shiftAction p g n)
    (hinit : ∀ n < p.natDegree, (q : ℤ) ∣ f n - g n) :
    ∀ n, (q : ℤ) ∣ f n - g n := by
  let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
  have hfmap : shiftAction (p.map φ) (fun n => φ (f n)) = 0 := by
    funext n
    rw [shiftAction_map]
    have hn := congrFun hf n
    rw [hn]
    simp
  have hgmap : shiftAction (p.map φ) (fun n => φ (g n)) = 0 := by
    funext n
    rw [shiftAction_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (hg n)
  have hunitmap : (p.map φ).coeff p.natDegree ^ 2 = 1 := by
    rw [coeff_map, coeff_natDegree, ← map_pow, hunit, map_one]
  have hsame := eq_of_recurrence_initial (p.map φ) p.natDegree natDegree_map_le hunitmap
    (fun n => φ (f n)) (fun n => φ (g n)) hfmap hgmap (fun n hn => by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (hinit n hn)
      change φ (f n - g n) = 0 at hz
      rw [map_sub] at hz
      exact sub_eq_zero.mp hz)
  intro n
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
  change φ (f n - g n) = 0
  rw [map_sub, congrFun hsame n, sub_self]
noncomputable def generatedRecurrence (p : ℤ[X])
    (init : Fin p.natDegree → ℤ) : ℕ → ℤ :=
  (polynomialRecurrence p).mkSol init
theorem generatedRecurrence_solution (p : ℤ[X]) (hunit : p.leadingCoeff ^ 2 = 1)
    (init : Fin p.natDegree → ℤ) : shiftAction p (generatedRecurrence p init) = 0 :=
  (polynomialRecurrence_iff p hunit _).mp ((polynomialRecurrence p).is_sol_mkSol init)
theorem generatedRecurrence_initial (p : ℤ[X]) (init : Fin p.natDegree → ℤ)
    (i : Fin p.natDegree) : generatedRecurrence p init i = init i :=
  (polynomialRecurrence p).mkSol_eq_init init i
theorem generated_power_congruence (p : ℤ[X]) (hunit : p.leadingCoeff ^ 2 = 1)
    (q k : ℕ) (hpower : ∀ n, (q : ℤ) ∣ shiftAction p (fun j : ℕ => (j : ℤ) ^ k) n) :
    ∀ n, (q : ℤ) ∣ generatedRecurrence p (fun i => (i : ℤ) ^ k) n - (n : ℤ) ^ k := by
  apply recurrence_congruence p hunit q _ _ (generatedRecurrence_solution p hunit _) hpower
  intro n hn
  have hinit := generatedRecurrence_initial p (fun i => (i : ℤ) ^ k) ⟨n, hn⟩
  simpa only [hinit, sub_self] using (dvd_zero (q : ℤ))
end E345Port
end
section
namespace E345Port
open Polynomial
theorem isCoprime_linear_of_eval_unit {R : Type*} [CommRing R]
    (Q : R[X]) (x : R) (hunit : IsUnit (Q.eval x)) :
    IsCoprime (X - C x) Q := by
  obtain ⟨u, hu⟩ := hunit
  have hdiv : (X - C x) ∣ Q - C (Q.eval x) := X_sub_C_dvd_sub_C_eval
  obtain ⟨S, hS⟩ := hdiv
  have hQ : Q = (X - C x) * S + C (Q.eval x) := sub_eq_iff_eq_add.mp hS
  let b : R := ↑(u⁻¹)
  refine ⟨-C b * S, C b, ?_⟩
  calc
    (-C b * S) * (X - C x) + C b * Q =
        C b * C (Q.eval x) := by
      conv_lhs => rw [hQ]
      ring
    _ = 1 := by rw [← hu, ← map_mul]; simp [b]
theorem cancel_unit_factor_on_polynomial_sequence {R : Type*} [CommRing R]
    (P Q : R[X]) (f : ℕ → R) (s : ℕ)
    (hunit : IsUnit (Q.eval 1)) (hdiff : iteratedDifference s f = 0)
    (hproduct : shiftAction (P * Q) f = 0) :
    shiftAction P f = 0 := by
  have hcop : IsCoprime ((X - 1 : R[X]) ^ s) Q := by
    simpa only [map_one] using (isCoprime_linear_of_eval_unit Q 1 hunit).pow_left (m := s)
  obtain ⟨A, B, hAB⟩ := hcop
  have hP : P = (A * P) * (X - 1) ^ s + B * (P * Q) := by
    calc
      P = 1 * P := by rw [one_mul]
      _ = (A * (X - 1) ^ s + B * Q) * P := by rw [hAB]
      _ = _ := by ring
  rw [hP, shiftAction_add, shiftAction_mul, shiftAction_difference_power, hdiff,
    shiftAction_zero_sequence, shiftAction_mul, hproduct, shiftAction_zero_sequence, add_zero]
theorem remove_unit_factor_from_power_annihilator (P Q : ℤ[X]) (q k : ℕ)
    (hunit : IsUnit ((Q.eval 1 : ℤ) : ZMod q))
    (hproduct : ∀ n, (q : ℤ) ∣ shiftAction (P * Q) (fun j : ℕ => (j : ℤ) ^ k) n) :
    ∀ n, (q : ℤ) ∣ shiftAction P (fun j : ℕ => (j : ℤ) ^ k) n := by
  let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
  let f : ℕ → ZMod q := fun j => φ ((j : ℤ) ^ k)
  have hnil : iteratedDifference (k + 1) f = 0 := by
    funext n
    change iteratedDifference (k + 1) (fun j => φ ((j : ℤ) ^ k)) n = 0
    rw [← map_iteratedDifference]
    have hzero := congrFun (iteratedDifference_power_vanish (R := ℤ) k (k + 1) (by omega)) n
    rw [hzero]
    simp
  have hQunit : IsUnit ((Q.map φ).eval 1) := by
    rw [eval_one_map]
    exact hunit
  have hprod : shiftAction (P.map φ * Q.map φ) f = 0 := by
    funext n
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (hproduct n)
    change φ (shiftAction (P * Q) (fun j : ℕ => (j : ℤ) ^ k) n) = 0 at hz
    rw [← shiftAction_map, Polynomial.map_mul] at hz
    exact hz
  have hrem := cancel_unit_factor_on_polynomial_sequence (P.map φ) (Q.map φ) f
    (k + 1) hQunit hnil hprod
  intro n
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
  have hz := congrFun hrem n
  change shiftAction (P.map φ) (fun j => φ ((j : ℤ) ^ k)) n = 0 at hz
  rw [shiftAction_map] at hz
  exact hz
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem cyclotomic_eval_one_isUnit_primePower
    (r e n : ℕ) (hr : r.Prime) (hn : n ≠ 1)
    (hnot : ∀ a : ℕ, n ≠ r ^ (a + 1)) :
    IsUnit (((cyclotomic n ℤ).eval 1 : ℤ) : ZMod (r ^ e)) := by
  classical
  by_cases hex : ∃ p a : ℕ, p.Prime ∧ n = p ^ (a + 1)
  · obtain ⟨p, a, hp, hnp⟩ := hex
    have hpr : p ≠ r := by
      intro h
      subst p
      exact hnot a hnp
    let : Fact p.Prime := ⟨hp⟩
    rw [hnp, eval_one_cyclotomic_prime_pow]
    simp only [Int.cast_natCast]
    apply (ZMod.isUnit_iff_coprime p (r ^ e)).mpr
    exact ((Nat.coprime_primes hp hr).mpr hpr).pow_right e
  · have hfree : ∀ {p : ℕ}, p.Prime → ∀ a : ℕ, p ^ a ≠ n := by
      intro p hp a
      cases a with
      | zero => simpa only [pow_zero, ne_eq, eq_comm] using hn
      | succ a =>
        intro h
        exact hex ⟨p, a, hp, h.symm⟩
    rw [eval_one_cyclotomic_not_prime_pow hfree]
    simp
noncomputable def cyclotomicProduct (S : Finset ℕ) (m : ℕ → ℕ) : ℤ[X] :=
  ∏ n ∈ S, (cyclotomic n ℤ) ^ m n
theorem cyclotomicProduct_eval_one_isUnit (S : Finset ℕ) (m : ℕ → ℕ)
    (r e : ℕ) (hr : r.Prime)
    (hS : ∀ n ∈ S, n ≠ 1 ∧ ∀ a : ℕ, n ≠ r ^ (a + 1)) :
    IsUnit (((cyclotomicProduct S m).eval 1 : ℤ) : ZMod (r ^ e)) := by
  rw [cyclotomicProduct, eval_prod, Int.cast_prod]
  apply IsUnit.prod_iff.mpr
  intro n hn
  rw [eval_pow, Int.cast_pow]
  exact (cyclotomic_eval_one_isUnit_primePower r e n hr (hS n hn).1 (hS n hn).2).pow (m n)
theorem remove_nonprimary_cyclotomic_factors (P : ℤ[X]) (S : Finset ℕ) (m : ℕ → ℕ)
    (r e k : ℕ) (hr : r.Prime)
    (hS : ∀ n ∈ S, n ≠ 1 ∧ ∀ a : ℕ, n ≠ r ^ (a + 1))
    (han : ∀ n, ((r ^ e : ℕ) : ℤ) ∣
      shiftAction (P * cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
    ∀ n, ((r ^ e : ℕ) : ℤ) ∣ shiftAction P (fun j : ℕ => (j : ℤ) ^ k) n :=
  remove_unit_factor_from_power_annihilator P (cyclotomicProduct S m) (r ^ e) k
    (cyclotomicProduct_eval_one_isUnit S m r e hr hS) han
end E345Port
end
section
namespace E345Port
open Finset
noncomputable def centerTerm (k u q n : ℕ) : ℝ :=
  Real.sin (Real.pi * (u : ℝ) * (n : ℝ) ^ k / (q : ℝ)) ^ 2
noncomputable def centerEnergy (k u q X : ℕ) : ℝ := ∑ n ∈ range X, centerTerm k u q n
theorem centerTerm_nonneg (k u q n : ℕ) : 0 ≤ centerTerm k u q n := sq_nonneg _
end E345Port
end
section
namespace E345Port
open Finset
theorem rounding_error_sine_bound (x : ℝ) :
    (x - (round x : ℝ)) ^ 2 ≤ Real.sin (Real.pi * x) ^ 2 / 4 := by
  let e := x - (round x : ℝ)
  have he : |e| ≤ 1 / 2 := abs_sub_round x
  have hangle : |Real.pi * e| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin hangle
  have hscale : 2 / Real.pi * |Real.pi * e| = 2 * |e| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    field_simp
  rw [hscale] at hsin
  have hsquared := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |e|) hsin 2
  have hperiod : Real.sin (Real.pi * e) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
    have harg : Real.pi * e = Real.pi * x - (round x : ℝ) * Real.pi := by
      dsimp only [e]
      ring
    rw [harg, Real.sin_sub_int_mul_pi, mul_pow]
    have hsign : ((-1 : ℝ) ^ round x) ^ 2 = 1 := by
      change (((-1 : ℝ) ^ round x) ^ (2 : ℤ)) = 1
      rw [← zpow_mul, Int.mul_comm (round x) 2, zpow_mul]
      norm_num
    rw [hsign, one_mul]
  rw [sq_abs, hperiod] at hsquared
  have he2 : |e| ^ 2 = e ^ 2 := sq_abs e
  dsimp only [e] at hsquared he2
  nlinarith
noncomputable def sineEnergy (f : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ n ∈ range X, Real.sin (Real.pi * f n) ^ 2
theorem rounding_error_energy_le (f : ℕ → ℝ) (X : ℕ) :
    (∑ n ∈ range X, (f n - (round (f n) : ℝ)) ^ 2) ≤ sineEnergy f X / 4 := by
  calc
    (∑ n ∈ range X, (f n - (round (f n) : ℝ)) ^ 2) ≤
        ∑ n ∈ range X, Real.sin (Real.pi * f n) ^ 2 / 4 :=
      sum_le_sum (fun n _ => rounding_error_sine_bound (f n))
    _ = sineEnergy f X / 4 := by rw [← sum_div]; rfl
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem rounded_residual_count_bound (p : ℤ[X]) (f : ℕ → ℝ)
    (T X : ℕ) (hTX : T + p.natDegree ≤ X)
    (han : ∀ n < T, shiftAction (p.map (Int.castRingHom ℝ)) f n = 0) :
    (((range T).filter (fun n => shiftAction p (fun j => round (f j)) n ≠ 0)).card : ℝ) ≤
      coefficientL1 p ^ 2 * sineEnergy f X / 4 := by
  have hcount := recurrence_residual_count_bound p f (fun j => round (f j)) T X hTX han
  have hsum := mul_le_mul_of_nonneg_left (rounding_error_energy_le f X)
    (sq_nonneg (coefficientL1 p))
  calc
    _ ≤ coefficientL1 p ^ 2 * ∑ n ∈ range X, (f n - (round (f n) : ℝ)) ^ 2 := hcount
    _ ≤ coefficientL1 p ^ 2 * (sineEnergy f X / 4) := hsum
    _ = _ := by ring
theorem exists_rounded_recurrence (p : ℤ[X]) (hp0 : p.coeff 0 = 1)
    (hpD : p.leadingCoeff ^ 2 = 1) (f : ℕ → ℝ)
    (T X : ℕ) (hTX : T + p.natDegree ≤ X)
    (han : ∀ n < T, shiftAction (p.map (Int.castRingHom ℝ)) f n = 0) :
    ∃ a L : ℕ, ∃ g : ℕ → ℤ,
      a + L ≤ T ∧
      (T : ℝ) / (coefficientL1 p ^ 2 * sineEnergy f X / 4 + 1) - 1 ≤ (L : ℝ) ∧
      shiftAction p g = 0 ∧
      (∀ j < p.natDegree + L, g (a + j) = round (f (a + j))) ∧
      (∑ j ∈ range (p.natDegree + L), (f (a + j) - (g (a + j) : ℝ)) ^ 2)
        ≤ sineEnergy f X / 4 := by
  obtain ⟨a, L, ha, hL, hz⟩ := exists_zero_run_of_badcount
    (fun n => shiftAction p (fun j => round (f j)) n) T
    (coefficientL1 p ^ 2 * sineEnergy f X / 4)
    (rounded_residual_count_bound p f T X hTX han)
  obtain ⟨g, hg, hmatch⟩ := exists_integral_recurrence_extension p hp0 hpD
    (fun j => round (f j)) a L hz
  refine ⟨a, L, g, ha, hL, hg, hmatch, ?_⟩
  calc
    (∑ j ∈ range (p.natDegree + L), (f (a + j) - (g (a + j) : ℝ)) ^ 2) =
        ∑ j ∈ range (p.natDegree + L), (f (a + j) - (round (f (a + j)) : ℝ)) ^ 2 := by
      apply sum_congr rfl
      intro j hj
      rw [hmatch j (mem_range.mp hj)]
    _ ≤ ∑ n ∈ range X, (f n - (round (f n) : ℝ)) ^ 2 := by
      have hshift := shifted_nonnegative_sum_le
        (fun n => (f n - (round (f n) : ℝ)) ^ 2) (fun n => sq_nonneg _)
        (show p.natDegree + L + a ≤ X by omega)
      simpa only [Nat.add_comm] using hshift
    _ ≤ sineEnergy f X / 4 := rounding_error_energy_le f X
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem shiftAction_C {R : Type*} [CommRing R] (c : R) (f : ℕ → R) :
    shiftAction (C c) f = c • f := by
  funext n
  simp [shiftAction_sum]
end E345Port
end
section
namespace E345Port
open Finset Polynomial
noncomputable def exponentialSequence {R : Type*} [CommRing R]
    (z : R) (f : ℕ → R) : ℕ → R := fun n => z ^ n * f n
noncomputable def exponentialPower {R : Type*} [CommRing R]
    (z : R) (j : ℕ) : ℕ → R := exponentialSequence z (fun n => (n : R) ^ j)
theorem shiftAction_sub {R : Type*} [CommRing R] (p q : R[X]) (f : ℕ → R) :
    shiftAction (p - q) f = shiftAction p f - shiftAction q f := by
  simp only [shiftAction, map_sub, LinearMap.sub_apply]
theorem shiftAction_X {R : Type*} [CommRing R] (f : ℕ → R) :
    shiftAction (X : R[X]) f = fun n => f (n + 1) := by
  simp only [shiftAction, aeval_X]
  rfl
theorem exponential_difference {R : Type*} [CommRing R] (z : R) (f : ℕ → R) :
    shiftAction (X - C z) (exponentialSequence z f) =
      z • exponentialSequence z (difference f) := by
  rw [shiftAction_sub, shiftAction_X, shiftAction_C]
  funext n
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, exponentialSequence, difference,
    pow_succ]
  ring
theorem exponential_difference_power {R : Type*} [CommRing R]
    (z : R) (f : ℕ → R) (s : ℕ) :
    shiftAction ((X - C z) ^ s) (exponentialSequence z f) =
      z ^ s • exponentialSequence z (iteratedDifference s f) := by
  induction s with
  | zero => simp [shiftAction, iteratedDifference]
  | succ s ih =>
    rw [pow_succ', shiftAction_mul, ih, map_smul, exponential_difference, smul_smul]
    rw [pow_succ]
    rfl
theorem exponentialPower_annihilate {R : Type*} [CommRing R]
    (z : R) (j s : ℕ) (hjs : j < s) :
    shiftAction ((X - C z) ^ s) (exponentialPower z j) = 0 := by
  rw [exponentialPower, exponential_difference_power, iteratedDifference_power_vanish j s hjs]
  funext n
  simp [exponentialSequence]
theorem exponentialPower_top_difference {R : Type*} [CommRing R]
    (z : R) (j : ℕ) :
    shiftAction ((X - C z) ^ j) (exponentialPower z j) 0 = z ^ j * (j.factorial : R) := by
  rw [exponentialPower, exponential_difference_power]
  simp only [Pi.smul_apply, smul_eq_mul, exponentialSequence, pow_zero, one_mul,
    iteratedDifference_power_zero]
  simp [powerCoefficient, Nat.stirlingSecond_self]
theorem exponentialPower_dilate {R : Type*} [CommRing R] (z : R) (j g : ℕ) :
    (fun n : ℕ => exponentialPower z j (g * n)) =
      (g : R) ^ j • exponentialPower (z ^ g) j := by
  funext n
  simp only [exponentialPower, exponentialSequence, Nat.cast_mul, mul_pow,
    Pi.smul_apply, smul_eq_mul, ← pow_mul]
  ring
theorem exponentialPower_linearIndependent {K : Type*} [Field K] [CharZero K]
    (z : K) (hz : z ≠ 0) (m : ℕ) :
    LinearIndependent K (fun j : Fin m => exponentialPower z j) := by
  induction m with
  | zero => exact linearIndependent_empty_type
  | succ m ih =>
    apply linearIndependent_finSucc'.mpr
    constructor
    · change LinearIndependent K (fun j : Fin m => exponentialPower z j)
      exact ih
    · let L : Module.End K (ℕ → K) := shiftAction ((X - C z) ^ m)
      have hspan : Submodule.span K
          (Set.range (Fin.init (fun j : Fin (m + 1) => exponentialPower z j))) ≤ LinearMap.ker L := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        exact exponentialPower_annihilate z j m j.is_lt
      intro hmem
      have hzero := hspan hmem
      change shiftAction ((X - C z) ^ m) (exponentialPower z m) = 0 at hzero
      have hval := congrFun hzero 0
      rw [exponentialPower_top_difference] at hval
      change z ^ m * (m.factorial : K) = 0 at hval
      exact (mul_ne_zero (pow_ne_zero _ hz) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))) hval
end E345Port
end
section
namespace E345Port
open Polynomial
theorem exponentialPower_mem_genEigenspace {K : Type*} [Field K]
    (z : K) (j : ℕ) :
    exponentialPower z j ∈ (sequenceShift K).genEigenspace z ⊤ := by
  apply Module.End.mem_genEigenspace_top.mpr
  refine ⟨j + 1, ?_⟩
  change ((sequenceShift K - z • 1) ^ (j + 1)) (exponentialPower z j) = 0
  have h := exponentialPower_annihilate z j (j + 1) (Nat.lt_succ_self j)
  simpa only [shiftAction, map_pow, map_sub, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one] using h
theorem independent_submodules_linearIndependent_sigma
    {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I]
    {J : I → Type*} [∀ i, Fintype (J i)] (P : I → Submodule K V)
    (hind : iSupIndep P) (v : ∀ i, J i → V)
    (hmem : ∀ i j, v i j ∈ P i)
    (hli : ∀ i, LinearIndependent K (v i)) :
    LinearIndependent K (fun ij : Sigma J => v ij.1 ij.2) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc ij
  have htotal : (∑ i, ∑ j, c ⟨i, j⟩ • v i j) = 0 := by
    simpa only [Fintype.sum_sigma] using hc
  have hzero (i : I) : (∑ j, c ⟨i, j⟩ • v i j) = 0 := by
    apply (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero P).mp hind Finset.univ
      (fun i => ∑ j, c ⟨i, j⟩ • v i j) _ htotal i (Finset.mem_univ i)
    intro a _
    exact (P a).sum_mem (fun b _ => (P a).smul_mem _ (hmem a b))
  exact (Fintype.linearIndependent_iff.mp (hli ij.1) (fun j => c ⟨ij.1, j⟩) (hzero ij.1)) ij.2
theorem exponentialPower_family_linearIndependent
    {K I : Type*} [Field K] [CharZero K] [Fintype I]
    (z : I → K) (m : I → ℕ) (hinj : Function.Injective z) (hz : ∀ i, z i ≠ 0) :
    LinearIndependent K (fun ij : (Σ i, Fin (m i)) => exponentialPower (z ij.1) ij.2) := by
  have hind : iSupIndep (fun i => (sequenceShift K).genEigenspace (z i) ⊤) :=
    ((sequenceShift K).independent_genEigenspace ⊤).comp hinj
  apply independent_submodules_linearIndependent_sigma (J := fun i => Fin (m i))
    (fun i => (sequenceShift K).genEigenspace (z i) ⊤) hind
    (fun i (j : Fin (m i)) => exponentialPower (z i) j)
  · intro i j
    exact exponentialPower_mem_genEigenspace (z i) j
  · intro i
    exact exponentialPower_linearIndependent (z i) (hz i) (m i)
end E345Port
end
section
namespace E345Port
open Finset Polynomial
noncomputable def recurrenceKernel {K : Type*} [Field K] (p : K[X]) :
    Submodule K (ℕ → K) := LinearMap.ker (shiftAction p)
noncomputable def recurrenceInitialMap {K : Type*} [Field K] (p : K[X]) :
    recurrenceKernel p →ₗ[K] (Fin p.natDegree → K) where
  toFun f i := f.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem recurrenceInitialMap_injective {K : Type*} [Field K]
    (p : K[X]) (hp : p.Monic) : Function.Injective (recurrenceInitialMap p) := by
  intro f g heq
  apply Subtype.ext
  exact eq_of_recurrence_initial p p.natDegree le_rfl
    (by simp only [coeff_natDegree, hp.leadingCoeff, one_pow]) f.val g.val f.property g.property
    (fun n hn => congrFun heq ⟨n, hn⟩)
theorem recurrenceKernel_finrank_le {K : Type*} [Field K] (p : K[X]) (hp : p.Monic) :
    Module.finrank K (recurrenceKernel p) ≤ p.natDegree := by
  have h := (recurrenceInitialMap p).finrank_le_finrank_of_injective
    (recurrenceInitialMap_injective p hp)
  simpa only [Module.finrank_pi, Module.finrank_self, Fintype.card_fin, Nat.mul_one] using h
theorem recurrence_expansion_of_card {K I : Type*} [Field K] [Fintype I]
    (p : K[X]) (hp : p.Monic) (v : I → ℕ → K)
    (hsol : ∀ i, shiftAction p (v i) = 0) (hli : LinearIndependent K v)
    (hcard : Fintype.card I = p.natDegree)
    (f : ℕ → K) (hf : shiftAction p f = 0) :
    ∃ c : I → K, f = ∑ i, c i • v i := by
  classical
  let w : I → recurrenceKernel p := fun i => ⟨v i, hsol i⟩
  have hw : LinearIndependent K w := hli.of_comp (recurrenceKernel p).subtype
  let : FiniteDimensional K (recurrenceKernel p) :=
    FiniteDimensional.of_injective (recurrenceInitialMap p) (recurrenceInitialMap_injective p hp)
  have hlower := hw.fintype_card_le_finrank
  have hupper := recurrenceKernel_finrank_le p hp
  have hdimension : Fintype.card I = Module.finrank K (recurrenceKernel p) := by omega
  have htop := hw.span_eq_top_of_card_eq_finrank' hdimension
  have hmem : (⟨f, hf⟩ : recurrenceKernel p) ∈ Submodule.span K (Set.range w) := by
    rw [htop]
    trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
  refine ⟨c, ?_⟩
  have hval := congrArg (recurrenceKernel p).subtype hc
  simpa [map_sum, map_smul, w] using hval.symm
noncomputable def linearFactorProduct {K I : Type*} [Field K] [Fintype I]
    (z : I → K) (m : I → ℕ) : K[X] := ∏ i, (X - C (z i)) ^ m i
theorem linearFactorProduct_monic {K I : Type*} [Field K] [Fintype I]
    (z : I → K) (m : I → ℕ) : (linearFactorProduct z m).Monic := by
  apply monic_prod_of_monic
  intro i _
  exact (monic_X_sub_C (z i)).pow (m i)
theorem linearFactorProduct_natDegree {K I : Type*} [Field K] [Fintype I]
    (z : I → K) (m : I → ℕ) : (linearFactorProduct z m).natDegree = ∑ i, m i := by
  rw [linearFactorProduct, natDegree_prod_of_monic]
  · apply sum_congr rfl
    intro i _
    simp only [natDegree_pow, natDegree_X_sub_C, Nat.mul_one]
  · intro i _
    exact (monic_X_sub_C (z i)).pow (m i)
theorem linearFactorProduct_annihilates_component
    {K I : Type*} [Field K] [Fintype I] (z : I → K) (m : I → ℕ)
    (i : I) (j : Fin (m i)) :
    shiftAction (linearFactorProduct z m) (exponentialPower (z i) j) = 0 := by
  have hdiv : (X - C (z i)) ^ m i ∣ linearFactorProduct z m :=
    dvd_prod_of_mem _ (mem_univ i)
  obtain ⟨Q, hQ⟩ := hdiv
  rw [hQ, mul_comm, shiftAction_mul, exponentialPower_annihilate (z i) j (m i) j.is_lt,
    shiftAction_zero_sequence]
theorem split_recurrence_expansion {K I : Type*} [Field K] [CharZero K] [Fintype I]
    (z : I → K) (m : I → ℕ) (hinj : Function.Injective z) (hz : ∀ i, z i ≠ 0)
    (f : ℕ → K) (hf : shiftAction (linearFactorProduct z m) f = 0) :
    ∃ c : (Σ i, Fin (m i)) → K,
      f = ∑ ij, c ij • exponentialPower (z ij.1) ij.2 := by
  apply recurrence_expansion_of_card (linearFactorProduct z m) (linearFactorProduct_monic z m)
    (fun ij : (Σ i, Fin (m i)) => exponentialPower (z ij.1) ij.2)
  · intro ij
    exact linearFactorProduct_annihilates_component z m ij.1 ij.2
  · exact exponentialPower_family_linearIndependent z m hinj hz
  · simp only [Fintype.card_sigma, Fintype.card_fin, linearFactorProduct_natDegree]
  · exact hf
end E345Port
end
section
namespace E345Port
open Finset Polynomial
abbrev CyclotomicRootIndex (S : Finset ℕ) :=
  Σ n : S, ↥(primitiveRoots (n : ℕ) ℂ)
def cyclotomicRootValue {S : Finset ℕ} (i : CyclotomicRootIndex S) : ℂ := i.2
def cyclotomicRootMultiplicity {S : Finset ℕ} (m : ℕ → ℕ)
    (i : CyclotomicRootIndex S) : ℕ := m i.1
theorem cyclotomicRootValue_injective (S : Finset ℕ) :
    Function.Injective (@cyclotomicRootValue S) := by
  rintro ⟨⟨n, hn⟩, ⟨a, ha⟩⟩ ⟨⟨m, hm⟩, ⟨b, hb⟩⟩ hab
  change a = b at hab
  have hna := isPrimitiveRoot_of_mem_primitiveRoots ha
  have hmb := isPrimitiveRoot_of_mem_primitiveRoots hb
  have hnm : n = m := hna.unique (hab.symm ▸ hmb)
  subst m
  subst b
  rfl
theorem cyclotomicRootValue_ne_zero (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n) (i : CyclotomicRootIndex S) : cyclotomicRootValue i ≠ 0 := by
  have hroot := isPrimitiveRoot_of_mem_primitiveRoots i.2.property
  exact hroot.ne_zero (Nat.ne_of_gt (hS i.1 i.1.property))
theorem cyclotomicProduct_split (S : Finset ℕ) (m : ℕ → ℕ)
    (hS : ∀ n ∈ S, 0 < n) :
    linearFactorProduct (@cyclotomicRootValue S) (cyclotomicRootMultiplicity m) =
      (cyclotomicProduct S m).map (Int.castRingHom ℂ) := by
  classical
  rw [linearFactorProduct, Fintype.prod_sigma]
  have hinner (n : S) :
      (∏ z : ↥(primitiveRoots (n : ℕ) ℂ), (X - C (z : ℂ)) ^ m n) =
        (cyclotomic (n : ℕ) ℂ) ^ m n := by
    rw [Finset.prod_coe_sort (primitiveRoots (n : ℕ) ℂ)
      (fun z : ℂ => (X - C z) ^ m n), Finset.prod_pow]
    congr 1
    exact (cyclotomic_eq_prod_X_sub_primitiveRoots
      (Complex.isPrimitiveRoot_exp (n : ℕ) (Nat.ne_of_gt (hS n n.property)))).symm
  calc
    _ = ∏ n : S, (cyclotomic (n : ℕ) ℂ) ^ m n := by
      apply prod_congr rfl
      intro n _
      exact hinner n
    _ = ∏ n ∈ S, (cyclotomic n ℂ) ^ m n :=
      Finset.prod_coe_sort S (fun n => (cyclotomic n ℂ) ^ m n)
    _ = (cyclotomicProduct S m).map (Int.castRingHom ℂ) := by
      simp only [cyclotomicProduct, Polynomial.map_prod, Polynomial.map_pow, map_cyclotomic]
theorem cyclotomic_recurrence_expansion (S : Finset ℕ) (m : ℕ → ℕ)
    (hS : ∀ n ∈ S, 0 < n) (f : ℕ → ℂ)
    (hf : shiftAction ((cyclotomicProduct S m).map (Int.castRingHom ℂ)) f = 0) :
    ∃ c : (Σ i : CyclotomicRootIndex S, Fin (cyclotomicRootMultiplicity m i)) → ℂ,
      f = ∑ ij, c ij • exponentialPower (cyclotomicRootValue ij.1) ij.2 := by
  apply split_recurrence_expansion (@cyclotomicRootValue S) (cyclotomicRootMultiplicity m)
    (cyclotomicRootValue_injective S) (cyclotomicRootValue_ne_zero S hS)
  rwa [cyclotomicProduct_split S m hS]
end E345Port
end
section
namespace E345Port
open Finset Complex
open scoped ComplexConjugate
theorem unit_geometric_sum_norm_le_length (z : ℂ) (hz : ‖z‖ = 1) (L : ℕ) :
    ‖∑ n ∈ range L, z ^ n‖ ≤ L := by
  calc
    _ ≤ ∑ n ∈ range L, ‖z ^ n‖ := norm_sum_le _ _
    _ = (L : ℝ) := by simp only [norm_pow, hz, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
theorem unit_norm_pow_sub_one_le (z : ℂ) (hz : ‖z‖ = 1) (L : ℕ) :
    ‖z ^ L - 1‖ ≤ L * ‖z - 1‖ := by
  rw [← geom_sum_mul z L, norm_mul]
  exact mul_le_mul_of_nonneg_right (unit_geometric_sum_norm_le_length z hz L) (norm_nonneg _)
theorem root_of_unity_separation (z : ℂ) (hz : ‖z‖ = 1)
    (L : ℕ) (hL : 0 < L) (hpow : z ^ L = 1) (hne : z ≠ 1) :
    1 / (L : ℝ) ≤ ‖z - 1‖ := by
  have hsum : ∑ n ∈ range L, z ^ n = 0 := by rw [geom_sum_eq hne, hpow, sub_self, zero_div]
  have heq : (L : ℂ) = ∑ n ∈ range L, (1 - z ^ n) := by
    rw [sum_sub_distrib, hsum]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one, sub_zero]
  have hR : (0 : ℝ) < L := by exact_mod_cast hL
  have hbound : (L : ℝ) ≤ (L : ℝ) * (L * ‖z - 1‖) := by
    calc
      (L : ℝ) = ‖(L : ℂ)‖ := (Complex.norm_natCast L).symm
      _ = ‖∑ n ∈ range L, (1 - z ^ n)‖ := by rw [heq]
      _ ≤ ∑ n ∈ range L, ‖1 - z ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ range L, (L : ℝ) * ‖z - 1‖ := by
        apply sum_le_sum
        intro n hn
        rw [norm_sub_rev]
        exact (unit_norm_pow_sub_one_le z hz n).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hn).le) (norm_nonneg _))
      _ = _ := by simp
  apply (div_le_iff₀ hR).mpr
  nlinarith
theorem distinct_roots_ratio_separation (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hxp : x ^ m = 1) (hyp : y ^ n = 1)
    (hne : x ≠ y) :
    1 / ((m * n : ℕ) : ℝ) ≤ ‖conj x * y - 1‖ := by
  have hnorm : ‖conj x * y‖ = 1 := by rw [norm_mul, norm_conj, hx, hy, one_mul]
  have hxp' : x ^ (m * n) = 1 := by rw [pow_mul, hxp, one_pow]
  have hyp' : y ^ (m * n) = 1 := by rw [Nat.mul_comm m n, pow_mul, hyp, one_pow]
  have hpow : (conj x * y) ^ (m * n) = 1 := by
    rw [mul_pow, ← map_pow, hxp', hyp', map_one, one_mul]
  have hunit : x * conj x = 1 := by rw [Complex.mul_conj', hx]; norm_num
  have hne' : conj x * y ≠ 1 := by
    intro heq
    have h := congrArg (fun u : ℂ => x * u) heq
    rw [← mul_assoc, hunit, one_mul, mul_one] at h
    exact hne h.symm
  exact root_of_unity_separation _ hnorm (m * n) (Nat.mul_pos hm hn) hpow hne'
theorem cyclotomic_root_separation (N : ℕ) (i j : CyclotomicRootIndex (Icc 1 N))
    (hij : i ≠ j) :
    1 / ((N : ℝ) ^ 2) ≤ ‖conj (cyclotomicRootValue i) * cyclotomicRootValue j - 1‖ := by
  have hi := isPrimitiveRoot_of_mem_primitiveRoots i.2.property
  have hj := isPrimitiveRoot_of_mem_primitiveRoots j.2.property
  have hiN := mem_Icc.mp i.1.property
  have hjN := mem_Icc.mp j.1.property
  have hm : 0 < (i.1 : ℕ) := hiN.1
  have hn : 0 < (j.1 : ℕ) := hjN.1
  have hne : cyclotomicRootValue i ≠ cyclotomicRootValue j :=
    fun heq => hij ((cyclotomicRootValue_injective _) heq)
  have hsep := distinct_roots_ratio_separation _ _
    ((hi.isOfFinOrder (Nat.ne_of_gt hm)).norm_eq_one)
    ((hj.isOfFinOrder (Nat.ne_of_gt hn)).norm_eq_one)
    i.1 j.1 hm hn hi.pow_eq_one hj.pow_eq_one hne
  have hpos : (0 : ℝ) < ((i.1 : ℕ) * (j.1 : ℕ) : ℕ) := by exact_mod_cast Nat.mul_pos hm hn
  have hle : (((i.1 : ℕ) * (j.1 : ℕ) : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
    simpa only [pow_two, Nat.cast_mul] using
      (by exact_mod_cast (Nat.mul_le_mul hiN.2 hjN.2) :
        (((i.1 : ℕ) * (j.1 : ℕ) : ℕ) : ℝ) ≤ (N : ℝ) * N)
  exact (one_div_le_one_div_of_le hpos hle).trans hsep
end E345Port
end
section
namespace E345Port
open Finset Complex
open scoped ComplexConjugate
noncomputable def modulatedSequence (z : ℂ) (a : ℕ → ℂ) (n : ℕ) : ℂ := a n * z ^ n
theorem modulated_discreteGram (a b : ℕ → ℂ) (x y : ℂ) (L : ℕ) :
    (∑ n ∈ range L, conj (modulatedSequence x a n) * modulatedSequence y b n) =
      ∑ n ∈ range L, (conj (a n) * b n) * (conj x * y) ^ n := by
  apply sum_congr rfl
  intro n _
  simp only [modulatedSequence, map_mul, map_pow, mul_pow]
  ring
theorem modulated_discreteGram_offDiagonal_le
    (a b : ℕ → ℂ) (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (L : ℕ) (hL : 0 < L) (B V δ : ℝ) (hB : 0 ≤ B) (hV : 0 ≤ V) (hδ : 0 < δ)
    (hsep : δ ≤ ‖conj x * y - 1‖)
    (ha : ∀ n < L, ‖a n‖ ≤ B) (hb : ∀ n < L, ‖b n‖ ≤ B)
    (had : ∀ n < L - 1, ‖a (n + 1) - a n‖ ≤ V / L)
    (hbd : ∀ n < L - 1, ‖b (n + 1) - b n‖ ≤ V / L) :
    ‖∑ n ∈ range L, conj (modulatedSequence x a n) * modulatedSequence y b n‖ ≤
      (B ^ 2 + 2 * B * V) * (2 / δ) := by
  rw [modulated_discreteGram]
  have hunit : ‖conj x * y‖ = 1 := by rw [norm_mul, norm_conj, hx, hy, one_mul]
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  apply oscillatory_sum_norm_le_of_step_bound (fun n => conj (a n) * b n)
    (conj x * y) hunit δ hδ hsep L hL (B ^ 2) (2 * B * V) (by positivity)
  · rw [norm_mul, norm_conj]
    exact (mul_le_mul (ha _ (by omega)) (hb _ (by omega)) (norm_nonneg _) hB).trans_eq (pow_two B).symm
  · intro n hn
    have hnL : n < L := by omega
    have hn1L : n + 1 < L := by omega
    have hdiff : ‖conj (a (n + 1)) - conj (a n)‖ ≤ V / L := by
      rw [← map_sub, norm_conj]
      exact had n hn
    calc
      _ ≤ ‖conj (a (n + 1))‖ * ‖b (n + 1) - b n‖ +
          ‖b n‖ * ‖conj (a (n + 1)) - conj (a n)‖ :=
        product_step_norm_le (fun n => conj (a n)) b n
      _ ≤ B * (V / L) + B * (V / L) := by
        apply add_le_add
        · exact mul_le_mul (by rw [norm_conj]; exact ha _ hn1L) (hbd n hn)
            (norm_nonneg _) hB
        · exact mul_le_mul (hb n hnL) hdiff (norm_nonneg _) hB
      _ = (2 * B * V) / L := by ring
end E345Port
end
section
namespace E345Port
open Finset Polynomial
noncomputable def shiftedChebyshev (K : Type*) [Field K] (n : ℕ) : K[X] :=
  (Chebyshev.T K (n : ℤ)).comp (C 2 * X - 1)
theorem shiftedChebyshev_natDegree (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (shiftedChebyshev K n).natDegree = n := by
  have hdeg : (C 2 * X - 1 : K[X]).natDegree = 1 := by
    simpa only [← C_1, natDegree_sub_C] using natDegree_C_mul_X (R := K) 2 (by norm_num)
  rw [shiftedChebyshev, natDegree_comp, hdeg, Chebyshev.natDegree_T,
    Int.natAbs_natCast, mul_one]
theorem shiftedChebyshev_leadingCoeff (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (shiftedChebyshev K n).leadingCoeff = (2 : K) ^ (n - 1) * 2 ^ n := by
  have hdeg : (C 2 * X - 1 : K[X]).natDegree = 1 := by
    simpa only [← C_1, natDegree_sub_C] using natDegree_C_mul_X (R := K) 2 (by norm_num)
  have hlead : (C 2 * X - 1 : K[X]).leadingCoeff = 2 := by
    rw [leadingCoeff, hdeg]
    simp [coeff_one]
  rw [shiftedChebyshev, leadingCoeff_comp (by rw [hdeg]; decide), hlead,
    Chebyshev.leadingCoeff_T, Chebyshev.natDegree_T, Int.natAbs_natCast]
theorem shiftedChebyshev_ne_zero (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    shiftedChebyshev K n ≠ 0 := by
  rw [← leadingCoeff_ne_zero, shiftedChebyshev_leadingCoeff]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
theorem shiftedChebyshev_degree (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (shiftedChebyshev K n).degree = n := by
  rw [degree_eq_natDegree (shiftedChebyshev_ne_zero K n), shiftedChebyshev_natDegree]
noncomputable def shiftedChebyshevSequence (K : Type*) [Field K] [CharZero K] : Sequence K where
  elems' := shiftedChebyshev K
  degree_eq' := shiftedChebyshev_degree K
theorem exists_shiftedChebyshev_expansion {K : Type*} [Field K] [CharZero K]
    (P : K[X]) (D : ℕ) (hP : P.degree < D) :
    ∃ c : Fin D → K, P = ∑ j, c j • shiftedChebyshev K j := by
  let S := shiftedChebyshevSequence K
  have hspan : Submodule.span K (Set.range (fun j : Fin D => shiftedChebyshev K j)) =
      degreeLT K D := by
    rw [← S.span_degreeLT (fun i _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero i)))]
    congr 1
    ext Q
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j, j.isLt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
  have hmem : P ∈ Submodule.span K (Set.range (fun j : Fin D => shiftedChebyshev K j)) := by
    rw [hspan, mem_degreeLT]
    exact hP
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
  exact ⟨c, hc.symm⟩
theorem shiftedChebyshev_eval (K : Type*) [Field K] (n : ℕ) (x : K) :
    (shiftedChebyshev K n).eval x = (Chebyshev.T K (n : ℤ)).eval (2 * x - 1) := by
  simp only [shiftedChebyshev, eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one]
theorem shiftedChebyshev_real_abs_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |(shiftedChebyshev ℝ n).eval x| ≤ 1 := by
  rw [shiftedChebyshev_eval]
  exact Chebyshev.abs_eval_T_real_le_one n (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
theorem shiftedChebyshev_real_derivative_abs_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |(shiftedChebyshev ℝ n).derivative.eval x| ≤ 2 * (n : ℝ) ^ 2 := by
  have harg : |2 * x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h := Chebyshev.abs_iterate_derivative_T_real_le (n : ℤ) 1 harg
  simp only [Function.iterate_one, Chebyshev.derivative_T_eval_one, Int.cast_natCast] at h
  rw [shiftedChebyshev, derivative_comp]
  simp only [eval_mul, eval_comp, eval_sub, eval_C, eval_X, eval_one,
    derivative_sub, derivative_mul, derivative_C, zero_mul, derivative_X,
    mul_one, zero_add, derivative_one, sub_zero, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith
theorem shiftedChebyshev_real_difference_le (n : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    |(shiftedChebyshev ℝ n).eval y - (shiftedChebyshev ℝ n).eval x| ≤
      2 * (n : ℝ) ^ 2 * |y - x| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun z => (shiftedChebyshev ℝ n).eval z)
    (fun z _ => (shiftedChebyshev ℝ n).differentiableAt)
    (fun z hz => by
      rw [Polynomial.deriv, Real.norm_eq_abs]
      exact shiftedChebyshev_real_derivative_abs_le n hz)
    (convex_Icc 0 1) hx hy
  simpa only [Real.norm_eq_abs] using h
theorem shiftedChebyshev_complex_eval (n : ℕ) (x : ℝ) :
    (shiftedChebyshev ℂ n).eval (x : ℂ) = Complex.ofReal ((shiftedChebyshev ℝ n).eval x) := by
  rw [shiftedChebyshev_eval, shiftedChebyshev_eval]
  norm_cast
theorem shiftedChebyshev_complex_norm_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ‖(shiftedChebyshev ℂ n).eval (x : ℂ)‖ ≤ 1 := by
  rw [shiftedChebyshev_complex_eval, Complex.norm_real, Real.norm_eq_abs]
  exact shiftedChebyshev_real_abs_le n hx
end E345Port
end
section
namespace E345Port
open Finset Polynomial MeasureTheory
theorem integral_sq_finite_sum {I A : Type*} [Fintype I] [MeasurableSpace A]
    (μ : Measure A) (v : I → A → ℝ) (c : I → ℝ)
    (hv : ∀ i j, Integrable (fun x => v i x * v j x) μ) :
    (∫ x, (∑ i, c i * v i x) ^ 2 ∂μ) =
      ∑ i, ∑ j, c i * c j * ∫ x, v i x * v j x ∂μ := by
  have hi (i j : I) : Integrable (fun x => (c i * v i x) * (c j * v j x)) μ := by
    convert! (hv i j).const_mul (c i * c j) using 1
    funext x
    ring
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply sum_congr rfl
  intro j _
  have heq : (fun x => (c i * v i x) * (c j * v j x)) =
      (fun x => (c i * c j) * (v i x * v j x)) := by funext x; ring
  rw [heq, integral_const_mul]
theorem integral_chebyshev_pair (i j : ℕ) :
    (∫ x, (Chebyshev.T ℝ i).eval x * (Chebyshev.T ℝ j).eval x ∂Chebyshev.measureT) =
      if i = j then (if i = 0 then Real.pi else Real.pi / 2) else 0 := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    by_cases hi : i = 0
    · subst i
      simpa using Chebyshev.integral_eval_T_real_mul_self_measureT_zero
    · rw [ite_eq_right hi]
      exact Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hi
  · rw [ite_eq_right hij]
    exact Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hij
noncomputable def chebyshevRealSeries {D : ℕ} (c : Fin D → ℝ) (x : ℝ) : ℝ :=
  ∑ j, c j * (Chebyshev.T ℝ (j : ℕ)).eval x
noncomputable def chebyshevSeries {D : ℕ} (c : Fin D → ℂ) (x : ℝ) : ℂ :=
  ∑ j, c j * Complex.ofReal ((Chebyshev.T ℝ (j : ℕ)).eval x)
theorem integral_chebyshev_realSeries_sq {D : ℕ} (c : Fin D → ℝ) :
    (∫ x, chebyshevRealSeries c x ^ 2 ∂Chebyshev.measureT) =
      ∑ j : Fin D, (if (j : ℕ) = 0 then Real.pi else Real.pi / 2) * c j ^ 2 := by
  unfold chebyshevRealSeries
  rw [integral_sq_finite_sum]
  · apply sum_congr rfl
    intro i _
    simp_rw [integral_chebyshev_pair]
    have heq (j : Fin D) : ((i : ℕ) = (j : ℕ)) ↔ i = j := Fin.val_inj
    simp_rw [heq]
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    split_ifs <;> ring
  · intro i j
    exact Chebyshev.integrable_measureT (by fun_prop)
theorem chebyshevSeries_norm_sq {D : ℕ} (c : Fin D → ℂ) (x : ℝ) :
    ‖chebyshevSeries c x‖ ^ 2 =
      chebyshevRealSeries (fun j => (c j).re) x ^ 2 +
      chebyshevRealSeries (fun j => (c j).im) x ^ 2 := by
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply, chebyshevSeries, chebyshevRealSeries,
    Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add]
  ring
theorem integral_chebyshevSeries_norm_sq {D : ℕ} (c : Fin D → ℂ) :
    (∫ x, ‖chebyshevSeries c x‖ ^ 2 ∂Chebyshev.measureT) =
      ∑ j : Fin D, (if (j : ℕ) = 0 then Real.pi else Real.pi / 2) * ‖c j‖ ^ 2 := by
  simp_rw [chebyshevSeries_norm_sq]
  rw [integral_add, integral_chebyshev_realSeries_sq, integral_chebyshev_realSeries_sq,
    ← sum_add_distrib]
  · apply sum_congr rfl
    intro j _
    rw [Complex.sq_norm]
    simp only [Complex.normSq_apply]
    ring
  · exact Chebyshev.integrable_measureT (by unfold chebyshevRealSeries; fun_prop)
  · exact Chebyshev.integrable_measureT (by unfold chebyshevRealSeries; fun_prop)
theorem cosineSeries_energy_lower {D : ℕ} (c : Fin D → ℂ) :
    (Real.pi / 2) * ∑ j, ‖c j‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..Real.pi, ‖chebyshevSeries c (Real.cos θ)‖ ^ 2 := by
  rw [← Chebyshev.integral_measureT_eq_integral_cos
    (f := fun x => ‖chebyshevSeries c x‖ ^ 2), integral_chebyshevSeries_norm_sq, mul_sum]
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  split_ifs
  · linarith [Real.pi_pos]
  · exact le_rfl
theorem chebyshevSeries_pointwise_sq_le {D : ℕ} (c : Fin D → ℂ) {x : ℝ}
    (hx : |x| ≤ 1) :
    ‖chebyshevSeries c x‖ ^ 2 ≤ (D : ℝ) * ∑ j, ‖c j‖ ^ 2 := by
  have hnorm : ‖chebyshevSeries c x‖ ≤ ∑ j, ‖c j‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro j _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (Chebyshev.abs_eval_T_real_le_one (j : ℕ) hx)
  have hsq : ‖chebyshevSeries c x‖ ^ 2 ≤ (∑ j, ‖c j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hCS := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin D))
    (fun _ => (1 : ℝ)) (fun j => ‖c j‖)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hCS
  exact hsq.trans hCS
end E345Port
end
section
namespace E345Port
open MeasureTheory intervalIntegral
theorem integral_split_three (f : ℝ → ℝ) (hf : Continuous f) (a b c d : ℝ) :
    (∫ x in a..d, f x) =
      (∫ x in a..b, f x) + (∫ x in b..c, f x) + (∫ x in c..d, f x) := by
  rw [integral_add_adjacent_intervals (hf.intervalIntegrable a b) (hf.intervalIntegrable b c),
    integral_add_adjacent_intervals (hf.intervalIntegrable a c) (hf.intervalIntegrable c d)]
theorem sin_lower_on_trimmed_interval {δ x : ℝ} (hδ : 0 ≤ δ)
    (hx : x ∈ Set.Icc δ (Real.pi - δ)) : 2 * δ / Real.pi ≤ Real.sin x := by
  have hx0 : 0 ≤ x := hδ.trans hx.1
  have hxpi : x ≤ Real.pi := by linarith [hx.2]
  by_cases hhalf : x ≤ Real.pi / 2
  · calc
      _ ≤ 2 / Real.pi * x := by
        have h := mul_le_mul_of_nonneg_left hx.1 (by positivity : 0 ≤ 2 / Real.pi)
        calc
          _ = 2 / Real.pi * δ := by ring
          _ ≤ _ := h
      _ ≤ _ := Real.mul_le_sin hx0 hhalf
  · have hrange : 0 ≤ Real.pi - x ∧ Real.pi - x ≤ Real.pi / 2 := by constructor <;> linarith
    calc
      _ ≤ 2 / Real.pi * (Real.pi - x) := by
        have h := mul_le_mul_of_nonneg_left (show δ ≤ Real.pi - x by linarith [hx.2])
          (by positivity : 0 ≤ 2 / Real.pi)
        calc
          _ = 2 / Real.pi * δ := by ring
          _ ≤ _ := h
      _ ≤ Real.sin (Real.pi - x) := Real.mul_le_sin hrange.1 hrange.2
      _ = _ := Real.sin_pi_sub x
theorem sine_weighted_integral_lower (f : ℝ → ℝ) (hf : Continuous f)
    (hnonneg : ∀ x, 0 ≤ f x) (B δ : ℝ)
    (hδ : 0 ≤ δ) (hδhalf : δ ≤ Real.pi / 2)
    (hbound : ∀ x ∈ Set.Icc 0 Real.pi, f x ≤ B) :
    ((∫ x in (0 : ℝ)..Real.pi, f x) - 2 * δ * B) * (2 * δ / Real.pi) ≤
      ∫ x in (0 : ℝ)..Real.pi, f x * Real.sin x := by
  have hmiddle : δ ≤ Real.pi - δ := by linarith
  have hright : Real.pi - δ ≤ Real.pi := by linarith
  have hleftpi : δ ≤ Real.pi := by linarith [Real.pi_pos]
  have hleft : (∫ x in (0 : ℝ)..δ, f x) ≤ δ * B := by
    calc
      _ ≤ ∫ _x in (0 : ℝ)..δ, B := integral_mono_on hδ (hf.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun x hx => hbound x ⟨hx.1, hx.2.trans hleftpi⟩)
      _ = _ := by simp
  have htail : (∫ x in (Real.pi - δ)..Real.pi, f x) ≤ δ * B := by
    calc
      _ ≤ ∫ _x in (Real.pi - δ)..Real.pi, B := integral_mono_on hright (hf.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun x hx => hbound x ⟨by linarith [hx.1], hx.2⟩)
      _ = _ := by simp
  have hsplit := integral_split_three f hf 0 δ (Real.pi - δ) Real.pi
  have hmass : (∫ x in (0 : ℝ)..Real.pi, f x) - 2 * δ * B ≤
      ∫ x in δ..(Real.pi - δ), f x := by linarith
  have hw : Continuous (fun x => f x * Real.sin x) := hf.mul Real.continuous_sin
  have hleftw : 0 ≤ ∫ x in (0 : ℝ)..δ, f x * Real.sin x :=
    integral_nonneg hδ (fun x hx => mul_nonneg (hnonneg x)
      (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans hleftpi)))
  have hrightw : 0 ≤ ∫ x in (Real.pi - δ)..Real.pi, f x * Real.sin x :=
    integral_nonneg hright (fun x hx => mul_nonneg (hnonneg x)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) hx.2))
  have hsplitw := integral_split_three (fun x => f x * Real.sin x) hw 0 δ (Real.pi - δ) Real.pi
  have hmidw : (2 * δ / Real.pi) * (∫ x in δ..(Real.pi - δ), f x) ≤
      ∫ x in δ..(Real.pi - δ), f x * Real.sin x := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_mono_on hmiddle ((continuous_const.mul hf).intervalIntegrable _ _) (hw.intervalIntegrable _ _)
    intro x hx
    have h := mul_le_mul_of_nonneg_left (sin_lower_on_trimmed_interval hδ hx) (hnonneg x)
    change (2 * δ / Real.pi) * f x ≤ f x * Real.sin x
    nlinarith
  have hscale := mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 2 * δ / Real.pi)
  nlinarith
theorem cosineSeries_sine_energy_lower {D : ℕ} (hD : 0 < D) (c : Fin D → ℂ) :
    Real.pi / (16 * (D : ℝ)) * (∑ j, ‖c j‖ ^ 2) ≤
      ∫ θ in (0 : ℝ)..Real.pi, ‖chebyshevSeries c (Real.cos θ)‖ ^ 2 * Real.sin θ := by
  let S : ℝ := ∑ j, ‖c j‖ ^ 2
  let δ := Real.pi / (8 * (D : ℝ))
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδhalf : δ ≤ Real.pi / 2 := by
    dsimp [δ]
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by nlinarith)
  have hf : Continuous (fun θ => ‖chebyshevSeries c (Real.cos θ)‖ ^ 2) := by
    unfold chebyshevSeries
    fun_prop
  have h := sine_weighted_integral_lower _ hf (fun θ => sq_nonneg _) ((D : ℝ) * S) δ hδ hδhalf
    (fun θ _ => chebyshevSeries_pointwise_sq_le c (Real.abs_cos_le_one θ))
  have hlow := cosineSeries_energy_lower c
  have hc : 2 * δ / Real.pi = 1 / (4 * (D : ℝ)) := by
    dsimp [δ]
    field_simp
    ring
  have hloss : 2 * δ * ((D : ℝ) * S) = Real.pi / 4 * S := by
    dsimp [δ]
    field_simp
    ring
  rw [hc, hloss] at h
  have hcmp := mul_le_mul_of_nonneg_right hlow (by positivity : 0 ≤ 1 / (4 * (D : ℝ)))
  change Real.pi / 2 * S * (1 / (4 * (D : ℝ))) ≤ _ at hcmp
  have heq : Real.pi / (16 * (D : ℝ)) * S =
      (Real.pi / 2 * S - Real.pi / 4 * S) * (1 / (4 * (D : ℝ))) := by ring
  rw [heq]
  nlinarith
end E345Port
end
section
namespace E345Port
open Finset Polynomial MeasureTheory intervalIntegral
noncomputable def shiftedChebyshevSeries {D : ℕ} (c : Fin D → ℂ) (x : ℝ) : ℂ :=
  ∑ j, c j * (shiftedChebyshev ℂ (j : ℕ)).eval (x : ℂ)
theorem shiftedChebyshevSeries_eq {D : ℕ} (c : Fin D → ℂ) (x : ℝ) :
    shiftedChebyshevSeries c x = chebyshevSeries c (2 * x - 1) := by
  unfold shiftedChebyshevSeries chebyshevSeries
  apply sum_congr rfl
  intro j _
  rw [shiftedChebyshev_complex_eval, shiftedChebyshev_eval]
theorem integral_cos_sine_substitution (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ) =
      ∫ x in (-1 : ℝ)..1, g x := by
  have h := integral_comp_mul_deriv (a := (0 : ℝ)) (b := Real.pi)
    (f := Real.cos) (f' := fun θ => -Real.sin θ) (g := g)
    (fun θ _ => Real.hasDerivAt_cos θ) (by fun_prop) hg
  simp only [Function.comp_apply, Real.cos_zero, Real.cos_pi] at h
  have hfun : (fun θ => g (Real.cos θ) * -Real.sin θ) =
      (fun θ => -(g (Real.cos θ) * Real.sin θ)) := by funext θ; ring
  rw [hfun, intervalIntegral.integral_neg, integral_symm (a := (-1 : ℝ)) (b := 1)] at h
  exact neg_injective h
theorem shiftedChebyshevSeries_integral_norm_sq {D : ℕ} (c : Fin D → ℂ) :
    (∫ x in (0 : ℝ)..1, ‖shiftedChebyshevSeries c x‖ ^ 2) =
      (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, ‖chebyshevSeries c x‖ ^ 2 := by
  simp_rw [shiftedChebyshevSeries_eq]
  have h := integral_comp_mul_sub (a := (0 : ℝ)) (b := (1 : ℝ))
    (fun x => ‖chebyshevSeries c x‖ ^ 2) (by norm_num : (2 : ℝ) ≠ 0) 1
  norm_num at h ⊢
  exact h
theorem shiftedChebyshevSeries_continuous_energy_lower {D : ℕ} (hD : 0 < D) (c : Fin D → ℂ) :
    Real.pi / (32 * (D : ℝ)) * (∑ j, ‖c j‖ ^ 2) ≤
      ∫ x in (0 : ℝ)..1, ‖shiftedChebyshevSeries c x‖ ^ 2 := by
  have hg : Continuous (fun x => ‖chebyshevSeries c x‖ ^ 2) := by
    unfold chebyshevSeries
    fun_prop
  have h := cosineSeries_sine_energy_lower hD c
  rw [integral_cos_sine_substitution _ hg] at h
  rw [shiftedChebyshevSeries_integral_norm_sq]
  have hhalf := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  convert! hhalf using 1
  ring
end E345Port
end
section
namespace E345Port
open Finset MeasureTheory intervalIntegral
theorem uniform_cell_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) (hf : Continuous f)
    (K : ℝ) (hK : 0 ≤ K)
    (hLip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖f x - f y‖ ≤ K * |x - y|)
    (L n : ℕ) (hL : 0 < L) (hn : n < L) :
    ‖(1 / (L : ℝ)) • f ((n : ℝ) / L) -
        ∫ x in ((n : ℝ) / L)..((n + 1 : ℕ) : ℝ) / L, f x‖ ≤ K / (L : ℝ) ^ 2 := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  let a : ℝ := (n : ℝ) / L
  let b : ℝ := ((n + 1 : ℕ) : ℝ) / L
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hLR.le
  have hb : b ≤ 1 := (div_le_one hLR).mpr (by exact_mod_cast Nat.succ_le_of_lt hn)
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hLR.le
  have hwidth : b - a = 1 / (L : ℝ) := by dsimp [a, b]; push_cast; ring
  have hcell : ‖∫ x in a..b, f a - f x‖ ≤ (K / L) * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hxx : x ∈ Set.Icc a b := (Set.uIoc_of_le hab ▸ hx) |> Set.Ioc_subset_Icc_self
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hxx.1, hxx.2.trans hb⟩
    have ha01 : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
    have h := hLip a ha01 x hx01
    rw [abs_of_nonpos (sub_nonpos.mpr hxx.1)] at h
    have hdx : -(a - x) ≤ 1 / (L : ℝ) := by linarith [hxx.2]
    have hmul := mul_le_mul_of_nonneg_left hdx hK
    calc
      _ ≤ K * -(a - x) := h
      _ ≤ K * (1 / L) := hmul
      _ = _ := by ring
  have heq : (1 / (L : ℝ)) • f a - (∫ x in a..b, f x) =
      ∫ x in a..b, f a - f x := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
      intervalIntegral.integral_const, hwidth]
  change ‖(1 / (L : ℝ)) • f a - (∫ x in a..b, f x)‖ ≤ _
  rw [heq]
  calc
    _ ≤ (K / L) * |b - a| := hcell
    _ = K / (L : ℝ) ^ 2 := by rw [hwidth, abs_of_pos (by positivity)]; ring
theorem uniform_sampling_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) (hf : Continuous f)
    (K : ℝ) (hK : 0 ≤ K)
    (hLip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖f x - f y‖ ≤ K * |x - y|)
    (L : ℕ) (hL : 0 < L) :
    ‖(1 / (L : ℝ)) • (∑ n ∈ range L, f ((n : ℝ) / L)) -
        ∫ x in (0 : ℝ)..1, f x‖ ≤ K / L := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hsum := sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun n => (n : ℝ) / L) (n := L)
    (fun k _ => hf.intervalIntegrable ((k : ℝ) / L) (((k + 1 : ℕ) : ℝ) / L))
  simp only [Nat.cast_zero, zero_div, div_self (ne_of_gt hLR)] at hsum
  rw [← hsum, Finset.smul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ range L,
        ‖(1 / (L : ℝ)) • f ((n : ℝ) / L) -
          ∫ x in ((n : ℝ) / L)..((n + 1 : ℕ) : ℝ) / L, f x‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ range L, K / (L : ℝ) ^ 2 :=
      sum_le_sum (fun n hn => uniform_cell_error_le f hf K hK hLip L n hL (mem_range.mp hn))
    _ = K / L := by simp; field_simp
end E345Port
end
section
namespace E345Port
open Finset Polynomial MeasureTheory
noncomputable def chebyshevCoefficientMass {D : ℕ} (c : Fin D → ℂ) : ℝ := ∑ j, ‖c j‖
theorem chebyshevCoefficientMass_nonneg {D : ℕ} (c : Fin D → ℂ) :
    0 ≤ chebyshevCoefficientMass c := sum_nonneg (fun _ _ => norm_nonneg _)
theorem shiftedChebyshevSeries_norm_le {D : ℕ} (c : Fin D → ℂ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖shiftedChebyshevSeries c x‖ ≤ chebyshevCoefficientMass c := by
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro j _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (shiftedChebyshev_complex_norm_le j hx)
theorem shiftedChebyshevSeries_difference_le {D : ℕ} (c : Fin D → ℂ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ‖shiftedChebyshevSeries c x - shiftedChebyshevSeries c y‖ ≤
      2 * (D : ℝ) ^ 2 * chebyshevCoefficientMass c * |x - y| := by
  unfold shiftedChebyshevSeries
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ j, ‖c j * (shiftedChebyshev ℂ j).eval (x : ℂ) -
        c j * (shiftedChebyshev ℂ j).eval (y : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖c j‖ * (2 * (D : ℝ) ^ 2 * |x - y|) := by
      apply sum_le_sum
      intro j _
      rw [← mul_sub, norm_mul, shiftedChebyshev_complex_eval, shiftedChebyshev_complex_eval,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have h := shiftedChebyshev_real_difference_le (j : ℕ) hy hx
      have hj : (j : ℝ) ≤ D := by exact_mod_cast j.isLt.le
      have hsq : (j : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg j.val (α := ℝ)]
      have hmul := mul_le_mul_of_nonneg_right hsq (abs_nonneg (x - y))
      nlinarith
    _ = _ := by rw [← sum_mul]; unfold chebyshevCoefficientMass; ring
theorem norm_sq_difference_le (u v : ℂ) (B : ℝ)
    (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ 2 * B * ‖u - v‖ := by
  have hsum : 0 ≤ ‖u‖ + ‖v‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have heq : ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) := by ring
  rw [heq, abs_mul, abs_of_nonneg hsum]
  have h := mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le u v) hsum
  have h' := mul_le_mul_of_nonneg_left (show ‖u‖ + ‖v‖ ≤ 2 * B by linarith) (norm_nonneg (u - v))
  nlinarith
theorem shiftedChebyshevSeries_norm_sq_difference_le {D : ℕ} (c : Fin D → ℂ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |‖shiftedChebyshevSeries c x‖ ^ 2 - ‖shiftedChebyshevSeries c y‖ ^ 2| ≤
      4 * (D : ℝ) ^ 2 * chebyshevCoefficientMass c ^ 2 * |x - y| := by
  have h := norm_sq_difference_le _ _ (chebyshevCoefficientMass c)
    (shiftedChebyshevSeries_norm_le c hx) (shiftedChebyshevSeries_norm_le c hy)
  have h' := mul_le_mul_of_nonneg_left (shiftedChebyshevSeries_difference_le c hx hy)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (chebyshevCoefficientMass_nonneg c))
  nlinarith
theorem shiftedChebyshevSeries_sampling_error {D : ℕ} (c : Fin D → ℂ) (L : ℕ) (hL : 0 < L) :
    |(1 / (L : ℝ)) * (∑ n ∈ range L, ‖shiftedChebyshevSeries c ((n : ℝ) / L)‖ ^ 2) -
        ∫ x in (0 : ℝ)..1, ‖shiftedChebyshevSeries c x‖ ^ 2| ≤
      (4 * (D : ℝ) ^ 2 * chebyshevCoefficientMass c ^ 2) / L := by
  have hf : Continuous (fun x => ‖shiftedChebyshevSeries c x‖ ^ 2) := by
    unfold shiftedChebyshevSeries
    fun_prop
  simpa only [Real.norm_eq_abs, smul_eq_mul] using uniform_sampling_error_le _ hf
    (4 * (D : ℝ) ^ 2 * chebyshevCoefficientMass c ^ 2) (by positivity)
    (fun x hx y hy => by
      rw [Real.norm_eq_abs]
      exact shiftedChebyshevSeries_norm_sq_difference_le c hx hy) L hL
end E345Port
end
section
namespace E345Port
open Finset Complex
open scoped ComplexConjugate
theorem matrix_sum_re_ge_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (G : I → I → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hG : ∀ i j, i ≠ j → ‖G i j‖ ≤ E) :
    (∑ i, (G i i).re) - (Fintype.card I : ℝ) ^ 2 * E ≤
      ∑ i, ∑ j, (G i j).re := by
  have hterm (i j : I) : (if i = j then (G i i).re else 0) - E ≤ (G i j).re := by
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      linarith
    · rw [ite_eq_right hij, zero_sub]
      exact (abs_le.mp ((abs_re_le_norm (G i j)).trans (hG i j hij))).1
  have hsum := sum_le_sum (s := (univ : Finset I)) (fun i _ =>
    sum_le_sum (s := (univ : Finset I)) (fun j _ => hterm i j))
  have heq : (∑ i, ∑ j, ((if i = j then (G i i).re else 0) - E)) =
      (∑ i, (G i i).re) - (Fintype.card I : ℝ) ^ 2 * E := by
    simp only [sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
    ring
  rwa [heq] at hsum
theorem discreteGram_self_re {I A : Type*} (S : Finset A) (v : I → A → ℂ) (i : I) :
    (discreteGram S v i i).re = ∑ n ∈ S, ‖v i n‖ ^ 2 := by
  rw [discreteGram, re_sum]
  apply sum_congr rfl
  intro n _
  exact (complex_sq_norm_re _).symm
theorem discrete_sum_energy_ge_diagonal {I A : Type*} [Fintype I] [DecidableEq I]
    (S : Finset A) (v : I → A → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hG : ∀ i j, i ≠ j → ‖discreteGram S v i j‖ ≤ E) :
    (∑ i, ∑ n ∈ S, ‖v i n‖ ^ 2) - (Fintype.card I : ℝ) ^ 2 * E ≤
      ∑ n ∈ S, ‖∑ i, v i n‖ ^ 2 := by
  have heq := discrete_energy_gram_identity S v (fun _ => (1 : ℂ))
  simp only [one_mul, map_one] at heq
  rw [heq]
  have h := matrix_sum_re_ge_diagonal (discreteGram S v) E hE hG
  simpa only [discreteGram_self_re] using h
end E345Port
end
section
namespace E345Port
open Finset Complex
open scoped ComplexConjugate
theorem unitGrid_mem (L n : ℕ) (hL : 0 < L) (hn : n ≤ L) :
    (n : ℝ) / L ∈ Set.Icc (0 : ℝ) 1 := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  exact ⟨div_nonneg (Nat.cast_nonneg _) hLR.le,
    (div_le_one hLR).mpr (by exact_mod_cast hn)⟩
theorem unitGrid_step_abs (L n : ℕ) (hL : 0 < L) :
    |((n + 1 : ℕ) : ℝ) / L - (n : ℝ) / L| = 1 / (L : ℝ) := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have heq : ((n + 1 : ℕ) : ℝ) / L - (n : ℝ) / L = 1 / (L : ℝ) := by push_cast; ring
  rw [heq, abs_of_pos (by positivity)]
noncomputable def chebyshevPhase {D : ℕ} (z : ℂ) (c : Fin D → ℂ) (L n : ℕ) : ℂ :=
  modulatedSequence z (fun n => shiftedChebyshevSeries c ((n : ℝ) / L)) n
theorem chebyshevPhase_norm {D : ℕ} (z : ℂ) (hz : ‖z‖ = 1)
    (c : Fin D → ℂ) (L n : ℕ) :
    ‖chebyshevPhase z c L n‖ = ‖shiftedChebyshevSeries c ((n : ℝ) / L)‖ := by
  simp only [chebyshevPhase, modulatedSequence, norm_mul, norm_pow, hz, one_pow, mul_one]
theorem chebyshev_sample_step_le {D : ℕ} (c : Fin D → ℂ) (B : ℝ)
    (hB : chebyshevCoefficientMass c ≤ B) (L : ℕ) (hL : 0 < L)
    (n : ℕ) (hn : n < L - 1) :
    ‖shiftedChebyshevSeries c (((n + 1 : ℕ) : ℝ) / L) -
      shiftedChebyshevSeries c ((n : ℝ) / L)‖ ≤ (2 * (D : ℝ) ^ 2 * B) / L := by
  have h := shiftedChebyshevSeries_difference_le c
    (unitGrid_mem L (n + 1) hL (by omega)) (unitGrid_mem L n hL (by omega))
  rw [unitGrid_step_abs L n hL] at h
  have hmul := mul_le_mul_of_nonneg_left hB
    (by positivity : 0 ≤ 2 * (D : ℝ) ^ 2 * (1 / L))
  ring_nf at h hmul ⊢
  nlinarith
theorem chebyshevPhase_cross_bound {D : ℕ} (a b : Fin D → ℂ)
    (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (B δ : ℝ) (hB : 0 ≤ B) (ha : chebyshevCoefficientMass a ≤ B)
    (hb : chebyshevCoefficientMass b ≤ B) (hδ : 0 < δ) (hsep : δ ≤ ‖conj x * y - 1‖)
    (L : ℕ) (hL : 0 < L) :
    ‖∑ n ∈ range L, conj (chebyshevPhase x a L n) * chebyshevPhase y b L n‖ ≤
      (1 + 4 * (D : ℝ) ^ 2) * B ^ 2 * (2 / δ) := by
  have h := modulated_discreteGram_offDiagonal_le
    (fun n => shiftedChebyshevSeries a ((n : ℝ) / L))
    (fun n => shiftedChebyshevSeries b ((n : ℝ) / L)) x y hx hy L hL B
    (2 * (D : ℝ) ^ 2 * B) δ hB (by positivity) hδ hsep
    (fun n hn => (shiftedChebyshevSeries_norm_le a (unitGrid_mem L n hL hn.le)).trans ha)
    (fun n hn => (shiftedChebyshevSeries_norm_le b (unitGrid_mem L n hL hn.le)).trans hb)
    (fun n hn => chebyshev_sample_step_le a B ha L hL n hn)
    (fun n hn => chebyshev_sample_step_le b B hb L hL n hn)
  change ‖∑ n ∈ range L, conj (chebyshevPhase x a L n) * chebyshevPhase y b L n‖ ≤ _ at h
  convert! h using 1
  ring
theorem chebyshev_sample_energy_mass_lower {D : ℕ} (hD : 0 < D)
    (c : Fin D → ℂ) (L : ℕ) (hL : 0 < L) :
    (L : ℝ) * (Real.pi / (32 * (D : ℝ))) * (∑ j, ‖c j‖ ^ 2) -
      4 * (D : ℝ) ^ 2 * chebyshevCoefficientMass c ^ 2 ≤
        ∑ n ∈ range L, ‖shiftedChebyshevSeries c ((n : ℝ) / L)‖ ^ 2 := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have he := (abs_le.mp (shiftedChebyshevSeries_sampling_error c L hL)).1
  have hl := shiftedChebyshevSeries_continuous_energy_lower hD c
  have hn : (Real.pi / (32 * (D : ℝ))) * (∑ j, ‖c j‖ ^ 2) -
      (4 * (D : ℝ) ^ 2 * chebyshevCoefficientMass c ^ 2) / L ≤
        (1 / (L : ℝ)) * ∑ n ∈ range L, ‖shiftedChebyshevSeries c ((n : ℝ) / L)‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hn hLR.le
  calc
    _ = (L : ℝ) * ((Real.pi / (32 * (D : ℝ))) * (∑ j, ‖c j‖ ^ 2) -
        (4 * (D : ℝ) ^ 2 * chebyshevCoefficientMass c ^ 2) / L) := by field_simp
    _ ≤ (L : ℝ) * ((1 / (L : ℝ)) * ∑ n ∈ range L,
        ‖shiftedChebyshevSeries c ((n : ℝ) / L)‖ ^ 2) := hmul
    _ = _ := by field_simp
end E345Port
end
section
namespace E345Port
open Finset Complex
open scoped ComplexConjugate
noncomputable def totalChebyshevMass {I : Type*} [Fintype I] {D : ℕ}
    (c : I → Fin D → ℂ) : ℝ := ∑ i, chebyshevCoefficientMass (c i)
theorem totalChebyshevMass_nonneg {I : Type*} [Fintype I] {D : ℕ}
    (c : I → Fin D → ℂ) : 0 ≤ totalChebyshevMass c :=
  sum_nonneg (fun i _ => chebyshevCoefficientMass_nonneg (c i))
theorem chebyshevMass_le_total {I : Type*} [Fintype I] {D : ℕ}
    (c : I → Fin D → ℂ) (i : I) : chebyshevCoefficientMass (c i) ≤ totalChebyshevMass c :=
  single_le_sum (fun j _ => chebyshevCoefficientMass_nonneg (c j)) (mem_univ i)
theorem totalChebyshevMass_sq_le {I : Type*} [Fintype I] {D : ℕ}
    (c : I → Fin D → ℂ) :
    totalChebyshevMass c ^ 2 ≤ (Fintype.card I : ℝ) * D * ∑ i, ∑ j, ‖c i j‖ ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (I × Fin D))
    (fun _ => (1 : ℝ)) (fun ij => ‖c ij.1 ij.2‖)
  simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Fintype.sum_prod_type, Nat.cast_mul,
    totalChebyshevMass, chebyshevCoefficientMass] using h
noncomputable def chebyshevMixingCost (R D : ℕ) (δ : ℝ) : ℝ :=
  4 * R * (D : ℝ) ^ 2 + (R : ℝ) ^ 2 * (1 + 4 * (D : ℝ) ^ 2) * (2 / δ)
theorem mixedChebyshev_energy_mass_lower {I : Type*} [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 0 < D) (c : I → Fin D → ℂ) (z : I → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖conj (z i) * z j - 1‖)
    (L : ℕ) (hL : 0 < L) :
    (L : ℝ) * (Real.pi / (32 * (D : ℝ))) * (∑ i, ∑ j, ‖c i j‖ ^ 2) -
        chebyshevMixingCost (Fintype.card I) D δ * totalChebyshevMass c ^ 2 ≤
      ∑ n ∈ range L, ‖∑ i, chebyshevPhase (z i) (c i) L n‖ ^ 2 := by
  let B := totalChebyshevMass c
  let R := Fintype.card I
  let E := (1 + 4 * (D : ℝ) ^ 2) * B ^ 2 * (2 / δ)
  let v : I → ℕ → ℂ := fun i => chebyshevPhase (z i) (c i) L
  have hB := totalChebyshevMass_nonneg c
  have hBi (i : I) : chebyshevCoefficientMass (c i) ≤ B := chebyshevMass_le_total c i
  have hcross := discrete_sum_energy_ge_diagonal (range L) v E (by dsimp [E]; positivity)
    (fun i j hij => chebyshevPhase_cross_bound (c i) (c j) (z i) (z j) (hz i) (hz j)
      B δ hB (hBi i) (hBi j) hδ (hsep i j hij) L hL)
  have hdiag (i : I) :
      (L : ℝ) * (Real.pi / (32 * (D : ℝ))) * (∑ j, ‖c i j‖ ^ 2) -
        4 * (D : ℝ) ^ 2 * B ^ 2 ≤ ∑ n ∈ range L, ‖v i n‖ ^ 2 := by
    have h := chebyshev_sample_energy_mass_lower hD (c i) L hL
    have hsquare := pow_le_pow_left₀ (chebyshevCoefficientMass_nonneg (c i)) (hBi i) 2
    have hcost := mul_le_mul_of_nonneg_left hsquare (by positivity : 0 ≤ 4 * (D : ℝ) ^ 2)
    have hv : (∑ n ∈ range L, ‖v i n‖ ^ 2) =
        ∑ n ∈ range L, ‖shiftedChebyshevSeries (c i) ((n : ℝ) / L)‖ ^ 2 := by
      apply sum_congr rfl
      intro n _
      dsimp only [v]
      rw [chebyshevPhase_norm _ (hz i)]
    rw [hv]
    linarith
  have hsum := sum_le_sum (s := (univ : Finset I)) (fun i _ => hdiag i)
  simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hsum
  dsimp only [E, R] at hcross
  change _ ≤ ∑ n ∈ range L, ‖∑ i, v i n‖ ^ 2
  unfold chebyshevMixingCost
  change (L : ℝ) * (Real.pi / (32 * (D : ℝ))) * (∑ i, ∑ j, ‖c i j‖ ^ 2) -
      (4 * (Fintype.card I : ℝ) * (D : ℝ) ^ 2 +
        (Fintype.card I : ℝ) ^ 2 * (1 + 4 * (D : ℝ) ^ 2) * (2 / δ)) * B ^ 2 ≤ _
  nlinarith
theorem mixedChebyshev_energy_lower {I : Type*} [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 0 < D) (c : I → Fin D → ℂ) (z : I → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖conj (z i) * z j - 1‖)
    (L : ℕ) (hL : 0 < L) :
    ((L : ℝ) * (Real.pi / (32 * (D : ℝ))) -
        chebyshevMixingCost (Fintype.card I) D δ * (Fintype.card I : ℝ) * D) *
          (∑ i, ∑ j, ‖c i j‖ ^ 2) ≤
      ∑ n ∈ range L, ‖∑ i, chebyshevPhase (z i) (c i) L n‖ ^ 2 := by
  have h := mixedChebyshev_energy_mass_lower hD c z hz δ hδ hsep L hL
  have hcost : 0 ≤ chebyshevMixingCost (Fintype.card I) D δ := by
    unfold chebyshevMixingCost
    positivity
  have hm := mul_le_mul_of_nonneg_left (totalChebyshevMass_sq_le c) hcost
  nlinarith
theorem mixedChebyshev_half_energy_lower {I : Type*} [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 0 < D) (c : I → Fin D → ℂ) (z : I → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖conj (z i) * z j - 1‖)
    (L : ℕ) (hL : 0 < L)
    (hbudget : chebyshevMixingCost (Fintype.card I) D δ * (Fintype.card I : ℝ) * D ≤
      (L : ℝ) * (Real.pi / (64 * (D : ℝ)))) :
    (L : ℝ) * (Real.pi / (64 * (D : ℝ))) * (∑ i, ∑ j, ‖c i j‖ ^ 2) ≤
      ∑ n ∈ range L, ‖∑ i, chebyshevPhase (z i) (c i) L n‖ ^ 2 := by
  have h := mixedChebyshev_energy_lower hD c z hz δ hδ hsep L hL
  have hp : Real.pi / (32 * (D : ℝ)) = 2 * (Real.pi / (64 * (D : ℝ))) := by ring
  have hcoef : (L : ℝ) * (Real.pi / (64 * (D : ℝ))) ≤
      (L : ℝ) * (Real.pi / (32 * (D : ℝ))) -
        chebyshevMixingCost (Fintype.card I) D δ * (Fintype.card I : ℝ) * D := by
    rw [hp]
    linarith
  exact (mul_le_mul_of_nonneg_right hcoef (sum_nonneg (fun _ _ => sum_nonneg
    (fun _ _ => sq_nonneg _)))).trans h
end E345Port
end
section
namespace E345Port
open Finset Complex
open scoped ComplexConjugate
theorem cyclotomicRootIndex_card_le (N : ℕ) :
    Fintype.card (CyclotomicRootIndex (Icc 1 N)) ≤ N ^ 2 := by
  classical
  change Fintype.card (Σ n : ↥(Icc 1 N), ↥(primitiveRoots (n : ℕ) ℂ)) ≤ N ^ 2
  rw [Fintype.card_sigma]
  have hcard (n : ↥(Icc 1 N)) : Fintype.card ↥(primitiveRoots (n : ℕ) ℂ) =
      (n : ℕ).totient := by
    rw [Fintype.card_coe]
    exact (isPrimitiveRoot_exp (n : ℕ) (Nat.ne_of_gt (mem_Icc.mp n.property).1)).card_primitiveRoots
  simp_rw [hcard]
  calc
    (∑ n : ↥(Icc 1 N), (n : ℕ).totient) ≤ ∑ _n : ↥(Icc 1 N), N := by
      apply sum_le_sum
      intro n _
      exact (Nat.totient_le n).trans (mem_Icc.mp n.property).2
    _ = N ^ 2 := by simp [Nat.card_Icc, pow_two]
theorem chebyshevMixingCost_polynomial_bound (R D N : ℕ)
    (hD : 0 < D) (hN : 0 < N) (hR : R ≤ N ^ 2) :
    chebyshevMixingCost R D (1 / (N : ℝ) ^ 2) * (R : ℝ) * D ≤
      16 * (N : ℝ) ^ 8 * (D : ℝ) ^ 3 := by
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hRR : (R : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hR
  have hN4 : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 8 := pow_le_pow_right₀ hNR (by omega)
  have hD3 : (D : ℝ) ≤ (D : ℝ) ^ 3 := le_self_pow₀ hDR (by omega)
  calc
    _ = 4 * (R : ℝ) ^ 2 * (D : ℝ) ^ 3 +
        2 * (R : ℝ) ^ 3 * (N : ℝ) ^ 2 * D +
        8 * (R : ℝ) ^ 3 * (N : ℝ) ^ 2 * (D : ℝ) ^ 3 := by
      unfold chebyshevMixingCost
      field_simp
      ring
    _ ≤ 4 * ((N : ℝ) ^ 2) ^ 2 * (D : ℝ) ^ 3 +
        2 * ((N : ℝ) ^ 2) ^ 3 * (N : ℝ) ^ 2 * D +
        8 * ((N : ℝ) ^ 2) ^ 3 * (N : ℝ) ^ 2 * (D : ℝ) ^ 3 := by gcongr
    _ = 4 * (N : ℝ) ^ 4 * (D : ℝ) ^ 3 +
        2 * (N : ℝ) ^ 8 * D + 8 * (N : ℝ) ^ 8 * (D : ℝ) ^ 3 := by ring
    _ ≤ 4 * (N : ℝ) ^ 8 * (D : ℝ) ^ 3 +
        2 * (N : ℝ) ^ 8 * (D : ℝ) ^ 3 + 8 * (N : ℝ) ^ 8 * (D : ℝ) ^ 3 := by gcongr
    _ ≤ _ := by nlinarith [show (0 : ℝ) ≤ (N : ℝ) ^ 8 * (D : ℝ) ^ 3 by positivity]
theorem cyclotomicChebyshev_energy_lower (N D L : ℕ) (hN : 0 < N) (hD : 0 < D) (hL : 0 < L)
    (hlarge : 1024 * (N : ℝ) ^ 8 * (D : ℝ) ^ 4 ≤ Real.pi * L)
    (c : CyclotomicRootIndex (Icc 1 N) → Fin D → ℂ) :
    (L : ℝ) * (Real.pi / (64 * (D : ℝ))) * (∑ i, ∑ j, ‖c i j‖ ^ 2) ≤
      ∑ n ∈ range L, ‖∑ i, chebyshevPhase (cyclotomicRootValue i) (c i) L n‖ ^ 2 := by
  classical
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  apply mixedChebyshev_half_energy_lower hD c (@cyclotomicRootValue (Icc 1 N))
    (fun i => ((isPrimitiveRoot_of_mem_primitiveRoots i.2.property).isOfFinOrder
      (Nat.ne_of_gt (mem_Icc.mp i.1.property).1)).norm_eq_one)
    (1 / (N : ℝ) ^ 2) (by positivity)
    (fun i j hij => cyclotomic_root_separation N i j hij) L hL
  have hcost := chebyshevMixingCost_polynomial_bound
    (Fintype.card (CyclotomicRootIndex (Icc 1 N))) D N hD hN (cyclotomicRootIndex_card_le N)
  have hbudget : 16 * (N : ℝ) ^ 8 * (D : ℝ) ^ 3 ≤
      (L : ℝ) * (Real.pi / (64 * (D : ℝ))) := by
    have heq : (L : ℝ) * (Real.pi / (64 * (D : ℝ))) =
        ((L : ℝ) * Real.pi) / (64 * (D : ℝ)) := by ring
    rw [heq]
    apply (le_div_iff₀ (by positivity : 0 < 64 * (D : ℝ))).mpr
    nlinarith [hlarge]
  exact hcost.trans hbudget
end E345Port
end
section
namespace E345Port
open Finset
def padFin {R : Type*} [Zero R] {m D : ℕ} (a : Fin m → R) (j : Fin D) : R :=
  if h : j.val < m then a ⟨j.val, h⟩ else 0
theorem padFin_castLE {R : Type*} [Zero R] {m D : ℕ}
    (a : Fin m → R) (hm : m ≤ D) (i : Fin m) :
    padFin a (Fin.castLE hm i) = a i := by
  simp [padFin, i.isLt]
theorem padFin_eq_zero {R : Type*} [Zero R] {m D : ℕ}
    (a : Fin m → R) (j : Fin D) (hj : m ≤ j.val) : padFin a j = 0 := by
  simp only [padFin, dite_eq_right (by omega : ¬j.val < m)]
theorem sum_padFin_smul {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {m D : ℕ} (a : Fin m → R) (hm : m ≤ D) (v : Fin D → M) :
    (∑ j : Fin D, padFin a j • v j) = ∑ i : Fin m, a i • v (Fin.castLE hm i) := by
  classical
  let S := (univ : Finset (Fin m)).image (Fin.castLE hm)
  calc
    _ = ∑ j ∈ S, padFin a j • v j := by
      symm
      apply sum_subset (subset_univ S)
      intro j _ hj
      have hlarge : m ≤ j.val := by
        by_contra h
        have hjm : j.val < m := by omega
        have heq : Fin.castLE hm (⟨j.val, hjm⟩ : Fin m) = j := by apply Fin.ext; rfl
        exact hj (mem_image.mpr ⟨⟨j.val, hjm⟩, mem_univ _, heq⟩)
      rw [padFin_eq_zero a j hlarge, zero_smul]
    _ = _ := by
      rw [show S = (univ : Finset (Fin m)).image (Fin.castLE hm) from rfl,
        sum_image (fun _ _ _ _ h => Fin.castLE_injective hm h)]
      apply sum_congr rfl
      intro i _
      rw [padFin_castLE]
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem shiftedChebyshev_expansion_top_coeff {K : Type*} [Field K] [CharZero K]
    {m : ℕ} (a : Fin m → K) (hm : 0 < m) :
    (∑ j, a j • shiftedChebyshev K j).coeff (m - 1) =
      a ⟨m - 1, by omega⟩ * ((2 : K) ^ (m - 1 - 1) * 2 ^ (m - 1)) := by
  rw [finsetSum_coeff, sum_eq_single (⟨m - 1, by omega⟩ : Fin m)]
  · simp only [coeff_smul, smul_eq_mul]
    congr 1
    rw [← shiftedChebyshev_leadingCoeff K (m - 1), leadingCoeff, shiftedChebyshev_natDegree]
  · intro j _ hj
    have hjlt : j.val < m - 1 := by
      have hjne : j.val ≠ m - 1 := fun h => hj (Fin.ext h)
      omega
    rw [coeff_smul, coeff_eq_zero_of_natDegree_lt (by rw [shiftedChebyshev_natDegree]; exact hjlt), smul_zero]
  · intro h
    exact False.elim (h (mem_univ _))
theorem exists_supported_chebyshev_expansion {K : Type*} [Field K] [CharZero K]
    (P : K[X]) (m D : ℕ) (hmD : m ≤ D) (hP : P.degree < m) :
    ∃ c : Fin D → K,
      (∀ j : Fin D, m ≤ j.val → c j = 0) ∧
      P = ∑ j, c j • shiftedChebyshev K j ∧
      (∀ hm : 0 < m,
        P.coeff (m - 1) = c ⟨m - 1, by omega⟩ * ((2 : K) ^ (m - 1 - 1) * 2 ^ (m - 1))) := by
  obtain ⟨a, ha⟩ := exists_shiftedChebyshev_expansion P m hP
  refine ⟨padFin a, fun j hj => padFin_eq_zero a j hj, ?_, ?_⟩
  · rw [sum_padFin_smul a hmD]
    exact ha
  · intro hm
    have hc := shiftedChebyshev_expansion_top_coeff a hm
    rw [← ha] at hc
    simpa [padFin, show m - 1 < m by omega] using hc
theorem exists_scaled_chebyshev_expansion {K : Type*} [Field K] [CharZero K]
    (P : K[X]) (s : K) (hs : s ≠ 0) (m D : ℕ) (hmD : m ≤ D) (hP : P.degree < m) :
    ∃ c : Fin D → K,
      (∀ j : Fin D, m ≤ j.val → c j = 0) ∧
      P.comp (C s * X) = ∑ j, c j • shiftedChebyshev K j ∧
      (∀ hm : 0 < m,
        P.coeff (m - 1) * s ^ (m - 1) =
          c ⟨m - 1, by omega⟩ * ((2 : K) ^ (m - 1 - 1) * 2 ^ (m - 1))) := by
  have hcomp : (P.comp (C s * X)).degree < m := by
    rw [degree_comp (by rw [degree_C_mul_X hs]; norm_num), degree_C_mul_X hs, mul_one]
    exact hP
  obtain ⟨c, hc0, hc, hctop⟩ := exists_supported_chebyshev_expansion (P.comp (C s * X)) m D hmD hcomp
  refine ⟨c, hc0, hc, ?_⟩
  intro hm
  simpa only [comp_C_mul_X_coeff] using hctop hm
theorem shiftedChebyshev_topScale_norm_le (b : ℕ) :
    ‖((2 : ℂ) ^ (b - 1) * 2 ^ b)‖ ≤ (4 : ℝ) ^ b := by
  have hn : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [norm_mul, norm_pow, norm_pow, hn]
  calc
    (2 : ℝ) ^ (b - 1) * 2 ^ b ≤ 2 ^ b * 2 ^ b := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le b 1)
    _ = 4 ^ b := by rw [← mul_pow]; norm_num
theorem scaled_chebyshev_top_norm_lower (P : ℂ[X]) (s : ℂ) (b : ℕ) (d : ℂ)
    (htop : P.coeff b * s ^ b = d * ((2 : ℂ) ^ (b - 1) * 2 ^ b)) :
    ‖P.coeff b‖ * ‖s‖ ^ b / (4 : ℝ) ^ b ≤ ‖d‖ := by
  have hn := congrArg norm htop
  simp only [norm_mul, norm_pow] at hn
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ b)).mpr
  calc
    _ = ‖d‖ * ‖((2 : ℂ) ^ (b - 1) * 2 ^ b)‖ := by simpa only [norm_mul, norm_pow] using hn
    _ ≤ ‖d‖ * (4 : ℝ) ^ b :=
      mul_le_mul_of_nonneg_left (shiftedChebyshev_topScale_norm_le b) (norm_nonneg _)
end E345Port
end
section
namespace E345Port
open Finset Polynomial
noncomputable def polynomialFrequencySum {I : Type*} [Fintype I]
    (P : I → ℂ[X]) (z : I → ℂ) (n : ℕ) : ℂ :=
  ∑ i, z i ^ n * (P i).eval (n : ℂ)
theorem scaled_chebyshev_samples {D : ℕ} (P : ℂ[X]) (d : Fin D → ℂ)
    (L : ℕ) (hL : 0 < L)
    (hd : P.comp (C (L : ℂ) * X) = ∑ j, d j • shiftedChebyshev ℂ j) (n : ℕ) :
    shiftedChebyshevSeries d ((n : ℝ) / L) = P.eval (n : ℂ) := by
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hL
  have hx : (L : ℂ) * (((n : ℝ) / L : ℝ) : ℂ) = n := by push_cast; field_simp
  have h := congrArg (fun Q : ℂ[X] => Q.eval (((n : ℝ) / L : ℝ) : ℂ)) hd
  simp only [eval_comp, eval_mul, eval_C, eval_X, hx, eval_finsetSum, eval_smul, smul_eq_mul] at h
  exact h.symm
theorem polynomialFrequency_energy_lower
    (N D L : ℕ) (hN : 0 < N) (hD : 0 < D) (hL : 0 < L)
    (hlarge : 1024 * (N : ℝ) ^ 8 * (D : ℝ) ^ 4 ≤ Real.pi * L)
    (m : CyclotomicRootIndex (Icc 1 N) → ℕ)
    (hmD : ∀ i, m i ≤ D)
    (P : CyclotomicRootIndex (Icc 1 N) → ℂ[X])
    (hP : ∀ i, (P i).degree < m i)
    (i : CyclotomicRootIndex (Icc 1 N)) (hmi : 0 < m i) :
    (L : ℝ) * (Real.pi / (64 * (D : ℝ))) *
        (‖(P i).coeff (m i - 1)‖ * (L : ℝ) ^ (m i - 1) / (4 : ℝ) ^ (m i - 1)) ^ 2 ≤
      ∑ n ∈ range L,
        ‖polynomialFrequencySum P (@cyclotomicRootValue (Icc 1 N)) n‖ ^ 2 := by
  classical
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hL
  have hex (j : CyclotomicRootIndex (Icc 1 N)) :=
    exists_scaled_chebyshev_expansion (P j) (L : ℂ) hLc (m j) D (hmD j) (hP j)
  choose d hd0 hd hdtop using hex
  have hsample (j : CyclotomicRootIndex (Icc 1 N)) (n : ℕ) :
      chebyshevPhase (cyclotomicRootValue j) (d j) L n =
        cyclotomicRootValue j ^ n * (P j).eval (n : ℂ) := by
    rw [chebyshevPhase, modulatedSequence, scaled_chebyshev_samples (P j) (d j) L hL (hd j), mul_comm]
  have he := cyclotomicChebyshev_energy_lower N D L hN hD hL hlarge d
  have hsum : (∑ n ∈ range L, ‖∑ j, chebyshevPhase (cyclotomicRootValue j) (d j) L n‖ ^ 2) =
      ∑ n ∈ range L, ‖polynomialFrequencySum P (@cyclotomicRootValue (Icc 1 N)) n‖ ^ 2 := by
    apply sum_congr rfl
    intro n _
    simp_rw [hsample]
    rfl
  rw [hsum] at he
  let top : Fin D := ⟨m i - 1, by have := hmD i; omega⟩
  have htop := scaled_chebyshev_top_norm_lower (P i) (L : ℂ) (m i - 1) (d i top) (hdtop i hmi)
  rw [Complex.norm_natCast] at htop
  have hpos : 0 ≤ ‖(P i).coeff (m i - 1)‖ * (L : ℝ) ^ (m i - 1) /
      (4 : ℝ) ^ (m i - 1) := by positivity
  have hsq := pow_le_pow_left₀ hpos htop 2
  have hrow : ‖d i top‖ ^ 2 ≤ ∑ j, ‖d i j‖ ^ 2 :=
    single_le_sum (f := fun j => ‖d i j‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ top)
  have hall : (∑ j, ‖d i j‖ ^ 2) ≤ ∑ j, ∑ k, ‖d j k‖ ^ 2 :=
    single_le_sum (f := fun j => ∑ k, ‖d j k‖ ^ 2)
      (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ i)
  have hscale : 0 ≤ (L : ℝ) * (Real.pi / (64 * (D : ℝ))) := by positivity
  exact (mul_le_mul_of_nonneg_left (hsq.trans (hrow.trans hall)) hscale).trans he
end E345Port
end
section
namespace E345Port
open Finset Polynomial
noncomputable def ordinaryComponentPolynomial {m : ℕ} (a : Fin m → ℂ) : ℂ[X] :=
  ∑ j : Fin m, monomial (j : ℕ) (a j)
theorem ordinaryComponentPolynomial_degree {m : ℕ} (a : Fin m → ℂ) :
    (ordinaryComponentPolynomial a).degree < m := by
  apply mem_degreeLT.mp
  exact (degreeLT ℂ m).sum_mem (fun j _ => monomial_coe_mem_degreeLT j (a j))
theorem ordinaryComponentPolynomial_coeff {m : ℕ} (a : Fin m → ℂ) (j : Fin m) :
    (ordinaryComponentPolynomial a).coeff j = a j := by
  rw [ordinaryComponentPolynomial, finsetSum_coeff, sum_eq_single j]
  · simp
  · intro i _ hij
    rw [coeff_monomial, ite_eq_right (fun h => hij (Fin.ext h))]
  · intro h
    exact False.elim (h (mem_univ _))
theorem ordinaryComponentPolynomial_eval {m : ℕ} (a : Fin m → ℂ) (x : ℂ) :
    (ordinaryComponentPolynomial a).eval x = ∑ j, a j * x ^ (j : ℕ) := by
  simp only [ordinaryComponentPolynomial, eval_finsetSum, eval_monomial]
theorem ordinary_expansion_as_frequency_sum {I : Type*} [Fintype I]
    (m : I → ℕ) (z : I → ℂ) (c : (Σ i, Fin (m i)) → ℂ) (f : ℕ → ℂ)
    (hrep : f = ∑ ij, c ij • exponentialPower (z ij.1) ij.2) (n : ℕ) :
    f n = polynomialFrequencySum
      (fun i => ordinaryComponentPolynomial (fun j => c ⟨i, j⟩)) z n := by
  have h := congrFun hrep n
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sigma,
    exponentialPower, exponentialSequence] at h
  rw [h]
  unfold polynomialFrequencySum
  apply sum_congr rfl
  intro i _
  rw [ordinaryComponentPolynomial_eval, mul_sum]
  apply sum_congr rfl
  intro j _
  ring
theorem ordinary_cyclotomic_expansion_energy_lower
    (N D L : ℕ) (hN : 0 < N) (hD : 0 < D) (hL : 0 < L)
    (hlarge : 1024 * (N : ℝ) ^ 8 * (D : ℝ) ^ 4 ≤ Real.pi * L)
    (m : ℕ → ℕ) (hmD : ∀ t ∈ Icc 1 N, m t ≤ D)
    (f : ℕ → ℂ)
    (c : (Σ i : CyclotomicRootIndex (Icc 1 N), Fin (cyclotomicRootMultiplicity m i)) → ℂ)
    (hrep : f = ∑ ij, c ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
    (i : CyclotomicRootIndex (Icc 1 N)) (hmi : 0 < m i.1) :
    (L : ℝ) * (Real.pi / (64 * (D : ℝ))) *
        (‖c ⟨i, ⟨m i.1 - 1, by change m i.1 - 1 < m i.1; omega⟩⟩‖ * (L : ℝ) ^ (m i.1 - 1) /
          (4 : ℝ) ^ (m i.1 - 1)) ^ 2 ≤
      ∑ n ∈ range L, ‖f n‖ ^ 2 := by
  let P : CyclotomicRootIndex (Icc 1 N) → ℂ[X] :=
    fun j => ordinaryComponentPolynomial (fun k => c ⟨j, k⟩)
  have h := polynomialFrequency_energy_lower N D L hN hD hL hlarge
    (cyclotomicRootMultiplicity m) (fun j => hmD j.1 j.1.property) P
    (fun j => ordinaryComponentPolynomial_degree (fun k => c ⟨j, k⟩)) i hmi
  have htop : (P i).coeff (m i.1 - 1) =
      c ⟨i, ⟨m i.1 - 1, by change m i.1 - 1 < m i.1; omega⟩⟩ :=
    ordinaryComponentPolynomial_coeff (fun k => c ⟨i, k⟩)
      ⟨m i.1 - 1, by change m i.1 - 1 < m i.1; omega⟩
  simp only [cyclotomicRootMultiplicity] at h
  rw [htop] at h
  have hf (n : ℕ) : f n = polynomialFrequencySum P (@cyclotomicRootValue (Icc 1 N)) n :=
    ordinary_expansion_as_frequency_sum (cyclotomicRootMultiplicity m)
      (@cyclotomicRootValue (Icc 1 N)) c f hrep n
  simp_rw [← hf] at h
  exact h
end E345Port
end
section
namespace E345Port
open Polynomial
def sequenceAnnihilator {R : Type*} [CommRing R] (f : ℕ → R) : Ideal R[X] where
  carrier := {p | shiftAction p f = 0}
  zero_mem' := by simp [shiftAction]
  add_mem' := by
    intro p q hp hq
    change shiftAction (p + q) f = 0
    rw [shiftAction_add, hp, hq, add_zero]
  smul_mem' := by
    intro p q hq
    change shiftAction (p * q) f = 0
    rw [shiftAction_mul, hq, shiftAction_zero_sequence]
noncomputable def minimalAnnihilator {K : Type*} [Field K] (f : ℕ → K) : K[X] := by
  classical
  exact normalize (Submodule.IsPrincipal.generator (sequenceAnnihilator f))
theorem minimalAnnihilator_dvd_iff {K : Type*} [Field K] (f : ℕ → K) (p : K[X]) :
    minimalAnnihilator f ∣ p ↔ shiftAction p f = 0 := by
  classical
  rw [minimalAnnihilator, normalize_dvd_iff,
    ← Submodule.IsPrincipal.mem_iff_generator_dvd (sequenceAnnihilator f)]
  rfl
theorem minimalAnnihilator_annihilates {K : Type*} [Field K] (f : ℕ → K) :
    shiftAction (minimalAnnihilator f) f = 0 :=
  (minimalAnnihilator_dvd_iff f _).mp dvd_rfl
theorem minimalAnnihilator_ne_zero {K : Type*} [Field K] (f : ℕ → K)
    (p : K[X]) (hp : p ≠ 0) (hf : shiftAction p f = 0) :
    minimalAnnihilator f ≠ 0 := by
  intro hz
  have hd := (minimalAnnihilator_dvd_iff f p).mpr hf
  rw [hz, zero_dvd_iff] at hd
  exact hp hd
theorem minimalAnnihilator_monic {K : Type*} [Field K] (f : ℕ → K)
    (p : K[X]) (hp : p ≠ 0) (hf : shiftAction p f = 0) :
    (minimalAnnihilator f).Monic := by
  classical
  have hn := minimalAnnihilator_ne_zero f p hp hf
  unfold minimalAnnihilator at hn ⊢
  exact monic_normalize (fun hz => hn (by rw [hz, normalize_zero]))
end E345Port
end
section
namespace E345Port
open Finset Polynomial
def initialShiftFamily {R : Type*} (f : ℕ → R) (D d : ℕ) : Fin d → Fin D → R :=
  fun i n => f ((n : ℕ) + i)
theorem shiftAction_monomial {R : Type*} [CommRing R]
    (f : ℕ → R) (i n : ℕ) (c : R) :
    shiftAction (monomial i c) f n = c * f (n + i) := by
  simp only [shiftAction, aeval_monomial, Module.End.mul_apply,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
    Pi.smul_apply, smul_eq_mul, sequenceShift_pow]
theorem shiftAction_ofFn {R : Type*} [CommRing R] [DecidableEq R]
    (f : ℕ → R) (d n : ℕ) (c : Fin d → R) :
    shiftAction (ofFn d c) f n = ∑ i, c i * f (n + i) := by
  rw [ofFn_eq_sum_monomial]
  simp only [shiftAction, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  exact shiftAction_monomial f i n (c i)
theorem initialShiftFamily_linearIndependent {K : Type*} [Field K]
    (f : ℕ → K) (P : K[X]) (hP : P.Monic) (hf : shiftAction P f = 0) :
    LinearIndependent K (initialShiftFamily f P.natDegree (minimalAnnihilator f).natDegree) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let Q := ofFn (minimalAnnihilator f).natDegree c
  have hrec : shiftAction P (shiftAction Q f) = 0 := by
    rw [← shiftAction_mul, mul_comm P Q, shiftAction_mul, hf, shiftAction_zero_sequence]
  have hinit : ∀ n < P.natDegree, shiftAction Q f n = 0 := by
    intro n hn
    have hv := congrFun hc ⟨n, hn⟩
    simpa only [Q, shiftAction_ofFn, LinearMap.sum_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, initialShiftFamily, Pi.zero_apply] using hv
  have hQann := zero_of_recurrence_initial P P.natDegree le_rfl
    (by simp only [coeff_natDegree, hP.leadingCoeff, one_pow])
    (shiftAction Q f) hrec hinit
  have hdvd := (minimalAnnihilator_dvd_iff f Q).mpr hQann
  have hQ : Q = 0 := by
    by_contra hnz
    have hdegree := (minimalAnnihilator_monic f P hP.ne_zero hf).natDegree_le_of_dvd hnz hdvd
    have hsmall : Q.natDegree < (minimalAnnihilator f).natDegree :=
      ofFn_natDegree_lt (by have := i.is_lt; omega) c
    omega
  have hcoeff := congrArg (fun p : K[X] => p.coeff i) hQ
  simpa only [Q, ofFn_coeff_eq_val_of_lt c i.is_lt, coeff_zero] using hcoeff
theorem no_small_annihilator_of_initial_independent
    {K : Type*} [Field K] (f : ℕ → K) (D d : ℕ)
    (hli : LinearIndependent K (initialShiftFamily f D d))
    (Q : K[X]) (hdeg : Q.natDegree < d) (hQ : shiftAction Q f = 0) : Q = 0 := by
  classical
  have hc : ∑ i, (toFn d Q) i • initialShiftFamily f D d i = 0 := by
    funext n
    have hv := congrFun hQ n
    rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg, shiftAction_ofFn] at hv
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, initialShiftFamily,
      Pi.zero_apply] using hv
  have hz := Fintype.linearIndependent_iff.mp hli (toFn d Q) hc
  have hzero : toFn d Q = 0 := funext hz
  rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg, hzero, map_zero]
theorem shiftAction_map_annihilates {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : ℕ → K) (P : K[X]) (hP : shiftAction P f = 0) :
    shiftAction (P.map (algebraMap K L)) (fun n => algebraMap K L (f n)) = 0 := by
  funext n
  simp only [shiftAction_map, congrFun hP n, Pi.zero_apply, map_zero]
theorem minimalAnnihilator_map {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : ℕ → K) (P : K[X]) (hP : P.Monic) (hf : shiftAction P f = 0) :
    (minimalAnnihilator f).map (algebraMap K L) =
      minimalAnnihilator (fun n => algebraMap K L (f n)) := by
  classical
  let fL : ℕ → L := fun n => algebraMap K L (f n)
  have hCm := minimalAnnihilator_monic f P hP.ne_zero hf
  have hCann := shiftAction_map_annihilates f (minimalAnnihilator f)
    (minimalAnnihilator_annihilates f) (L := L)
  have hRm := minimalAnnihilator_monic fL _ (hCm.map (algebraMap K L)).ne_zero hCann
  have hdiv := (minimalAnnihilator_dvd_iff fL _).mpr hCann
  apply eq_of_monic_of_dvd_of_natDegree_le hRm (hCm.map (algebraMap K L)) hdiv
  rw [hCm.natDegree_map]
  by_contra hle
  have hdeg : (minimalAnnihilator fL).natDegree < (minimalAnnihilator f).natDegree := by omega
  have hli := initialShiftFamily_linearIndependent f P hP hf
  have hliL : LinearIndependent L
      (initialShiftFamily fL P.natDegree (minimalAnnihilator f).natDegree) := by
    exact (linearIndependent_algebraMap_comp_iff (S := L)).mpr hli
  have hz := no_small_annihilator_of_initial_independent fL P.natDegree
    (minimalAnnihilator f).natDegree hliL (minimalAnnihilator fL) hdeg
    (minimalAnnihilator_annihilates fL)
  exact hRm.ne_zero hz
end E345Port
end
section
namespace E345Port
open Finset Polynomial
noncomputable def sequenceDilation (R : Type*) [CommRing R] (g : ℕ) :
    Module.End R (ℕ → R) where
  toFun f n := f (g * n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
noncomputable def dilationAction {R : Type*} [CommRing R] (g : ℕ) (H : R[X]) :
    Module.End R (ℕ → R) := aeval (sequenceDilation R g) H
theorem sequenceDilation_pow {R : Type*} [CommRing R]
    (g h : ℕ) (f : ℕ → R) (n : ℕ) :
    (sequenceDilation R g ^ h) f n = f (g ^ h * n) := by
  induction h generalizing n with
  | zero => simp [sequenceDilation]
  | succ h ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (sequenceDilation R g ^ h) f (g * n) = f (g ^ (h + 1) * n)
    rw [ih, pow_succ]
    congr 1
    ring
theorem dilationAction_sum {R : Type*} [CommRing R]
    (g : ℕ) (H : R[X]) (f : ℕ → R) (n : ℕ) :
    dilationAction g H f n =
      ∑ j ∈ range (H.natDegree + 1), H.coeff j * f (g ^ j * n) := by
  rw [dilationAction, aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, sequenceDilation_pow]
theorem dilationAction_mul {R : Type*} [CommRing R]
    (g : ℕ) (P Q : R[X]) (f : ℕ → R) :
    dilationAction g (P * Q) f = dilationAction g P (dilationAction g Q f) := by
  simp only [dilationAction, map_mul, Module.End.mul_apply]
theorem dilationAction_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (g : ℕ) (H : R[X]) (f : ℕ → R) (n : ℕ) :
    dilationAction g (H.map φ) (fun j => φ (f j)) n = φ (dilationAction g H f n) := by
  rw [dilationAction, aeval_eq_sum_range'
    (natDegree_map_le.trans_lt (Nat.lt_succ_self H.natDegree))]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, sequenceDilation_pow, coeff_map]
  rw [dilationAction_sum, map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul]
theorem dilationAction_factor_exponential {K : Type*} [Field K]
    (g j L : ℕ) (z : K) (hperiod : z ^ (g ^ L) = z) :
    dilationAction g (X ^ L - C ((g : K) ^ (j * L))) (exponentialPower z j) = 0 := by
  have hiter : (sequenceDilation K g ^ L) (exponentialPower z j) =
      (g : K) ^ (j * L) • exponentialPower z j := by
    funext n
    rw [sequenceDilation_pow]
    have hexp := congrFun (exponentialPower_dilate z j (g ^ L)) n
    rw [hperiod] at hexp
    simpa only [Nat.cast_pow, Pi.smul_apply, smul_eq_mul, ← pow_mul, Nat.mul_comm L j] using hexp
  simp only [dilationAction, map_sub, aeval_X_pow, aeval_C,
    Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
  rw [hiter, sub_self]
theorem dilationAction_multiple_kills_exponential {K : Type*} [Field K]
    (g j L : ℕ) (z : K) (hperiod : z ^ (g ^ L) = z) (H : K[X])
    (hdiv : (X ^ L - C ((g : K) ^ (j * L))) ∣ H) :
    dilationAction g H (exponentialPower z j) = 0 := by
  obtain ⟨Q, hQ⟩ := hdiv
  rw [hQ, mul_comm, dilationAction_mul, dilationAction_factor_exponential g j L z hperiod, map_zero]
theorem split_dilation_annihilator {K I : Type*} [Field K] [CharZero K] [Fintype I]
    (z : I → K) (m L : I → ℕ) (hinj : Function.Injective z) (hz : ∀ i, z i ≠ 0)
    (g : ℕ) (H : K[X]) (hperiod : ∀ i, z i ^ (g ^ L i) = z i)
    (hdiv : ∀ i (j : Fin (m i)), (X ^ L i - C ((g : K) ^ ((j : ℕ) * L i))) ∣ H)
    (f : ℕ → K) (hf : shiftAction (linearFactorProduct z m) f = 0) :
    dilationAction g H f = 0 := by
  obtain ⟨c, hc⟩ := split_recurrence_expansion z m hinj hz f hf
  rw [hc, map_sum]
  apply sum_eq_zero
  intro ij _
  rw [map_smul, dilationAction_multiple_kills_exponential g ij.2 (L ij.1) (z ij.1)
    (hperiod ij.1) H (hdiv ij.1 ij.2), smul_zero]
theorem dilationAction_power_at_one (g k : ℕ) (H : ℤ[X]) :
    dilationAction g H (fun n : ℕ => (n : ℤ) ^ k) 1 = H.eval ((g : ℤ) ^ k) := by
  rw [dilationAction_sum, eval_eq_sum_range]
  apply sum_congr rfl
  intro j _
  simp only [Nat.mul_one, Nat.cast_pow, ← pow_mul, Nat.mul_comm j k]
theorem dilationAction_congruence (g q : ℕ) (H : ℤ[X]) (f h : ℕ → ℤ)
    (hcong : ∀ n, (q : ℤ) ∣ f n - h n) (n : ℕ) :
    (q : ℤ) ∣ dilationAction g H f n - dilationAction g H h n := by
  rw [dilationAction_sum, dilationAction_sum, ← sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (hcong _) _
theorem dilation_annihilator_divides_value (g q k : ℕ) (H : ℤ[X]) (f : ℕ → ℤ)
    (hcong : ∀ n, (q : ℤ) ∣ f n - (n : ℤ) ^ k) (hH : dilationAction g H f = 0) :
    (q : ℤ) ∣ H.eval ((g : ℤ) ^ k) := by
  have h := dilationAction_congruence g q H f (fun n : ℕ => (n : ℤ) ^ k) hcong 1
  rw [congrFun hH 1, dilationAction_power_at_one] at h
  simpa only [Pi.zero_apply, zero_sub, dvd_neg] using h
end E345Port
end
section
namespace E345Port
open Finset Polynomial
noncomputable def dilationBoundPolynomial (S : Finset ℕ) (m L : ℕ → ℕ) (g : ℕ) : ℤ[X] :=
  ∏ n ∈ S, ∏ j ∈ range (m n), (X ^ L n - C ((g : ℤ) ^ (j * L n)))
theorem cyclotomicProduct_monic (S : Finset ℕ) (m : ℕ → ℕ) :
    (cyclotomicProduct S m).Monic := by
  apply monic_prod_of_monic
  intro n _
  exact (cyclotomic.monic n ℤ).pow (m n)
theorem dilationBoundPolynomial_eval (S : Finset ℕ) (m L : ℕ → ℕ) (g k : ℕ) :
    (dilationBoundPolynomial S m L g).eval ((g : ℤ) ^ k) =
      ∏ n ∈ S, ∏ j ∈ range (m n), ((g : ℤ) ^ (k * L n) - (g : ℤ) ^ (j * L n)) := by
  simp only [dilationBoundPolynomial, eval_prod, eval_sub, eval_pow, eval_X, eval_C, ← pow_mul]
theorem dilationBoundPolynomial_factor (S : Finset ℕ) (m L : ℕ → ℕ) (g n j : ℕ)
    (hn : n ∈ S) (hj : j < m n) :
    (X ^ L n - C ((g : ℤ) ^ (j * L n))) ∣ dilationBoundPolynomial S m L g := by
  have hinner : (X ^ L n - C ((g : ℤ) ^ (j * L n))) ∣
      ∏ t ∈ range (m n), (X ^ L n - C ((g : ℤ) ^ (t * L n))) :=
    dvd_prod_of_mem _ (mem_range.mpr hj)
  exact hinner.trans (dvd_prod_of_mem _ hn)
theorem dilationBoundPolynomial_annihilates_complex
    (S : Finset ℕ) (m L : ℕ → ℕ) (g : ℕ)
    (hS : ∀ n ∈ S, 0 < n)
    (hperiod : ∀ n ∈ S, Nat.ModEq n (g ^ L n) 1)
    (f : ℕ → ℂ)
    (hf : shiftAction ((cyclotomicProduct S m).map (Int.castRingHom ℂ)) f = 0) :
    dilationAction g ((dilationBoundPolynomial S m L g).map (Int.castRingHom ℂ)) f = 0 := by
  let z := @cyclotomicRootValue S
  let d := cyclotomicRootMultiplicity (S := S) m
  let ell : CyclotomicRootIndex S → ℕ := fun i => L i.1
  refine split_dilation_annihilator z d ell (cyclotomicRootValue_injective S)
    (cyclotomicRootValue_ne_zero S hS) g
    ((dilationBoundPolynomial S m L g).map (Int.castRingHom ℂ)) ?_ ?_ f ?_
  · intro i
    have hroot := isPrimitiveRoot_of_mem_primitiveRoots i.2.property
    have hpow := pow_eq_pow_of_modEq (hperiod i.1 i.1.property) hroot.pow_eq_one
    simpa only [z, ell, cyclotomicRootValue, pow_one] using hpow
  · intro i j
    have hdiv := Polynomial.map_dvd (Int.castRingHom ℂ)
      (dilationBoundPolynomial_factor S m L g i.1 j i.1.property j.is_lt)
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C, map_X,
      Int.coe_castRingHom, Int.cast_pow, Int.cast_natCast] using hdiv
  · rwa [cyclotomicProduct_split S m hS]
theorem dilationBoundPolynomial_annihilates_integer
    (S : Finset ℕ) (m L : ℕ → ℕ) (g : ℕ)
    (hS : ∀ n ∈ S, 0 < n)
    (hperiod : ∀ n ∈ S, Nat.ModEq n (g ^ L n) 1)
    (f : ℕ → ℤ) (hf : shiftAction (cyclotomicProduct S m) f = 0) :
    dilationAction g (dilationBoundPolynomial S m L g) f = 0 := by
  let φ : ℤ →+* ℂ := Int.castRingHom ℂ
  have hfC : shiftAction ((cyclotomicProduct S m).map φ) (fun j => φ (f j)) = 0 := by
    funext n
    rw [shiftAction_map, congrFun hf n]
    simp
  have hC := dilationBoundPolynomial_annihilates_complex S m L g hS hperiod
    (fun j => φ (f j)) hfC
  funext n
  apply Int.cast_injective (α := ℂ)
  have hn := congrFun hC n
  rw [dilationAction_map] at hn
  simpa only [φ, Int.coe_castRingHom, Pi.zero_apply, Int.cast_zero] using hn
theorem power_annihilator_dilation_product_dvd
    (S : Finset ℕ) (m L : ℕ → ℕ) (g q k : ℕ)
    (hS : ∀ n ∈ S, 0 < n)
    (hperiod : ∀ n ∈ S, Nat.ModEq n (g ^ L n) 1)
    (hpower : ∀ n, (q : ℤ) ∣ shiftAction (cyclotomicProduct S m)
      (fun j : ℕ => (j : ℤ) ^ k) n) :
    (q : ℤ) ∣ ∏ n ∈ S, ∏ j ∈ range (m n),
      ((g : ℤ) ^ (k * L n) - (g : ℤ) ^ (j * L n)) := by
  let p := cyclotomicProduct S m
  have hunit : p.leadingCoeff ^ 2 = 1 := by
    rw [(cyclotomicProduct_monic S m).leadingCoeff]
    norm_num
  let f := generatedRecurrence p (fun i => (i : ℤ) ^ k)
  have hf : shiftAction p f = 0 := generatedRecurrence_solution p hunit _
  have hcong : ∀ n, (q : ℤ) ∣ f n - (n : ℤ) ^ k :=
    generated_power_congruence p hunit q k hpower
  have hH := dilationBoundPolynomial_annihilates_integer S m L g hS hperiod f hf
  have hd := dilation_annihilator_divides_value g q k (dilationBoundPolynomial S m L g) f hcong hH
  rwa [dilationBoundPolynomial_eval] at hd
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem monic_divisor_of_prime_product
    {K I : Type*} [Field K] (S : Finset I) (p : I → K[X]) (m : I → ℕ)
    (hp : ∀ i ∈ S, Prime (p i)) (hmonic : ∀ i ∈ S, (p i).Monic)
    (C : K[X]) (hC : C.Monic) (hdiv : C ∣ ∏ i ∈ S, p i ^ m i) :
    ∃ h : I → ℕ, (∀ i ∈ S, h i ≤ m i) ∧ C = ∏ i ∈ S, p i ^ h i := by
  classical
  induction S using Finset.induction_on generalizing C with
  | empty =>
    have heq : C = 1 := hC.eq_one_of_isUnit (isUnit_iff_dvd_one.mpr (by simpa using hdiv))
    exact ⟨fun _ => 0, by simp, by simpa using heq⟩
  | @insert a S ha ih =>
    rw [prod_insert ha] at hdiv
    obtain ⟨A, B, hA, hB, hAB⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
    have hpa := hp a (mem_insert_self _ _)
    have hpaMonic := hmonic a (mem_insert_self _ _)
    obtain ⟨j, hj, hAj⟩ := (dvd_prime_pow hpa (m a)).mp hA
    have hAnorm : normalize A = p a ^ j := by
      rw [normalize_eq_normalize_iff_associated.mpr hAj, (hpaMonic.pow j).normalize_eq_self]
    have hprodMonic : (∏ i ∈ S, p i ^ m i).Monic := by
      apply monic_prod_of_monic
      intro i hi
      exact (hmonic i (mem_insert_of_mem hi)).pow (m i)
    have hBnz : B ≠ 0 := ne_zero_of_dvd_ne_zero hprodMonic.ne_zero hB
    obtain ⟨h, hhm, hhprod⟩ := ih
      (fun i hi => hp i (mem_insert_of_mem hi))
      (fun i hi => hmonic i (mem_insert_of_mem hi))
      (normalize B) (monic_normalize hBnz) (normalize_dvd_iff.mpr hB)
    refine ⟨Function.update h a j, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with heq | hi
      · subst i
        simpa only [Function.update_self] using hj
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
        exact hhm i hi
    · calc
        C = normalize C := hC.normalize_eq_self.symm
        _ = normalize A * normalize B := by rw [hAB, normalize_mul]
        _ = p a ^ j * ∏ i ∈ S, p i ^ h i := by rw [hAnorm, hhprod]
        _ = ∏ i ∈ insert a S, p i ^ Function.update h a j i := by
          rw [prod_insert ha, Function.update_self]
          congr 1
          apply prod_congr rfl
          intro i hi
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
theorem monic_divisor_of_cyclotomicProduct
    (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n)
    (C : ℚ[X]) (hC : C.Monic)
    (hdiv : C ∣ (cyclotomicProduct S m).map (Int.castRingHom ℚ)) :
    ∃ h : ℕ → ℕ, (∀ n ∈ S, h n ≤ m n) ∧
      C = (cyclotomicProduct S h).map (Int.castRingHom ℚ) := by
  have hmap : (cyclotomicProduct S m).map (Int.castRingHom ℚ) =
      ∏ n ∈ S, (cyclotomic n ℚ) ^ m n := by
    simp only [cyclotomicProduct, Polynomial.map_prod, Polynomial.map_pow, map_cyclotomic]
  rw [hmap] at hdiv
  obtain ⟨h, hbound, heq⟩ := monic_divisor_of_prime_product S (fun n => cyclotomic n ℚ) m
    (fun n hn => (cyclotomic.irreducible_rat (hS n hn)).prime)
    (fun n _ => cyclotomic.monic n ℚ) C hC hdiv
  refine ⟨h, hbound, ?_⟩
  simpa only [cyclotomicProduct, Polynomial.map_prod, Polynomial.map_pow, map_cyclotomic] using heq
theorem exists_minimal_cyclotomic_annihilator
    (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n) (f : ℕ → ℚ)
    (hf : shiftAction ((cyclotomicProduct S m).map (Int.castRingHom ℚ)) f = 0) :
    ∃ h : ℕ → ℕ, (∀ n ∈ S, h n ≤ m n) ∧
      (cyclotomicProduct S h).map (Int.castRingHom ℚ) = minimalAnnihilator f := by
  have hm : ((cyclotomicProduct S m).map (Int.castRingHom ℚ)).Monic :=
    (cyclotomicProduct_monic S m).map _
  obtain ⟨h, hh, heq⟩ := monic_divisor_of_cyclotomicProduct S m hS
    (minimalAnnihilator f) (minimalAnnihilator_monic f _ hm.ne_zero hf)
    ((minimalAnnihilator_dvd_iff f _).mpr hf)
  exact ⟨h, hh, heq.symm⟩
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem minimal_split_expansion_top_ne_zero
    {K I : Type*} [Field K] [Fintype I] (z : I → K) (m : I → ℕ)
    (f : ℕ → K) (hminimal : linearFactorProduct z m = minimalAnnihilator f)
    (c : (Σ i, Fin (m i)) → K)
    (hrep : f = ∑ ij, c ij • exponentialPower (z ij.1) ij.2)
    (i : I) (hmi : 0 < m i) :
    c ⟨i, ⟨m i - 1, by omega⟩⟩ ≠ 0 := by
  classical
  intro hzero
  let m' : I → ℕ := Function.update m i (m i - 1)
  let Q := linearFactorProduct z m'
  have hQann : shiftAction Q f = 0 := by
    rw [hrep, map_sum]
    apply sum_eq_zero
    rintro ⟨a, j⟩ _
    by_cases hc : c ⟨a, j⟩ = 0
    · rw [hc, zero_smul, map_zero]
    · have hj : (j : ℕ) < m' a := by
        by_cases ha : a = i
        · subst a
          have hlast : (j : ℕ) ≠ m i - 1 := by
            intro heq
            have hjeq : j = ⟨m i - 1, by omega⟩ := Fin.ext heq
            exact hc (hjeq ▸ hzero)
          simp only [m', Function.update_self]
          have := j.is_lt
          omega
        · simpa only [m', Function.update_of_ne ha] using j.is_lt
      have hkill : shiftAction Q (exponentialPower (z a) j) = 0 :=
        linearFactorProduct_annihilates_component z m' a ⟨j, hj⟩
      rw [map_smul, hkill, smul_zero]
  have hdvd : linearFactorProduct z m ∣ Q := by
    rw [hminimal]
    exact (minimalAnnihilator_dvd_iff f Q).mpr hQann
  have hdegree := (linearFactorProduct_monic z m).natDegree_le_of_dvd
    (linearFactorProduct_monic z m').ne_zero hdvd
  have hstrict : (∑ a, m' a) < ∑ a, m a := by
    apply sum_lt_sum
    · intro a _
      by_cases ha : a = i
      · subst a
        simp only [m', Function.update_self]
        omega
      · simp only [m', Function.update_of_ne ha, le_refl]
    · refine ⟨i, mem_univ i, ?_⟩
      simp only [m', Function.update_self]
      omega
  change (linearFactorProduct z m).natDegree ≤ (linearFactorProduct z m').natDegree at hdegree
  rw [linearFactorProduct_natDegree, linearFactorProduct_natDegree] at hdegree
  omega
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem divisors_eq_filter_Icc {h N : ℕ} (hh : 0 < h) (hN : h ≤ N) :
    h.divisors = (Icc 1 N).filter (fun n => n ∣ h) := by
  ext n
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  constructor
  · intro hn
    exact ⟨⟨Nat.pos_of_dvd_of_pos hn.1 hh, (Nat.le_of_dvd hh hn.1).trans hN⟩, hn.1⟩
  · intro hn
    exact ⟨hn.2, Nat.ne_of_gt hh⟩
theorem X_power_sub_one_power_cyclotomic (N i b : ℕ) (hi : i < N) :
    ((X : ℤ[X]) ^ (i + 1) - 1) ^ b =
      ∏ n ∈ Icc 1 N, (cyclotomic n ℤ) ^ (if n ∣ i + 1 then b else 0) := by
  rw [← prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < i + 1),
    ← Finset.prod_pow, divisors_eq_filter_Icc (h := i + 1) (N := N) (by omega) (by omega),
    prod_filter]
  apply prod_congr rfl
  intro n _
  split_ifs <;> simp
theorem flatPolynomial_cyclotomic_factorization (N : ℕ) (a : ℕ → ℕ) :
    ((-1 : ℤ[X]) ^ weightMass N a) * flatPolynomial N a =
      cyclotomicProduct (Icc 1 N) (rootSlots N a) := by
  have hswap : (∏ i ∈ range N, ((X : ℤ[X]) ^ (i + 1) - 1) ^ a i) =
      cyclotomicProduct (Icc 1 N) (rootSlots N a) := by
    calc
      _ = ∏ i ∈ range N, ∏ n ∈ Icc 1 N,
          (cyclotomic n ℤ) ^ (if n ∣ i + 1 then a i else 0) := by
        apply prod_congr rfl
        intro i hi
        exact X_power_sub_one_power_cyclotomic N i (a i) (mem_range.mp hi)
      _ = ∏ n ∈ Icc 1 N, ∏ i ∈ range N,
          (cyclotomic n ℤ) ^ (if n ∣ i + 1 then a i else 0) := prod_comm
      _ = _ := by
        apply prod_congr rfl
        intro n _
        rw [prod_pow_eq_pow_sum]
        rfl
  have hsign : flatPolynomial N a =
      (-1 : ℤ[X]) ^ weightMass N a * ∏ i ∈ range N, (X ^ (i + 1) - 1) ^ a i := by
    rw [flatPolynomial]
    calc
      _ = ∏ i ∈ range N, ((-1 : ℤ[X]) * (X ^ (i + 1) - 1)) ^ a i := by
        apply prod_congr rfl
        intro i _
        congr 1
        ring
      _ = _ := by
        simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, weightMass]
  rw [hsign, ← mul_assoc, ← mul_pow]
  norm_num only [neg_mul_neg, one_mul, one_pow]
  exact hswap
theorem flatCyclotomic_annihilates (N : ℕ) (a : ℕ → ℕ) (f : ℕ → ℚ)
    (hf : shiftAction ((flatPolynomial N a).map (Int.castRingHom ℚ)) f = 0) :
    shiftAction ((cyclotomicProduct (Icc 1 N) (rootSlots N a)).map (Int.castRingHom ℚ)) f = 0 := by
  rw [← flatPolynomial_cyclotomic_factorization, Polynomial.map_mul,
    shiftAction_mul, hf, shiftAction_zero_sequence]
theorem exists_minimal_flat_cyclotomic_annihilator (N : ℕ) (a : ℕ → ℕ) (f : ℕ → ℚ)
    (hf : shiftAction ((flatPolynomial N a).map (Int.castRingHom ℚ)) f = 0) :
    ∃ h : ℕ → ℕ, (∀ n ∈ Icc 1 N, h n ≤ rootSlots N a n) ∧
      (cyclotomicProduct (Icc 1 N) h).map (Int.castRingHom ℚ) = minimalAnnihilator f := by
  exact exists_minimal_cyclotomic_annihilator (Icc 1 N) (rootSlots N a)
    (fun n hn => (mem_Icc.mp hn).1) f (flatCyclotomic_annihilates N a f hf)
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem iteratedDifference_power_self {R : Type*} [CommRing R] (j n : ℕ) :
    iteratedDifference j (fun a : ℕ => (a : R) ^ j) n = (j.factorial : R) := by
  have hdiff := iteratedDifference_power_vanish (R := R) j (j + 1) (by omega)
  induction n with
  | zero =>
    rw [iteratedDifference_power_zero]
    simp only [powerCoefficient, Nat.stirlingSecond_self, mul_one]
  | succ n ih =>
    have hn := congrFun hdiff n
    change iteratedDifference j (fun a : ℕ => (a : R) ^ j) (n + 1) -
      iteratedDifference j (fun a : ℕ => (a : R) ^ j) n = 0 at hn
    exact (sub_eq_zero.mp hn).trans ih
theorem exponentialPower_top_filter {R : Type*} [CommRing R] (z : R) (j : ℕ) :
    shiftAction ((X - C z) ^ j) (exponentialPower z j) =
      (z ^ j * (j.factorial : R)) • exponentialPower z 0 := by
  rw [exponentialPower, exponential_difference_power]
  funext n
  simp only [Pi.smul_apply, smul_eq_mul, exponentialSequence, iteratedDifference_power_self,
    exponentialPower, pow_zero, mul_one]
  ring
theorem shiftAction_exponential {R : Type*} [CommRing R] (P : R[X]) (z : R) :
    shiftAction P (exponentialPower z 0) = P.eval z • exponentialPower z 0 := by
  funext n
  rw [shiftAction_sum, eval_eq_sum_range]
  simp only [Pi.smul_apply, smul_eq_mul, exponentialPower, exponentialSequence, pow_zero, mul_one]
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  rw [pow_add]
  ring
theorem shiftAction_annihilates_multiple {R : Type*} [CommRing R]
    (P Q : R[X]) (f : ℕ → R) (hdiv : P ∣ Q) (hP : shiftAction P f = 0) :
    shiftAction Q f = 0 := by
  obtain ⟨A, rfl⟩ := hdiv
  rw [mul_comm, shiftAction_mul, hP, shiftAction_zero_sequence]
noncomputable def complementFactor {K I : Type*} [Field K] [Fintype I]
    (z : I → K) (m : I → ℕ) (i : I) : K[X] := by
  classical
  exact ∏ a ∈ (univ.erase i), (X - C (z a)) ^ m a
noncomputable def componentFilter {K I : Type*} [Field K] [Fintype I]
    (z : I → K) (m : I → ℕ) (i : I) : K[X] :=
  complementFactor z m i * (X - C (z i)) ^ (m i - 1)
theorem componentFilter_top {K I : Type*} [Field K] [Fintype I]
    (z : I → K) (m : I → ℕ) (i : I) :
    shiftAction (componentFilter z m i) (exponentialPower (z i) (m i - 1)) =
      ((z i ^ (m i - 1) * ((m i - 1).factorial : K)) * (complementFactor z m i).eval (z i)) •
        exponentialPower (z i) 0 := by
  rw [componentFilter, shiftAction_mul, exponentialPower_top_filter, map_smul,
    shiftAction_exponential, smul_smul]
theorem componentFilter_other {K I : Type*} [Field K] [Fintype I]
    (z : I → K) (m : I → ℕ) (i a : I) (j : Fin (m a))
    (hother : a ≠ i ∨ (j : ℕ) < m i - 1) :
    shiftAction (componentFilter z m i) (exponentialPower (z a) j) = 0 := by
  classical
  by_cases ha : a = i
  · subst a
    have hj := hother.resolve_left (by simp)
    apply shiftAction_annihilates_multiple ((X - C (z i)) ^ (m i - 1))
      (componentFilter z m i) (exponentialPower (z i) j)
    · exact dvd_mul_left _ _
    · exact exponentialPower_annihilate (z i) j (m i - 1) hj
  · have hd : (X - C (z a)) ^ m a ∣ componentFilter z m i := by
      have hd' : (X - C (z a)) ^ m a ∣ complementFactor z m i :=
        dvd_prod_of_mem (fun b => (X - C (z b)) ^ m b) (mem_erase.mpr ⟨ha, mem_univ a⟩)
      exact hd'.trans (dvd_mul_right _ _)
    exact shiftAction_annihilates_multiple _ _ _ hd
      (exponentialPower_annihilate (z a) j (m a) j.is_lt)
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem componentFilter_expansion_at_zero
    {K I : Type*} [Field K] [Fintype I] (z : I → K) (m : I → ℕ)
    (f : ℕ → K) (c : (Σ i, Fin (m i)) → K)
    (hrep : f = ∑ ij, c ij • exponentialPower (z ij.1) ij.2)
    (i : I) (hmi : 0 < m i) :
    shiftAction (componentFilter z m i) f 0 =
      c ⟨i, ⟨m i - 1, by omega⟩⟩ *
        ((z i ^ (m i - 1) * ((m i - 1).factorial : K)) *
          (complementFactor z m i).eval (z i)) := by
  classical
  let last : (Σ a, Fin (m a)) := ⟨i, ⟨m i - 1, by omega⟩⟩
  have hother (aj : Σ a, Fin (m a)) (hne : aj ≠ last) :
      aj.1 ≠ i ∨ (aj.2 : ℕ) < m i - 1 := by
    rcases aj with ⟨a, j⟩
    by_cases ha : a = i
    · subst a
      apply Or.inr
      have hjne : (j : ℕ) ≠ m i - 1 := by
        intro hj
        have hjeq : j = ⟨m i - 1, by omega⟩ := Fin.ext hj
        apply hne
        simp only [last, hjeq]
      have := j.is_lt
      change (j : ℕ) < m i - 1
      omega
    · exact Or.inl ha
  rw [hrep, map_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single last]
  · dsimp only [last]
    rw [map_smul, componentFilter_top]
    simp only [Pi.smul_apply, smul_eq_mul, exponentialPower, exponentialSequence,
      pow_zero, mul_one]
  · intro aj _ hne
    rw [map_smul, componentFilter_other z m i aj.1 aj.2 (hother aj hne), smul_zero]
    rfl
  · simp
theorem complementFactor_eval_ne_zero
    {K I : Type*} [Field K] [Fintype I] (z : I → K) (m : I → ℕ)
    (hinj : Function.Injective z) (i : I) : (complementFactor z m i).eval (z i) ≠ 0 := by
  classical
  rw [complementFactor, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro a ha
  rw [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => (mem_erase.mp ha).1 (hinj he).symm))
theorem filtered_top_ne_zero
    {K I : Type*} [Field K] [CharZero K] [Fintype I] (z : I → K) (m : I → ℕ)
    (hinj : Function.Injective z) (hz : ∀ i, z i ≠ 0)
    (f : ℕ → K) (hminimal : linearFactorProduct z m = minimalAnnihilator f)
    (c : (Σ i, Fin (m i)) → K)
    (hrep : f = ∑ ij, c ij • exponentialPower (z ij.1) ij.2)
    (i : I) (hmi : 0 < m i) :
    c ⟨i, ⟨m i - 1, by omega⟩⟩ *
      ((z i ^ (m i - 1) * ((m i - 1).factorial : K)) *
        (complementFactor z m i).eval (z i)) ≠ 0 := by
  exact mul_ne_zero (minimal_split_expansion_top_ne_zero z m f hminimal c hrep i hmi)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hz i))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) (complementFactor_eval_ne_zero z m hinj i))
end E345Port
end
section
namespace E345Port
open Finset Polynomial
noncomputable def cofactorWitness (P : ℤ[X]) (f : ℕ → ℤ) : ℤ[X] :=
  ∑ n ∈ range P.natDegree,
    C (f n) * ∑ h ∈ Icc (n + 1) P.natDegree, C (P.coeff h) * X ^ (h - (n + 1))
theorem cofactorWitness_eval (P : ℤ[X]) (f : ℕ → ℤ) (z : ℂ)
    (hD : 0 < P.natDegree) :
    (cofactorWitness P f).eval₂ (Int.castRingHom ℂ) z =
      shiftAction (P.map (Int.castRingHom ℂ) /ₘ (X - C z)) (fun n => (f n : ℂ)) 0 := by
  have hmap : (P.map (Int.castRingHom ℂ)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) (Int.cast_injective (α := ℂ)) P
  have hq : (P.map (Int.castRingHom ℂ) /ₘ (X - C z)).natDegree < P.natDegree := by
    rw [natDegree_divByMonic _ (monic_X_sub_C z), natDegree_X_sub_C, hmap]
    omega
  rw [shiftAction_sum_of_degree_lt _ _ hq]
  simp only [cofactorWitness, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
    Nat.zero_add]
  apply sum_congr rfl
  intro n _
  rw [coeff_divByMonic_X_sub_C, hmap]
  simp only [coeff_map, sum_mul, mul_sum, Int.coe_castRingHom]
  apply sum_congr rfl
  intro h _
  ring
theorem componentFilter_mul_linear {K I : Type*} [Field K] [Fintype I]
    (z : I → K) (m : I → ℕ) (i : I) (hmi : 0 < m i) :
    componentFilter z m i * (X - C (z i)) = linearFactorProduct z m := by
  classical
  have heq : linearFactorProduct z m = complementFactor z m i * (X - C (z i)) ^ m i :=
    (prod_erase_mul _ _ (mem_univ i)).symm
  rw [heq, componentFilter, mul_assoc, ← pow_succ, Nat.sub_add_cancel hmi]
theorem componentFilter_eq_div {K I : Type*} [Field K] [Fintype I]
    (z : I → K) (m : I → ℕ) (i : I) (hmi : 0 < m i) :
    componentFilter z m i = linearFactorProduct z m /ₘ (X - C (z i)) := by
  rw [← componentFilter_mul_linear z m i hmi, mul_comm (componentFilter z m i),
    mul_divByMonic_cancel_left _ (monic_X_sub_C (z i))]
theorem cofactorWitness_eq_top
    {I : Type*} [Fintype I] (z : I → ℂ) (m : I → ℕ)
    (P : ℤ[X]) (hD : 0 < P.natDegree)
    (hsplit : linearFactorProduct z m = P.map (Int.castRingHom ℂ))
    (f : ℕ → ℤ) (c : (Σ i, Fin (m i)) → ℂ)
    (hrep : (fun n => (f n : ℂ)) = ∑ ij, c ij • exponentialPower (z ij.1) ij.2)
    (i : I) (hmi : 0 < m i) :
    (cofactorWitness P f).eval₂ (Int.castRingHom ℂ) (z i) =
      c ⟨i, ⟨m i - 1, by omega⟩⟩ *
        ((z i ^ (m i - 1) * ((m i - 1).factorial : ℂ)) *
          (complementFactor z m i).eval (z i)) := by
  rw [cofactorWitness_eval P f (z i) hD, ← hsplit, ← componentFilter_eq_div z m i hmi]
  exact componentFilter_expansion_at_zero z m _ c hrep i hmi
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem cyclotomic_resultant_eq_product (t : ℕ) (ht : 0 < t) (A : ℤ[X]) :
    ((resultant (cyclotomic t ℤ) A : ℤ) : ℂ) =
      ∏ z ∈ primitiveRoots t ℂ, A.eval₂ (Int.castRingHom ℂ) z := by
  let φ : ℤ →+* ℂ := Int.castRingHom ℂ
  let : NeZero (t : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)⟩
  have hdegree : ((cyclotomic t ℤ).map φ).natDegree = (cyclotomic t ℤ).natDegree :=
    (cyclotomic.monic t ℤ).natDegree_map φ
  have hres := resultant_eq_prod_eval ((cyclotomic t ℤ).map φ) (A.map φ)
    A.natDegree natDegree_map_le (IsAlgClosed.splits _)
  rw [hdegree, resultant_map_map, (cyclotomic.monic t ℤ).map φ |>.leadingCoeff,
    one_pow, one_mul, map_cyclotomic, cyclotomic.roots_eq_primitiveRoots_val] at hres
  change φ (resultant (cyclotomic t ℤ) A) = _
  rw [hres]
  simp only [eval_map, φ]
  rfl
theorem one_le_norm_intCast (a : ℤ) (ha : a ≠ 0) : (1 : ℝ) ≤ ‖(a : ℂ)‖ := by
  rw [Complex.norm_intCast, ← Int.cast_abs]
  have h : (1 : ℤ) ≤ |a| := by have := abs_pos.mpr ha; omega
  exact_mod_cast h
theorem primitive_value_norm_product_ge_one
    (t : ℕ) (ht : 0 < t) (A : ℤ[X])
    (hA : ∀ z ∈ primitiveRoots t ℂ, A.eval₂ (Int.castRingHom ℂ) z ≠ 0) :
    (1 : ℝ) ≤ ∏ z ∈ primitiveRoots t ℂ, ‖A.eval₂ (Int.castRingHom ℂ) z‖ := by
  have hp : (∏ z ∈ primitiveRoots t ℂ, A.eval₂ (Int.castRingHom ℂ) z) ≠ 0 :=
    prod_ne_zero_iff.mpr hA
  have heq := cyclotomic_resultant_eq_product t ht A
  have hres : resultant (cyclotomic t ℤ) A ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at heq
    exact hp heq.symm
  have hnorm := one_le_norm_intCast _ hres
  rwa [heq, norm_prod] at hnorm
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem cyclotomicProduct_degree_pos
    (S : Finset ℕ) (m : ℕ → ℕ) {t : ℕ} (ht : t ∈ S) (ht0 : 0 < t) (hm : 0 < m t) :
    0 < (cyclotomicProduct S m).natDegree := by
  have hdvd : (cyclotomic t ℤ) ^ m t ∣ cyclotomicProduct S m := dvd_prod_of_mem _ ht
  have hdegree := ((cyclotomic.monic t ℤ).pow (m t)).natDegree_le_of_dvd
    (cyclotomicProduct_monic S m).ne_zero hdvd
  have hpos : 0 < ((cyclotomic t ℤ) ^ m t).natDegree := by
    rw [natDegree_pow, natDegree_cyclotomic]
    exact Nat.mul_pos hm (Nat.totient_pos.mpr ht0)
  exact hpos.trans_le hdegree
theorem integer_minimal_cyclotomic_complex
    (S : Finset ℕ) (m : ℕ → ℕ) (f : ℕ → ℤ)
    (hminimal : (cyclotomicProduct S m).map (Int.castRingHom ℚ) =
      minimalAnnihilator (fun n => (f n : ℚ))) :
    (cyclotomicProduct S m).map (Int.castRingHom ℂ) =
      minimalAnnihilator (fun n => (f n : ℂ)) := by
  let fQ : ℕ → ℚ := fun n => f n
  have hfQ : shiftAction ((cyclotomicProduct S m).map (Int.castRingHom ℚ)) fQ = 0 := by
    rw [hminimal]
    exact minimalAnnihilator_annihilates fQ
  have hb := minimalAnnihilator_map (L := ℂ) fQ
    ((cyclotomicProduct S m).map (Int.castRingHom ℚ))
    ((cyclotomicProduct_monic S m).map _) hfQ
  change (minimalAnnihilator fQ).map (algebraMap ℚ ℂ) =
    minimalAnnihilator (fun n => (fQ n : ℂ)) at hb
  have hmap : ((cyclotomicProduct S m).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) =
      (cyclotomicProduct S m).map (Int.castRingHom ℂ) := by
    ext n
    simp only [coeff_map, Int.coe_castRingHom]
    rfl
  rw [← hminimal] at hb
  rw [hmap] at hb
  simpa only [fQ, Rat.cast_intCast] using hb
theorem minimal_cyclotomic_witness_norm_lower
    (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n) (f : ℕ → ℤ)
    (hminimal : (cyclotomicProduct S m).map (Int.castRingHom ℚ) =
      minimalAnnihilator (fun n => (f n : ℚ)))
    {t : ℕ} (ht : t ∈ S) (hmt : 0 < m t) :
    (1 : ℝ) ≤ ∏ z ∈ primitiveRoots t ℂ,
      ‖(cofactorWitness (cyclotomicProduct S m) f).eval₂ (Int.castRingHom ℂ) z‖ := by
  let z := @cyclotomicRootValue S
  let d := cyclotomicRootMultiplicity (S := S) m
  have hminC := integer_minimal_cyclotomic_complex S m f hminimal
  have hrecC : shiftAction ((cyclotomicProduct S m).map (Int.castRingHom ℂ))
      (fun n => (f n : ℂ)) = 0 := by
    rw [hminC]
    exact minimalAnnihilator_annihilates _
  obtain ⟨c, hc⟩ := cyclotomic_recurrence_expansion S m hS (fun n => (f n : ℂ)) hrecC
  have hsplit : linearFactorProduct z d = (cyclotomicProduct S m).map (Int.castRingHom ℂ) :=
    cyclotomicProduct_split S m hS
  have hminimalC : linearFactorProduct z d = minimalAnnihilator (fun n => (f n : ℂ)) :=
    hsplit.trans hminC
  apply primitive_value_norm_product_ge_one t (hS t ht)
  intro w hw
  let i : CyclotomicRootIndex S := ⟨⟨t, ht⟩, ⟨w, hw⟩⟩
  have hdi : 0 < d i := hmt
  have heq := cofactorWitness_eq_top z d (cyclotomicProduct S m)
    (cyclotomicProduct_degree_pos S m ht (hS t ht) hmt) hsplit f c hc i hdi
  change (cofactorWitness (cyclotomicProduct S m) f).eval₂ (Int.castRingHom ℂ) (z i) ≠ 0
  rw [heq]
  exact filtered_top_ne_zero z d (cyclotomicRootValue_injective S)
    (cyclotomicRootValue_ne_zero S hS) _ hminimalC c hc i hdi
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem primitive_power_difference_product_eq_norm
    {n : ℕ} (hn : 0 < n) {L : Type*} [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {n} ℚ L] {z : L} (hz : IsPrimitiveRoot z n) (h : ℕ) :
    (∏ w ∈ primitiveRoots n ℂ, (w ^ h - 1)) =
      algebraMap ℚ ℂ (Algebra.norm ℚ (z ^ h - 1)) := by
  classical
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {n} ℚ L
  let : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ, ← Finset.prod_coe_sort (primitiveRoots n ℂ)
    (fun w : ℂ => w ^ h - 1)]
  symm
  apply Fintype.prod_equiv (hz.embeddingsEquivPrimitiveRoots ℂ (cyclotomic.irreducible_rat hn))
  intro σ
  simp only [map_sub, map_pow, map_one, IsPrimitiveRoot.embeddingsEquivPrimitiveRoots_apply_coe]
theorem prime_primitive_sub_one_norm_product (p : ℕ) (hp : p.Prime) :
    (∏ w ∈ primitiveRoots p ℂ, ‖w - 1‖) = (p : ℝ) := by
  let : Fact p.Prime := ⟨hp⟩
  have hpoly := cyclotomic_eq_prod_X_sub_primitiveRoots
    (Complex.isPrimitiveRoot_exp p hp.ne_zero)
  have hvalue := congrArg (Polynomial.eval (1 : ℂ)) hpoly
  simp only [eval_prod, eval_sub, eval_X, eval_C] at hvalue
  have hone : (cyclotomic p ℂ).eval 1 = (p : ℂ) := by
    simpa only [Nat.zero_add, pow_one] using (eval_one_cyclotomic_prime_pow (R := ℂ) (p := p) 0)
  calc
    (∏ w ∈ primitiveRoots p ℂ, ‖w - 1‖) = ∏ w ∈ primitiveRoots p ℂ, ‖1 - w‖ := by
      apply prod_congr rfl
      intro w _
      exact norm_sub_rev w 1
    _ = ‖∏ w ∈ primitiveRoots p ℂ, (1 - w)‖ := (norm_prod _ _).symm
    _ = (p : ℝ) := by rw [← hvalue, hone, Complex.norm_natCast]
theorem primePower_pure_power_norm_product
    (p k s : ℕ) (hp : p.Prime) (hs : s ≤ k) :
    (∏ w ∈ primitiveRoots (p ^ (k + 1)) ℂ, ‖w ^ (p ^ s) - 1‖) =
      (p : ℝ) ^ (p ^ s) := by
  classical
  by_cases hk : k = 0
  · have hs0 : s = 0 := by omega
    subst k
    subst s
    simpa only [Nat.zero_add, pow_zero, pow_one] using prime_primitive_sub_one_norm_product p hp
  · let L := CyclotomicField (p ^ (k + 1)) ℚ
    let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let : NeZero ((p ^ (k + 1) : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)⟩
    let : IsCyclotomicExtension {p ^ (k + 1)} ℚ L :=
      CyclotomicField.isCyclotomicExtension (p ^ (k + 1)) ℚ
    let : Fact p.Prime := ⟨hp⟩
    let z : L := IsCyclotomicExtension.zeta (p ^ (k + 1)) ℚ L
    have hz : IsPrimitiveRoot z (p ^ (k + 1)) := IsCyclotomicExtension.zeta_spec _ _ _
    have hnorm := hz.norm_pow_sub_one_eq_prime_pow_of_ne_zero
      (cyclotomic.irreducible_rat (pow_pos hp.pos _)) hs hk
    have hprod := primitive_power_difference_product_eq_norm (pow_pos hp.pos _) hz (p ^ s)
    rw [hnorm] at hprod
    rw [← norm_prod, hprod]
    simp only [map_pow, map_natCast, norm_pow, Complex.norm_natCast]
end E345Port
end
section
namespace E345Port
open Finset
theorem primitive_power_norm_coprime_invariant
    (n a u : ℕ) (hn : 0 < n) (hu : u.Coprime n) :
    (∏ w ∈ primitiveRoots n ℂ, ‖w ^ (a * u) - 1‖) =
      ∏ w ∈ primitiveRoots n ℂ, ‖w ^ a - 1‖ := by
  classical
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [← prod_coe_sort (primitiveRoots n ℂ) (fun w : ℂ => ‖w ^ (a * u) - 1‖),
    ← prod_coe_sort (primitiveRoots n ℂ) (fun w : ℂ => ‖w ^ a - 1‖)]
  apply Fintype.prod_equiv (IsPrimitiveRoot.primitiveRootsPowEquivOfCoprime (R := ℂ) hu)
  intro w
  simp only [IsPrimitiveRoot.primitiveRootsPowEquivOfCoprime_apply_coe, ← pow_mul,
    Nat.mul_comm a u]
theorem primePower_general_power_norm_product
    (p k h : ℕ) (hp : p.Prime) (hh : 0 < h) (hnot : ¬p ^ (k + 1) ∣ h) :
    (∏ w ∈ primitiveRoots (p ^ (k + 1)) ℂ, ‖w ^ h - 1‖) =
      (p : ℝ) ^ (p ^ h.factorization p) := by
  let s := h.factorization p
  let u := h / p ^ s
  have hdecomp : p ^ s * u = h := Nat.ordProj_mul_ordCompl_eq_self h p
  have hcoprime : u.Coprime (p ^ (k + 1)) :=
    (Nat.coprime_ordCompl hp (Nat.ne_of_gt hh)).symm.pow_right _
  have hs : s ≤ k := by
    by_contra hsk
    have hle : k + 1 ≤ h.factorization p := by dsimp only [s] at hsk; omega
    exact hnot ((hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hh)).mpr hle)
  have heq := primitive_power_norm_coprime_invariant (p ^ (k + 1)) (p ^ s) u
    (pow_pos hp.pos _) hcoprime
  rw [hdecomp] at heq
  exact heq.trans (primePower_pure_power_norm_product p k s hp hs)
end E345Port
end
section
namespace E345Port
open Finset
theorem primePowerValuation_le_divisor_sum
    (p a n : ℕ) (hp : p.Prime) (hn : n ≠ 0) (hnot : ¬p ^ a ∣ n) :
    p ^ n.factorization p ≤ ∑ b ∈ range a, if p ^ b ∣ n then p ^ b else 0 := by
  have hv : n.factorization p < a := by
    by_contra h
    exact hnot ((hp.pow_dvd_iff_le_factorization hn).mpr (by omega))
  have hd : p ^ n.factorization p ∣ n :=
    (hp.pow_dvd_iff_le_factorization hn).mpr le_rfl
  have hle := single_le_sum
    (f := fun b => if p ^ b ∣ n then p ^ b else 0)
    (fun b _ => Nat.zero_le _) (mem_range.mpr hv)
  simpa only [ite_eq_left hd] using hle
def nonvanishingPrimeWeight (N : ℕ) (w : ℕ → ℕ) (p a : ℕ) : ℕ :=
  ∑ i ∈ range N, if p ^ a ∣ i + 1 then 0 else w i * p ^ (i + 1).factorization p
theorem nonvanishingPrimeWeight_le_slot_sum
    (N : ℕ) (w : ℕ → ℕ) (p a : ℕ) (hp : p.Prime) :
    nonvanishingPrimeWeight N w p a ≤ ∑ b ∈ range a, p ^ b * rootSlots N w (p ^ b) := by
  calc
    nonvanishingPrimeWeight N w p a ≤
        ∑ i ∈ range N, w i * ∑ b ∈ range a, if p ^ b ∣ i + 1 then p ^ b else 0 := by
      apply sum_le_sum
      intro i _
      by_cases hd : p ^ a ∣ i + 1
      · simp only [ite_eq_left hd]
        exact Nat.zero_le _
      · simp only [ite_eq_right hd]
        exact Nat.mul_le_mul_left (w i)
          (primePowerValuation_le_divisor_sum p a (i + 1) hp (by omega) hd)
    _ = ∑ b ∈ range a, p ^ b * rootSlots N w (p ^ b) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [rootSlots, mul_sum]
      apply sum_congr rfl
      intro i _
      split_ifs <;> simp [Nat.mul_comm]
theorem nonvanishingPrimeWeight_le_mass
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
    (p a : ℕ) (hp : p.Prime) :
    nonvanishingPrimeWeight N w p a ≤ a * weightMass N w := by
  calc
    nonvanishingPrimeWeight N w p a ≤ ∑ b ∈ range a, p ^ b * rootSlots N w (p ^ b) :=
      nonvanishingPrimeWeight_le_slot_sum N w p a hp
    _ ≤ ∑ _b ∈ range a, weightMass N w := by
      apply sum_le_sum
      intro b _
      exact rootSlots_mul_le_mass hw (p ^ b)
    _ = a * weightMass N w := by simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem cyclotomicProduct_add (S : Finset ℕ) (a b : ℕ → ℕ) :
    cyclotomicProduct S (fun n => a n + b n) = cyclotomicProduct S a * cyclotomicProduct S b := by
  simp only [cyclotomicProduct, pow_add, prod_mul_distrib]
theorem cyclotomicProduct_congr (S : Finset ℕ) (a b : ℕ → ℕ)
    (hab : ∀ n ∈ S, a n = b n) : cyclotomicProduct S a = cyclotomicProduct S b := by
  apply prod_congr rfl
  intro n hn
  rw [hab n hn]
noncomputable def regularizedCyclotomicValue (S : Finset ℕ) (m : ℕ → ℕ) (t : ℕ) (z : ℂ) : ℂ :=
  ((cyclotomic t ℤ).derivative.eval₂ (Int.castRingHom ℂ) z) ^ m t *
    (cyclotomicProduct (S.erase t) m).eval₂ (Int.castRingHom ℂ) z
noncomputable def regularizedCyclotomicNorm (S : Finset ℕ) (m : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∏ z ∈ primitiveRoots t ℂ, ‖regularizedCyclotomicValue S m t z‖
theorem cyclotomic_derivative_eval_ne_zero (t : ℕ) (ht : 0 < t) (z : ℂ)
    (hz : z ∈ primitiveRoots t ℂ) :
    (cyclotomic t ℤ).derivative.eval₂ (Int.castRingHom ℂ) z ≠ 0 := by
  let : NeZero (t : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)⟩
  have hr : (cyclotomic t ℂ).IsRoot z :=
    (isRoot_cyclotomic_iff_charZero ht).mpr (isPrimitiveRoot_of_mem_primitiveRoots hz)
  have hd := (separable_cyclotomic t ℂ).eval₂_derivative_ne_zero (RingHom.id ℂ)
    (by simpa only [eval₂_id, Polynomial.IsRoot] using hr)
  rw [eval₂_eq_eval_map, ← derivative_map, map_cyclotomic]
  simpa only [eval₂_id] using hd
theorem cyclotomicComplement_eval_ne_zero
    (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n)
    (t : ℕ) (z : ℂ) (hz : z ∈ primitiveRoots t ℂ) :
    (cyclotomicProduct (S.erase t) m).eval₂ (Int.castRingHom ℂ) z ≠ 0 := by
  simp only [eval₂_eq_eval_map, cyclotomicProduct, Polynomial.map_prod, Polynomial.map_pow,
    map_cyclotomic, eval_prod, eval_pow]
  apply prod_ne_zero_iff.mpr
  intro n hn
  apply pow_ne_zero
  intro heq
  have hnr : IsPrimitiveRoot z n :=
    (isRoot_cyclotomic_iff_charZero (hS n (mem_of_mem_erase hn))).mp heq
  have htr := isPrimitiveRoot_of_mem_primitiveRoots hz
  exact (mem_erase.mp hn).1 (hnr.unique htr)
theorem regularizedCyclotomicValue_ne_zero
    (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n)
    (t : ℕ) (ht : 0 < t) (z : ℂ) (hz : z ∈ primitiveRoots t ℂ) :
    regularizedCyclotomicValue S m t z ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (cyclotomic_derivative_eval_ne_zero t ht z hz))
    (cyclotomicComplement_eval_ne_zero S m hS t z hz)
theorem regularizedCyclotomicNorm_ge_one
    (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n) (t : ℕ) (ht : 0 < t) :
    1 ≤ regularizedCyclotomicNorm S m t := by
  let A : ℤ[X] := (cyclotomic t ℤ).derivative ^ m t * cyclotomicProduct (S.erase t) m
  have hn : ∀ z ∈ primitiveRoots t ℂ, A.eval₂ (Int.castRingHom ℂ) z ≠ 0 := by
    intro z hz
    simpa only [A, eval₂_mul, eval₂_pow, regularizedCyclotomicValue] using
      regularizedCyclotomicValue_ne_zero S m hS t ht z hz
  simpa only [A, eval₂_mul, eval₂_pow, regularizedCyclotomicValue, regularizedCyclotomicNorm] using
    primitive_value_norm_product_ge_one t ht A hn
theorem regularizedCyclotomicValue_add (S : Finset ℕ) (a b : ℕ → ℕ) (t : ℕ) (z : ℂ) :
    regularizedCyclotomicValue S (fun n => a n + b n) t z =
      regularizedCyclotomicValue S a t z * regularizedCyclotomicValue S b t z := by
  rw [regularizedCyclotomicValue, cyclotomicProduct_add, eval₂_mul, pow_add]
  unfold regularizedCyclotomicValue
  ring
theorem regularizedCyclotomicNorm_add (S : Finset ℕ) (a b : ℕ → ℕ) (t : ℕ) :
    regularizedCyclotomicNorm S (fun n => a n + b n) t =
      regularizedCyclotomicNorm S a t * regularizedCyclotomicNorm S b t := by
  simp only [regularizedCyclotomicNorm, regularizedCyclotomicValue_add, norm_mul, prod_mul_distrib]
theorem regularizedCyclotomicValue_congr
    (S : Finset ℕ) (a b : ℕ → ℕ) (t : ℕ) (ht : t ∈ S) (z : ℂ)
    (hab : ∀ n ∈ S, a n = b n) :
    regularizedCyclotomicValue S a t z = regularizedCyclotomicValue S b t z := by
  rw [regularizedCyclotomicValue, regularizedCyclotomicValue, hab t ht,
    cyclotomicProduct_congr (S.erase t) a b (fun n hn => hab n (mem_of_mem_erase hn))]
theorem regularizedCyclotomicNorm_mono
    (S : Finset ℕ) (a b : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n) (t : ℕ) (ht : t ∈ S)
    (hab : ∀ n ∈ S, a n ≤ b n) :
    regularizedCyclotomicNorm S a t ≤ regularizedCyclotomicNorm S b t := by
  let d : ℕ → ℕ := fun n => b n - a n
  have heq : regularizedCyclotomicNorm S b t = regularizedCyclotomicNorm S a t *
      regularizedCyclotomicNorm S d t := by
    rw [← regularizedCyclotomicNorm_add]
    apply prod_congr rfl
    intro z _
    congr 1
    exact regularizedCyclotomicValue_congr S b (fun n => a n + d n) t ht z
      (fun n hn => (Nat.add_sub_of_le (hab n hn)).symm)
  have hd := regularizedCyclotomicNorm_ge_one S d hS t (hS t ht)
  have ha : 0 ≤ regularizedCyclotomicNorm S a t := prod_nonneg (fun _ _ => norm_nonneg _)
  rw [heq]
  nlinarith
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem cyclotomicProduct_factor (S : Finset ℕ) (m : ℕ → ℕ) (t : ℕ) (ht : t ∈ S) :
    cyclotomicProduct S m = (cyclotomic t ℤ) ^ m t * cyclotomicProduct (S.erase t) m := by
  rw [mul_comm]
  exact (prod_erase_mul _ _ ht).symm
theorem eval_divByMonic_X_sub_C_eq_derivative {K : Type*} [Field K] (P : K[X]) (z : K) :
    (P /ₘ (X - C z)).eval z = P.derivative.eval z := by
  have h := congrArg (fun Q : K[X] => Q.eval z)
    (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative P z)
  simpa only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] using h
theorem complementFactor_of_factorization
    {K I : Type*} [Field K] [Fintype I] (z : I → K) (m : I → ℕ) (i : I)
    (U V F : K[X]) (hF : (X - C (z i)) * U = F)
    (hfactor : linearFactorProduct z m = F ^ m i * V) :
    complementFactor z m i = U ^ m i * V := by
  classical
  apply mul_left_cancel₀ (pow_ne_zero (m i) (X_sub_C_ne_zero (z i)))
  calc
    (X - C (z i)) ^ m i * complementFactor z m i = linearFactorProduct z m := by
      rw [mul_comm]
      exact prod_erase_mul _ _ (mem_univ i)
    _ = F ^ m i * V := hfactor
    _ = (X - C (z i)) ^ m i * (U ^ m i * V) := by rw [← hF, mul_pow, mul_assoc]
theorem complementFactor_eval_eq_regularized
    (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n) (i : CyclotomicRootIndex S) :
    (complementFactor (@cyclotomicRootValue S) (cyclotomicRootMultiplicity m) i).eval
        (cyclotomicRootValue i) =
      regularizedCyclotomicValue S m i.1 (cyclotomicRootValue i) := by
  let z := cyclotomicRootValue i
  let F := cyclotomic (i.1 : ℕ) ℂ
  let U := F /ₘ (X - C z)
  let V := (cyclotomicProduct (S.erase i.1) m).map (Int.castRingHom ℂ)
  have hroot : F.IsRoot z :=
    (isRoot_cyclotomic_iff_charZero (hS i.1 i.1.property)).mpr
      (isPrimitiveRoot_of_mem_primitiveRoots i.2.property)
  have hlinear : (X - C z) * U = F := mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hfactor : linearFactorProduct (@cyclotomicRootValue S) (cyclotomicRootMultiplicity m) =
      F ^ m i.1 * V := by
    rw [cyclotomicProduct_split S m hS, cyclotomicProduct_factor S m i.1 i.1.property,
      Polynomial.map_mul, Polynomial.map_pow, map_cyclotomic]
  have heq := complementFactor_of_factorization (@cyclotomicRootValue S)
    (cyclotomicRootMultiplicity m) i U V F hlinear hfactor
  rw [heq, eval_mul, eval_pow]
  change (F /ₘ (X - C z)).eval z ^ m i.1 * V.eval z = _
  rw [eval_divByMonic_X_sub_C_eq_derivative]
  simp only [regularizedCyclotomicValue, V, F, z, eval₂_eq_eval_map,
    ← derivative_map, map_cyclotomic]
end E345Port
end
section
namespace E345Port
open Finset Polynomial
noncomputable def regularizedPowerFactor (t h : ℕ) (z : ℂ) : ℂ[X] :=
  if t ∣ h then (X ^ h - 1) /ₘ (X - C z) else X ^ h - 1
noncomputable def regularizedPowerProduct (N : ℕ) (w : ℕ → ℕ) (t : ℕ) (z : ℂ) : ℂ[X] :=
  ∏ i ∈ range N, regularizedPowerFactor t (i + 1) z ^ w i
noncomputable def rawFlatPolynomial (N : ℕ) (w : ℕ → ℕ) : ℤ[X] :=
  ∏ i ∈ range N, (X ^ (i + 1) - 1) ^ w i
theorem rawFlatPolynomial_eq_cyclotomic (N : ℕ) (w : ℕ → ℕ) :
    rawFlatPolynomial N w = cyclotomicProduct (Icc 1 N) (rootSlots N w) := by
  rw [← flatPolynomial_cyclotomic_factorization]
  symm
  calc
    (-1 : ℤ[X]) ^ weightMass N w * flatPolynomial N w =
        ∏ i ∈ range N, (-1 : ℤ[X]) ^ w i * (1 - X ^ (i + 1)) ^ w i := by
      rw [weightMass, ← prod_pow_eq_pow_sum, flatPolynomial, prod_mul_distrib]
    _ = rawFlatPolynomial N w := by
      apply prod_congr rfl
      intro i _
      rw [← mul_pow]
      congr 1
      ring
theorem regularizedPowerFactor_factor
    (t h a : ℕ) (z : ℂ) (hz : IsPrimitiveRoot z t) :
    (X - C z) ^ (if t ∣ h then a else 0) * regularizedPowerFactor t h z ^ a =
      ((X : ℂ[X]) ^ h - 1) ^ a := by
  by_cases hd : t ∣ h
  · have hzh : z ^ h = 1 := by
      obtain ⟨v, rfl⟩ := hd
      rw [pow_mul, hz.pow_eq_one, one_pow]
    have hroot : ((X : ℂ[X]) ^ h - 1).IsRoot z := by
      simp only [Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_one, hzh, sub_self]
    have heq := mul_divByMonic_eq_iff_isRoot.mpr hroot
    rw [regularizedPowerFactor, ite_eq_left hd, ite_eq_left hd, ← mul_pow, heq]
  · simp only [regularizedPowerFactor, ite_eq_right hd, pow_zero, one_mul]
theorem regularizedPowerProduct_factor
    (N : ℕ) (w : ℕ → ℕ) (t : ℕ) (z : ℂ) (hz : IsPrimitiveRoot z t) :
    (X - C z) ^ rootSlots N w t * regularizedPowerProduct N w t z =
      (rawFlatPolynomial N w).map (Int.castRingHom ℂ) := by
  rw [regularizedPowerProduct, rootSlots, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  simp only [rawFlatPolynomial, Polynomial.map_prod, Polynomial.map_pow,
    Polynomial.map_sub, map_X, Polynomial.map_one]
  apply prod_congr rfl
  intro i _
  exact regularizedPowerFactor_factor t (i + 1) (w i) z hz
theorem regularizedPowerFactor_norm_of_dvd
    (t h : ℕ) (ht : 0 < t) (z : ℂ) (hz : IsPrimitiveRoot z t) (hd : t ∣ h) :
    ‖(regularizedPowerFactor t h z).eval z‖ = (h : ℝ) := by
  have hnorm : ‖z‖ = 1 := (hz.isOfFinOrder (Nat.ne_of_gt ht)).norm_eq_one
  rw [regularizedPowerFactor, ite_eq_left hd, eval_divByMonic_X_sub_C_eq_derivative]
  simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul,
    eval_C, eval_pow, eval_X, norm_mul, Complex.norm_natCast, norm_pow, hnorm,
    one_pow, mul_one]
theorem regularizedPowerFactor_primitive_norm_product
    (p k h : ℕ) (hp : p.Prime) (hh : 0 < h) :
    (∏ z ∈ primitiveRoots (p ^ (k + 1)) ℂ, ‖(regularizedPowerFactor (p ^ (k + 1)) h z).eval z‖) =
      if p ^ (k + 1) ∣ h then (h : ℝ) ^ (p ^ (k + 1)).totient
      else (p : ℝ) ^ (p ^ h.factorization p) := by
  by_cases hd : p ^ (k + 1) ∣ h
  · rw [ite_eq_left hd]
    have hn := pow_pos hp.pos (k + 1)
    have hcard : (primitiveRoots (p ^ (k + 1)) ℂ).card = (p ^ (k + 1)).totient :=
      (Complex.isPrimitiveRoot_exp _ (Nat.ne_of_gt hn)).card_primitiveRoots
    calc
      _ = ∏ _z ∈ primitiveRoots (p ^ (k + 1)) ℂ, (h : ℝ) := by
        apply prod_congr rfl
        intro z hz
        exact regularizedPowerFactor_norm_of_dvd _ _ hn z
          (isPrimitiveRoot_of_mem_primitiveRoots hz) hd
      _ = _ := by rw [prod_const, hcard]
  · rw [ite_eq_right hd]
    simp only [regularizedPowerFactor, ite_eq_right hd, eval_sub, eval_pow, eval_X, eval_one]
    exact primePower_general_power_norm_product p k h hp hh hd
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem flat_regularizedValue_eq (N : ℕ) (w : ℕ → ℕ) (t : ℕ)
    (ht : t ∈ Icc 1 N) (z : ℂ) (hz : z ∈ primitiveRoots t ℂ) :
    regularizedCyclotomicValue (Icc 1 N) (rootSlots N w) t z =
      (regularizedPowerProduct N w t z).eval z := by
  let i : CyclotomicRootIndex (Icc 1 N) := ⟨⟨t, ht⟩, ⟨z, hz⟩⟩
  have hS : ∀ n ∈ Icc 1 N, 0 < n := fun n hn => (mem_Icc.mp hn).1
  have hfactor : linearFactorProduct (@cyclotomicRootValue (Icc 1 N))
      (cyclotomicRootMultiplicity (rootSlots N w)) =
      (X - C z) ^ rootSlots N w t * regularizedPowerProduct N w t z := by
    rw [cyclotomicProduct_split _ _ hS, ← rawFlatPolynomial_eq_cyclotomic]
    exact (regularizedPowerProduct_factor N w t z (isPrimitiveRoot_of_mem_primitiveRoots hz)).symm
  have hcomp := complementFactor_of_factorization (@cyclotomicRootValue (Icc 1 N))
    (cyclotomicRootMultiplicity (rootSlots N w)) i 1 (regularizedPowerProduct N w t z)
    (X - C z) (by simp [i, cyclotomicRootValue]) hfactor
  simp only [one_pow, one_mul] at hcomp
  have hv := complementFactor_eval_eq_regularized (Icc 1 N) (rootSlots N w) hS i
  rw [hcomp] at hv
  exact hv.symm
noncomputable def vanishingPowerProduct (N : ℕ) (w : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∏ i ∈ range N, if t ∣ i + 1 then ((i + 1 : ℕ) : ℝ) ^ w i else 1
theorem vanishingPowerProduct_nonneg (N : ℕ) (w : ℕ → ℕ) (t : ℕ) :
    0 ≤ vanishingPowerProduct N w t := by
  apply prod_nonneg
  intro i _
  split_ifs
  · exact pow_nonneg (Nat.cast_nonneg _) _
  · exact zero_le_one
theorem vanishingPowerProduct_le (N : ℕ) (w : ℕ → ℕ) (t : ℕ) :
    vanishingPowerProduct N w t ≤ (N : ℝ) ^ rootSlots N w t := by
  calc
    vanishingPowerProduct N w t ≤
        ∏ i ∈ range N, (N : ℝ) ^ (if t ∣ i + 1 then w i else 0) := by
      apply prod_le_prod
      · intro i _
        split_ifs
        · exact pow_nonneg (Nat.cast_nonneg _) _
        · exact zero_le_one
      · intro i hi
        by_cases hd : t ∣ i + 1
        · simp only [ite_eq_left hd]
          have hle : ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle _
        · simp only [ite_eq_right hd, pow_zero, le_refl]
    _ = (N : ℝ) ^ rootSlots N w t := by rw [prod_pow_eq_pow_sum]; rfl
theorem flat_regularizedNorm_formula
    (N : ℕ) (w : ℕ → ℕ) (p k : ℕ) (hp : p.Prime)
    (ht : p ^ (k + 1) ∈ Icc 1 N) :
    regularizedCyclotomicNorm (Icc 1 N) (rootSlots N w) (p ^ (k + 1)) =
      vanishingPowerProduct N w (p ^ (k + 1)) ^ (p ^ (k + 1)).totient *
        (p : ℝ) ^ nonvanishingPrimeWeight N w p (k + 1) := by
  let t := p ^ (k + 1)
  have hstart : regularizedCyclotomicNorm (Icc 1 N) (rootSlots N w) t =
      ∏ i ∈ range N, (∏ z ∈ primitiveRoots t ℂ,
        ‖(regularizedPowerFactor t (i + 1) z).eval z‖) ^ w i := by
    unfold regularizedCyclotomicNorm
    trans ∏ z ∈ primitiveRoots t ℂ, ∏ i ∈ range N,
      ‖(regularizedPowerFactor t (i + 1) z).eval z‖ ^ w i
    · apply prod_congr rfl
      intro z hz
      rw [flat_regularizedValue_eq N w t ht z hz]
      simp only [regularizedPowerProduct, eval_prod, norm_prod, eval_pow, norm_pow]
    · rw [prod_comm]
      apply prod_congr rfl
      intro i _
      exact Finset.prod_pow _ _ _
  rw [hstart]
  trans ∏ i ∈ range N,
    (if t ∣ i + 1 then ((i + 1 : ℕ) : ℝ) ^ w i else 1) ^ t.totient *
      (p : ℝ) ^ (if t ∣ i + 1 then 0 else w i * p ^ (i + 1).factorization p)
  · apply prod_congr rfl
    intro i _
    rw [regularizedPowerFactor_primitive_norm_product p k (i + 1) hp (by omega)]
    by_cases hd : t ∣ i + 1
    · simp only [t] at hd ⊢
      simp only [ite_eq_left hd, pow_zero, mul_one, ← pow_mul, Nat.mul_comm]
    · simp only [t] at hd ⊢
      simp only [ite_eq_right hd, one_pow, one_mul, ← pow_mul, Nat.mul_comm]
  · simp only [prod_mul_distrib, Finset.prod_pow, prod_pow_eq_pow_sum,
      vanishingPowerProduct, nonvanishingPrimeWeight, t]
theorem flat_regularizedNorm_le
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
    (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) :
    regularizedCyclotomicNorm (Icc 1 N) (rootSlots N w) (p ^ (k + 1)) ≤
      ((N : ℝ) ^ rootSlots N w (p ^ (k + 1))) ^ (p ^ (k + 1)).totient *
        (p : ℝ) ^ ((k + 1) * weightMass N w) := by
  rw [flat_regularizedNorm_formula N w p k hp ht]
  have hv := vanishingPowerProduct_le N w (p ^ (k + 1))
  have hn := vanishingPowerProduct_nonneg N w (p ^ (k + 1))
  have he := nonvanishingPrimeWeight_le_mass hw p (k + 1) hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  gcongr
end E345Port
end
section
namespace E345Port
open Finset
theorem log_regularizedNorm_le
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
    (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
    (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) :
    Real.log (regularizedCyclotomicNorm (Icc 1 N) m (p ^ (k + 1))) ≤
      ((p ^ (k + 1)).totient : ℝ) * (rootSlots N w (p ^ (k + 1)) : ℝ) * Real.log N +
        ((k + 1) * weightMass N w : ℕ) * Real.log p := by
  have hS : ∀ n ∈ Icc 1 N, 0 < n := fun n hn => (mem_Icc.mp hn).1
  have hbound := (regularizedCyclotomicNorm_mono (Icc 1 N) m (rootSlots N w) hS
    (p ^ (k + 1)) ht hm).trans (flat_regularizedNorm_le hw p k hp ht)
  have hpos : 0 < regularizedCyclotomicNorm (Icc 1 N) m (p ^ (k + 1)) :=
    lt_of_lt_of_le zero_lt_one (regularizedCyclotomicNorm_ge_one (Icc 1 N) m hS
      (p ^ (k + 1)) (pow_pos hp.pos _))
  have hN : (N : ℝ) ≠ 0 := by
    have ht' := mem_Icc.mp ht
    have : 0 < N := lt_of_lt_of_le (pow_pos hp.pos _) ht'.2
    exact_mod_cast Nat.ne_of_gt this
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hlog := Real.log_le_log hpos hbound
  rw [Real.log_mul (pow_ne_zero _ (pow_ne_zero _ hN)) (pow_ne_zero _ hp0),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  nlinarith [hlog]
theorem primePower_le_twice_totient (p k : ℕ) (hp : p.Prime) :
    p ^ (k + 1) ≤ 2 * (p ^ (k + 1)).totient := by
  rw [Nat.totient_prime_pow_succ hp, pow_succ]
  have hp' : p ≤ 2 * (p - 1) := by have := hp.two_le; omega
  have hm := Nat.mul_le_mul_left (p ^ k) hp'
  nlinarith
theorem scaled_log_regularizedNorm_le
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
    (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
    (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) :
    (p ^ (k + 1) : ℕ) * Real.log (regularizedCyclotomicNorm (Icc 1 N) m (p ^ (k + 1))) ≤
      ((p ^ (k + 1)).totient : ℝ) * (weightMass N w : ℝ) *
        (Real.log N + 2 * Real.log (p ^ (k + 1) : ℕ)) := by
  have hb := mul_le_mul_of_nonneg_left (log_regularizedNorm_le hw m hm p k hp ht)
    (Nat.cast_nonneg (p ^ (k + 1)))
  have hslot : (p ^ (k + 1) : ℕ) * (rootSlots N w (p ^ (k + 1)) : ℝ) ≤ weightMass N w := by
    exact_mod_cast rootSlots_mul_le_mass hw (p ^ (k + 1))
  have hratio : (p ^ (k + 1) : ℕ) ≤ (2 : ℝ) * (p ^ (k + 1)).totient := by
    exact_mod_cast primePower_le_twice_totient p k hp
  have hN := Real.log_natCast_nonneg N
  have hpLog := Real.log_natCast_nonneg p
  have hterm1 := mul_le_mul_of_nonneg_right hslot
    (mul_nonneg (Nat.cast_nonneg ((p ^ (k + 1)).totient)) hN)
  have hterm2 := mul_le_mul_of_nonneg_right hratio
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg (k + 1)) (Nat.cast_nonneg (weightMass N w))) hpLog)
  have htLog : Real.log (p ^ (k + 1) : ℕ) = ((k + 1 : ℕ) : ℝ) * Real.log p := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [htLog]
  simp only [Nat.cast_mul] at hb
  nlinarith [hb, hterm1, hterm2]
theorem scaled_log_regularizedNorm_le_three
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
    (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
    (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) :
    (p ^ (k + 1) : ℕ) * Real.log (regularizedCyclotomicNorm (Icc 1 N) m (p ^ (k + 1))) ≤
      3 * ((p ^ (k + 1)).totient : ℝ) * (weightMass N w : ℝ) * Real.log N := by
  have hb := scaled_log_regularizedNorm_le hw m hm p k hp ht
  have hlog : Real.log (p ^ (k + 1) : ℕ) ≤ Real.log N := by
    apply Real.log_le_log (by exact_mod_cast pow_pos hp.pos (k + 1))
    exact_mod_cast (mem_Icc.mp ht).2
  have hmul := mul_le_mul_of_nonneg_right hlog
    (mul_nonneg (Nat.cast_nonneg ((p ^ (k + 1)).totient)) (Nat.cast_nonneg (weightMass N w)))
  nlinarith [hb, hmul]
end E345Port
end
section
namespace E345Port
open Finset
theorem exists_factor_ge_exp_neg {I : Type*} [Fintype I] [Nonempty I]
    (g : I → ℝ) (hg : ∀ i, 0 < g i) (D B : ℝ) (hD : 0 < D)
    (hproduct : 1 ≤ (∏ i, g i) * D)
    (hbudget : Real.log D ≤ (Fintype.card I : ℝ) * B) :
    ∃ i, Real.exp (-B) ≤ g i := by
  classical
  have hp : (∏ i, g i) ≠ 0 := ne_of_gt (prod_pos (fun i _ => hg i))
  have hlog : 0 ≤ (∑ i, Real.log (g i)) + Real.log D := by
    have hh := Real.log_nonneg hproduct
    rwa [Real.log_mul hp (ne_of_gt hD), Real.log_prod (fun i _ => ne_of_gt (hg i))] at hh
  by_contra h
  push Not at h
  have hstrict : (∑ i, Real.log (g i)) < ∑ _i : I, -B := by
    apply sum_lt_sum
    · intro i _
      have hh := Real.log_lt_log (hg i) (h i)
      rw [Real.log_exp] at hh
      exact hh.le
    · obtain ⟨i⟩ := ‹Nonempty I›
      refine ⟨i, mem_univ i, ?_⟩
      have hh := Real.log_lt_log (hg i) (h i)
      rwa [Real.log_exp] at hh
  simp only [sum_const, card_univ, nsmul_eq_mul] at hstrict
  nlinarith
end E345Port
end
section
namespace E345Port
open Finset
noncomputable def topDenominator (S : Finset ℕ) (m : ℕ → ℕ) (t : ℕ) : ℝ :=
  (((m t - 1).factorial : ℝ) ^ t.totient) * regularizedCyclotomicNorm S m t
theorem topDenominator_pos
    (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n) (t : ℕ) (ht : 0 < t) :
    0 < topDenominator S m t := by
  have hf : (0 : ℝ) < (m t - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  exact mul_pos (pow_pos hf _) (lt_of_lt_of_le zero_lt_one (regularizedCyclotomicNorm_ge_one S m hS t ht))
theorem scaled_log_topDenominator_le
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N)) (hMass : weightMass N w ≤ N)
    (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
    (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) :
    (p ^ (k + 1) : ℕ) * Real.log (topDenominator (Icc 1 N) m (p ^ (k + 1))) ≤
      4 * ((p ^ (k + 1)).totient : ℝ) * (weightMass N w : ℝ) * Real.log N := by
  let t := p ^ (k + 1)
  let b := m t - 1
  have ht0 : 0 < t := pow_pos hp.pos _
  have hslot := rootSlots_mul_le_mass hw t
  have hslots : rootSlots N w t ≤ weightMass N w := by nlinarith
  have hbN : b ≤ N := (Nat.sub_le _ _).trans ((hm t ht).trans (hslots.trans hMass))
  have hbt : t * b ≤ weightMass N w :=
    (Nat.mul_le_mul_left t ((Nat.sub_le _ _).trans (hm t ht))).trans hslot
  have hf : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have hfbound : (b.factorial : ℝ) ≤ (N : ℝ) ^ b := by
    exact_mod_cast (Nat.factorial_le_pow b).trans (Nat.pow_le_pow_left hbN b)
  have hlogf := Real.log_le_log hf hfbound
  rw [Real.log_pow] at hlogf
  have hbtR : (t : ℝ) * b ≤ weightMass N w := by exact_mod_cast hbt
  have hlogN := Real.log_natCast_nonneg N
  have hfscaled : (t : ℝ) * Real.log (b.factorial : ℝ) ≤ (weightMass N w : ℝ) * Real.log N := by
    have h1 := mul_le_mul_of_nonneg_left hlogf (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
    have h2 := mul_le_mul_of_nonneg_right hbtR hlogN
    nlinarith
  have hR := scaled_log_regularizedNorm_le_three hw m hm p k hp ht
  have hphi := mul_le_mul_of_nonneg_left hfscaled (Nat.cast_nonneg t.totient : (0 : ℝ) ≤ t.totient)
  have hS : ∀ n ∈ Icc 1 N, 0 < n := fun n hn => (mem_Icc.mp hn).1
  have hRpos : 0 < regularizedCyclotomicNorm (Icc 1 N) m t :=
    lt_of_lt_of_le zero_lt_one (regularizedCyclotomicNorm_ge_one _ _ hS t ht0)
  change (t : ℝ) * Real.log ((b.factorial : ℝ) ^ t.totient * regularizedCyclotomicNorm (Icc 1 N) m t) ≤ _
  rw [Real.log_mul (pow_ne_zero _ (ne_of_gt hf)) (ne_of_gt hRpos), Real.log_pow]
  change (t : ℝ) * Real.log (regularizedCyclotomicNorm (Icc 1 N) m t) ≤ _ at hR
  nlinarith [hR, hphi]
theorem log_topDenominator_le
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N)) (hMass : weightMass N w ≤ N)
    (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
    (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) :
    Real.log (topDenominator (Icc 1 N) m (p ^ (k + 1))) ≤
      ((p ^ (k + 1)).totient : ℝ) *
        (4 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N) := by
  have ht0 : (0 : ℝ) < (p ^ (k + 1) : ℕ) := by exact_mod_cast pow_pos hp.pos (k + 1)
  have h := scaled_log_topDenominator_le hw hMass m hm p k hp ht
  calc
    _ ≤ (4 * ((p ^ (k + 1)).totient : ℝ) * (weightMass N w : ℝ) * Real.log N) /
        (p ^ (k + 1) : ℕ) := (le_div_iff₀ ht0).mpr (by nlinarith [h])
    _ = _ := by ring
end E345Port
end
section
namespace E345Port
open Finset Polynomial
def primitiveTopCoefficient (S : Finset ℕ) (m : ℕ → ℕ)
    (c : (Σ i : CyclotomicRootIndex S, Fin (cyclotomicRootMultiplicity m i)) → ℂ)
    (t : ℕ) (ht : t ∈ S) (hmt : 0 < m t) (z : ↥(primitiveRoots t ℂ)) : ℂ :=
  c ⟨⟨⟨t, ht⟩, z⟩, ⟨m t - 1, by change m t - 1 < m t; omega⟩⟩
theorem primitiveTopCoefficient_norm_identity
    (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n) (f : ℕ → ℤ)
    (c : (Σ i : CyclotomicRootIndex S, Fin (cyclotomicRootMultiplicity m i)) → ℂ)
    (hrep : (fun n => (f n : ℂ)) =
      ∑ ij, c ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
    (t : ℕ) (ht : t ∈ S) (hmt : 0 < m t) (z : ↥(primitiveRoots t ℂ)) :
    ‖(cofactorWitness (cyclotomicProduct S m) f).eval₂ (Int.castRingHom ℂ) z‖ =
      ‖primitiveTopCoefficient S m c t ht hmt z‖ * ((m t - 1).factorial : ℝ) *
        ‖regularizedCyclotomicValue S m t z‖ := by
  let i : CyclotomicRootIndex S := ⟨⟨t, ht⟩, z⟩
  have hz : ‖(z : ℂ)‖ = 1 :=
    ((isPrimitiveRoot_of_mem_primitiveRoots z.property).isOfFinOrder (Nat.ne_of_gt (hS t ht))).norm_eq_one
  have heq := cofactorWitness_eq_top (@cyclotomicRootValue S) (cyclotomicRootMultiplicity m)
    (cyclotomicProduct S m) (cyclotomicProduct_degree_pos S m ht (hS t ht) hmt)
    (cyclotomicProduct_split S m hS) f c hrep i hmt
  rw [complementFactor_eval_eq_regularized S m hS i] at heq
  have hn := congrArg norm heq
  simp only [norm_mul, norm_pow, Complex.norm_natCast] at hn
  change ‖(cofactorWitness (cyclotomicProduct S m) f).eval₂ (Int.castRingHom ℂ) z‖ =
    ‖primitiveTopCoefficient S m c t ht hmt z‖ *
      ((‖(z : ℂ)‖ ^ (m t - 1) * ((m t - 1).factorial : ℝ)) *
        ‖regularizedCyclotomicValue S m t z‖) at hn
  rw [hz, one_pow, one_mul] at hn
  nlinarith [hn]
theorem primitiveTopCoefficient_product_identity
    (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n) (f : ℕ → ℤ)
    (c : (Σ i : CyclotomicRootIndex S, Fin (cyclotomicRootMultiplicity m i)) → ℂ)
    (hrep : (fun n => (f n : ℂ)) =
      ∑ ij, c ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
    (t : ℕ) (ht : t ∈ S) (hmt : 0 < m t) :
    (∏ z ∈ primitiveRoots t ℂ,
      ‖(cofactorWitness (cyclotomicProduct S m) f).eval₂ (Int.castRingHom ℂ) z‖) =
      (∏ z : ↥(primitiveRoots t ℂ), ‖primitiveTopCoefficient S m c t ht hmt z‖) *
        topDenominator S m t := by
  have hcard : Fintype.card ↥(primitiveRoots t ℂ) = t.totient := by
    rw [Fintype.card_coe]
    exact (Complex.isPrimitiveRoot_exp t (Nat.ne_of_gt (hS t ht))).card_primitiveRoots
  rw [← prod_coe_sort (primitiveRoots t ℂ)
    (fun z : ℂ => ‖(cofactorWitness (cyclotomicProduct S m) f).eval₂ (Int.castRingHom ℂ) z‖)]
  simp_rw [primitiveTopCoefficient_norm_identity S m hS f c hrep t ht hmt]
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, Finset.card_univ, hcard,
    prod_coe_sort (primitiveRoots t ℂ) (fun z : ℂ => ‖regularizedCyclotomicValue S m t z‖)]
  unfold topDenominator regularizedCyclotomicNorm
  ring
theorem primitiveTopCoefficient_ne_zero
    (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ n ∈ S, 0 < n) (f : ℕ → ℤ)
    (hminimal : (cyclotomicProduct S m).map (Int.castRingHom ℚ) =
      minimalAnnihilator (fun n => (f n : ℚ)))
    (c : (Σ i : CyclotomicRootIndex S, Fin (cyclotomicRootMultiplicity m i)) → ℂ)
    (hrep : (fun n => (f n : ℂ)) =
      ∑ ij, c ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
    (t : ℕ) (ht : t ∈ S) (hmt : 0 < m t) (z : ↥(primitiveRoots t ℂ)) :
    primitiveTopCoefficient S m c t ht hmt z ≠ 0 := by
  have hm := (cyclotomicProduct_split S m hS).trans
    (integer_minimal_cyclotomic_complex S m f hminimal)
  exact minimal_split_expansion_top_ne_zero (@cyclotomicRootValue S) (cyclotomicRootMultiplicity m)
    (fun n => (f n : ℂ)) hm c hrep ⟨⟨t, ht⟩, z⟩ hmt
theorem exists_large_primePower_top_coefficient
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N)) (hMass : weightMass N w ≤ N)
    (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
    (f : ℕ → ℤ)
    (hminimal : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) =
      minimalAnnihilator (fun n => (f n : ℚ)))
    (c : (Σ i : CyclotomicRootIndex (Icc 1 N), Fin (cyclotomicRootMultiplicity m i)) → ℂ)
    (hrep : (fun n => (f n : ℂ)) =
      ∑ ij, c ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
    (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) (hmt : 0 < m (p ^ (k + 1))) :
    ∃ z : ↥(primitiveRoots (p ^ (k + 1)) ℂ),
      Real.exp (-(4 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N)) ≤
        ‖primitiveTopCoefficient (Icc 1 N) m c (p ^ (k + 1)) ht hmt z‖ := by
  classical
  let t := p ^ (k + 1)
  let S := Icc 1 N
  have hS : ∀ n ∈ S, 0 < n := fun n hn => (mem_Icc.mp hn).1
  have ht0 : 0 < t := pow_pos hp.pos _
  have hcard : Fintype.card ↥(primitiveRoots t ℂ) = t.totient := by
    rw [Fintype.card_coe]
    exact (Complex.isPrimitiveRoot_exp t (Nat.ne_of_gt ht0)).card_primitiveRoots
  let : Nonempty ↥(primitiveRoots t ℂ) := Fintype.card_pos_iff.mp
    (by rw [hcard]; exact Nat.totient_pos.mpr ht0)
  let g : ↥(primitiveRoots t ℂ) → ℝ := fun z => ‖primitiveTopCoefficient S m c t ht hmt z‖
  have hg : ∀ z, 0 < g z := fun z => norm_pos_iff.mpr
    (primitiveTopCoefficient_ne_zero S m hS f hminimal c hrep t ht hmt z)
  have hprod := minimal_cyclotomic_witness_norm_lower S m hS f hminimal ht hmt
  rw [primitiveTopCoefficient_product_identity S m hS f c hrep t ht hmt] at hprod
  have hbudget := log_topDenominator_le hw hMass m hm p k hp ht
  rw [← hcard] at hbudget
  exact exists_factor_ge_exp_neg g hg (topDenominator S m t)
    (4 * ((weightMass N w : ℝ) / t) * Real.log N) (topDenominator_pos S m hS t ht0) hprod hbudget
end E345Port
end
section
namespace E345Port
open Finset Polynomial IsPrimitiveRoot
theorem flat_regularizedNorm_one (N : ℕ) (w : ℕ → ℕ) (hN : 1 ≤ N) :
    regularizedCyclotomicNorm (Icc 1 N) (rootSlots N w) 1 =
      (normalizedMoment N w : ℝ) := by
  have ht : 1 ∈ Icc 1 N := mem_Icc.mpr ⟨le_refl 1, hN⟩
  have hz : (1 : ℂ) ∈ primitiveRoots 1 ℂ := by simp [primitiveRoots_one]
  rw [regularizedCyclotomicNorm, primitiveRoots_one, prod_singleton,
    flat_regularizedValue_eq N w 1 ht 1 hz]
  simp only [regularizedPowerProduct, eval_prod, norm_prod, eval_pow, norm_pow]
  trans ∏ i ∈ range N, ((i + 1 : ℕ) : ℝ) ^ w i
  · apply prod_congr rfl
    intro i _
    rw [regularizedPowerFactor_norm_of_dvd 1 (i + 1) zero_lt_one 1
      (IsPrimitiveRoot.one_right_iff.mpr rfl) (one_dvd _)]
  · simp only [normalizedMoment, Nat.cast_prod, Nat.cast_pow]
theorem log_topDenominator_one_le
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
    (hMass : weightMass N w ≤ N) (hN : 1 ≤ N)
    (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n) :
    Real.log (topDenominator (Icc 1 N) m 1) ≤
      2 * (weightMass N w : ℝ) * Real.log N := by
  let J := weightMass N w
  let b := m 1 - 1
  have ht : 1 ∈ Icc 1 N := mem_Icc.mpr ⟨le_refl 1, hN⟩
  have hS : ∀ n ∈ Icc 1 N, 0 < n := fun n hn => (mem_Icc.mp hn).1
  have hslot : rootSlots N w 1 ≤ J := by simpa only [one_mul] using rootSlots_mul_le_mass hw 1
  have hb : b ≤ J := (Nat.sub_le _ _).trans ((hm 1 ht).trans hslot)
  have hJF : (J.factorial : ℝ) ≤ (N : ℝ) ^ J := by
    exact_mod_cast (Nat.factorial_le_pow J).trans (Nat.pow_le_pow_left hMass J)
  have hbF : (b.factorial : ℝ) ≤ (N : ℝ) ^ J := by
    have hle : (b.factorial : ℝ) ≤ J.factorial := by exact_mod_cast Nat.factorial_le hb
    exact hle.trans hJF
  have hR : regularizedCyclotomicNorm (Icc 1 N) m 1 ≤ (N : ℝ) ^ J := by
    calc
      _ ≤ regularizedCyclotomicNorm (Icc 1 N) (rootSlots N w) 1 :=
        regularizedCyclotomicNorm_mono _ _ _ hS 1 ht hm
      _ = (normalizedMoment N w : ℝ) := flat_regularizedNorm_one N w hN
      _ ≤ J.factorial := by
        exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos J) (normalizedMoment_dvd_factorial hw)
      _ ≤ (N : ℝ) ^ J := hJF
  have hbpos : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have hRpos : 0 < regularizedCyclotomicNorm (Icc 1 N) m 1 :=
    lt_of_lt_of_le zero_lt_one (regularizedCyclotomicNorm_ge_one _ _ hS 1 zero_lt_one)
  have hlogb := Real.log_le_log hbpos hbF
  have hlogR := Real.log_le_log hRpos hR
  rw [Real.log_pow] at hlogb hlogR
  change Real.log ((b.factorial : ℝ) ^ Nat.totient 1 *
    regularizedCyclotomicNorm (Icc 1 N) m 1) ≤ _
  rw [Nat.totient_one, pow_one, Real.log_mul (ne_of_gt hbpos) (ne_of_gt hRpos)]
  change _ ≤ 2 * (J : ℝ) * Real.log N
  linarith
theorem exists_large_rootOne_top_coefficient
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
    (hMass : weightMass N w ≤ N) (hN : 1 ≤ N)
    (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
    (f : ℕ → ℤ)
    (hminimal : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) =
      minimalAnnihilator (fun n => (f n : ℚ)))
    (c : (Σ i : CyclotomicRootIndex (Icc 1 N), Fin (cyclotomicRootMultiplicity m i)) → ℂ)
    (hrep : (fun n => (f n : ℂ)) =
      ∑ ij, c ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
    (hmt : 0 < m 1) :
    ∃ z : ↥(primitiveRoots 1 ℂ),
      Real.exp (-(2 * (weightMass N w : ℝ) * Real.log N)) ≤
        ‖primitiveTopCoefficient (Icc 1 N) m c 1 (mem_Icc.mpr ⟨le_refl 1, hN⟩) hmt z‖ := by
  classical
  let S := Icc 1 N
  have hS : ∀ n ∈ S, 0 < n := fun n hn => (mem_Icc.mp hn).1
  have ht : 1 ∈ S := mem_Icc.mpr ⟨le_refl 1, hN⟩
  have hcard : Fintype.card ↥(primitiveRoots 1 ℂ) = 1 := by simp [primitiveRoots_one]
  let : Nonempty ↥(primitiveRoots 1 ℂ) := ⟨⟨1, by simp [primitiveRoots_one]⟩⟩
  let g : ↥(primitiveRoots 1 ℂ) → ℝ := fun z => ‖primitiveTopCoefficient S m c 1 ht hmt z‖
  have hg : ∀ z, 0 < g z := fun z => norm_pos_iff.mpr
    (primitiveTopCoefficient_ne_zero S m hS f hminimal c hrep 1 ht hmt z)
  have hprod := minimal_cyclotomic_witness_norm_lower S m hS f hminimal ht hmt
  rw [primitiveTopCoefficient_product_identity S m hS f c hrep 1 ht hmt] at hprod
  have hbudget : Real.log (topDenominator S m 1) ≤
      (Fintype.card ↥(primitiveRoots 1 ℂ) : ℝ) *
        (2 * (weightMass N w : ℝ) * Real.log N) := by
    rw [hcard, Nat.cast_one, one_mul]
    exact log_topDenominator_one_le hw hMass hN m hm
  exact exists_factor_ge_exp_neg g hg (topDenominator S m 1)
    (2 * (weightMass N w : ℝ) * Real.log N)
    (topDenominator_pos S m hS 1 zero_lt_one) hprod hbudget
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem sequenceAnnihilator_smul {K : Type*} [Field K]
    (f : ℕ → K) (a : K) (ha : a ≠ 0) :
    sequenceAnnihilator (a • f) = sequenceAnnihilator f := by
  ext p
  change shiftAction p (a • f) = 0 ↔ shiftAction p f = 0
  rw [map_smul, smul_eq_zero, or_iff_right ha]
theorem minimalAnnihilator_smul {K : Type*} [Field K]
    (f : ℕ → K) (a : K) (ha : a ≠ 0) :
    minimalAnnihilator (a • f) = minimalAnnihilator f := by
  classical
  exact congrArg (fun I : Ideal K[X] => normalize (Submodule.IsPrincipal.generator I))
    (sequenceAnnihilator_smul f a ha)
theorem scale_finite_expansion {I : Type*} [Fintype I]
    (v : I → ℕ → ℂ) (c : I → ℂ) (a : ℂ) :
    a • (∑ i, c i • v i) = ∑ i, (a * c i) • v i := by
  simp only [Finset.smul_sum, smul_smul]
theorem primitiveTopCoefficient_scale
    (S : Finset ℕ) (m : ℕ → ℕ)
    (c : (Σ i : CyclotomicRootIndex S, Fin (cyclotomicRootMultiplicity m i)) → ℂ)
    (a : ℂ) (t : ℕ) (ht : t ∈ S) (hmt : 0 < m t) (z : ↥(primitiveRoots t ℂ)) :
    primitiveTopCoefficient S m (fun i => a * c i) t ht hmt z =
      a * primitiveTopCoefficient S m c t ht hmt z := rfl
theorem norm_ge_exp_of_scaled (q B : ℝ) (hq : 0 < q) (a : ℂ)
    (h : Real.exp (-B) ≤ ‖(q : ℂ) * a‖) :
    Real.exp (-(Real.log q + B)) ≤ ‖a‖ := by
  have heq : Real.exp (-(Real.log q + B)) = Real.exp (-B) / q := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hq]
    ring
  rw [heq]
  apply (div_le_iff₀ hq).mpr
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] at h
  nlinarith
theorem exists_large_scaled_rootOne_top_coefficient
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
    (hMass : weightMass N w ≤ N) (hN : 1 ≤ N)
    (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n)
    (f : ℕ → ℤ)
    (hminimal : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) =
      minimalAnnihilator (fun n => (f n : ℚ)))
    (c : (Σ i : CyclotomicRootIndex (Icc 1 N), Fin (cyclotomicRootMultiplicity m i)) → ℂ)
    (q : ℝ) (hq : 0 < q)
    (hrep : (fun n => (f n : ℂ)) = (q : ℂ) •
      (∑ ij, c ij • exponentialPower (cyclotomicRootValue ij.1) ij.2))
    (hmt : 0 < m 1) :
    ∃ z : ↥(primitiveRoots 1 ℂ),
      Real.exp (-(Real.log q + 2 * (weightMass N w : ℝ) * Real.log N)) ≤
        ‖primitiveTopCoefficient (Icc 1 N) m c 1 (mem_Icc.mpr ⟨le_refl 1, hN⟩) hmt z‖ := by
  have hrep' : (fun n => (f n : ℂ)) = ∑ ij, ((q : ℂ) * c ij) •
      exponentialPower (cyclotomicRootValue ij.1) ij.2 := by
    rw [hrep, scale_finite_expansion]
  obtain ⟨z, hz⟩ := exists_large_rootOne_top_coefficient hw hMass hN m hm f hminimal
    (fun ij => (q : ℂ) * c ij) hrep' hmt
  refine ⟨z, ?_⟩
  rw [primitiveTopCoefficient_scale] at hz
  exact norm_ge_exp_of_scaled q (2 * (weightMass N w : ℝ) * Real.log N) hq _ hz
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem flat_multiplicity_le_dimension {N : ℕ} {w : ℕ → ℕ}
    (hw : AntitoneOn w (Set.Iio N)) (hMass : weightMass N w ≤ N)
    (m : ℕ → ℕ) (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n) :
    ∀ n ∈ Icc 1 N, m n ≤ N := by
  intro n hn
  have hn1 := (mem_Icc.mp hn).1
  have hslots := rootSlots_mul_le_mass hw n
  have hbound := hm n hn
  nlinarith
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem shiftAction_translate_general {R : Type*} [CommRing R]
    (P : R[X]) (f : ℕ → R) (a n : ℕ) :
    shiftAction P (fun j => f (a + j)) n = shiftAction P f (a + n) := by
  simp only [shiftAction_sum, Nat.add_assoc]
theorem recurrence_zero_of_zero_tail {K : Type*} [Field K]
    (P : K[X]) (hP : P.coeff 0 ≠ 0) (f : ℕ → K)
    (hrec : shiftAction P f = 0) (a : ℕ) (htail : ∀ n, a ≤ n → f n = 0) : f = 0 := by
  have hall : ∀ d n : ℕ, a - n = d → f n = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro n hdn
      by_cases han : a ≤ n
      · exact htail n han
      have hrow := congrFun hrec n
      rw [shiftAction_sum, sum_range_succ'] at hrow
      have hrest : (∑ j ∈ range P.natDegree, P.coeff (j + 1) * f (n + (j + 1))) = 0 := by
        apply sum_eq_zero
        intro j _
        have hsmall : a - (n + (j + 1)) < d := by omega
        rw [ih _ hsmall _ rfl, mul_zero]
      have hzero : P.coeff 0 * f n = 0 := by
        simpa only [hrest, Nat.add_zero, zero_add, add_zero, Pi.zero_apply] using hrow
      exact (mul_eq_zero.mp hzero).resolve_left hP
  exact funext (fun n => hall (a - n) n rfl)
theorem sequenceAnnihilator_translate {K : Type*} [Field K]
    (P : K[X]) (hP : P.coeff 0 ≠ 0) (f : ℕ → K)
    (hrec : shiftAction P f = 0) (a : ℕ) :
    sequenceAnnihilator (fun n => f (a + n)) = sequenceAnnihilator f := by
  ext Q
  change shiftAction Q (fun n => f (a + n)) = 0 ↔ shiftAction Q f = 0
  constructor
  · intro hQ
    have hg : shiftAction P (shiftAction Q f) = 0 := by
      rw [← shiftAction_mul, mul_comm P Q, shiftAction_mul, hrec, shiftAction_zero_sequence]
    apply recurrence_zero_of_zero_tail P hP (shiftAction Q f) hg a
    intro n hn
    have h := congrFun hQ (n - a)
    rw [shiftAction_translate_general, Nat.add_sub_of_le hn] at h
    exact h
  · intro hQ
    funext n
    rw [shiftAction_translate_general]
    exact congrFun hQ (a + n)
theorem minimalAnnihilator_translate {K : Type*} [Field K]
    (P : K[X]) (hP : P.coeff 0 ≠ 0) (f : ℕ → K)
    (hrec : shiftAction P f = 0) (a : ℕ) :
    minimalAnnihilator (fun n => f (a + n)) = minimalAnnihilator f := by
  classical
  exact congrArg (fun I : Ideal K[X] => normalize (Submodule.IsPrincipal.generator I))
    (sequenceAnnihilator_translate P hP f hrec a)
theorem minimalAnnihilator_flat_translate {N : ℕ} (w : ℕ → ℕ) (f : ℕ → ℚ)
    (hf : shiftAction ((flatPolynomial N w).map (Int.castRingHom ℚ)) f = 0) (a : ℕ) :
    minimalAnnihilator (fun n => f (a + n)) = minimalAnnihilator f := by
  apply minimalAnnihilator_translate _ _ f hf a
  simp only [coeff_map, flatPolynomial_coeff_zero, map_one, ne_eq, one_ne_zero, not_false_eq_true]
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem multiplicity_log_bound_of_energy (m : ℕ) (hm : 0 < m)
    (L K B E : ℝ) (hL : 0 < L) (hK : 0 < K)
    (hscale : 2 * Real.log 4 ≤ Real.log L)
    (henergy : L * K * (Real.exp (-B) * L ^ (m - 1) / (4 : ℝ) ^ (m - 1)) ^ 2 ≤ E) :
    (m : ℝ) * Real.log L ≤ Real.log E + 2 * B - Real.log K := by
  let b := m - 1
  let A := Real.exp (-B) * L ^ b / (4 : ℝ) ^ b
  have hA : 0 < A := by dsimp [A]; positivity
  have hLA : 0 < L * K * A ^ 2 := mul_pos (mul_pos hL hK) (pow_pos hA _)
  have hlog := Real.log_le_log hLA henergy
  have hlogA : Real.log A = -B + (b : ℝ) * Real.log L - (b : ℝ) * Real.log 4 := by
    dsimp [A]
    rw [Real.log_div (ne_of_gt (mul_pos (Real.exp_pos _) (pow_pos hL _)))
      (pow_ne_zero _ (by norm_num : (4 : ℝ) ≠ 0)),
      Real.log_mul (ne_of_gt (Real.exp_pos _)) (pow_ne_zero _ (ne_of_gt hL)),
      Real.log_exp, Real.log_pow, Real.log_pow]
  change Real.log (L * K * A ^ 2) ≤ Real.log E at hlog
  rw [Real.log_mul (ne_of_gt (mul_pos hL hK)) (pow_ne_zero _ (ne_of_gt hA)),
    Real.log_mul (ne_of_gt hL) (ne_of_gt hK), Real.log_pow, hlogA] at hlog
  have hm' : (m : ℝ) = (b : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hm : m - 1 + 1 = m).symm
  have hnonneg : 0 ≤ (b : ℝ) * (Real.log L - 2 * Real.log 4) :=
    mul_nonneg (Nat.cast_nonneg b) (sub_nonneg.mpr hscale)
  norm_num only [Nat.cast_ofNat] at hlog
  rw [hm']
  nlinarith
theorem multiplicity_bound_of_energy (m : ℕ) (hm : 0 < m)
    (L K B E : ℝ) (hL : 16 ≤ L) (hK : 0 < K)
    (henergy : L * K * (Real.exp (-B) * L ^ (m - 1) / (4 : ℝ) ^ (m - 1)) ^ 2 ≤ E) :
    (m : ℝ) ≤ (Real.log E + 2 * B - Real.log K) / Real.log L := by
  have hLpos : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hscale : 2 * Real.log 4 ≤ Real.log L := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hL
    have heq : Real.log (16 : ℝ) = 2 * Real.log 4 := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rwa [heq] at h
  exact (le_div_iff₀ hlogL).mpr
    (multiplicity_log_bound_of_energy m hm L K B E hLpos hK hscale henergy)
end E345Port
end
section
namespace E345Port
open Finset Polynomial
def padExpansionCoefficient {K I : Type*} [Zero K] {m M : I → ℕ}
    (a : (Σ i, Fin (m i)) → K) (ij : (Σ i, Fin (M i))) : K :=
  padFin (fun j => a ⟨ij.1, j⟩) ij.2
theorem pad_exponential_expansion {K I : Type*} [Field K] [Fintype I]
    (z : I → K) (m M : I → ℕ) (hm : ∀ i, m i ≤ M i)
    (a : (Σ i, Fin (m i)) → K) :
    (∑ ij : (Σ i, Fin (M i)), padExpansionCoefficient a ij • exponentialPower (z ij.1) ij.2) =
      ∑ ij : (Σ i, Fin (m i)), a ij • exponentialPower (z ij.1) ij.2 := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  exact sum_padFin_smul (fun j => a ⟨i, j⟩) (hm i)
    (fun j => exponentialPower (z i) j)
def polynomialExpansionCoefficient {K I : Type*} [Field K] [DecidableEq I]
    (M : I → ℕ) (i₀ : I) (P : K[X]) (ij : (Σ i, Fin (M i))) : K :=
  if ij.1 = i₀ then P.coeff ij.2 else 0
theorem polynomial_exponential_expansion {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (z : I → K) (M : I → ℕ) (i₀ : I) (hz : z i₀ = 1) (P : K[X]) (hP : P.degree < M i₀) :
    (fun n : ℕ => P.eval (n : K)) =
      ∑ ij : (Σ i, Fin (M i)), polynomialExpansionCoefficient M i₀ P ij •
        exponentialPower (z ij.1) ij.2 := by
  rw [Fintype.sum_sigma, sum_eq_single i₀]
  · funext n
    have h := eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr hP) (n : K)
    change P.eval (n : K) = ∑ j : Fin (M i₀), P.coeff j * (n : K) ^ (j : ℕ) at h
    simpa only [polynomialExpansionCoefficient, ite_true, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, exponentialPower, exponentialSequence, hz, one_pow, one_mul] using h
  · intro i _ hi
    apply sum_eq_zero
    intro j _
    simp only [polynomialExpansionCoefficient, ite_eq_right hi, zero_smul]
  · intro h
    exact False.elim (h (mem_univ _))
theorem nonunit_expansion_sum_zero {K I : Type*} [Field K] [CharZero K]
    [Fintype I] [DecidableEq I]
    (z : I → K) (M : I → ℕ) (hinj : Function.Injective z) (hz : ∀ i, z i ≠ 0)
    (i₀ : I) (hroot : z i₀ = 1) (P : K[X]) (hP : P.degree < M i₀)
    (f g : ℕ → K) (hfP : f + g = fun n : ℕ => P.eval (n : K))
    (a b : (Σ i, Fin (M i)) → K)
    (ha : f = ∑ ij, a ij • exponentialPower (z ij.1) ij.2)
    (hb : g = ∑ ij, b ij • exponentialPower (z ij.1) ij.2) :
    ∀ i, i ≠ i₀ → ∀ j : Fin (M i), a ⟨i, j⟩ + b ⟨i, j⟩ = 0 := by
  have hpoly := polynomial_exponential_expansion z M i₀ hroot P hP
  have hzero : (∑ ij, (a ij + b ij - polynomialExpansionCoefficient M i₀ P ij) •
      exponentialPower (z ij.1) ij.2) = 0 := by
    simp_rw [sub_smul, add_smul, sum_sub_distrib, sum_add_distrib]
    rw [← ha, ← hb, ← hpoly, hfP, sub_self]
  have hli := exponentialPower_family_linearIndependent z M hinj hz
  intro i hi j
  have h := Fintype.linearIndependent_iff.mp hli _ hzero ⟨i, j⟩
  simpa only [polynomialExpansionCoefficient, ite_eq_right hi, sub_zero] using h
theorem multiplicity_le_of_padded_sum_zero {K : Type*} [Field K]
    {m n M : ℕ} (a : Fin m → K) (b : Fin n → K)
    (hm : m ≤ M)
    (ha : ∀ hp : 0 < m, a ⟨m - 1, by omega⟩ ≠ 0)
    (hsum : ∀ j : Fin M, padFin a j + padFin b j = 0) : m ≤ n := by
  by_contra hmn
  have hp : 0 < m := by omega
  let j : Fin M := ⟨m - 1, by omega⟩
  have h := hsum j
  have hjm : m - 1 < m := by omega
  have hjn : ¬m - 1 < n := by omega
  change (if h : m - 1 < m then a ⟨m - 1, h⟩ else 0) +
    (if h : m - 1 < n then b ⟨m - 1, h⟩ else 0) = 0 at h
  rw [dite_eq_left hjm, dite_eq_right hjn, add_zero] at h
  exact ha hp h
theorem multiplicities_eq_of_padded_sum_zero {K : Type*} [Field K]
    {m n M : ℕ} (a : Fin m → K) (b : Fin n → K)
    (hm : m ≤ M) (hn : n ≤ M)
    (ha : ∀ hp : 0 < m, a ⟨m - 1, by omega⟩ ≠ 0)
    (hb : ∀ hp : 0 < n, b ⟨n - 1, by omega⟩ ≠ 0)
    (hsum : ∀ j : Fin M, padFin a j + padFin b j = 0) : m = n := by
  apply Nat.le_antisymm (multiplicity_le_of_padded_sum_zero a b hm ha hsum)
  apply multiplicity_le_of_padded_sum_zero b a hn hb
  intro j
  rw [add_comm]
  exact hsum j
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem minimal_nonunit_component_comparison {K I : Type*} [Field K] [CharZero K]
    [Fintype I] [DecidableEq I]
    (z : I → K) (m n M : I → ℕ) (hm : ∀ i, m i ≤ M i) (hn : ∀ i, n i ≤ M i)
    (hinj : Function.Injective z) (hz : ∀ i, z i ≠ 0)
    (i₀ : I) (hroot : z i₀ = 1) (P : K[X]) (hP : P.degree < M i₀)
    (f g : ℕ → K) (hfP : f + g = fun j : ℕ => P.eval (j : K))
    (a : (Σ i, Fin (m i)) → K) (b : (Σ i, Fin (n i)) → K)
    (ha : f = ∑ ij, a ij • exponentialPower (z ij.1) ij.2)
    (hb : g = ∑ ij, b ij • exponentialPower (z ij.1) ij.2)
    (hminf : linearFactorProduct z m = minimalAnnihilator f)
    (hming : linearFactorProduct z n = minimalAnnihilator g) :
    (∀ i, i ≠ i₀ → m i = n i) ∧
      (∀ i, i ≠ i₀ → ∀ j : ℕ, ∀ hjm : j < m i, ∀ hjn : j < n i,
        a ⟨i, ⟨j, hjm⟩⟩ + b ⟨i, ⟨j, hjn⟩⟩ = 0) := by
  have ha' : f = ∑ ij : (Σ i, Fin (M i)), padExpansionCoefficient a ij •
      exponentialPower (z ij.1) ij.2 := by rw [pad_exponential_expansion z m M hm a]; exact ha
  have hb' : g = ∑ ij : (Σ i, Fin (M i)), padExpansionCoefficient b ij •
      exponentialPower (z ij.1) ij.2 := by rw [pad_exponential_expansion z n M hn b]; exact hb
  have hcompare := nonunit_expansion_sum_zero z M hinj hz i₀ hroot P hP f g hfP
    (padExpansionCoefficient a) (padExpansionCoefficient b) ha' hb'
  constructor
  · intro i hi
    apply multiplicities_eq_of_padded_sum_zero (fun j => a ⟨i, j⟩) (fun j => b ⟨i, j⟩)
      (hm i) (hn i)
    · intro hp
      exact minimal_split_expansion_top_ne_zero z m f hminf a ha i hp
    · intro hp
      exact minimal_split_expansion_top_ne_zero z n g hming b hb i hp
    · intro j
      exact hcompare i hi j
  · intro i hi j hjm hjn
    have hjM : j < M i := hjm.trans_le (hm i)
    have h := hcompare i hi ⟨j, hjM⟩
    simpa only [padExpansionCoefficient, padFin, dite_eq_left hjm, dite_eq_left hjn] using h
theorem rational_minimal_cyclotomic_complex
    (S : Finset ℕ) (m : ℕ → ℕ) (f : ℕ → ℚ)
    (hminimal : (cyclotomicProduct S m).map (Int.castRingHom ℚ) = minimalAnnihilator f) :
    (cyclotomicProduct S m).map (Int.castRingHom ℂ) =
      minimalAnnihilator (fun n => (f n : ℂ)) := by
  have hf : shiftAction ((cyclotomicProduct S m).map (Int.castRingHom ℚ)) f = 0 := by
    rw [hminimal]
    exact minimalAnnihilator_annihilates f
  have hb := minimalAnnihilator_map (L := ℂ) f ((cyclotomicProduct S m).map (Int.castRingHom ℚ))
    ((cyclotomicProduct_monic S m).map _) hf
  rw [← hminimal, Polynomial.map_map] at hb
  exact hb
noncomputable def unitCyclotomicIndex (S : Finset ℕ) (hS : 1 ∈ S) : CyclotomicRootIndex S :=
  ⟨⟨1, hS⟩, ⟨1, by simp [IsPrimitiveRoot.primitiveRoots_one]⟩⟩
theorem unitCyclotomicIndex_value (S : Finset ℕ) (hS : 1 ∈ S) :
    cyclotomicRootValue (unitCyclotomicIndex S hS) = 1 := rfl
theorem cyclotomic_index_ne_unit (S : Finset ℕ) (hS : 1 ∈ S)
    (i : CyclotomicRootIndex S) (hi : (i.1 : ℕ) ≠ 1) : i ≠ unitCyclotomicIndex S hS := by
  intro heq
  have h := congrArg (fun j : CyclotomicRootIndex S => (j.1 : ℕ)) heq
  exact hi h
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem rootSlots_one (N : ℕ) (w : ℕ → ℕ) : rootSlots N w 1 = weightMass N w := by
  simp only [rootSlots, one_dvd, ite_true, weightMass]
theorem rational_polynomial_perturbation_components
    (S : Finset ℕ) (hS : ∀ t ∈ S, 0 < t) (h1 : 1 ∈ S)
    (m n M : ℕ → ℕ) (hm : ∀ t ∈ S, m t ≤ M t) (hn : ∀ t ∈ S, n t ≤ M t)
    (f g : ℕ → ℚ)
    (hminf : (cyclotomicProduct S m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
    (hming : (cyclotomicProduct S n).map (Int.castRingHom ℚ) = minimalAnnihilator g)
    (a : (Σ i : CyclotomicRootIndex S, Fin (cyclotomicRootMultiplicity m i)) → ℂ)
    (b : (Σ i : CyclotomicRootIndex S, Fin (cyclotomicRootMultiplicity n i)) → ℂ)
    (ha : (fun k => (f k : ℂ)) = ∑ ij, a ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
    (hb : (fun k => (g k : ℂ)) = ∑ ij, b ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
    (P : ℂ[X]) (hP : P.degree < M 1)
    (hfg : (fun k => (f k : ℂ)) + (fun k => (g k : ℂ)) = fun k : ℕ => P.eval (k : ℂ)) :
    (∀ t ∈ S, t ≠ 1 → m t = n t) ∧
      (∀ i : CyclotomicRootIndex S, (i.1 : ℕ) ≠ 1 → ∀ j : ℕ,
        ∀ hjm : j < m i.1, ∀ hjn : j < n i.1,
          a ⟨i, ⟨j, hjm⟩⟩ + b ⟨i, ⟨j, hjn⟩⟩ = 0) := by
  classical
  have hcf : linearFactorProduct (@cyclotomicRootValue S) (cyclotomicRootMultiplicity m) =
      minimalAnnihilator (fun k => (f k : ℂ)) :=
    (cyclotomicProduct_split S m hS).trans (rational_minimal_cyclotomic_complex S m f hminf)
  have hcg : linearFactorProduct (@cyclotomicRootValue S) (cyclotomicRootMultiplicity n) =
      minimalAnnihilator (fun k => (g k : ℂ)) :=
    (cyclotomicProduct_split S n hS).trans (rational_minimal_cyclotomic_complex S n g hming)
  have hc := minimal_nonunit_component_comparison (@cyclotomicRootValue S)
    (cyclotomicRootMultiplicity m) (cyclotomicRootMultiplicity n) (cyclotomicRootMultiplicity M)
    (fun i => hm i.1 i.1.property) (fun i => hn i.1 i.1.property)
    (cyclotomicRootValue_injective S) (cyclotomicRootValue_ne_zero S hS)
    (unitCyclotomicIndex S h1) (unitCyclotomicIndex_value S h1) P hP
    (fun k => (f k : ℂ)) (fun k => (g k : ℂ)) hfg a b ha hb hcf hcg
  constructor
  · intro t ht ht1
    have hcard : (primitiveRoots t ℂ).card = t.totient :=
      (Complex.isPrimitiveRoot_exp t (Nat.ne_of_gt (hS t ht))).card_primitiveRoots
    have hpos : 0 < (primitiveRoots t ℂ).card := by rw [hcard]; exact Nat.totient_pos.mpr (hS t ht)
    obtain ⟨z, hz⟩ := card_pos.mp hpos
    let i : CyclotomicRootIndex S := ⟨⟨t, ht⟩, ⟨z, hz⟩⟩
    exact hc.1 i (cyclotomic_index_ne_unit S h1 i ht1)
  · intro i hi j hjm hjn
    exact hc.2 i (cyclotomic_index_ne_unit S h1 i hi) j hjm hjn
theorem complex_polynomial_sum_of_rational (f : ℕ → ℚ) (g : ℕ → ℤ) (P : ℚ[X])
    (hfg : ∀ n : ℕ, f n + (g n : ℚ) = P.eval (n : ℚ)) :
    (fun n => (f n : ℂ)) + (fun n => (g n : ℂ)) =
      fun n : ℕ => (P.map (algebraMap ℚ ℂ)).eval (n : ℂ) := by
  funext n
  have h := congrArg (algebraMap ℚ ℂ) (hfg n)
  have heval : (P.map (algebraMap ℚ ℂ)).eval (n : ℂ) = (algebraMap ℚ ℂ) (P.eval (n : ℚ)) := by
    rw [eval_map, ← map_natCast (algebraMap ℚ ℂ) n, eval₂_at_apply]
  change (f n : ℂ) + (g n : ℂ) = _
  rw [heval]
  simpa only [map_add, map_intCast, eq_ratCast] using h
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem top_norm_eq_of_component_sum (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hmn : m = n) (a : Fin m → ℂ) (b : Fin n → ℂ)
    (hsum : ∀ j : ℕ, ∀ hjm : j < m, ∀ hjn : j < n, a ⟨j, hjm⟩ + b ⟨j, hjn⟩ = 0) :
    ‖a ⟨m - 1, by omega⟩‖ = ‖b ⟨n - 1, by omega⟩‖ := by
  subst n
  have h := hsum (m - 1) (by omega) (by omega)
  rw [eq_neg_of_add_eq_zero_left h, norm_neg]
theorem rational_error_primePower_coefficient_height
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
    (hMass : weightMass N w ≤ N) (f : ℕ → ℚ) (g : ℕ → ℤ) (P : ℚ[X])
    (hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ))
    (hdeg : P.degree < weightMass N w)
    (m n : ℕ → ℕ)
    (hm : ∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t)
    (hn : ∀ t ∈ Icc 1 N, n t ≤ rootSlots N w t)
    (hminf : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
    (hming : (cyclotomicProduct (Icc 1 N) n).map (Int.castRingHom ℚ) =
      minimalAnnihilator (fun j => (g j : ℚ)))
    (a : (Σ i : CyclotomicRootIndex (Icc 1 N), Fin (cyclotomicRootMultiplicity m i)) → ℂ)
    (ha : (fun j => (f j : ℂ)) = ∑ ij, a ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
    (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) (hmt : 0 < m (p ^ (k + 1))) :
    ∃ z : ↥(primitiveRoots (p ^ (k + 1)) ℂ),
      Real.exp (-(4 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N)) ≤
        ‖primitiveTopCoefficient (Icc 1 N) m a (p ^ (k + 1)) ht hmt z‖ := by
  classical
  let S := Icc 1 N
  have hS : ∀ t ∈ S, 0 < t := fun t ht => (mem_Icc.mp ht).1
  have htpos : 0 < p ^ (k + 1) := pow_pos hp.pos _
  have ht1 : p ^ (k + 1) ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt (by omega : k + 1 ≠ 0))
  have hN : 0 < N := htpos.trans_le (mem_Icc.mp ht).2
  have h1 : 1 ∈ S := mem_Icc.mpr ⟨le_refl 1, hN⟩
  have hcg := integer_minimal_cyclotomic_complex S n g hming
  have hrecg : shiftAction ((cyclotomicProduct S n).map (Int.castRingHom ℂ))
      (fun j => (g j : ℂ)) = 0 := by rw [hcg]; exact minimalAnnihilator_annihilates _
  obtain ⟨b, hb⟩ := cyclotomic_recurrence_expansion S n hS (fun j => (g j : ℂ)) hrecg
  have hb' : (fun j => ((g j : ℚ) : ℂ)) =
      ∑ ij, b ij • exponentialPower (cyclotomicRootValue ij.1) ij.2 := by
    simpa only [Rat.cast_intCast] using hb
  have hP : (P.map (algebraMap ℚ ℂ)).degree < rootSlots N w 1 := by
    rw [rootSlots_one]
    exact degree_map_le.trans_lt hdeg
  have hphaseC : (fun j => (f j : ℂ)) + (fun j => ((g j : ℚ) : ℂ)) =
      fun j : ℕ => (P.map (algebraMap ℚ ℂ)).eval (j : ℂ) := by
    simpa only [Rat.cast_intCast] using complex_polynomial_sum_of_rational f g P hphase
  have hcompare := rational_polynomial_perturbation_components S hS h1 m n (rootSlots N w)
    hm hn f (fun j => (g j : ℚ)) hminf hming a b ha hb' (P.map (algebraMap ℚ ℂ)) hP hphaseC
  have hmn : m (p ^ (k + 1)) = n (p ^ (k + 1)) := hcompare.1 _ ht ht1
  have hnt : 0 < n (p ^ (k + 1)) := by omega
  obtain ⟨z, hz⟩ := exists_large_primePower_top_coefficient hw hMass n hn g hming b hb p k hp ht hnt
  let i : CyclotomicRootIndex S := ⟨⟨p ^ (k + 1), ht⟩, z⟩
  have hnorm := top_norm_eq_of_component_sum _ _ hmt hnt hmn
    (fun j => a ⟨i, j⟩) (fun j => b ⟨i, j⟩)
    (fun j hjm hjn => hcompare.2 i ht1 j hjm hjn)
  change ‖primitiveTopCoefficient S m a (p ^ (k + 1)) ht hmt z‖ =
    ‖primitiveTopCoefficient S n b (p ^ (k + 1)) ht hnt z‖ at hnorm
  exact ⟨z, hz.trans_eq hnorm.symm⟩
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem rational_error_primePower_energy_lower
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
    (hMass : weightMass N w ≤ N) (f : ℕ → ℚ) (g : ℕ → ℤ) (P : ℚ[X])
    (hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ))
    (hdeg : P.degree < weightMass N w)
    (m n : ℕ → ℕ)
    (hm : ∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t)
    (hn : ∀ t ∈ Icc 1 N, n t ≤ rootSlots N w t)
    (hminf : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
    (hming : (cyclotomicProduct (Icc 1 N) n).map (Int.castRingHom ℚ) =
      minimalAnnihilator (fun j => (g j : ℚ)))
    (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) (hmt : 0 < m (p ^ (k + 1)))
    (L : ℕ) (hL : 0 < L)
    (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L) :
    (L : ℝ) * (Real.pi / (64 * (N : ℝ))) *
        (Real.exp (-(4 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N)) *
          (L : ℝ) ^ (m (p ^ (k + 1)) - 1) / (4 : ℝ) ^ (m (p ^ (k + 1)) - 1)) ^ 2 ≤
      ∑ j ∈ range L, ‖(f j : ℂ)‖ ^ 2 := by
  have hS : ∀ t ∈ Icc 1 N, 0 < t := fun t ht => (mem_Icc.mp ht).1
  have hcf := rational_minimal_cyclotomic_complex (Icc 1 N) m f hminf
  have hrecf : shiftAction ((cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℂ))
      (fun j => (f j : ℂ)) = 0 := by rw [hcf]; exact minimalAnnihilator_annihilates _
  obtain ⟨a, ha⟩ := cyclotomic_recurrence_expansion (Icc 1 N) m hS (fun j => (f j : ℂ)) hrecf
  obtain ⟨z, hz⟩ := rational_error_primePower_coefficient_height hw hMass f g P hphase hdeg
    m n hm hn hminf hming a ha p k hp ht hmt
  let i : CyclotomicRootIndex (Icc 1 N) := ⟨⟨p ^ (k + 1), ht⟩, z⟩
  have hN : 0 < N := (pow_pos hp.pos (k + 1)).trans_le (mem_Icc.mp ht).2
  have he := ordinary_cyclotomic_expansion_energy_lower N N L hN hN hL hlarge m
    (flat_multiplicity_le_dimension hw hMass m hm) (fun j => (f j : ℂ)) a ha i hmt
  change (L : ℝ) * (Real.pi / (64 * (N : ℝ))) *
      (‖primitiveTopCoefficient (Icc 1 N) m a (p ^ (k + 1)) ht hmt z‖ *
        (L : ℝ) ^ (m (p ^ (k + 1)) - 1) / (4 : ℝ) ^ (m (p ^ (k + 1)) - 1)) ^ 2 ≤ _ at he
  refine le_trans ?_ he
  gcongr
theorem rational_error_primePower_multiplicity_bound
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
    (hMass : weightMass N w ≤ N) (f : ℕ → ℚ) (g : ℕ → ℤ) (P : ℚ[X])
    (hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ))
    (hdeg : P.degree < weightMass N w)
    (m n : ℕ → ℕ)
    (hm : ∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t)
    (hn : ∀ t ∈ Icc 1 N, n t ≤ rootSlots N w t)
    (hminf : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
    (hming : (cyclotomicProduct (Icc 1 N) n).map (Int.castRingHom ℚ) =
      minimalAnnihilator (fun j => (g j : ℚ)))
    (p k : ℕ) (hp : p.Prime) (ht : p ^ (k + 1) ∈ Icc 1 N) (hmt : 0 < m (p ^ (k + 1)))
    (L : ℕ) (hL : (16 : ℝ) ≤ L)
    (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L)
    (E : ℝ) (hE : (∑ j ∈ range L, ‖(f j : ℂ)‖ ^ 2) ≤ E) :
    (m (p ^ (k + 1)) : ℝ) ≤
      (Real.log E + 8 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N -
        Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L := by
  have hLn : 0 < L := by exact_mod_cast (show (0 : ℝ) < L by linarith)
  have hN : 0 < N := (pow_pos hp.pos (k + 1)).trans_le (mem_Icc.mp ht).2
  have henergy := (rational_error_primePower_energy_lower hw hMass f g P hphase hdeg
    m n hm hn hminf hming p k hp ht hmt L hLn hlarge).trans hE
  have h := multiplicity_bound_of_energy (m (p ^ (k + 1))) hmt (L : ℝ)
    (Real.pi / (64 * (N : ℝ))) (4 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N)
    E hL (by positivity) henergy
  convert! h using 1
  ring
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem integer_multiple_minimal_cyclotomic
    (S : Finset ℕ) (m : ℕ → ℕ) (f : ℕ → ℚ) (g : ℕ → ℤ) (q : ℕ) (hq : 0 < q)
    (hscale : ∀ j, (g j : ℚ) = (q : ℚ) * f j)
    (hminimal : (cyclotomicProduct S m).map (Int.castRingHom ℚ) = minimalAnnihilator f) :
    (cyclotomicProduct S m).map (Int.castRingHom ℚ) =
      minimalAnnihilator (fun j => (g j : ℚ)) := by
  have hseq : (fun j => (g j : ℚ)) = (q : ℚ) • f := funext hscale
  rw [hseq, minimalAnnihilator_smul f (q : ℚ) (by exact_mod_cast Nat.ne_of_gt hq)]
  exact hminimal
theorem complex_integer_multiple (f : ℕ → ℚ) (g : ℕ → ℤ) (q : ℕ)
    (hscale : ∀ j, (g j : ℚ) = (q : ℚ) * f j) :
    (fun j => (g j : ℂ)) = (q : ℂ) • (fun j => (f j : ℂ)) := by
  funext j
  have h := congrArg (algebraMap ℚ ℂ) (hscale j)
  simpa only [map_mul, map_intCast, map_natCast, eq_ratCast, Pi.smul_apply, smul_eq_mul] using h
theorem rational_error_rootOne_coefficient_height
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
    (hMass : weightMass N w ≤ N) (hN : 1 ≤ N) (f : ℕ → ℚ) (g : ℕ → ℤ)
    (q : ℕ) (hq : 0 < q) (hscale : ∀ j, (g j : ℚ) = (q : ℚ) * f j)
    (m : ℕ → ℕ) (hm : ∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t)
    (hminf : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
    (a : (Σ i : CyclotomicRootIndex (Icc 1 N), Fin (cyclotomicRootMultiplicity m i)) → ℂ)
    (ha : (fun j => (f j : ℂ)) = ∑ ij, a ij • exponentialPower (cyclotomicRootValue ij.1) ij.2)
    (hmt : 0 < m 1) :
    ∃ z : ↥(primitiveRoots 1 ℂ),
      Real.exp (-(Real.log q + 2 * (weightMass N w : ℝ) * Real.log N)) ≤
        ‖primitiveTopCoefficient (Icc 1 N) m a 1 (mem_Icc.mpr ⟨le_refl 1, hN⟩) hmt z‖ := by
  have hming := integer_multiple_minimal_cyclotomic (Icc 1 N) m f g q hq hscale hminf
  have hqC : ((q : ℝ) : ℂ) = (q : ℂ) := by norm_cast
  have hg : (fun j => (g j : ℂ)) = ((q : ℝ) : ℂ) •
      (∑ ij, a ij • exponentialPower (cyclotomicRootValue ij.1) ij.2) := by
    rw [hqC, ← ha]
    exact complex_integer_multiple f g q hscale
  exact exists_large_scaled_rootOne_top_coefficient hw hMass hN m hm g hming a
    (q : ℝ) (by exact_mod_cast hq) hg hmt
theorem rational_error_rootOne_energy_lower
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
    (hMass : weightMass N w ≤ N) (hN : 1 ≤ N) (f : ℕ → ℚ) (g : ℕ → ℤ)
    (q : ℕ) (hq : 0 < q) (hscale : ∀ j, (g j : ℚ) = (q : ℚ) * f j)
    (m : ℕ → ℕ) (hm : ∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t)
    (hminf : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
    (hmt : 0 < m 1) (L : ℕ) (hL : 0 < L)
    (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L) :
    (L : ℝ) * (Real.pi / (64 * (N : ℝ))) *
        (Real.exp (-(Real.log q + 2 * (weightMass N w : ℝ) * Real.log N)) *
          (L : ℝ) ^ (m 1 - 1) / (4 : ℝ) ^ (m 1 - 1)) ^ 2 ≤
      ∑ j ∈ range L, ‖(f j : ℂ)‖ ^ 2 := by
  have hS : ∀ t ∈ Icc 1 N, 0 < t := fun t ht => (mem_Icc.mp ht).1
  have hcf := rational_minimal_cyclotomic_complex (Icc 1 N) m f hminf
  have hrecf : shiftAction ((cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℂ))
      (fun j => (f j : ℂ)) = 0 := by rw [hcf]; exact minimalAnnihilator_annihilates _
  obtain ⟨a, ha⟩ := cyclotomic_recurrence_expansion (Icc 1 N) m hS (fun j => (f j : ℂ)) hrecf
  obtain ⟨z, hz⟩ := rational_error_rootOne_coefficient_height hw hMass hN f g q hq hscale m hm hminf a ha hmt
  let ht : 1 ∈ Icc 1 N := mem_Icc.mpr ⟨le_refl 1, hN⟩
  let i : CyclotomicRootIndex (Icc 1 N) := ⟨⟨1, ht⟩, z⟩
  have he := ordinary_cyclotomic_expansion_energy_lower N N L hN hN hL hlarge m
    (flat_multiplicity_le_dimension hw hMass m hm) (fun j => (f j : ℂ)) a ha i hmt
  change (L : ℝ) * (Real.pi / (64 * (N : ℝ))) *
      (‖primitiveTopCoefficient (Icc 1 N) m a 1 ht hmt z‖ *
        (L : ℝ) ^ (m 1 - 1) / (4 : ℝ) ^ (m 1 - 1)) ^ 2 ≤ _ at he
  refine le_trans ?_ he
  gcongr
theorem rational_error_rootOne_multiplicity_bound
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
    (hMass : weightMass N w ≤ N) (hN : 1 ≤ N) (f : ℕ → ℚ) (g : ℕ → ℤ)
    (q : ℕ) (hq : 0 < q) (hscale : ∀ j, (g j : ℚ) = (q : ℚ) * f j)
    (m : ℕ → ℕ) (hm : ∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t)
    (hminf : (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
    (hmt : 0 < m 1) (L : ℕ) (hL : (16 : ℝ) ≤ L)
    (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L)
    (E : ℝ) (hE : (∑ j ∈ range L, ‖(f j : ℂ)‖ ^ 2) ≤ E) :
    (m 1 : ℝ) ≤ (Real.log E + 2 * Real.log q + 4 * (weightMass N w : ℝ) * Real.log N -
      Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L := by
  have hLn : 0 < L := by exact_mod_cast (show (0 : ℝ) < L by linarith)
  have henergy := (rational_error_rootOne_energy_lower hw hMass hN f g q hq hscale m hm hminf hmt
    L hLn hlarge).trans hE
  have h := multiplicity_bound_of_energy (m 1) hmt (L : ℝ)
    (Real.pi / (64 * (N : ℝ))) (Real.log q + 2 * (weightMass N w : ℝ) * Real.log N)
    E hL (by positivity) henergy
  convert! h using 1
  ring
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem rational_cast_flat_recurrence (N : ℕ) (w : ℕ → ℕ) (g : ℕ → ℤ)
    (hg : shiftAction (flatPolynomial N w) g = 0) :
    shiftAction ((flatPolynomial N w).map (Int.castRingHom ℚ)) (fun j => (g j : ℚ)) = 0 := by
  funext j
  change shiftAction ((flatPolynomial N w).map (Int.castRingHom ℚ))
    (fun k => (Int.castRingHom ℚ) (g k)) j = 0
  rw [shiftAction_map, congrFun hg j]
  rfl
theorem flat_error_annihilation (N : ℕ) (w : ℕ → ℕ) (f : ℕ → ℚ) (g : ℕ → ℤ) (P : ℚ[X])
    (hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ))
    (hdeg : P.natDegree < weightMass N w)
    (hg : shiftAction (flatPolynomial N w) g = 0) :
    shiftAction ((flatPolynomial N w).map (Int.castRingHom ℚ)) f = 0 := by
  have hfg : f = (fun j : ℕ => P.eval (j : ℚ)) - (fun j => (g j : ℚ)) := by
    funext j
    exact eq_sub_of_add_eq (hphase j)
  rw [hfg, map_sub, flatPolynomial_annihilates N w P hdeg,
    rational_cast_flat_recurrence N w g hg, sub_self]
theorem exists_flat_error_minimal_pair (N : ℕ) (w : ℕ → ℕ)
    (f : ℕ → ℚ) (g : ℕ → ℤ) (P : ℚ[X])
    (hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ))
    (hdeg : P.natDegree < weightMass N w)
    (hg : shiftAction (flatPolynomial N w) g = 0) :
    ∃ m n : ℕ → ℕ,
      (∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t) ∧
      (∀ t ∈ Icc 1 N, n t ≤ rootSlots N w t) ∧
      (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) = minimalAnnihilator f ∧
      (cyclotomicProduct (Icc 1 N) n).map (Int.castRingHom ℚ) =
        minimalAnnihilator (fun j => (g j : ℚ)) := by
  obtain ⟨m, hm, hmf⟩ := exists_minimal_flat_cyclotomic_annihilator N w f
    (flat_error_annihilation N w f g P hphase hdeg hg)
  obtain ⟨n, hn, hng⟩ := exists_minimal_flat_cyclotomic_annihilator N w (fun j => (g j : ℚ))
    (rational_cast_flat_recurrence N w g hg)
  exact ⟨m, n, hm, hn, hmf, hng⟩
theorem exists_flat_error_multiplicity_bounds
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N)) (hMass : weightMass N w ≤ N)
    (f : ℕ → ℚ) (g z : ℕ → ℤ) (P : ℚ[X])
    (hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ))
    (hdeg : P.natDegree < weightMass N w)
    (hg : shiftAction (flatPolynomial N w) g = 0)
    (q : ℕ) (hq : 0 < q) (hqf : ∀ j, (z j : ℚ) = (q : ℚ) * f j)
    (L : ℕ) (hL : (16 : ℝ) ≤ L)
    (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L)
    (E : ℝ) (hE : (∑ j ∈ range L, ‖(f j : ℂ)‖ ^ 2) ≤ E) :
    ∃ m : ℕ → ℕ,
      (∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t) ∧
      (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) = minimalAnnihilator f ∧
      (∀ p k : ℕ, p.Prime → p ^ (k + 1) ∈ Icc 1 N → 0 < m (p ^ (k + 1)) →
        (m (p ^ (k + 1)) : ℝ) ≤
          (Real.log E + 8 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N -
            Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L) ∧
      (0 < m 1 → (m 1 : ℝ) ≤
        (Real.log E + 2 * Real.log q + 4 * (weightMass N w : ℝ) * Real.log N -
          Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L) := by
  obtain ⟨m, n, hm, hn, hmf, hng⟩ := exists_flat_error_minimal_pair N w f g P hphase hdeg hg
  have hP : P.degree < weightMass N w := degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hdeg)
  have hN : 1 ≤ N := (Nat.succ_le_of_lt (Nat.zero_le P.natDegree |>.trans_lt hdeg)).trans hMass
  refine ⟨m, hm, hmf, ?_, ?_⟩
  · intro p k hp ht hmt
    exact rational_error_primePower_multiplicity_bound hw hMass f g P hphase hP
      m n hm hn hmf hng p k hp ht hmt L hL hlarge E hE
  · intro hmt
    exact rational_error_rootOne_multiplicity_bound hw hMass hN f z q hq hqf m hm hmf hmt
      L hL hlarge E hE
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem translated_phase_identity (f : ℕ → ℚ) (g : ℕ → ℤ) (P : ℚ[X])
    (hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ)) (a j : ℕ) :
    f (a + j) + (g (a + j) : ℚ) = (P.comp (X + C (a : ℚ))).eval (j : ℚ) := by
  simpa only [eval_comp, eval_add, eval_X, eval_C, Nat.cast_add, add_comm] using hphase (a + j)
theorem translated_flat_recurrence (N : ℕ) (w : ℕ → ℕ) (g : ℕ → ℤ)
    (hg : shiftAction (flatPolynomial N w) g = 0) (a : ℕ) :
    shiftAction (flatPolynomial N w) (fun j => g (a + j)) = 0 := by
  funext j
  rw [shiftAction_translate_general]
  exact congrFun hg (a + j)
theorem exists_integer_error_multiple (f : ℕ → ℚ) (g : ℕ → ℤ) (P : ℚ[X])
    (hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ)) (q : ℕ)
    (hInt : integerValuedPolynomial (C (q : ℚ) * P)) :
    ∃ z : ℕ → ℤ, ∀ j, (z j : ℚ) = (q : ℚ) * f j := by
  have hint (j : ℕ) : ∃ z : ℤ, (q : ℚ) * P.eval (j : ℚ) = (z : ℚ) := by
    simpa only [eval_mul, eval_C, Int.cast_natCast] using hInt (j : ℤ)
  choose A hA using hint
  refine ⟨fun j => A j - (q : ℤ) * g j, ?_⟩
  intro j
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  rw [← hA j, ← hphase j]
  ring
theorem exists_flat_error_window_multiplicity_bounds
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N)) (hMass : weightMass N w ≤ N)
    (f : ℕ → ℚ) (g z : ℕ → ℤ) (P : ℚ[X])
    (hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ))
    (hdeg : P.natDegree < weightMass N w)
    (hg : shiftAction (flatPolynomial N w) g = 0)
    (q : ℕ) (hq : 0 < q) (hqf : ∀ j, (z j : ℚ) = (q : ℚ) * f j)
    (a L : ℕ) (hL : (16 : ℝ) ≤ L)
    (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L)
    (E : ℝ) (hE : (∑ j ∈ range L, ‖(f (a + j) : ℂ)‖ ^ 2) ≤ E) :
    ∃ m : ℕ → ℕ,
      (∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t) ∧
      (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) = minimalAnnihilator f ∧
      (∀ p k : ℕ, p.Prime → p ^ (k + 1) ∈ Icc 1 N → 0 < m (p ^ (k + 1)) →
        (m (p ^ (k + 1)) : ℝ) ≤
          (Real.log E + 8 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N -
            Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L) ∧
      (0 < m 1 → (m 1 : ℝ) ≤
        (Real.log E + 2 * Real.log q + 4 * (weightMass N w : ℝ) * Real.log N -
          Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L) := by
  have hdeg' : (P.comp (X + C (a : ℚ))).natDegree < weightMass N w := by
    simpa only [natDegree_comp, natDegree_X_add_C, mul_one] using hdeg
  obtain ⟨m, hm, hmin, hp, hroot⟩ := exists_flat_error_multiplicity_bounds hw hMass
    (fun j => f (a + j)) (fun j => g (a + j)) (fun j => z (a + j))
    (P.comp (X + C (a : ℚ))) (translated_phase_identity f g P hphase a) hdeg'
    (translated_flat_recurrence N w g hg a) q hq (fun j => hqf (a + j)) L hL hlarge E hE
  refine ⟨m, hm, ?_, hp, hroot⟩
  exact hmin.trans (minimalAnnihilator_flat_translate w f (flat_error_annihilation N w f g P hphase hdeg hg) a)
theorem exists_rational_phase_height_bounds
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N)) (hMass : weightMass N w ≤ N)
    (g : ℕ → ℤ) (P : ℚ[X]) (hdeg : P.natDegree < weightMass N w)
    (hg : shiftAction (flatPolynomial N w) g = 0)
    (q : ℕ) (hq : 0 < q) (hInt : integerValuedPolynomial (C (q : ℚ) * P))
    (a L : ℕ) (hL : (16 : ℝ) ≤ L)
    (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L)
    (E : ℝ) (hE : (∑ j ∈ range L, ‖((P.eval ((a + j : ℕ) : ℚ) - (g (a + j) : ℚ) : ℚ) : ℂ)‖ ^ 2) ≤ E) :
    ∃ m : ℕ → ℕ,
      (∀ t ∈ Icc 1 N, m t ≤ rootSlots N w t) ∧
      (cyclotomicProduct (Icc 1 N) m).map (Int.castRingHom ℚ) =
        minimalAnnihilator (fun j : ℕ => P.eval (j : ℚ) - (g j : ℚ)) ∧
      (∀ p k : ℕ, p.Prime → p ^ (k + 1) ∈ Icc 1 N → 0 < m (p ^ (k + 1)) →
        (m (p ^ (k + 1)) : ℝ) ≤
          (Real.log E + 8 * ((weightMass N w : ℝ) / (p ^ (k + 1) : ℕ)) * Real.log N -
            Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L) ∧
      (0 < m 1 → (m 1 : ℝ) ≤
        (Real.log E + 2 * Real.log q + 4 * (weightMass N w : ℝ) * Real.log N -
          Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L) := by
  let f : ℕ → ℚ := fun j => P.eval (j : ℚ) - (g j : ℚ)
  have hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ) := by intro j; simp only [f, sub_add_cancel]
  obtain ⟨z, hz⟩ := exists_integer_error_multiple f g P hphase q hInt
  exact exists_flat_error_window_multiplicity_bounds hw hMass f g z P hphase hdeg hg q hq hz
    a L hL hlarge E hE
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem integer_annihilator_of_rational_map (P : ℤ[X]) (f : ℕ → ℤ)
    (hf : shiftAction (P.map (Int.castRingHom ℚ)) (fun n => (f n : ℚ)) = 0) :
    shiftAction P f = 0 := by
  funext n
  have h := congrFun hf n
  change shiftAction (P.map (Int.castRingHom ℚ)) (fun n => (Int.castRingHom ℚ) (f n)) n = 0 at h
  rw [shiftAction_map] at h
  change ((shiftAction P f n : ℤ) : ℚ) = 0 at h
  change shiftAction P f n = 0
  exact_mod_cast h
theorem minimal_integer_cyclotomic_annihilates (S : Finset ℕ) (m : ℕ → ℕ) (f : ℕ → ℤ)
    (hminimal : (cyclotomicProduct S m).map (Int.castRingHom ℚ) =
      minimalAnnihilator (fun n => (f n : ℚ))) :
    shiftAction (cyclotomicProduct S m) f = 0 := by
  apply integer_annihilator_of_rational_map
  rw [hminimal]
  exact minimalAnnihilator_annihilates _
theorem annihilator_transfer_to_power (P : ℤ[X]) (f : ℕ → ℤ)
    (hf : shiftAction P f = 0) (q u k : ℕ) (hu : u.Coprime q)
    (hcong : ∀ n, (q : ℤ) ∣ f n - (u : ℤ) * (n : ℤ) ^ k) :
    ∀ n, (q : ℤ) ∣ shiftAction P (fun j : ℕ => (j : ℤ) ^ k) n := by
  let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
  have hmap : shiftAction (P.map φ) (fun n => φ (f n)) = 0 := by
    funext n
    simp only [shiftAction_map, congrFun hf n, Pi.zero_apply, map_zero]
  have hseq : (fun n => φ (f n)) = (u : ZMod q) • (fun n : ℕ => φ ((n : ℤ) ^ k)) := by
    funext n
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (hcong n)
    change φ (f n - (u : ℤ) * (n : ℤ) ^ k) = 0 at h
    rw [map_sub, map_mul] at h
    simpa only [Pi.smul_apply, smul_eq_mul, φ, Int.coe_castRingHom, Int.cast_natCast] using sub_eq_zero.mp h
  rw [hseq, map_smul] at hmap
  have hunit : IsUnit (u : ZMod q) := (ZMod.isUnit_iff_coprime u q).mpr hu
  have hpower := hunit.smul_eq_zero.mp hmap
  intro n
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
  have h := congrFun hpower n
  rw [shiftAction_map] at h
  exact h
theorem integer_error_power_congruence (f : ℕ → ℚ) (g z : ℕ → ℤ) (P : ℚ[X])
    (q u k : ℕ)
    (hphase : ∀ n : ℕ, f n + (g n : ℚ) = P.eval (n : ℚ))
    (hscale : ∀ n, (z n : ℚ) = (q : ℚ) * f n)
    (hPmod : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
      (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k) :
    ∀ n, (q : ℤ) ∣ z n - (u : ℤ) * (n : ℤ) ^ k := by
  intro n
  obtain ⟨A, hA, hmod⟩ := hPmod n
  have heqQ : (A : ℚ) = (z n : ℚ) + (q : ℚ) * (g n : ℚ) := by
    rw [← hA, ← hphase n, hscale n]
    ring
  have heq : A = z n + (q : ℤ) * g n := by exact_mod_cast heqQ
  have h := dvd_sub hmod (dvd_mul_right (q : ℤ) (g n))
  rw [heq] at h
  convert! h using 1
  ring
theorem rational_error_annihilator_mod_power (S : Finset ℕ) (m : ℕ → ℕ)
    (f : ℕ → ℚ) (g z : ℕ → ℤ) (P : ℚ[X]) (q u k : ℕ) (hq : 0 < q) (hu : u.Coprime q)
    (hminimal : (cyclotomicProduct S m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
    (hphase : ∀ n : ℕ, f n + (g n : ℚ) = P.eval (n : ℚ))
    (hscale : ∀ n, (z n : ℚ) = (q : ℚ) * f n)
    (hPmod : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
      (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k) :
    ∀ n, (q : ℤ) ∣ shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n := by
  have hminz := integer_multiple_minimal_cyclotomic S m f z q hq hscale hminimal
  exact annihilator_transfer_to_power (cyclotomicProduct S m) z
    (minimal_integer_cyclotomic_annihilates S m z hminz) q u k hu
    (integer_error_power_congruence f g z P q u k hphase hscale hPmod)
end E345Port
end
section
namespace E345Port
open Finset
def valuationWindow (p k m : ℕ) : ℕ :=
  ∑ j ∈ range m, (k - j).factorization p
theorem valuationWindow_eq (p k m : ℕ) (hm : m ≤ k) :
    valuationWindow p k m = m.factorial.factorization p + (k.choose m).factorization p := by
  have hprod := Nat.factorization_prod_apply (p := p)
    (S := range m) (g := fun j => k - j) (fun j hj => by
      have hjm := mem_range.mp hj
      omega)
  rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose] at hprod
  rw [Nat.factorization_mul (Nat.factorial_ne_zero m) (Nat.choose_ne_zero hm), Finsupp.add_apply] at hprod
  exact hprod.symm
theorem factorial_valuation_scaled_le (p m : ℕ) (hp : p.Prime) :
    (p - 1) * m.factorial.factorization p ≤ m := by
  let : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _
theorem valuationWindow_scaled_le (p k m : ℕ) (hp : p.Prime) (hm : m ≤ k) :
    (p - 1) * valuationWindow p k m ≤ m + (p - 1) * Nat.log p k := by
  rw [valuationWindow_eq p k m hm, Nat.mul_add]
  exact Nat.add_le_add (factorial_valuation_scaled_le p m hp)
    (Nat.mul_le_mul_left _ Nat.factorization_choose_le_log)
def multipleWindow (d k m : ℕ) : Finset ℕ :=
  (range m).filter fun j => d ∣ k - j
theorem multipleWindow_card_le (d k m : ℕ) (hm : m ≤ k) :
    (multipleWindow d k m).card ≤ m / d + 1 := by
  classical
  have hmod (j : ℕ) (hj : j ∈ multipleWindow d k m) : j % d = k % d := by
    have hjm := mem_range.mp (mem_filter.mp hj).1
    exact (Nat.modEq_iff_dvd' (by omega : j ≤ k)).mpr (mem_filter.mp hj).2
  have hinj : Set.InjOn (fun j : ℕ => j / d) (↑(multipleWindow d k m) : Set ℕ) := by
    intro i hi j hj hdiv
    have hiMod := hmod i hi
    have hjMod := hmod j hj
    have hiSplit := Nat.div_add_mod i d
    have hjSplit := Nat.div_add_mod j d
    dsimp only at hdiv
    rw [hdiv, hiMod] at hiSplit
    rw [hjMod] at hjSplit
    omega
  have hsub : (multipleWindow d k m).image (fun j => j / d) ⊆ range (m / d + 1) := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    have hjm := mem_range.mp (mem_filter.mp hj).1
    have hdiv : j / d ≤ m / d := Nat.div_le_div_right (show j ≤ m by omega)
    exact mem_range.mpr (by omega)
  calc
    (multipleWindow d k m).card =
        ((multipleWindow d k m).image (fun j => j / d)).card :=
      (card_image_of_injOn hinj).symm
    _ ≤ (range (m / d + 1)).card := card_le_card hsub
    _ = m / d + 1 := card_range _
theorem multipleWindow_card_scaled_le (d k m : ℕ) (hm : m ≤ k) :
    d * (multipleWindow d k m).card ≤ m + d := by
  have hcount := Nat.mul_le_mul_left d (multipleWindow_card_le d k m hm)
  have hfloor := Nat.div_mul_le_self m d
  nlinarith
def rootOneWindow (p k m : ℕ) : ℕ :=
  ∑ j ∈ multipleWindow (p - 1) k m, (1 + (k - j).factorization p)
theorem rootOneWindow_le (p k m : ℕ) :
    rootOneWindow p k m ≤ (multipleWindow (p - 1) k m).card + valuationWindow p k m := by
  rw [rootOneWindow, sum_add_distrib]
  simp only [sum_const, smul_eq_mul, mul_one]
  apply Nat.add_le_add_left
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
theorem rootOneWindow_scaled_le (p k m : ℕ) (hp : p.Prime) (hm : m ≤ k) :
    (p - 1) * rootOneWindow p k m ≤ 2 * m + (p - 1) * (Nat.log p k + 1) := by
  have hcount := multipleWindow_card_scaled_le (p - 1) k m hm
  have hval := valuationWindow_scaled_le p k m hp hm
  calc
    (p - 1) * rootOneWindow p k m ≤
        (p - 1) * (multipleWindow (p - 1) k m).card + (p - 1) * valuationWindow p k m := by
      simpa only [Nat.mul_add] using Nat.mul_le_mul_left (p - 1) (rootOneWindow_le p k m)
    _ ≤ (m + (p - 1)) + (m + (p - 1) * Nat.log p k) := Nat.add_le_add hcount hval
    _ = _ := by ring
end E345Port
end
section
namespace E345Port
open Finset
def dilationDifference (g k j L : ℕ) : ℕ := g ^ (k * L) - g ^ (j * L)
theorem dilationDifference_pos {g k j L : ℕ}
    (hg : 1 < g) (hj : j < k) (hL : 0 < L) :
    0 < dilationDifference g k j L := by
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hg (Nat.mul_lt_mul_of_pos_right hj hL))
theorem dilationDifference_cast {g k j L : ℕ} (hg : 1 ≤ g) (hj : j ≤ k) :
    (dilationDifference g k j L : ℤ) =
      (g : ℤ) ^ (k * L) - (g : ℤ) ^ (j * L) := by
  rw [dilationDifference, Int.natCast_sub
    (Nat.pow_le_pow_right hg (Nat.mul_le_mul_right L hj))]
  simp only [Int.natCast_pow]
theorem dilationDifference_factor {g k j L : ℕ} (hj : j ≤ k) :
    dilationDifference g k j L = g ^ (j * L) * (g ^ ((k - j) * L) - 1) := by
  rw [dilationDifference, nat_power_difference_factor g (Nat.mul_le_mul_right L hj),
    ← Nat.sub_mul]
theorem primePower_le_dilation_valuation_sum
    (S : Finset ℕ) (m L : ℕ → ℕ) (g p e k : ℕ)
    (hp : p.Prime) (hg : 1 < g) (hS : ∀ n ∈ S, 0 < n)
    (hL : ∀ n ∈ S, 0 < L n) (hm : ∀ n ∈ S, m n ≤ k)
    (hperiod : ∀ n ∈ S, Nat.ModEq n (g ^ L n) 1)
    (hpower : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
      shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
    e ≤ ∑ n ∈ S, ∑ j ∈ range (m n),
      (dilationDifference g k j (L n)).factorization p := by
  have hpos (n : ℕ) (hn : n ∈ S) (j : ℕ) (hj : j ∈ range (m n)) :
      0 < dilationDifference g k j (L n) :=
    dilationDifference_pos hg (lt_of_lt_of_le (mem_range.mp hj) (hm n hn)) (hL n hn)
  have hcast :
      ((∏ n ∈ S, ∏ j ∈ range (m n), dilationDifference g k j (L n) : ℕ) : ℤ) =
        ∏ n ∈ S, ∏ j ∈ range (m n),
          ((g : ℤ) ^ (k * L n) - (g : ℤ) ^ (j * L n)) := by
    push_cast
    apply prod_congr rfl
    intro n hn
    apply prod_congr rfl
    intro j hj
    exact dilationDifference_cast hg.le (le_trans (mem_range.mp hj).le (hm n hn))
  have hd : p ^ e ∣ ∏ n ∈ S, ∏ j ∈ range (m n), dilationDifference g k j (L n) := by
    apply Int.natCast_dvd_natCast.mp
    rw [hcast]
    exact power_annihilator_dilation_product_dvd S m L g (p ^ e) k hS hperiod hpower
  have hnonzero : (∏ n ∈ S, ∏ j ∈ range (m n), dilationDifference g k j (L n)) ≠ 0 := by
    apply ne_of_gt
    apply prod_pos
    intro n hn
    exact prod_pos (hpos n hn)
  have hb := (hp.pow_dvd_iff_le_factorization hnonzero).mp hd
  rw [Nat.factorization_prod_apply (fun n hn =>
    (ne_of_gt (prod_pos (hpos n hn))))] at hb
  calc
    e ≤ ∑ n ∈ S, (∏ j ∈ range (m n), dilationDifference g k j (L n)).factorization p := hb
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      exact Nat.factorization_prod_apply (fun j hj => ne_of_gt (hpos n hn j hj))
theorem dilationDifference_five_factorization {k j L : ℕ}
    (hj : j < k) (hL : 0 < L) :
    (dilationDifference 5 k j L).factorization 2 =
      2 + (k - j).factorization 2 + L.factorization 2 := by
  have hdiff : k - j ≠ 0 := by omega
  have hmain : emultiplicity 2 (dilationDifference 5 k j L) =
      2 + emultiplicity 2 (k - j) + emultiplicity 2 L := by
    rw [dilationDifference_factor hj.le, Nat.prime_two.emultiplicity_mul,
      Nat.prime_two.emultiplicity_pow, emultiplicity_eq_zero.mpr (by decide : ¬2 ∣ (5 : ℕ)),
      mul_zero, zero_add, five_power_sub_one_multiplicity,
      Nat.prime_two.emultiplicity_mul, add_assoc]
  rw [← factorization_cast_eq_emultiplicity Nat.prime_two
      (Nat.ne_of_gt (dilationDifference_pos (by decide) hj hL)),
    ← factorization_cast_eq_emultiplicity Nat.prime_two hdiff,
    ← factorization_cast_eq_emultiplicity Nat.prime_two (Nat.ne_of_gt hL)] at hmain
  exact_mod_cast hmain
end E345Port
end
section
namespace E345Port
theorem natCast_power_eq_one_iff_dvd_sub (g N n : ℕ) (hg : 1 ≤ g) :
    (g : ZMod N) ^ n = 1 ↔ N ∣ g ^ n - 1 := by
  rw [← sub_eq_zero, ← Nat.cast_pow, ← Nat.cast_one,
    ← Nat.cast_sub (one_le_pow₀ hg), ZMod.natCast_eq_zero_iff]
theorem odd_prime_lift_dvd {p g n : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hg : 1 < g) (hpg : ¬p ∣ g) (hd : p ∣ g ^ n - 1) :
    p ^ 2 ∣ g ^ (n * p) - 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · have hNZ : g ^ n - 1 ≠ 0 :=
      Nat.ne_of_gt (Nat.sub_pos_of_lt (one_lt_pow₀ hg hn))
    have hNP : g ^ (n * p) - 1 ≠ 0 :=
      Nat.ne_of_gt (Nat.sub_pos_of_lt (one_lt_pow₀ hg (mul_ne_zero hn hp.ne_zero)))
    have hh := Nat.emultiplicity_pow_sub_pow hp hodd (x := g ^ n) (y := 1)
      hd (fun h => hpg (hp.dvd_of_dvd_pow h)) p
    rw [one_pow, ← pow_mul, hp.emultiplicity_self,
      ← factorization_cast_eq_emultiplicity hp hNZ,
      ← factorization_cast_eq_emultiplicity hp hNP] at hh
    have heq : (g ^ (n * p) - 1).factorization p = (g ^ n - 1).factorization p + 1 := by
      exact_mod_cast hh
    apply (hp.pow_dvd_iff_le_factorization hNP).mpr
    have h1 := (hp.dvd_iff_one_le_factorization hNZ).mp hd
    omega
theorem exists_odd_dilation_generator (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ g : ℕ, 1 < g ∧ ¬p ∣ g ∧
      (∀ n : ℕ, p ∣ g ^ n - 1 ↔ p - 1 ∣ n) ∧
      (g ^ (p - 1) - 1).factorization p = 1 := by
  classical
  let : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hcyclic := ZMod.isCyclic_units_of_prime_pow p hp hp2 2
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyclic
  let g : ℕ := (u : ZMod (p ^ 2)).val
  have hcast : (g : ZMod (p ^ 2)) = (u : ZMod (p ^ 2)) := ZMod.natCast_zmod_val _
  have ho : orderOf (g : ZMod (p ^ 2)) = p * (p - 1) := by
    have hi := orderOf_injective (Units.coeHom (ZMod (p ^ 2))) Units.coeHom_injective u
    change orderOf (u : ZMod (p ^ 2)) = orderOf u at hi
    rw [hcast, hi, hu,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    simpa only [pow_one] using Nat.totient_prime_pow_succ hp 1
  have hgp2 : g.Coprime (p ^ 2) :=
    (ZMod.isUnit_iff_coprime g (p ^ 2)).mp (hcast.symm ▸ u.isUnit)
  have hgp : g.Coprime p := hgp2.coprime_dvd_right (dvd_pow_self p (by decide))
  have hpg : ¬p ∣ g := fun hd => hp.not_dvd_one
    (hgp.symm.dvd_of_dvd_mul_left (by simpa only [mul_one] using hd : p ∣ g * 1))
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpred : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
  have hg : 1 < g := by
    by_contra h
    have hcases : g = 0 ∨ g = 1 := by omega
    rcases hcases with hz | h1
    · exact hpg (hz ▸ dvd_zero p)
    · rw [h1, Nat.cast_one, orderOf_one] at ho
      nlinarith
  have hodd : Odd p := Nat.odd_iff.mpr ((hp.eq_two_or_odd).resolve_left hp2)
  have horder (n : ℕ) : p ^ 2 ∣ g ^ n - 1 ↔ p * (p - 1) ∣ n := by
    rw [← natCast_power_eq_one_iff_dvd_sub g (p ^ 2) n hg.le,
      ← orderOf_dvd_iff_pow_eq_one, ho]
  have hfermat : Nat.ModEq p (g ^ (p - 1)) 1 := by
    simpa only [Nat.totient_prime hp] using Nat.ModEq.pow_totient hgp
  have hclass (n : ℕ) : p ∣ g ^ n - 1 ↔ p - 1 ∣ n := by
    constructor
    · intro hd
      have hd2 := odd_prime_lift_dvd hp hodd hg hpg hd
      have hmul := (horder (n * p)).mp hd2
      have hc : (p - 1) * p ∣ n * p := by simpa only [Nat.mul_comm p (p - 1)] using hmul
      exact (Nat.mul_dvd_mul_iff_right hp.pos).mp hc
    · rintro ⟨t, rfl⟩
      have ht := hfermat.pow t
      have hmod : Nat.ModEq p 1 (g ^ ((p - 1) * t)) := by
        simpa only [← pow_mul, one_pow] using ht.symm
      exact (Nat.modEq_iff_dvd' (one_le_pow₀ hg.le)).mp hmod
  have hNZ : g ^ (p - 1) - 1 ≠ 0 :=
    Nat.ne_of_gt (Nat.sub_pos_of_lt (one_lt_pow₀ hg (by omega)))
  have hlow : 1 ≤ (g ^ (p - 1) - 1).factorization p :=
    (hp.dvd_iff_one_le_factorization hNZ).mp ((hclass (p - 1)).mpr dvd_rfl)
  have hupper : ¬2 ≤ (g ^ (p - 1) - 1).factorization p := by
    intro h
    have hd := (horder (p - 1)).mp ((hp.pow_dvd_iff_le_factorization hNZ).mpr h)
    have hle := Nat.le_of_dvd (by omega : 0 < p - 1) hd
    nlinarith
  exact ⟨g, hg, hpg, hclass, by omega⟩
end E345Port
end
section
namespace E345Port
theorem prime_not_dvd_pred {p : ℕ} (hp : p.Prime) : ¬p ∣ p - 1 := by
  exact Nat.not_dvd_of_pos_of_lt (by have := hp.one_lt; omega) (by have := hp.pos; omega)
theorem generator_power_sub_one_factorization
    {p g : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hg : 1 < g) (hpg : ¬p ∣ g)
    (hclass : ∀ n : ℕ, p ∣ g ^ n - 1 ↔ p - 1 ∣ n)
    (hbase : (g ^ (p - 1) - 1).factorization p = 1)
    {h : ℕ} (hh : 0 < h) :
    (g ^ h - 1).factorization p = if p - 1 ∣ h then 1 + h.factorization p else 0 := by
  by_cases hd : p - 1 ∣ h
  · rw [ite_eq_left hd]
    obtain ⟨t, ht⟩ := hd
    have ht0 : t ≠ 0 := by intro hz; rw [hz, mul_zero] at ht; omega
    have hpred : p - 1 ≠ 0 := by have := hp.one_lt; omega
    have hNZ : g ^ h - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt
      (one_lt_pow₀ hg (Nat.ne_of_gt hh)))
    have hNZbase : g ^ (p - 1) - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt
      (one_lt_pow₀ hg hpred))
    have hodd : Odd p := Nat.odd_iff.mpr ((hp.eq_two_or_odd).resolve_left hp2)
    have hlift := Nat.emultiplicity_pow_sub_pow hp hodd (x := g ^ (p - 1)) (y := 1)
      ((hclass (p - 1)).mpr dvd_rfl) (fun hd => hpg (hp.dvd_of_dvd_pow hd)) t
    rw [one_pow, ← pow_mul, ← ht,
      ← factorization_cast_eq_emultiplicity hp hNZ,
      ← factorization_cast_eq_emultiplicity hp hNZbase,
      ← factorization_cast_eq_emultiplicity hp ht0, hbase] at hlift
    have heq : (g ^ h - 1).factorization p = 1 + t.factorization p := by
      exact_mod_cast hlift
    rw [heq]
    congr 1
    rw [ht, Nat.factorization_mul hpred ht0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (prime_not_dvd_pred hp), zero_add]
  · rw [ite_eq_right hd]
    exact Nat.factorization_eq_zero_of_not_dvd ((hclass h).not.mpr hd)
theorem dilationDifference_odd_factorization
    {p g k j L : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hg : 1 < g) (hpg : ¬p ∣ g)
    (hclass : ∀ n : ℕ, p ∣ g ^ n - 1 ↔ p - 1 ∣ n)
    (hbase : (g ^ (p - 1) - 1).factorization p = 1)
    (hj : j < k) (hL : 0 < L) :
    (dilationDifference g k j L).factorization p =
      if p - 1 ∣ (k - j) * L then 1 + (k - j).factorization p + L.factorization p else 0 := by
  have hdiff : k - j ≠ 0 := by omega
  have hL0 := Nat.ne_of_gt hL
  have hlen : 0 < (k - j) * L := Nat.mul_pos (by omega) hL
  have hNZ : g ^ ((k - j) * L) - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt
    (one_lt_pow₀ hg (Nat.ne_of_gt hlen)))
  rw [dilationDifference_factor hj.le, Nat.factorization_mul
    (pow_ne_zero _ (by omega : g ≠ 0)) hNZ, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun hd => hpg (hp.dvd_of_dvd_pow hd)), zero_add,
    generator_power_sub_one_factorization hp hp2 hg hpg hclass hbase hlen,
    Nat.factorization_mul hdiff hL0, Finsupp.add_apply, add_assoc]
theorem generator_coprime {p g : ℕ} (hp : p.Prime) (hpg : ¬p ∣ g) : g.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr hpg).symm
theorem odd_generator_prime_power_period {p g : ℕ}
    (hp : p.Prime) (hpg : ¬p ∣ g) (a : ℕ) :
    Nat.ModEq (p ^ (a + 1)) (g ^ (p ^ a * (p - 1))) 1 := by
  simpa only [Nat.totient_prime_pow_succ hp] using
    Nat.ModEq.pow_totient ((generator_coprime hp hpg).pow_right (a + 1))
theorem generator_prime_power_period_factorization {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p ^ a * (p - 1)).factorization p = a := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
    (by have := hp.one_lt; omega : p - 1 ≠ 0), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (prime_not_dvd_pred hp), add_zero]
  simp only [Nat.factorization_pow, Finsupp.nsmul_apply, hp.factorization_self,
    nsmul_eq_mul, mul_one, Nat.cast_id]
end E345Port
end
section
namespace E345Port
open Finset
def oddPrimeDilationPeriod (_p n : ℕ) : ℕ := if n = 1 then 1 else n.totient
theorem oddPrimeDilationPeriod_one (p : ℕ) : oddPrimeDilationPeriod p 1 = 1 := by
  simp [oddPrimeDilationPeriod]
theorem oddPrimeDilationPeriod_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    oddPrimeDilationPeriod p (p ^ (a + 1)) = p ^ a * (p - 1) := by
  have hn : p ^ (a + 1) ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt (by omega))
  rw [oddPrimeDilationPeriod, ite_eq_right hn, Nat.totient_prime_pow_succ hp]
theorem oddPrimeDilationPeriod_pos {p n : ℕ} (hp : p.Prime)
    (hn : ∃ a : ℕ, n = p ^ a) : 0 < oddPrimeDilationPeriod p n := by
  obtain ⟨a, rfl⟩ := hn
  cases a with
  | zero => simp [oddPrimeDilationPeriod]
  | succ a =>
    rw [oddPrimeDilationPeriod_pow_succ hp]
    exact Nat.mul_pos (Nat.pow_pos hp.pos) (by have := hp.one_lt; omega)
theorem oddPrimeDilationPeriod_period {p g n : ℕ} (hp : p.Prime) (hpg : ¬p ∣ g)
    (hn : ∃ a : ℕ, n = p ^ a) :
    Nat.ModEq n (g ^ oddPrimeDilationPeriod p n) 1 := by
  obtain ⟨a, rfl⟩ := hn
  cases a with
  | zero => simp [oddPrimeDilationPeriod, Nat.ModEq, Nat.mod_one]
  | succ a =>
    rw [oddPrimeDilationPeriod_pow_succ hp]
    exact odd_generator_prime_power_period hp hpg a
theorem odd_dilation_root_one_sum
    {p g k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hg : 1 < g) (hpg : ¬p ∣ g)
    (hclass : ∀ n : ℕ, p ∣ g ^ n - 1 ↔ p - 1 ∣ n)
    (hbase : (g ^ (p - 1) - 1).factorization p = 1) (hm : m ≤ k) :
    (∑ j ∈ range m, (dilationDifference g k j 1).factorization p) = rootOneWindow p k m := by
  rw [rootOneWindow, multipleWindow, sum_filter]
  apply sum_congr rfl
  intro j hj
  rw [dilationDifference_odd_factorization hp hp2 hg hpg hclass hbase
    (lt_of_lt_of_le (mem_range.mp hj) hm) (by decide)]
  simp only [Nat.mul_one, Nat.factorization_one, Finsupp.zero_apply, add_zero]
theorem odd_dilation_primary_sum
    {p g k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hg : 1 < g) (hpg : ¬p ∣ g)
    (hclass : ∀ n : ℕ, p ∣ g ^ n - 1 ↔ p - 1 ∣ n)
    (hbase : (g ^ (p - 1) - 1).factorization p = 1) (hm : m ≤ k) (a : ℕ) :
    (∑ j ∈ range m, (dilationDifference g k j (p ^ a * (p - 1))).factorization p) =
      (a + 1) * m + valuationWindow p k m := by
  have hL : 0 < p ^ a * (p - 1) :=
    Nat.mul_pos (Nat.pow_pos hp.pos) (by have := hp.one_lt; omega)
  calc
    (∑ j ∈ range m, (dilationDifference g k j (p ^ a * (p - 1))).factorization p) =
        ∑ j ∈ range m, ((a + 1) + (k - j).factorization p) := by
      apply sum_congr rfl
      intro j hj
      have hd : p - 1 ∣ (k - j) * (p ^ a * (p - 1)) := ⟨(k - j) * p ^ a, by ring⟩
      rw [dilationDifference_odd_factorization hp hp2 hg hpg hclass hbase
        (lt_of_lt_of_le (mem_range.mp hj) hm) hL, ite_eq_left hd,
        generator_prime_power_period_factorization hp a]
      omega
    _ = _ := by
      rw [sum_add_distrib]
      simp only [sum_const, card_range, smul_eq_mul, valuationWindow]
      ring
theorem oddPrime_cyclotomic_multiplicity_bound
    (S : Finset ℕ) (m : ℕ → ℕ) (p e k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hS : ∀ n ∈ S, ∃ a : ℕ, n = p ^ a) (hm : ∀ n ∈ S, m n ≤ k)
    (hpower : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
      shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
    e ≤ ∑ n ∈ S, if n = 1 then rootOneWindow p k (m n) else
      Nat.log p n * m n + valuationWindow p k (m n) := by
  obtain ⟨g, hg, hpg, hclass, hbase⟩ := exists_odd_dilation_generator p hp hp2
  have hval := primePower_le_dilation_valuation_sum S m (oddPrimeDilationPeriod p)
    g p e k hp hg
    (fun n hn => by obtain ⟨a, rfl⟩ := hS n hn; exact Nat.pow_pos hp.pos)
    (fun n hn => oddPrimeDilationPeriod_pos hp (hS n hn)) hm
    (fun n hn => oddPrimeDilationPeriod_period hp hpg (hS n hn)) hpower
  apply hval.trans_eq
  apply sum_congr rfl
  intro n hn
  by_cases h1 : n = 1
  · rw [h1, ite_eq_left rfl, oddPrimeDilationPeriod_one]
    exact odd_dilation_root_one_sum hp hp2 hg hpg hclass hbase (hm 1 (h1 ▸ hn))
  · rw [ite_eq_right h1]
    obtain ⟨a, ha⟩ := hS n hn
    cases a with
    | zero => simp only [pow_zero] at ha; exact (h1 ha).elim
    | succ a =>
      have hmm : m (p ^ (a + 1)) ≤ k := by simpa only [ha] using hm n hn
      rw [ha, oddPrimeDilationPeriod_pow_succ hp,
        odd_dilation_primary_sum hp hp2 hg hpg hclass hbase hmm,
        Nat.log_pow hp.one_lt]
theorem oddPrime_cyclotomic_multiplicity_log_bound
    (S : Finset ℕ) (m : ℕ → ℕ) (p e k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hS : ∀ n ∈ S, ∃ a : ℕ, n = p ^ a) (hm : ∀ n ∈ S, m n ≤ k)
    (hpower : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
      shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
    (p - 1) * e ≤ ∑ n ∈ S,
      if n = 1 then 2 * m n + (p - 1) * (Nat.log p k + 1) else
        ((p - 1) * Nat.log p n + 1) * m n + (p - 1) * Nat.log p k := by
  have hb := Nat.mul_le_mul_left (p - 1)
    (oddPrime_cyclotomic_multiplicity_bound S m p e k hp hp2 hS hm hpower)
  rw [mul_sum] at hb
  apply hb.trans
  apply sum_le_sum
  intro n hn
  by_cases h1 : n = 1
  · simp only [ite_eq_left h1]
    exact rootOneWindow_scaled_le p k (m n) hp (hm n hn)
  · simp only [ite_eq_right h1]
    have hw := valuationWindow_scaled_le p k (m n) hp (hm n hn)
    nlinarith
end E345Port
end
section
namespace E345Port
open Finset
theorem five_period_two_power (a : ℕ) :
    Nat.ModEq (2 ^ a) (5 ^ (2 ^ (a - 2))) 1 := by
  by_cases ha : a < 2
  · interval_cases a <;> decide
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a by omega)
    have hpow := pow_orderOf_eq_one (5 : ZMod (2 ^ (b + 2)))
    rw [ZMod.orderOf_five] at hpow
    have hcast : ((5 ^ (2 ^ b) : ℕ) : ZMod (2 ^ (b + 2))) = (1 : ℕ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hpow
    simpa only [Nat.add_comm 2 b, Nat.add_sub_cancel] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
def twoPowerDilationPeriod (n : ℕ) : ℕ := 2 ^ (Nat.log 2 n - 2)
theorem twoPowerDilationPeriod_pos (n : ℕ) : 0 < twoPowerDilationPeriod n :=
  Nat.pow_pos (by decide)
theorem twoPowerDilationPeriod_period (a : ℕ) :
    Nat.ModEq (2 ^ a) (5 ^ twoPowerDilationPeriod (2 ^ a)) 1 := by
  simpa only [twoPowerDilationPeriod, Nat.log_pow (by decide : 1 < (2 : ℕ))] using
    five_period_two_power a
theorem twoAdic_cyclotomic_multiplicity_bound
    (S : Finset ℕ) (m : ℕ → ℕ) (e k : ℕ)
    (hS : ∀ n ∈ S, ∃ a : ℕ, n = 2 ^ a)
    (hm : ∀ n ∈ S, m n ≤ k)
    (hpower : ∀ n, ((2 ^ e : ℕ) : ℤ) ∣
      shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
    e ≤ ∑ n ∈ S, ((2 + (Nat.log 2 n - 2)) * m n + valuationWindow 2 k (m n)) := by
  have hp := primePower_le_dilation_valuation_sum S m twoPowerDilationPeriod
    5 2 e k Nat.prime_two (by decide)
    (fun n hn => by obtain ⟨a, rfl⟩ := hS n hn; exact Nat.pow_pos (by decide))
    (fun n _ => twoPowerDilationPeriod_pos n) hm
    (fun n hn => by obtain ⟨a, rfl⟩ := hS n hn; exact twoPowerDilationPeriod_period a)
    hpower
  calc
    e ≤ ∑ n ∈ S, ∑ j ∈ range (m n),
        (dilationDifference 5 k j (twoPowerDilationPeriod n)).factorization 2 := hp
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      calc
        (∑ j ∈ range (m n),
            (dilationDifference 5 k j (twoPowerDilationPeriod n)).factorization 2) =
            ∑ j ∈ range (m n), (2 + (Nat.log 2 n - 2) + (k - j).factorization 2) := by
          apply sum_congr rfl
          intro j hj
          rw [dilationDifference_five_factorization
            (lt_of_lt_of_le (mem_range.mp hj) (hm n hn)) (twoPowerDilationPeriod_pos n),
            twoPowerDilationPeriod]
          simp only [Nat.factorization_pow, Finsupp.nsmul_apply,
            Nat.prime_two.factorization_self, nsmul_eq_mul, mul_one, Nat.cast_id]
          ring
        _ = _ := by
          rw [sum_add_distrib]
          simp only [sum_const, card_range, smul_eq_mul, valuationWindow]
          ring
theorem twoAdic_cyclotomic_multiplicity_log_bound
    (S : Finset ℕ) (m : ℕ → ℕ) (e k : ℕ)
    (hS : ∀ n ∈ S, ∃ a : ℕ, n = 2 ^ a)
    (hm : ∀ n ∈ S, m n ≤ k)
    (hpower : ∀ n, ((2 ^ e : ℕ) : ℤ) ∣
      shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
    e ≤ ∑ n ∈ S, ((3 + (Nat.log 2 n - 2)) * m n + Nat.log 2 k) := by
  apply (twoAdic_cyclotomic_multiplicity_bound S m e k hS hm hpower).trans
  apply sum_le_sum
  intro n hn
  have hw := valuationWindow_scaled_le 2 k (m n) Nat.prime_two (hm n hn)
  norm_num at hw
  nlinarith
end E345Port
end
section
namespace E345Port
open Finset
theorem local_scaling_multiplicity_bound
    (S : Finset ℕ) (m : ℕ → ℕ) (p e k : ℕ) (hp : p.Prime)
    (hS : ∀ n ∈ S, ∃ a : ℕ, n = p ^ a) (hm : ∀ n ∈ S, m n ≤ k)
    (hpower : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
      shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
    (p - 1) * e ≤ ∑ n ∈ S, if n = 1 then
      3 * m n + (p - 1) * (Nat.log p k + 1) else
      (p - 1) * ((Nat.log p n + 2) * m n + Nat.log p k + 1) := by
  by_cases hp2 : p = 2
  · subst p
    simp only [Nat.reduceSub, one_mul]
    apply (twoAdic_cyclotomic_multiplicity_log_bound S m e k hS hm hpower).trans
    apply sum_le_sum
    intro n hn
    by_cases h1 : n = 1
    · rw [ite_eq_left h1, h1, Nat.log_one_right]
      simp only [Nat.zero_sub, add_zero]
      omega
    · rw [ite_eq_right h1]
      obtain ⟨a, ha⟩ := hS n hn
      have hlog : Nat.log 2 n = a := by rw [ha, Nat.log_pow (by decide : 1 < (2 : ℕ))]
      rw [hlog]
      have hc : 3 + (a - 2) ≤ a + 2 := by
        have ha1 : 1 ≤ a := by
          by_contra h
          have ha0 : a = 0 := by omega
          simp only [ha0, pow_zero] at ha
          exact h1 ha
        omega
      have hmul := Nat.mul_le_mul_right (m n) hc
      omega
  · apply (oddPrime_cyclotomic_multiplicity_log_bound S m p e k hp hp2 hS hm hpower).trans
    apply sum_le_sum
    intro n hn
    by_cases h1 : n = 1
    · simp only [ite_eq_left h1]
      omega
    · simp only [ite_eq_right h1]
      have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
      have hc : (p - 1) * Nat.log p n + 1 ≤ (p - 1) * (Nat.log p n + 2) := by
        nlinarith
      have hmul := Nat.mul_le_mul_right (m n) hc
      have htail := Nat.mul_le_mul_left (p - 1) (Nat.le_succ (Nat.log p k))
      calc
        ((p - 1) * Nat.log p n + 1) * m n + (p - 1) * Nat.log p k ≤
            ((p - 1) * (Nat.log p n + 2)) * m n + (p - 1) * (Nat.log p k + 1) :=
          Nat.add_le_add hmul htail
        _ = _ := by ring
end E345Port
end
section
namespace E345Port
open Finset Polynomial
noncomputable def primaryOrders (S : Finset ℕ) (p : ℕ) : Finset ℕ := by
  classical
  exact S.filter (fun n => ∃ a : ℕ, n = p ^ a)
noncomputable def nonprimaryOrders (S : Finset ℕ) (p : ℕ) : Finset ℕ := by
  classical
  exact S.filter (fun n => ¬∃ a : ℕ, n = p ^ a)
theorem mem_primaryOrders (S : Finset ℕ) (p n : ℕ) :
    n ∈ primaryOrders S p ↔ n ∈ S ∧ ∃ a : ℕ, n = p ^ a := by
  classical
  exact mem_filter
theorem mem_nonprimaryOrders (S : Finset ℕ) (p n : ℕ) :
    n ∈ nonprimaryOrders S p ↔ n ∈ S ∧ ¬∃ a : ℕ, n = p ^ a := by
  classical
  exact mem_filter
theorem cyclotomicProduct_primary_split (S : Finset ℕ) (m : ℕ → ℕ) (p : ℕ) :
    cyclotomicProduct S m =
      cyclotomicProduct (primaryOrders S p) m * cyclotomicProduct (nonprimaryOrders S p) m := by
  classical
  symm
  exact prod_filter_mul_prod_filter_not S (fun n => ∃ a : ℕ, n = p ^ a)
    (fun n => (cyclotomic n ℤ) ^ m n)
theorem nonprimaryOrders_exclude_primePowers (S : Finset ℕ) (p n : ℕ)
    (hn : n ∈ nonprimaryOrders S p) : n ≠ 1 ∧ ∀ a : ℕ, n ≠ p ^ (a + 1) := by
  have hnot := ((mem_nonprimaryOrders S p n).mp hn).2
  constructor
  · intro h
    exact hnot ⟨0, by simpa using h⟩
  · intro a h
    exact hnot ⟨a + 1, h⟩
theorem primary_power_annihilator (S : Finset ℕ) (m : ℕ → ℕ) (p e k : ℕ) (hp : p.Prime)
    (hglobal : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
      shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
    ∀ n, ((p ^ e : ℕ) : ℤ) ∣
      shiftAction (cyclotomicProduct (primaryOrders S p) m) (fun j : ℕ => (j : ℤ) ^ k) n := by
  apply remove_nonprimary_cyclotomic_factors (cyclotomicProduct (primaryOrders S p) m)
    (nonprimaryOrders S p) m p e k hp
    (fun n hn => nonprimaryOrders_exclude_primePowers S p n hn)
  intro n
  rw [← cyclotomicProduct_primary_split]
  exact hglobal n
theorem primary_local_scaling_bound (S : Finset ℕ) (m : ℕ → ℕ) (p e k : ℕ) (hp : p.Prime)
    (hm : ∀ n ∈ S, m n ≤ k)
    (hglobal : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
      shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
    (p - 1) * e ≤ ∑ n ∈ primaryOrders S p, if n = 1 then
      3 * m n + (p - 1) * (Nat.log p k + 1) else
      (p - 1) * ((Nat.log p n + 2) * m n + Nat.log p k + 1) := by
  apply local_scaling_multiplicity_bound (primaryOrders S p) m p e k hp
  · intro n hn
    exact ((mem_primaryOrders S p n).mp hn).2
  · intro n hn
    exact hm n ((mem_primaryOrders S p n).mp hn).1
  · exact primary_power_annihilator S m p e k hp hglobal
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem iteratedDifference_add {R : Type*} [Sub R] (f : ℕ → R) (a b : ℕ) :
    iteratedDifference (a + b) f = iteratedDifference b (iteratedDifference a f) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change difference (iteratedDifference (a + b) f) =
      difference (iteratedDifference b (iteratedDifference a f))
    exact congrArg difference ih
theorem difference_annihilator_reduction (q k h : ℕ) (hh : 0 < h)
    (hann : ∀ n, (q : ℤ) ∣ iteratedDifference h (fun j : ℕ => (j : ℤ) ^ k) n) :
    q ∣ reductionModulus k (h - 1) := by
  rw [dvd_reductionModulus_iff]
  intro j hj
  have hhj : h ≤ j := by omega
  have h := dvd_iteratedDifference (q : ℤ) (iteratedDifference h (fun n : ℕ => (n : ℤ) ^ k))
    hann (j - h) 0
  rw [← iteratedDifference_add, Nat.add_sub_of_le hhj, iteratedDifference_power_zero] at h
  exact_mod_cast h
theorem zeroth_difference_modulus_one (q k : ℕ)
    (hann : ∀ n, (q : ℤ) ∣ iteratedDifference 0 (fun j : ℕ => (j : ℤ) ^ k) n) : q = 1 := by
  have h := hann 1
  simp only [iteratedDifference, Nat.cast_one, one_pow] at h
  have hq : q ∣ 1 := by exact_mod_cast h
  exact Nat.dvd_one.mp hq
theorem primaryProduct_eq_rootOne (S : Finset ℕ) (m : ℕ → ℕ) (p : ℕ)
    (h1 : 1 ∈ S) (hzero : ∀ n ∈ primaryOrders S p, n ≠ 1 → m n = 0) :
    cyclotomicProduct (primaryOrders S p) m = (X - 1 : ℤ[X]) ^ m 1 := by
  classical
  rw [cyclotomicProduct, prod_eq_single 1]
  · simp only [cyclotomic_one]
  · intro n hn hn1
    rw [hzero n hn hn1, pow_zero]
  · intro hnot
    exact False.elim (hnot ((mem_primaryOrders S p 1).mpr ⟨h1, ⟨0, by simp⟩⟩))
theorem primary_multiplicity_zero_of_large_prime (S : Finset ℕ) (m : ℕ → ℕ)
    (p : ℕ) (hp : p.Prime) (T : ℝ) (hpT : T < p)
    (hbound : ∀ n ∈ primaryOrders S p, n ≠ 1 → (n : ℝ) * m n ≤ T) :
    ∀ n ∈ primaryOrders S p, n ≠ 1 → m n = 0 := by
  intro n hn hn1
  obtain ⟨a, ha⟩ := ((mem_primaryOrders S p n).mp hn).2
  have ha0 : a ≠ 0 := by intro h; subst a; simp only [pow_zero] at ha; exact hn1 ha
  have hpn : p ≤ n := by rw [ha]; exact le_self_pow₀ hp.one_lt.le ha0
  have hpnR : (p : ℝ) ≤ n := by exact_mod_cast hpn
  have hb := hbound n hn hn1
  by_contra hm
  have hm1 : (1 : ℝ) ≤ m n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hprod := mul_le_mul_of_nonneg_left hm1 hn0
  nlinarith
theorem primary_rootOne_reduction (S : Finset ℕ) (m : ℕ → ℕ) (p e k : ℕ)
    (hp : p.Prime) (h1 : 1 ∈ S)
    (hzero : ∀ n ∈ primaryOrders S p, n ≠ 1 → m n = 0)
    (hglobal : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
      shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
    (m 1 = 0 → p ^ e = 1) ∧
      (0 < m 1 → p ^ e ∣ reductionModulus k (m 1 - 1)) := by
  have hprimary := primary_power_annihilator S m p e k hp hglobal
  rw [primaryProduct_eq_rootOne S m p h1 hzero] at hprimary
  have hdiff : ∀ n, ((p ^ e : ℕ) : ℤ) ∣ iteratedDifference (m 1) (fun j : ℕ => (j : ℤ) ^ k) n := by
    intro n
    simpa only [shiftAction_difference_power] using hprimary n
  constructor
  · intro hm
    rw [hm] at hdiff
    exact zeroth_difference_modulus_one (p ^ e) k hdiff
  · intro hm
    exact difference_annihilator_reduction (p ^ e) k (m 1) hm hdiff
theorem large_prime_power_reduction (S : Finset ℕ) (m : ℕ → ℕ) (p e k : ℕ)
    (hp : p.Prime) (h1 : 1 ∈ S) (T : ℝ) (hpT : T < p)
    (hbound : ∀ n ∈ primaryOrders S p, n ≠ 1 → (n : ℝ) * m n ≤ T)
    (hglobal : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
      shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n) :
    (m 1 = 0 → p ^ e = 1) ∧
      (0 < m 1 → p ^ e ∣ reductionModulus k (m 1 - 1)) :=
  primary_rootOne_reduction S m p e k hp h1
    (primary_multiplicity_zero_of_large_prime S m p hp T hpT hbound) hglobal
end E345Port
end
section
namespace E345Port
open Finset
theorem primary_order_ge_prime (S : Finset ℕ) (p n : ℕ) (hp : p.Prime)
    (hn : n ∈ primaryOrders S p) (hn1 : n ≠ 1) : p ≤ n := by
  obtain ⟨a, ha⟩ := ((mem_primaryOrders S p n).mp hn).2
  have ha0 : a ≠ 0 := by intro h; subst a; simp only [pow_zero] at ha; exact hn1 ha
  rw [ha]
  exact le_self_pow₀ hp.one_lt.le ha0
theorem primaryOrders_card_le_log (S : Finset ℕ) (p N : ℕ) (hp : p.Prime)
    (hmax : ∀ n ∈ S, n ≤ N) : (primaryOrders S p).card ≤ Nat.log p N + 1 := by
  have hle : (primaryOrders S p).card ≤ (range (Nat.log p N + 1)).card := by
    apply card_le_card_of_injOn (Nat.log p)
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hmax n ((mem_primaryOrders S p n).mp hn).1)))
    · intro a ha b hb hab
      obtain ⟨i, hi⟩ := ((mem_primaryOrders S p a).mp ha).2
      obtain ⟨j, hj⟩ := ((mem_primaryOrders S p b).mp hb).2
      rw [hi, hj, Nat.log_pow hp.one_lt, Nat.log_pow hp.one_lt] at hab
      rw [hi, hj, hab]
  simpa only [card_range] using hle
theorem primary_exponent_bound (S : Finset ℕ) (m : ℕ → ℕ) (p e k N : ℕ) (hp : p.Prime)
    (hmax : ∀ n ∈ S, n ≤ N) (hm : ∀ n ∈ S, m n ≤ k)
    (hglobal : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
      shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n)
    (T : ℝ) (hT : 0 ≤ T) (hroot : (m 1 : ℝ) ≤ T)
    (hbound : ∀ n ∈ primaryOrders S p, n ≠ 1 → (n : ℝ) * m n ≤ T) :
    (e : ℝ) ≤
      (((Nat.log p N : ℝ) + 1) * ((Nat.log p N : ℝ) + 5) * T) / ((p - 1 : ℕ) : ℝ) +
        ((Nat.log p N : ℝ) + 1) * ((Nat.log p k : ℝ) + 1) := by
  let A := Nat.log p N
  let W : ℝ := (Nat.log p k : ℝ) + 1
  let b : ℝ := (p - 1 : ℕ)
  let H : ℝ := ((A : ℝ) + 5) * T + b * W
  have hb : 0 < b := by dsimp [b]; exact_mod_cast (by have := hp.two_le; omega : 0 < p - 1)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hlocal := primary_local_scaling_bound S m p e k hp hm hglobal
  have hlocalR : b * (e : ℝ) ≤ ∑ n ∈ primaryOrders S p, if n = 1 then
      3 * (m n : ℝ) + b * W else b * (((Nat.log p n : ℝ) + 2) * (m n : ℝ) + W) := by
    dsimp only [b, W]
    exact_mod_cast hlocal
  have hterm : ∀ n ∈ primaryOrders S p,
      (if n = 1 then 3 * (m n : ℝ) + b * W else
        b * (((Nat.log p n : ℝ) + 2) * (m n : ℝ) + W)) ≤ H := by
    intro n hn
    by_cases hn1 : n = 1
    · rw [ite_eq_left hn1, hn1]
      dsimp only [H]
      have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
      nlinarith
    · rw [ite_eq_right hn1]
      have hpn : p ≤ n := primary_order_ge_prime S p n hp hn hn1
      have hbn : b ≤ (n : ℝ) := by
        dsimp [b]
        exact_mod_cast (Nat.sub_le p 1).trans hpn
      have hmul : b * (m n : ℝ) ≤ T :=
        (mul_le_mul_of_nonneg_right hbn (Nat.cast_nonneg _)).trans (hbound n hn hn1)
      have hlog : (Nat.log p n : ℝ) ≤ A := by
        exact_mod_cast Nat.log_mono_right (hmax n ((mem_primaryOrders S p n).mp hn).1)
      have hstep : ((Nat.log p n : ℝ) + 2) * (b * (m n : ℝ)) ≤ ((A : ℝ) + 2) * T := by
        exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith) hT)
      dsimp only [H]
      nlinarith
  have hsum : (∑ n ∈ primaryOrders S p, if n = 1 then
      3 * (m n : ℝ) + b * W else b * (((Nat.log p n : ℝ) + 2) * (m n : ℝ) + W)) ≤
        ((primaryOrders S p).card : ℝ) * H := by
    calc
      _ ≤ ∑ _n ∈ primaryOrders S p, H := sum_le_sum hterm
      _ = _ := by simp
  have hcard : ((primaryOrders S p).card : ℝ) ≤ (A : ℝ) + 1 := by
    exact_mod_cast primaryOrders_card_le_log S p N hp hmax
  have htotal : b * (e : ℝ) ≤ ((A : ℝ) + 1) * H :=
    (hlocalR.trans hsum).trans (mul_le_mul_of_nonneg_right hcard hH)
  have hbp : ((p - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hb
  calc
    (e : ℝ) ≤ (((A : ℝ) + 1) * H) / b := (le_div_iff₀ hb).mpr (by nlinarith)
    _ = _ := by
      dsimp [H, b, W, A]
      field_simp [hbp]
end E345Port
end
section
namespace E345Port
open Finset
theorem power_dvd_factorial_of_mul_le (p e M : ℕ) (hp : 0 < p) (hpe : p * e ≤ M) :
    p ^ e ∣ M.factorial := by
  have hfirst : p ^ e ∣ p.factorial ^ e :=
    pow_dvd_pow_of_dvd (Nat.dvd_factorial hp le_rfl) e
  have hsecond : p.factorial ^ e ∣ (p * e).factorial := by
    simpa only [prod_const, card_range, sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm] using
      Nat.prod_factorial_dvd_factorial_sum (range e) (fun _ => p)
  exact hfirst.trans (hsecond.trans (Nat.factorial_dvd_factorial hpe))
theorem prime_scaled_exponent_bound (p e : ℕ) (hp : p.Prime)
    (A B T : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hpT : (p : ℝ) ≤ T)
    (he : (e : ℝ) ≤ A * T / ((p - 1 : ℕ) : ℝ) + B) :
    (p : ℝ) * e ≤ (2 * A + B) * T := by
  have hb : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by have := hp.two_le; omega : 0 < p - 1)
  have hp2 : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by have := hp.two_le; omega : p ≤ 2 * (p - 1))
  have hratio : (p : ℝ) / ((p - 1 : ℕ) : ℝ) ≤ 2 :=
    (div_le_iff₀ hb).mpr hp2
  calc
    (p : ℝ) * e ≤ p * (A * T / ((p - 1 : ℕ) : ℝ) + B) :=
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg p)
    _ = ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) * (A * T) + p * B := by ring
    _ ≤ 2 * (A * T) + T * B := add_le_add
      (mul_le_mul_of_nonneg_right hratio (mul_nonneg hA hT))
      (mul_le_mul_of_nonneg_right hpT hB)
    _ = (2 * A + B) * T := by ring
def conductorCoefficient (N k : ℕ) : ℝ :=
  2 * (((Nat.log 2 N : ℝ) + 1) * ((Nat.log 2 N : ℝ) + 5)) +
    ((Nat.log 2 N : ℝ) + 1) * ((Nat.log 2 k : ℝ) + 1)
theorem conductorCoefficient_ge_one (N k : ℕ) : 1 ≤ conductorCoefficient N k := by
  have hN : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ Nat.log 2 k := Nat.cast_nonneg _
  unfold conductorCoefficient
  nlinarith [sq_nonneg (Nat.log 2 N : ℝ), mul_nonneg hN hk]
theorem primary_uniform_exponent_bound (S : Finset ℕ) (m : ℕ → ℕ)
    (p e k N : ℕ) (hp : p.Prime)
    (hmax : ∀ n ∈ S, n ≤ N) (hm : ∀ n ∈ S, m n ≤ k)
    (hglobal : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
      shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n)
    (T : ℝ) (hT : 0 ≤ T) (hroot : (m 1 : ℝ) ≤ T)
    (hbound : ∀ n ∈ primaryOrders S p, n ≠ 1 → (n : ℝ) * m n ≤ T) :
    (e : ℝ) ≤
      (((Nat.log 2 N : ℝ) + 1) * ((Nat.log 2 N : ℝ) + 5) * T) /
        ((p - 1 : ℕ) : ℝ) +
      ((Nat.log 2 N : ℝ) + 1) * ((Nat.log 2 k : ℝ) + 1) := by
  have hN : (Nat.log p N : ℝ) ≤ Nat.log 2 N := by
    exact_mod_cast Nat.log_anti_left (by decide : 1 < 2) hp.two_le
  have hk : (Nat.log p k : ℝ) ≤ Nat.log 2 k := by
    exact_mod_cast Nat.log_anti_left (by decide : 1 < 2) hp.two_le
  have hA : ((Nat.log p N : ℝ) + 1) * ((Nat.log p N : ℝ) + 5) ≤
      ((Nat.log 2 N : ℝ) + 1) * ((Nat.log 2 N : ℝ) + 5) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hB : ((Nat.log p N : ℝ) + 1) * ((Nat.log p k : ℝ) + 1) ≤
      ((Nat.log 2 N : ℝ) + 1) * ((Nat.log 2 k : ℝ) + 1) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  exact (primary_exponent_bound S m p e k N hp hmax hm hglobal T hT hroot hbound).trans
    (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA hT)
      (Nat.cast_nonneg (p - 1))) hB)
end E345Port
end
section
namespace E345Port
def divisorCount (n : ℕ) : ℕ := n.divisors.card
theorem sum_divisorCount (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, divisorCount n) =
      ∑ n ∈ Finset.Ioc 0 N, N / n := by
  simpa only [divisorCount, ArithmeticFunction.sigma_zero_apply] using
    ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div N
theorem harmonic_eq_sum_Ioc (N : ℕ) :
    harmonic N = ∑ n ∈ Finset.Ioc 0 N, (n : ℚ)⁻¹ := by
  rw [harmonic, Finset.range_eq_Ico,
    Finset.sum_Ico_add' (fun n : ℕ => (n : ℚ)⁻¹) 0 N (c := 1)]
  have hset : Finset.Ico 1 (N + 1) = Finset.Ioc 0 N := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  simp only [zero_add, hset]
theorem sum_divisorCount_le_harmonic (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, (divisorCount n : ℚ)) ≤ (N : ℚ) * harmonic N := by
  calc
    (∑ n ∈ Finset.Ioc 0 N, (divisorCount n : ℚ)) =
        ((∑ n ∈ Finset.Ioc 0 N, divisorCount n : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
    _ = ((∑ n ∈ Finset.Ioc 0 N, N / n : ℕ) : ℚ) :=
      congrArg (fun m : ℕ => (m : ℚ)) (sum_divisorCount N)
    _ = ∑ n ∈ Finset.Ioc 0 N, ((N / n : ℕ) : ℚ) := by rw [Nat.cast_sum]
    _ ≤ ∑ n ∈ Finset.Ioc 0 N, (N : ℚ) / (n : ℚ) :=
      Finset.sum_le_sum (fun _ _ => Nat.cast_div_le)
    _ = (N : ℚ) * ∑ n ∈ Finset.Ioc 0 N, (n : ℚ)⁻¹ := by
      rw [Finset.mul_sum]
      simp only [div_eq_mul_inv]
    _ = (N : ℚ) * harmonic N := by rw [harmonic_eq_sum_Ioc]
end E345Port
end
section
namespace E345Port
theorem exists_simultaneous_bound {ι κ : Type*}
    (I : Finset ι) (S : Finset κ) (hS : S.Nonempty)
    (w : ι → κ → ℚ) (M B : ℚ)
    (hw : ∀ i ∈ I, ∀ k ∈ S, 0 ≤ w i k)
    (hm : ∀ i ∈ I, ∑ k ∈ S, w i k ≤ M)
    (hbudget : (I.card : ℚ) * M ≤ (S.card : ℚ) * B) :
    ∃ k ∈ S, ∀ i ∈ I, w i k ≤ B := by
  classical
  by_contra hnone
  push Not at hnone
  have hbad : ∀ k ∈ S, B < ∑ i ∈ I, w i k := by
    intro k hk
    obtain ⟨i, hi, hlt⟩ := hnone k hk
    exact hlt.trans_le (Finset.single_le_sum (fun j hj => hw j hj k hk) hi)
  obtain ⟨k₀, hk₀⟩ := hS
  have hstrict : (∑ k ∈ S, B) < ∑ k ∈ S, ∑ i ∈ I, w i k :=
    Finset.sum_lt_sum (fun k hk => (hbad k hk).le) ⟨k₀, hk₀, hbad k₀ hk₀⟩
  have hupper : (∑ k ∈ S, ∑ i ∈ I, w i k) ≤ (I.card : ℚ) * M := by
    rw [Finset.sum_comm]
    calc
      (∑ i ∈ I, ∑ k ∈ S, w i k) ≤ ∑ i ∈ I, M :=
        Finset.sum_le_sum (fun i hi => hm i hi)
      _ = (I.card : ℚ) * M := by simp
  have hlower : (S.card : ℚ) * B < ∑ k ∈ S, ∑ i ∈ I, w i k := by
    simpa using hstrict
  exact (not_lt_of_ge hbudget) (hlower.trans_le hupper)
theorem exists_simultaneous_weighted_bound {ι κ : Type*}
    (I : Finset ι) (S : Finset κ) (hS : S.Nonempty)
    (A : ι → κ → ℚ) (d : ι → ℚ) (M B : ℚ)
    (hd : ∀ i ∈ I, 0 < d i)
    (hA : ∀ i ∈ I, ∀ k ∈ S, 0 ≤ A i k)
    (hm : ∀ i ∈ I, ∑ k ∈ S, A i k ≤ M * d i)
    (hbudget : (I.card : ℚ) * M ≤ (S.card : ℚ) * B) :
    ∃ k ∈ S, ∀ i ∈ I, A i k ≤ B * d i := by
  obtain ⟨k, hk, hbound⟩ :=
    exists_simultaneous_bound I S hS (fun i k => A i k / d i) M B
      (fun i hi k hk => div_nonneg (hA i hi k hk) (hd i hi).le)
      (fun i hi => by
        rw [← Finset.sum_div]
        exact (div_le_iff₀ (hd i hi)).mpr (hm i hi)) hbudget
  exact ⟨k, hk, fun i hi => (div_le_iff₀ (hd i hi)).mp (hbound i hi)⟩
end E345Port
end
section
namespace E345Port
theorem translated_sum_le (S U : Finset ℤ) (f : ℤ → ℚ) (t : ℤ)
    (hsub : ∀ k ∈ S, k - t ∈ U) (hf : ∀ u ∈ U, 0 ≤ f u) :
    (∑ k ∈ S, f (k - t)) ≤ ∑ u ∈ U, f u := by
  classical
  have hinj : ∀ a ∈ S, ∀ b ∈ S, a - t = b - t → a = b := by
    intro a _ b _ h
    omega
  have himage : S.image (fun k => k - t) ⊆ U := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    exact hsub k hk
  calc
    (∑ k ∈ S, f (k - t)) = ∑ u ∈ S.image (fun k => k - t), f u :=
      (Finset.sum_image hinj).symm
    _ ≤ ∑ u ∈ U, f u :=
      Finset.sum_le_sum_of_subset_of_nonneg himage (fun u hu _ => hf u hu)
theorem translated_sum_le_support (S U : Finset ℤ) (f : ℤ → ℚ) (t : ℤ)
    (hzero : ∀ z : ℤ, z ∉ U → f z = 0) (hf : ∀ z : ℤ, 0 ≤ f z) :
    (∑ k ∈ S, f (k - t)) ≤ ∑ u ∈ U, f u := by
  classical
  let V := S.image (fun k => k - t)
  have heq : (∑ u ∈ U, f u) = ∑ u ∈ U ∪ V, f u :=
    Finset.sum_subset Finset.subset_union_left (fun z _ hz => hzero z hz)
  have hsub : ∀ k ∈ S, k - t ∈ U ∪ V := by
    intro k hk
    exact Finset.mem_union_right U (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
  rw [heq]
  exact translated_sum_le S (U ∪ V) f t hsub (fun z _ => hf z)
theorem sum_backward_prefix_le_support (S U T : Finset ℤ) (f : ℤ → ℚ)
    (hzero : ∀ z : ℤ, z ∉ U → f z = 0) (hf : ∀ z : ℤ, 0 ≤ f z) :
    (∑ k ∈ S, ∑ t ∈ T, f (k - t)) ≤
      (T.card : ℚ) * ∑ u ∈ U, f u := by
  rw [Finset.sum_comm]
  calc
    (∑ t ∈ T, ∑ k ∈ S, f (k - t)) ≤ ∑ _t ∈ T, ∑ u ∈ U, f u :=
      Finset.sum_le_sum (fun t _ => translated_sum_le_support S U f t hzero hf)
    _ = (T.card : ℚ) * ∑ u ∈ U, f u := by simp
theorem exists_simultaneous_backward_averages_support {ι : Type*}
    (I : Finset ι) (S U : Finset ℤ) (T : ι → Finset ℤ) (f : ℤ → ℚ)
    (hS : S.Nonempty) (hT : ∀ i ∈ I, (T i).Nonempty)
    (hzero : ∀ z : ℤ, z ∉ U → f z = 0)
    (hf : ∀ z : ℤ, 0 ≤ f z) (B : ℚ)
    (hbudget : (I.card : ℚ) * (∑ u ∈ U, f u) ≤ (S.card : ℚ) * B) :
    ∃ k ∈ S, ∀ i ∈ I,
      (∑ t ∈ T i, f (k - t)) ≤ B * ((T i).card : ℚ) := by
  apply exists_simultaneous_weighted_bound I S hS
    (fun i k => ∑ t ∈ T i, f (k - t)) (fun i => ((T i).card : ℚ))
    (∑ u ∈ U, f u) B
  · intro i hi
    exact_mod_cast Finset.card_pos.mpr (hT i hi)
  · intro i _ k _
    exact Finset.sum_nonneg (fun t _ => hf (k - t))
  · intro i _
    simpa [mul_comm] using sum_backward_prefix_le_support S U (T i) f hzero hf
  · exact hbudget
end E345Port
end
section
namespace E345Port
def divisorSupport (N : ℕ) : Finset ℤ :=
  (Finset.Ioc 0 N).image (fun n : ℕ => (n : ℤ))
def divisorWeight (N : ℕ) (z : ℤ) : ℚ :=
  if z ∈ divisorSupport N then (divisorCount z.toNat : ℚ) else 0
theorem divisorWeight_nonneg (N : ℕ) (z : ℤ) : 0 ≤ divisorWeight N z := by
  unfold divisorWeight
  split
  · exact Nat.cast_nonneg _
  · exact le_refl 0
theorem divisorWeight_zero (N : ℕ) (z : ℤ) (hz : z ∉ divisorSupport N) :
    divisorWeight N z = 0 := by
  simp [divisorWeight, hz]
theorem divisorWeight_nat {N n : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    divisorWeight N (n : ℤ) = (divisorCount n : ℚ) := by
  have hm : (n : ℤ) ∈ divisorSupport N :=
    Finset.mem_image.mpr ⟨n, Finset.mem_Ioc.mpr ⟨hn, hN⟩, rfl⟩
  simp [divisorWeight, hm]
theorem sum_divisorWeight (N : ℕ) :
    (∑ z ∈ divisorSupport N, divisorWeight N z) =
      ∑ n ∈ Finset.Ioc 0 N, (divisorCount n : ℚ) := by
  rw [divisorSupport, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro n hn
    exact divisorWeight_nat (Finset.mem_Ioc.mp hn).1 (Finset.mem_Ioc.mp hn).2
  · intro a _ b _ hab
    exact Int.ofNat_injective hab
theorem sum_divisorWeight_le (N : ℕ) :
    (∑ z ∈ divisorSupport N, divisorWeight N z) ≤ (N : ℚ) * harmonic N := by
  rw [sum_divisorWeight]
  exact sum_divisorCount_le_harmonic N
end E345Port
end
section
namespace E345Port
theorem dyadic_cover_below {d L : ℕ} (hd : 0 < d) (hL : d < 2 ^ L) :
    ∃ i : ℕ, i ≤ L ∧ d ≤ 2 ^ i ∧ 2 ^ i ≤ 2 * d := by
  let i := Nat.log 2 d + 1
  have hlog : Nat.log 2 d < L :=
    (Nat.log_lt_iff_lt_pow (by decide) (Nat.ne_of_gt hd)).mpr hL
  have hlo : d < 2 ^ i :=
    (Nat.log_lt_iff_lt_pow (by decide) (Nat.ne_of_gt hd)).mp (Nat.lt_succ_self _)
  have hbase : 2 ^ Nat.log 2 d ≤ d :=
    Nat.pow_le_of_le_log (Nat.ne_of_gt hd) le_rfl
  refine ⟨i, ?_, hlo.le, ?_⟩
  · dsimp [i]
    omega
  · calc
      2 ^ i = 2 * 2 ^ Nat.log 2 d := by simp [i, pow_succ, mul_comm]
      _ ≤ 2 * d := Nat.mul_le_mul_left 2 hbase
def backwardPrefix (f : ℤ → ℚ) (k : ℤ) (d : ℕ) : ℚ :=
  ∑ t ∈ Finset.range d, f (k - (t : ℤ) - 1)
theorem backwardPrefix_mono (f : ℤ → ℚ) (hf : ∀ z, 0 ≤ f z)
    (k : ℤ) {d D : ℕ} (h : d ≤ D) :
    backwardPrefix f k d ≤ backwardPrefix f k D := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
  intro t _ _
  exact hf _
theorem backwardPrefix_bound_of_dyadic (f : ℤ → ℚ) (hf : ∀ z, 0 ≤ f z)
    (k : ℤ) (L : ℕ) (B : ℚ) (hB : 0 ≤ B)
    (hgood : ∀ i : ℕ, i ≤ L → backwardPrefix f k (2 ^ i) ≤ (2 ^ i : ℕ) * B)
    {d : ℕ} (hd : 0 < d) (hlen : d < 2 ^ L) :
    backwardPrefix f k d ≤ 2 * (d : ℚ) * B := by
  obtain ⟨i, hi, hlow, hhigh⟩ := dyadic_cover_below hd hlen
  have hc : ((2 ^ i : ℕ) : ℚ) ≤ 2 * (d : ℚ) := by exact_mod_cast hhigh
  calc
    backwardPrefix f k d ≤ backwardPrefix f k (2 ^ i) :=
      backwardPrefix_mono f hf k hlow
    _ ≤ ((2 ^ i : ℕ) : ℚ) * B := hgood i hi
    _ ≤ 2 * (d : ℚ) * B := mul_le_mul_of_nonneg_right hc hB
end E345Port
end
section
namespace E345Port
def degreeInterval (Y : ℕ) : Finset ℤ :=
  (Finset.range (Y + 1)).image (fun n => ((Y + n : ℕ) : ℤ))
def dyadicShifts (i : ℕ) : Finset ℤ :=
  (Finset.range (2 ^ i)).image (fun n : ℕ => (n : ℤ) + 1)
theorem degreeInterval_card (Y : ℕ) : (degreeInterval Y).card = Y + 1 := by
  rw [degreeInterval, Finset.card_image_of_injective, Finset.card_range]
  intro a b hab
  exact Nat.add_left_cancel (Int.ofNat_injective hab)
theorem degreeInterval_nonempty (Y : ℕ) : (degreeInterval Y).Nonempty := by
  refine ⟨(Y : ℤ), Finset.mem_image.mpr ⟨0, ?_, ?_⟩⟩
  · exact Finset.mem_range.mpr (Nat.succ_pos Y)
  · simp
theorem dyadicShifts_card (i : ℕ) : (dyadicShifts i).card = 2 ^ i := by
  rw [dyadicShifts, Finset.card_image_of_injective, Finset.card_range]
  intro a b hab
  exact Int.ofNat_injective (add_right_cancel hab)
theorem dyadicShifts_nonempty (i : ℕ) : (dyadicShifts i).Nonempty := by
  apply Finset.card_pos.mp
  rw [dyadicShifts_card]
  exact pow_pos (by decide) i
theorem sum_dyadicShifts (f : ℤ → ℚ) (k : ℤ) (i : ℕ) :
    (∑ t ∈ dyadicShifts i, f (k - t)) = backwardPrefix f k (2 ^ i) := by
  rw [dyadicShifts, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro t _
    congr 1
    omega
  · intro a _ b _ hab
    exact Int.ofNat_injective (add_right_cancel hab)
theorem harmonic_nonneg (N : ℕ) : 0 ≤ harmonic N :=
  Finset.sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
theorem exists_good_dyadic_degree (Y L : ℕ) :
    ∃ k ∈ degreeInterval Y, ∀ i : ℕ, i ≤ L →
      backwardPrefix (divisorWeight (2 * Y)) k (2 ^ i) ≤
        (2 * ((L + 1 : ℕ) : ℚ) * harmonic (2 * Y)) * ((2 ^ i : ℕ) : ℚ) := by
  let B : ℚ := 2 * ((L + 1 : ℕ) : ℚ) * harmonic (2 * Y)
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg (by decide) (Nat.cast_nonneg _)) (harmonic_nonneg _)
  have hbudget :
      ((Finset.range (L + 1)).card : ℚ) *
        (∑ u ∈ divisorSupport (2 * Y), divisorWeight (2 * Y) u) ≤
        ((degreeInterval Y).card : ℚ) * B := by
    rw [Finset.card_range, degreeInterval_card]
    calc
      ((L + 1 : ℕ) : ℚ) *
          (∑ u ∈ divisorSupport (2 * Y), divisorWeight (2 * Y) u) ≤
          ((L + 1 : ℕ) : ℚ) * ((2 * Y : ℕ) : ℚ) * harmonic (2 * Y) := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left
          (sum_divisorWeight_le (2 * Y)) (Nat.cast_nonneg (L + 1))
      _ = (Y : ℚ) * B := by dsimp [B]; push_cast; ring
      _ ≤ ((Y + 1 : ℕ) : ℚ) * B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ Y) hB
  obtain ⟨k, hk, hgood⟩ := exists_simultaneous_backward_averages_support
    (Finset.range (L + 1)) (degreeInterval Y) (divisorSupport (2 * Y))
    dyadicShifts (divisorWeight (2 * Y)) (degreeInterval_nonempty Y)
    (fun i _ => dyadicShifts_nonempty i) (divisorWeight_zero (2 * Y))
    (divisorWeight_nonneg (2 * Y)) B hbudget
  refine ⟨k, hk, ?_⟩
  intro i hi
  have h := hgood i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  simpa only [sum_dyadicShifts, dyadicShifts_card] using h
theorem exists_good_prefix_degree (Y L : ℕ) :
    ∃ k ∈ degreeInterval Y, ∀ d : ℕ, 0 < d → d < 2 ^ L →
      backwardPrefix (divisorWeight (2 * Y)) k d ≤
        4 * (d : ℚ) * ((L + 1 : ℕ) : ℚ) * harmonic (2 * Y) := by
  obtain ⟨k, hk, hgood⟩ := exists_good_dyadic_degree Y L
  refine ⟨k, hk, ?_⟩
  intro d hd hlen
  have hB : 0 ≤ (2 * ((L + 1 : ℕ) : ℚ) * harmonic (2 * Y)) :=
    mul_nonneg (mul_nonneg (by decide) (Nat.cast_nonneg _)) (harmonic_nonneg _)
  have h := backwardPrefix_bound_of_dyadic (divisorWeight (2 * Y))
    (divisorWeight_nonneg (2 * Y)) k L
    (2 * ((L + 1 : ℕ) : ℚ) * harmonic (2 * Y)) hB
    (fun i hi => by simpa only [mul_comm] using hgood i hi) hd hlen
  convert! h using 1; ring
theorem exists_good_degree (Y : ℕ) (hY : 0 < Y) :
    ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧
      ∀ d : ℕ, 0 < d → d < k →
        (∑ t ∈ Finset.range d, (divisorCount (k - t - 1) : ℚ)) ≤
          4 * (d : ℚ) * ((Nat.log 2 (2 * Y) + 2 : ℕ) : ℚ) * harmonic (2 * Y) := by
  let L := Nat.log 2 (2 * Y) + 1
  have hlen : 2 * Y < 2 ^ L :=
    (Nat.log_lt_iff_lt_pow (by decide) (by omega : 2 * Y ≠ 0)).mp
      (Nat.lt_succ_self _)
  obtain ⟨k, hk, hgood⟩ := exists_good_prefix_degree Y L
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
  have hnY : n ≤ Y := by
    have := Finset.mem_range.mp hn
    omega
  refine ⟨Y + n, by omega, by omega, ?_⟩
  intro d hd hdk
  have hdlen : d < 2 ^ L := by omega
  have hraw := hgood d hd hdlen
  have heq :
      backwardPrefix (divisorWeight (2 * Y)) ((Y + n : ℕ) : ℤ) d =
        ∑ t ∈ Finset.range d, (divisorCount (Y + n - t - 1) : ℚ) := by
    apply Finset.sum_congr rfl
    intro t ht
    have htd : t < d := Finset.mem_range.mp ht
    have hpos : 0 < Y + n - t - 1 := by omega
    have hle : Y + n - t - 1 ≤ 2 * Y := by omega
    have hz :
        ((Y + n : ℕ) : ℤ) - (t : ℤ) - 1 =
          ((Y + n - t - 1 : ℕ) : ℤ) := by omega
    rw [hz]
    exact divisorWeight_nat hpos hle
  rw [heq] at hraw
  simpa [L, Nat.add_assoc] using hraw
end E345Port
end
section
namespace E345Port
theorem shiftedPrimes_card_le_divisorCount {h : ℕ} (hh : 0 < h) :
    (shiftedPrimes h).card ≤ divisorCount h := by
  classical
  have hinj : Set.InjOn (fun p : ℕ => p - 1) (↑(shiftedPrimes h) : Set ℕ) := by
    intro a ha b hb he
    have ha2 := (Finset.mem_filter.mp ha).2.1.two_le
    have hb2 := (Finset.mem_filter.mp hb).2.1.two_le
    dsimp only at he
    omega
  have hsub : (shiftedPrimes h).image (fun p => p - 1) ⊆ h.divisors := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hp).2.2, Nat.ne_of_gt hh⟩
  calc
    (shiftedPrimes h).card =
        ((shiftedPrimes h).image (fun p => p - 1)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ h.divisors.card := Finset.card_le_card hsub
    _ = divisorCount h := rfl
theorem shiftedPrimeProduct_le {h : ℕ} (hh : 0 < h) :
    shiftedPrimeProduct h ≤ (h + 1) ^ divisorCount h := by
  have hprod : shiftedPrimeProduct h ≤ (h + 1) ^ (shiftedPrimes h).card := by
    calc
      shiftedPrimeProduct h ≤ ∏ _p ∈ shiftedPrimes h, (h + 1) := by
        change (∏ p ∈ shiftedPrimes h, p) ≤ ∏ _p ∈ shiftedPrimes h, (h + 1)
        apply Finset.prod_le_prod'
        intro p hp
        have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
        omega
      _ = (h + 1) ^ (shiftedPrimes h).card := by simp
  exact hprod.trans (Nat.pow_le_pow_right (by omega)
    (shiftedPrimes_card_le_divisorCount hh))
theorem reductionModulus_le_divisorEnvelope (k d : ℕ) (hd : d < k) :
    reductionModulus k d ≤
      (2 * k) ^ d * k ^ (∑ i ∈ Finset.range d, divisorCount (k - (i + 1))) := by
  have hpos :
      0 < ∏ i ∈ Finset.range d,
        2 * shiftedPrimeProduct (k - (i + 1)) * (k - (i + 1)) := by
    apply Finset.prod_pos
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact mul_pos (mul_pos (by decide) (shiftedPrimeProduct_pos _)) (by omega)
  calc
    reductionModulus k d ≤
        ∏ i ∈ Finset.range d,
          2 * shiftedPrimeProduct (k - (i + 1)) * (k - (i + 1)) :=
      Nat.le_of_dvd hpos (reductionModulus_dvd_shiftedPrimeBound k d hd)
    _ ≤ ∏ i ∈ Finset.range d, (2 * k) * k ^ divisorCount (k - (i + 1)) := by
      apply Finset.prod_le_prod'
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hh : 0 < k - (i + 1) := by omega
      have hb : k - (i + 1) + 1 ≤ k := by omega
      have hD := (shiftedPrimeProduct_le hh).trans
        (Nat.pow_le_pow_left hb (divisorCount (k - (i + 1))))
      calc
        2 * shiftedPrimeProduct (k - (i + 1)) * (k - (i + 1)) =
            2 * (shiftedPrimeProduct (k - (i + 1)) * (k - (i + 1))) := by ring
        _ ≤ 2 * (k ^ divisorCount (k - (i + 1)) * k) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul hD (by omega))
        _ = (2 * k) * k ^ divisorCount (k - (i + 1)) := by ring
    _ = (2 * k) ^ d * k ^ (∑ i ∈ Finset.range d, divisorCount (k - (i + 1))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      simp
theorem log_reductionModulus_le (k d : ℕ) (hd : d < k) :
    Real.log (reductionModulus k d : ℝ) ≤
      (d : ℝ) * Real.log ((2 * k : ℕ) : ℝ) +
        (∑ i ∈ Finset.range d, divisorCount (k - (i + 1)) : ℕ) * Real.log (k : ℝ) := by
  have hk : 0 < k := by omega
  have hg : 0 < (reductionModulus k d : ℝ) := by
    exact_mod_cast reductionModulus_pos hd
  have hbase : ((2 * k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (by decide) hk)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have henv :
      (reductionModulus k d : ℝ) ≤
        ((2 * k : ℕ) : ℝ) ^ d *
          (k : ℝ) ^ (∑ i ∈ Finset.range d, divisorCount (k - (i + 1))) := by
    exact_mod_cast reductionModulus_le_divisorEnvelope k d hd
  have hlog := Real.log_le_log hg henv
  rw [Real.log_mul (pow_ne_zero _ hbase) (pow_ne_zero _ hk'),
    Real.log_pow, Real.log_pow] at hlog
  exact hlog
end E345Port
end
section
namespace E345Port
theorem exists_good_reduction_degree (Y : ℕ) (hY : 0 < Y) :
    ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧ ∀ d : ℕ, 0 < d → d < k →
      Real.log (reductionModulus k d : ℝ) ≤
        (d : ℝ) * Real.log ((2 * k : ℕ) : ℝ) +
          (4 * (d : ℝ) * ((Nat.log 2 (2 * Y) + 2 : ℕ) : ℝ) *
            (harmonic (2 * Y) : ℝ)) * Real.log (k : ℝ) := by
  obtain ⟨k, hkY, hk2Y, hgood⟩ := exists_good_degree Y hY
  refine ⟨k, hkY, hk2Y, ?_⟩
  intro d hd hdk
  have hsumQ :
      ((∑ i ∈ Finset.range d, divisorCount (k - (i + 1)) : ℕ) : ℚ) ≤
        4 * (d : ℚ) * ((Nat.log 2 (2 * Y) + 2 : ℕ) : ℚ) * harmonic (2 * Y) := by
    simpa only [Nat.cast_sum, Nat.sub_sub] using hgood d hd hdk
  have hsumR :
      ((∑ i ∈ Finset.range d, divisorCount (k - (i + 1)) : ℕ) : ℝ) ≤
        4 * (d : ℝ) * ((Nat.log 2 (2 * Y) + 2 : ℕ) : ℝ) *
          (harmonic (2 * Y) : ℝ) := by exact_mod_cast hsumQ
  have hk : 0 < k := hY.trans_le hkY
  have hlogk : 0 ≤ Real.log (k : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hk)
  exact (log_reductionModulus_le k d hdk).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsumR hlogk))
end E345Port
end
section
namespace E345Port
theorem dvd_reductionModulus_self (q k : ℕ) : q ∣ reductionModulus k k := by
  rw [dvd_reductionModulus_iff]
  intro j hj
  rw [powerCoefficient_eq_zero hj]
  exact dvd_zero q
theorem exists_reduction_degree (q k : ℕ) : ∃ d : ℕ, q ∣ reductionModulus k d :=
  ⟨k, dvd_reductionModulus_self q k⟩
def minimalReductionDegree (q k : ℕ) : ℕ := Nat.find (exists_reduction_degree q k)
theorem minimalReductionDegree_spec (q k : ℕ) :
    q ∣ reductionModulus k (minimalReductionDegree q k) :=
  Nat.find_spec (exists_reduction_degree q k)
theorem minimalReductionDegree_le {q k d : ℕ} (hd : q ∣ reductionModulus k d) :
    minimalReductionDegree q k ≤ d := Nat.find_min' (exists_reduction_degree q k) hd
theorem minimalReductionDegree_le_self (q k : ℕ) : minimalReductionDegree q k ≤ k :=
  minimalReductionDegree_le (dvd_reductionModulus_self q k)
theorem minimalReductionDegree_pos {q k : ℕ} (hq : 1 < q) (hk : 0 < k) :
    0 < minimalReductionDegree q k := by
  by_contra h
  have hz : minimalReductionDegree q k = 0 := by omega
  have hd := minimalReductionDegree_spec q k
  rw [hz, reductionModulus_zero hk] at hd
  have := Nat.dvd_one.mp hd
  omega
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem conductor_divisibility_of_heights (S : Finset ℕ) (m : ℕ → ℕ)
    (q k N M : ℕ) (h1 : 1 ∈ S) (hmax : ∀ n ∈ S, n ≤ N)
    (hm : ∀ n ∈ S, m n ≤ k)
    (hglobal : ∀ n, (q : ℤ) ∣
      shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n)
    (T : ℝ) (hT : 0 ≤ T) (hroot : (m 1 : ℝ) ≤ T)
    (hbound : ∀ p : ℕ, p.Prime →
      ∀ n ∈ primaryOrders S p, n ≠ 1 → (n : ℝ) * m n ≤ T)
    (hbudget : conductorCoefficient N k * T ≤ M) :
    q ∣ reductionModulus k M := by
  have hTM : T ≤ (M : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (conductorCoefficient_ge_one N k) hT
    have h' : T ≤ conductorCoefficient N k * T := by simpa only [one_mul] using h
    exact h'.trans hbudget
  have hrootM : m 1 ≤ M := by exact_mod_cast hroot.trans hTM
  apply (Nat.dvd_iff_prime_pow_dvd_dvd (reductionModulus k M) q).mpr
  intro p e hp hpeq
  have hpeqZ : ((p ^ e : ℕ) : ℤ) ∣ (q : ℤ) := by exact_mod_cast hpeq
  have hpe : ∀ n, ((p ^ e : ℕ) : ℤ) ∣
      shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n :=
    fun n => hpeqZ.trans (hglobal n)
  by_cases hpT : (p : ℝ) ≤ T
  · have he := primary_uniform_exponent_bound S m p e k N hp hmax hm hpe
      T hT hroot (hbound p hp)
    have hscaled := prime_scaled_exponent_bound p e hp
      (((Nat.log 2 N : ℝ) + 1) * ((Nat.log 2 N : ℝ) + 5))
      (((Nat.log 2 N : ℝ) + 1) * ((Nat.log 2 k : ℝ) + 1)) T
      (by positivity) (by positivity) hT hpT he
    have hpeM : p * e ≤ M := by
      have h : (p : ℝ) * e ≤ (M : ℝ) := hscaled.trans hbudget
      exact_mod_cast h
    exact (power_dvd_factorial_of_mul_le p e M hp.pos hpeM).trans
      (factorial_dvd_reductionModulus k M)
  · have hlarge := large_prime_power_reduction S m p e k hp h1 T
      (lt_of_not_ge hpT) (hbound p hp) hpe
    by_cases hm0 : m 1 = 0
    · rw [hlarge.1 hm0]
      exact one_dvd _
    · exact (hlarge.2 (Nat.pos_of_ne_zero hm0)).trans
        (reductionModulus_mono_dvd k ((Nat.sub_le (m 1) 1).trans hrootM))
theorem rational_error_conductor_divisibility (S : Finset ℕ) (m : ℕ → ℕ)
    (f : ℕ → ℚ) (g z : ℕ → ℤ) (P : ℚ[X]) (q u k N M : ℕ)
    (hq : 0 < q) (hu : u.Coprime q)
    (hminimal : (cyclotomicProduct S m).map (Int.castRingHom ℚ) = minimalAnnihilator f)
    (hphase : ∀ n : ℕ, f n + (g n : ℚ) = P.eval (n : ℚ))
    (hscale : ∀ n, (z n : ℚ) = (q : ℚ) * f n)
    (hPmod : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
      (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k)
    (h1 : 1 ∈ S) (hmax : ∀ n ∈ S, n ≤ N) (hm : ∀ n ∈ S, m n ≤ k)
    (T : ℝ) (hT : 0 ≤ T) (hroot : (m 1 : ℝ) ≤ T)
    (hbound : ∀ p : ℕ, p.Prime →
      ∀ n ∈ primaryOrders S p, n ≠ 1 → (n : ℝ) * m n ≤ T)
    (hbudget : conductorCoefficient N k * T ≤ M) :
    q ∣ reductionModulus k M :=
  conductor_divisibility_of_heights S m q k N M h1 hmax hm
    (rational_error_annihilator_mod_power S m f g z P q u k hq hu hminimal hphase hscale hPmod)
    T hT hroot hbound hbudget
end E345Port
end
section
namespace E345Port
open Finset
noncomputable def energyHeightConstant (N : ℕ) (E : ℝ) : ℝ :=
  max 0 (Real.log E - Real.log (Real.pi / (64 * (N : ℝ))))
noncomputable def windowHeightBudget (N J q L : ℕ) (E : ℝ) : ℝ :=
  max 0 (max
    ((energyHeightConstant N E + 2 * Real.log q + 4 * (J : ℝ) * Real.log N) / Real.log L)
    (((N : ℝ) * energyHeightConstant N E + 8 * (J : ℝ) * Real.log N) / Real.log L))
theorem windowHeightBudget_nonneg (N J q L : ℕ) (E : ℝ) :
    0 ≤ windowHeightBudget N J q L E := le_max_left _ _
theorem weighted_primePower_height_bound (N J L t m : ℕ) (ht : 0 < t) (htN : t ≤ N)
    (hL : (16 : ℝ) ≤ L) (E : ℝ)
    (hm : (m : ℝ) ≤
      (Real.log E + 8 * ((J : ℝ) / t) * Real.log N -
        Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L) :
    (t : ℝ) * m ≤
      ((N : ℝ) * energyHeightConstant N E + 8 * (J : ℝ) * Real.log N) / Real.log L := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hlog : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
  have htNR : (t : ℝ) ≤ N := by exact_mod_cast htN
  have hC : Real.log E - Real.log (Real.pi / (64 * (N : ℝ))) ≤ energyHeightConstant N E :=
    le_max_right _ _
  have hC0 : 0 ≤ energyHeightConstant N E := le_max_left _ _
  have hprod : (t : ℝ) * (Real.log E - Real.log (Real.pi / (64 * (N : ℝ)))) ≤
      (N : ℝ) * energyHeightConstant N E :=
    (mul_le_mul_of_nonneg_left hC htR.le).trans (mul_le_mul_of_nonneg_right htNR hC0)
  calc
    (t : ℝ) * m ≤ t * ((Real.log E + 8 * ((J : ℝ) / t) * Real.log N -
        Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L) :=
      mul_le_mul_of_nonneg_left hm htR.le
    _ = ((t : ℝ) * (Real.log E - Real.log (Real.pi / (64 * (N : ℝ)))) +
        8 * (J : ℝ) * Real.log N) / Real.log L := by
      field_simp [ne_of_gt htR, ne_of_gt hlog]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hlog.le
theorem height_bounds_to_uniform (N J q L : ℕ) (m : ℕ → ℕ)
    (hL : (16 : ℝ) ≤ L) (E : ℝ)
    (hprime : ∀ p a : ℕ, p.Prime → p ^ (a + 1) ∈ Icc 1 N → 0 < m (p ^ (a + 1)) →
      (m (p ^ (a + 1)) : ℝ) ≤
        (Real.log E + 8 * ((J : ℝ) / (p ^ (a + 1) : ℕ)) * Real.log N -
          Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L)
    (hroot : 0 < m 1 → (m 1 : ℝ) ≤
      (Real.log E + 2 * Real.log q + 4 * (J : ℝ) * Real.log N -
        Real.log (Real.pi / (64 * (N : ℝ)))) / Real.log L) :
    (m 1 : ℝ) ≤ windowHeightBudget N J q L E ∧
      ∀ p : ℕ, p.Prime → ∀ n ∈ primaryOrders (Icc 1 N) p, n ≠ 1 →
        (n : ℝ) * m n ≤ windowHeightBudget N J q L E := by
  have hlog : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
  have hC : Real.log E - Real.log (Real.pi / (64 * (N : ℝ))) ≤ energyHeightConstant N E :=
    le_max_right _ _
  constructor
  · by_cases hm : m 1 = 0
    · rw [hm, Nat.cast_zero]
      exact windowHeightBudget_nonneg _ _ _ _ _
    · calc
        (m 1 : ℝ) ≤ _ := hroot (Nat.pos_of_ne_zero hm)
        _ ≤ (energyHeightConstant N E + 2 * Real.log q + 4 * (J : ℝ) * Real.log N) / Real.log L :=
          div_le_div_of_nonneg_right (by linarith) hlog.le
        _ ≤ windowHeightBudget N J q L E := (le_max_left _ _).trans (le_max_right _ _)
  · intro p hp n hn hn1
    by_cases hm : m n = 0
    · rw [hm, Nat.cast_zero, mul_zero]
      exact windowHeightBudget_nonneg _ _ _ _ _
    · obtain ⟨hnS, a, ha⟩ := (mem_primaryOrders (Icc 1 N) p n).mp hn
      cases a with
      | zero => simp only [pow_zero] at ha; exact False.elim (hn1 ha)
      | succ a =>
        rw [ha]
        have ht : p ^ (a + 1) ∈ Icc 1 N := by simpa only [ha] using hnS
        have hmt : 0 < m (p ^ (a + 1)) := by simpa only [ha] using Nat.pos_of_ne_zero hm
        exact (weighted_primePower_height_bound N J L (p ^ (a + 1)) (m (p ^ (a + 1)))
          (pow_pos hp.pos _) (mem_Icc.mp ht).2 hL E (hprime p a hp ht hmt)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
theorem flat_multiplicity_le_power_degree {N : ℕ} {w : ℕ → ℕ}
    (hw : AntitoneOn w (Set.Iio N)) (k : ℕ) (hk : 0 < k)
    (hMass : weightMass N w ≤ k + 1) (m : ℕ → ℕ)
    (hm : ∀ n ∈ Icc 1 N, m n ≤ rootSlots N w n) (hroot : m 1 ≤ k) :
    ∀ n ∈ Icc 1 N, m n ≤ k := by
  intro n hn
  by_cases hn1 : n = 1
  · simpa only [hn1] using hroot
  · have hn2 : 2 ≤ n := by have := (mem_Icc.mp hn).1; omega
    have hslots := rootSlots_mul_le_mass hw n
    have hbound := hm n hn
    nlinarith
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem rational_phase_window_reduction
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
    (hN : 1 ≤ N) (hMass : weightMass N w ≤ N)
    (k : ℕ) (hk : 0 < k) (hMassK : weightMass N w ≤ k + 1)
    (g : ℕ → ℤ) (P : ℚ[X]) (hdeg : P.natDegree < weightMass N w)
    (hg : shiftAction (flatPolynomial N w) g = 0)
    (q u : ℕ) (hq : 0 < q) (hu : u.Coprime q)
    (hInt : integerValuedPolynomial (C (q : ℚ) * P))
    (hPmod : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
      (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k)
    (a L : ℕ) (hL : (16 : ℝ) ≤ L)
    (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L)
    (E : ℝ)
    (hE : (∑ j ∈ range L,
      ‖((P.eval ((a + j : ℕ) : ℚ) - (g (a + j) : ℚ) : ℚ) : ℂ)‖ ^ 2) ≤ E)
    (M : ℕ)
    (hsmall : windowHeightBudget N (weightMass N w) q L E ≤ k)
    (hbudget : conductorCoefficient N k * windowHeightBudget N (weightMass N w) q L E ≤ M) :
    q ∣ reductionModulus k M ∧ minimalReductionDegree q k ≤ M ∧
      hasGlobalIntegerPolynomialReduction q k M := by
  let f : ℕ → ℚ := fun j => P.eval (j : ℚ) - (g j : ℚ)
  have hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ) := by
    intro j
    simp only [f, sub_add_cancel]
  obtain ⟨m, hm, hmin, hprime, hroot⟩ := exists_rational_phase_height_bounds
    hw hMass g P hdeg hg q hq hInt a L hL hlarge E hE
  have hheight := height_bounds_to_uniform N (weightMass N w) q L m hL E hprime hroot
  have hrootk : m 1 ≤ k := by exact_mod_cast hheight.1.trans hsmall
  have hmk := flat_multiplicity_le_power_degree hw k hk hMassK m hm hrootk
  obtain ⟨z, hz⟩ := exists_integer_error_multiple f g P hphase q hInt
  have hdiv : q ∣ reductionModulus k M :=
    rational_error_conductor_divisibility (Icc 1 N) m f g z P q u k N M hq hu hmin
      hphase hz hPmod (mem_Icc.mpr ⟨le_rfl, hN⟩)
      (fun n hn => (mem_Icc.mp hn).2) hmk
      (windowHeightBudget N (weightMass N w) q L E)
      (windowHeightBudget_nonneg _ _ _ _ _) hheight.1 hheight.2 hbudget
  exact ⟨hdiv, minimalReductionDegree_le hdiv,
    (hasGlobalIntegerPolynomialReduction_iff_dvd q k M).mpr hdiv⟩
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem exists_rational_reduction_phase (q u k d : ℕ) (hq : 0 < q)
    (hred : q ∣ reductionModulus k d) :
    ∃ P : ℚ[X], P.natDegree ≤ d ∧ integerValuedPolynomial (C (q : ℚ) * P) ∧
      ∀ n : ℤ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
        (q : ℤ) ∣ A - (u : ℤ) * n ^ k := by
  obtain ⟨R, hdegree, hInt, hmod⟩ :=
    (hasGlobalIntegerPolynomialReduction_iff_dvd q k d).mpr hred
  let P : ℚ[X] := C ((u : ℚ) / q) * R
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have hpoly : C (q : ℚ) * P = C (u : ℚ) * R := by
    dsimp only [P]
    rw [← mul_assoc, ← C_mul]
    congr 2
    field_simp
  have heval (n : ℤ) : (q : ℚ) * P.eval (n : ℚ) = (u : ℚ) * R.eval (n : ℚ) := by
    have h := congrArg (fun A : ℚ[X] => A.eval (n : ℚ)) hpoly
    simpa only [eval_mul, eval_C] using h
  refine ⟨P, ?_, ?_, ?_⟩
  · exact (natDegree_mul_le.trans (by simpa only [natDegree_C, zero_add] using hdegree))
  · rw [hpoly]
    intro n
    obtain ⟨z, hz⟩ := hInt n
    refine ⟨(u : ℤ) * z, ?_⟩
    simp only [eval_mul, eval_C, hz, Int.cast_mul, Int.cast_natCast]
  · intro n
    obtain ⟨z, hz, hdiv⟩ := hmod n
    refine ⟨(u : ℤ) * z, ?_, ?_⟩
    · simpa only [hz, Int.cast_mul, Int.cast_natCast] using heval n
    · have h := dvd_neg.mpr (dvd_mul_of_dvd_right hdiv (u : ℤ))
      convert! h using 1
      ring
theorem rational_phase_int_shift (P : ℚ[X]) (q u k n : ℕ) (hq : 0 < q)
    (hmod : ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
      (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k) :
    ∃ z : ℤ, P.eval (n : ℚ) = (u : ℚ) / q * (n : ℚ) ^ k + (z : ℚ) := by
  obtain ⟨A, hA, z, hz⟩ := hmod
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have hzQ : (A : ℚ) - (u : ℚ) * (n : ℚ) ^ k = (q : ℚ) * z := by exact_mod_cast hz
  refine ⟨z, ?_⟩
  apply (mul_left_cancel₀ hqQ)
  rw [hA]
  field_simp
  nlinarith
theorem sin_pi_sq_int_shift (x : ℝ) (z : ℤ) :
    Real.sin (Real.pi * (x + z)) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
  rw [show Real.pi * (x + z) = Real.pi * x + (z : ℝ) * Real.pi by ring,
    Real.sin_add_int_mul_pi, mul_pow]
  have hsign : ((-1 : ℝ) ^ z) ^ 2 = 1 := by
    change (((-1 : ℝ) ^ z) ^ (2 : ℤ)) = 1
    rw [← zpow_mul, Int.mul_comm z 2, zpow_mul]
    norm_num
  rw [hsign, one_mul]
theorem rational_phase_sineEnergy_eq_center (P : ℚ[X]) (q u k X : ℕ) (hq : 0 < q)
    (hmod : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
      (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k) :
    sineEnergy (fun n : ℕ => ((P.eval (n : ℚ) : ℚ) : ℝ)) X = centerEnergy k u q X := by
  unfold sineEnergy centerEnergy
  apply sum_congr rfl
  intro n _
  obtain ⟨z, hz⟩ := rational_phase_int_shift P q u k n hq (hmod n)
  have hzR : ((P.eval (n : ℚ) : ℚ) : ℝ) = (u : ℝ) / q * (n : ℝ) ^ k + (z : ℝ) := by
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_intCast] using congrArg (fun x : ℚ => (x : ℝ)) hz
  change Real.sin (Real.pi * ((P.eval (n : ℚ) : ℚ) : ℝ)) ^ 2 = _
  rw [hzR, sin_pi_sq_int_shift]
  unfold centerTerm
  congr 2
  ring
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem real_cast_flat_polynomial_annihilation (N : ℕ) (w : ℕ → ℕ) (P : ℚ[X])
    (hdeg : P.natDegree < weightMass N w) :
    shiftAction ((flatPolynomial N w).map (Int.castRingHom ℝ))
      (fun n : ℕ => ((P.eval (n : ℚ) : ℚ) : ℝ)) = 0 := by
  let φ : ℚ →+* ℝ := algebraMap ℚ ℝ
  have hmap : ((flatPolynomial N w).map (Int.castRingHom ℚ)).map φ =
      (flatPolynomial N w).map (Int.castRingHom ℝ) := by
    rw [Polynomial.map_map]
    congr 1
  have hrec := flatPolynomial_annihilates N w P hdeg
  funext n
  change shiftAction ((flatPolynomial N w).map (Int.castRingHom ℝ))
    (fun j : ℕ => φ (P.eval (j : ℚ))) n = 0
  rw [← hmap, shiftAction_map, congrFun hrec n]
  exact map_zero φ
theorem exists_reduced_phase_recurrence (N : ℕ) (w : ℕ → ℕ) (P : ℚ[X])
    (hdeg : P.natDegree < weightMass N w) (q u k X : ℕ) (hq : 0 < q)
    (hmod : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
      (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k)
    (hX : (flatPolynomial N w).natDegree ≤ X) :
    ∃ a L : ℕ, ∃ g : ℕ → ℤ,
      a + L ≤ X - (flatPolynomial N w).natDegree ∧
      ((X - (flatPolynomial N w).natDegree : ℕ) : ℝ) /
          (coefficientL1 (flatPolynomial N w) ^ 2 * centerEnergy k u q X / 4 + 1) - 1 ≤ (L : ℝ) ∧
      shiftAction (flatPolynomial N w) g = 0 ∧
      (∀ j < (flatPolynomial N w).natDegree + L,
        g (a + j) = round ((P.eval ((a + j : ℕ) : ℚ) : ℚ) : ℝ)) ∧
      (∑ j ∈ range ((flatPolynomial N w).natDegree + L),
        ‖((P.eval ((a + j : ℕ) : ℚ) - (g (a + j) : ℚ) : ℚ) : ℂ)‖ ^ 2)
        ≤ centerEnergy k u q X / 4 := by
  have hlead : (flatPolynomial N w).leadingCoeff ^ 2 = 1 := by
    rw [flatPolynomial_leadingCoeff, ← pow_mul, Nat.mul_comm (weightMass N w) 2, pow_mul]
    norm_num
  have hann := real_cast_flat_polynomial_annihilation N w P hdeg
  obtain ⟨a, L, g, ha, hL, hg, hmatch, henergy⟩ := exists_rounded_recurrence
    (flatPolynomial N w) (flatPolynomial_coeff_zero N w) hlead
    (fun n : ℕ => ((P.eval (n : ℚ) : ℚ) : ℝ))
    (X - (flatPolynomial N w).natDegree) X (by omega)
    (fun n _ => congrFun hann n)
  rw [rational_phase_sineEnergy_eq_center P q u k X hq hmod] at hL henergy
  refine ⟨a, L, g, ha, hL, hg, hmatch, ?_⟩
  convert! henergy using 1
  apply sum_congr rfl
  intro j _
  rw [Complex.norm_ratCast, sq_abs, Rat.cast_sub, Rat.cast_intCast]
end E345Port
end
section
namespace E345Port
theorem windowHeightBudget_antitone_length (N J q W L : ℕ) (hN : 1 ≤ N)
    (hq : 0 < q) (hW : (16 : ℝ) ≤ W) (hWL : W ≤ L) (E : ℝ) :
    windowHeightBudget N J q L E ≤ windowHeightBudget N J q W E := by
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hC : 0 ≤ energyHeightConstant N E := le_max_left _ _
  have hlogW : 0 < Real.log (W : ℝ) := Real.log_pos (by linarith)
  have hlogWL : Real.log (W : ℝ) ≤ Real.log (L : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hWL)
  unfold windowHeightBudget
  apply max_le_max le_rfl
  apply max_le_max
  · exact div_le_div_of_nonneg_left (by positivity) hlogW hlogWL
  · exact div_le_div_of_nonneg_left (by positivity) hlogW hlogWL
theorem windowHeightBudget_le_explicit (N J q L : ℕ) (hN : 1 ≤ N)
    (hq : 0 < q) (hL : (16 : ℝ) ≤ L) (E : ℝ) :
    windowHeightBudget N J q L E ≤
      (2 * Real.log q + (N : ℝ) * energyHeightConstant N E +
        8 * (J : ℝ) * Real.log N) / Real.log L := by
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hC : 0 ≤ energyHeightConstant N E := le_max_left _ _
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNC : energyHeightConstant N E ≤ (N : ℝ) * energyHeightConstant N E := by
    nlinarith
  have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
  have hterm : 0 ≤ (J : ℝ) * Real.log N := mul_nonneg (Nat.cast_nonneg _) hlogN
  unfold windowHeightBudget
  apply max_le
  · apply div_nonneg
    · positivity
    · exact hlogL.le
  · apply max_le
    · exact div_le_div_of_nonneg_right (by linarith) hlogL.le
    · exact div_le_div_of_nonneg_right (by linarith) hlogL.le
theorem windowHeightBudget_le_log_envelope (N J q L : ℕ) (hN : 1 ≤ N)
    (hq : 0 < q) (hL : (16 : ℝ) ≤ L) (hJN : J ≤ N) (E R K : ℝ)
    (hC : energyHeightConstant N E ≤ R) (hK : Real.log (N : ℝ) ≤ K) :
    windowHeightBudget N J q L E ≤
      (2 * Real.log q + (N : ℝ) * (R + 8 * K)) / Real.log L := by
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hC0 : 0 ≤ energyHeightConstant N E := le_max_left _ _
  have hK0 : 0 ≤ K := hlogN.trans hK
  have hJN' : (J : ℝ) ≤ N := by exact_mod_cast hJN
  have hprod : (J : ℝ) * Real.log N ≤ (N : ℝ) * K :=
    mul_le_mul hJN' hK hlogN (Nat.cast_nonneg _)
  have hNC : (N : ℝ) * energyHeightConstant N E ≤ (N : ℝ) * R :=
    mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
  refine (windowHeightBudget_le_explicit N J q L hN hq hL E).trans ?_
  apply div_le_div_of_nonneg_right
  · nlinarith
  · exact (Real.log_pos (by linarith : (1 : ℝ) < L)).le
theorem windowHeightBudget_le_linear_degree (d J q L : ℕ) (hd : 0 < d)
    (hq : 0 < q) (hL : (16 : ℝ) ≤ L) (hJ : J ≤ d + 1) (E R K H : ℝ)
    (hC : energyHeightConstant (d + 1) E ≤ R)
    (hK : Real.log ((d + 1 : ℕ) : ℝ) ≤ K)
    (hlogq : Real.log (q : ℝ) ≤ H * d) :
    windowHeightBudget (d + 1) J q L E ≤
      ((2 * H + 2 * R + 16 * K) / Real.log L) * d := by
  have hC0 : 0 ≤ energyHeightConstant (d + 1) E := le_max_left _ _
  have hR0 : 0 ≤ R := hC0.trans hC
  have hK0 : 0 ≤ K := (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d + 1 by omega))).trans hK
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hprod : ((d + 1 : ℕ) : ℝ) * (R + 8 * K) ≤ (2 * d : ℝ) * (R + 8 * K) := by
    push_cast
    nlinarith
  refine (windowHeightBudget_le_log_envelope (d + 1) J q L (by omega) hq hL hJ E R K hC hK).trans ?_
  calc
    _ ≤ ((2 * H + 2 * R + 16 * K) * d) / Real.log L := by
      apply div_le_div_of_nonneg_right
      · nlinarith
      · exact (Real.log_pos (by linarith : (1 : ℝ) < L)).le
    _ = _ := by ring
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem exists_reduced_phase_long_window (N : ℕ) (w : ℕ → ℕ) (P : ℚ[X])
    (hdeg : P.natDegree < weightMass N w) (q u k X W : ℕ) (hq : 0 < q)
    (hmod : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
      (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k)
    (B E : ℝ) (hB : coefficientL1 (flatPolynomial N w) ≤ B)
    (hcenter : centerEnergy k u q X ≤ E)
    (hsize : ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) +
      (N : ℝ) * weightMass N w ≤ X) :
    ∃ a L : ℕ, ∃ g : ℕ → ℤ, W ≤ L ∧ a + L ≤ X ∧
      shiftAction (flatPolynomial N w) g = 0 ∧
      (∑ j ∈ range L,
        ‖((P.eval ((a + j : ℕ) : ℚ) - (g (a + j) : ℚ) : ℚ) : ℂ)‖ ^ 2) ≤ E / 4 := by
  let D := (flatPolynomial N w).natDegree
  let b := coefficientL1 (flatPolynomial N w)
  let F := centerEnergy k u q X
  have hb : 0 ≤ b := coefficientL1_nonneg _
  have hB0 : 0 ≤ B := hb.trans hB
  have hF : 0 ≤ F := sum_nonneg (fun n _ => centerTerm_nonneg k u q n)
  have hE : 0 ≤ E := hF.trans hcenter
  have hD : (D : ℝ) ≤ (N : ℝ) * weightMass N w := by
    exact_mod_cast flatPolynomial_natDegree_le N w
  have hsize0 : (N : ℝ) * weightMass N w ≤ X := by
    have hpos : 0 ≤ ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) := by positivity
    linarith
  have hDX : D ≤ X := by exact_mod_cast hD.trans hsize0
  have hprod : b ^ 2 * F ≤ B ^ 2 * E :=
    mul_le_mul (by nlinarith) hcenter hF (sq_nonneg B)
  have hden : b ^ 2 * F / 4 + 1 ≤ B ^ 2 * E / 4 + 1 := by linarith
  have hdenpos : 0 < b ^ 2 * F / 4 + 1 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hden (show 0 ≤ (W : ℝ) + 1 by positivity)
  have hremain : ((W : ℝ) + 1) * (b ^ 2 * F / 4 + 1) ≤ ((X - D : ℕ) : ℝ) := by
    rw [Nat.cast_sub hDX]
    nlinarith
  have hfrac : (W : ℝ) + 1 ≤ ((X - D : ℕ) : ℝ) / (b ^ 2 * F / 4 + 1) :=
    (le_div_iff₀ hdenpos).mpr hremain
  obtain ⟨a, L, g, ha, hL, hg, _hmatch, henergy⟩ :=
    exists_reduced_phase_recurrence N w P hdeg q u k X hq hmod hDX
  have hWL : W ≤ L := by
    have hLR : (W : ℝ) ≤ L := by dsimp only [D, b, F] at hfrac; linarith
    exact_mod_cast hLR
  refine ⟨a, D + L, g, hWL.trans (Nat.le_add_left L D), ?_, hg, ?_⟩
  · change a + L ≤ X - D at ha
    omega
  · exact henergy.trans (by linarith)
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem exact_reduction_step (q u k d X W M : ℕ)
    (hq : 0 < q) (hu : u.Coprime q) (hk : 0 < k) (hdk : d ≤ k)
    (hred : q ∣ reductionModulus k d)
    (w : ℕ → ℕ) (hw : AntitoneOn w (Set.Iio (d + 1)))
    (hmass : weightMass (d + 1) w = d + 1)
    (B E : ℝ) (hB : coefficientL1 (flatPolynomial (d + 1) w) ≤ B)
    (hcenter : centerEnergy k u q X ≤ E)
    (hsize : ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) + ((d + 1 : ℕ) : ℝ) ^ 2 ≤ X)
    (hW : (16 : ℝ) ≤ W)
    (hlarge : 1024 * ((d + 1 : ℕ) : ℝ) ^ 8 * ((d + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
    (hsmall : windowHeightBudget (d + 1) (d + 1) q W (E / 4) ≤ k)
    (hbudget : conductorCoefficient (d + 1) k *
      windowHeightBudget (d + 1) (d + 1) q W (E / 4) ≤ M) :
    q ∣ reductionModulus k M := by
  obtain ⟨P, hdegree, hInt, hmod⟩ := exists_rational_reduction_phase q u k d hq hred
  have hdeg : P.natDegree < weightMass (d + 1) w := by omega
  have hmodNat : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
      (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k := by
    intro n
    simpa only [Int.cast_natCast] using hmod (n : ℤ)
  have hsize' : ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) +
      ((d + 1 : ℕ) : ℝ) * weightMass (d + 1) w ≤ X := by
    rw [hmass]
    simpa only [pow_two] using hsize
  obtain ⟨a, L, g, hWL, _ha, hg, henergy⟩ := exists_reduced_phase_long_window
    (d + 1) w P hdeg q u k X W hq hmodNat B E hB hcenter hsize'
  have hLR : (W : ℝ) ≤ L := by exact_mod_cast hWL
  have hL : (16 : ℝ) ≤ L := hW.trans hLR
  have hlargeL : 1024 * ((d + 1 : ℕ) : ℝ) ^ 8 * ((d + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * L :=
    hlarge.trans (mul_le_mul_of_nonneg_left hLR Real.pi_pos.le)
  have hT := windowHeightBudget_antitone_length (d + 1) (d + 1) q W L (by omega) hq hW hWL (E / 4)
  have hC : 0 ≤ conductorCoefficient (d + 1) k :=
    le_trans (by norm_num) (conductorCoefficient_ge_one _ _)
  have hsmallL : windowHeightBudget (d + 1) (weightMass (d + 1) w) q L (E / 4) ≤ k := by
    rw [hmass]
    exact hT.trans hsmall
  have hbudgetL : conductorCoefficient (d + 1) k *
      windowHeightBudget (d + 1) (weightMass (d + 1) w) q L (E / 4) ≤ M := by
    rw [hmass]
    exact (mul_le_mul_of_nonneg_left hT hC).trans hbudget
  exact (rational_phase_window_reduction hw (by omega) hmass.le k hk (by omega)
    g P hdeg hg q u hq hu hInt hmodNat a L hL hlargeL (E / 4) henergy M hsmallL hbudgetL).1
theorem exists_exact_reduction_step (q u k d X W : ℕ)
    (hq : 0 < q) (hu : u.Coprime q) (hk : 0 < k) (hdk : d ≤ k)
    (hred : q ∣ reductionModulus k d)
    (w : ℕ → ℕ) (hw : AntitoneOn w (Set.Iio (d + 1)))
    (hmass : weightMass (d + 1) w = d + 1)
    (B E : ℝ) (hB : coefficientL1 (flatPolynomial (d + 1) w) ≤ B)
    (hcenter : centerEnergy k u q X ≤ E)
    (hsize : ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) + ((d + 1 : ℕ) : ℝ) ^ 2 ≤ X)
    (hW : (16 : ℝ) ≤ W)
    (hlarge : 1024 * ((d + 1 : ℕ) : ℝ) ^ 8 * ((d + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
    (hsmall : windowHeightBudget (d + 1) (d + 1) q W (E / 4) ≤ k) :
    ∃ M : ℕ, q ∣ reductionModulus k M ∧ (M : ℝ) <
      conductorCoefficient (d + 1) k * windowHeightBudget (d + 1) (d + 1) q W (E / 4) + 1 := by
  let R := conductorCoefficient (d + 1) k * windowHeightBudget (d + 1) (d + 1) q W (E / 4)
  have hR : 0 ≤ R := mul_nonneg
    (le_trans (by norm_num) (conductorCoefficient_ge_one _ _)) (windowHeightBudget_nonneg _ _ _ _ _)
  refine ⟨Nat.ceil R, ?_, Nat.ceil_lt_add_one hR⟩
  exact exact_reduction_step q u k d X W (Nat.ceil R) hq hu hk hdk hred w hw hmass
    B E hB hcenter hsize hW hlarge hsmall (Nat.le_ceil R)
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem power_modulus_one_of_small_heights (S : Finset ℕ) (m : ℕ → ℕ)
    (q k : ℕ) (h1 : 1 ∈ S)
    (hglobal : ∀ n, (q : ℤ) ∣
      shiftAction (cyclotomicProduct S m) (fun j : ℕ => (j : ℤ) ^ k) n)
    (T : ℝ) (hT : T < 1) (hroot : (m 1 : ℝ) ≤ T)
    (hbound : ∀ p : ℕ, p.Prime →
      ∀ n ∈ primaryOrders S p, n ≠ 1 → (n : ℝ) * m n ≤ T) : q = 1 := by
  have hm0 : m 1 = 0 := by
    by_contra hm
    have hpos : (1 : ℝ) ≤ m 1 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    linarith
  apply Nat.dvd_one.mp
  apply (Nat.dvd_iff_prime_pow_dvd_dvd 1 q).mpr
  intro p e hp hpeq
  have hdiv : ((p ^ e : ℕ) : ℤ) ∣ (q : ℤ) := by exact_mod_cast hpeq
  have hpT : T < (p : ℝ) := hT.trans (by exact_mod_cast hp.one_lt)
  have h := (large_prime_power_reduction S m p e k hp h1 T hpT (hbound p hp)
    (fun n => hdiv.trans (hglobal n))).1 hm0
  rw [h]
theorem rational_phase_window_modulus_one
    {N : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Iio N))
    (hN : 1 ≤ N) (hMass : weightMass N w ≤ N)
    (g : ℕ → ℤ) (P : ℚ[X]) (hdeg : P.natDegree < weightMass N w)
    (hg : shiftAction (flatPolynomial N w) g = 0)
    (q u k : ℕ) (hq : 0 < q) (hu : u.Coprime q)
    (hInt : integerValuedPolynomial (C (q : ℚ) * P))
    (hPmod : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
      (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k)
    (a L : ℕ) (hL : (16 : ℝ) ≤ L)
    (hlarge : 1024 * (N : ℝ) ^ 8 * (N : ℝ) ^ 4 ≤ Real.pi * L)
    (E : ℝ)
    (hE : (∑ j ∈ range L,
      ‖((P.eval ((a + j : ℕ) : ℚ) - (g (a + j) : ℚ) : ℚ) : ℂ)‖ ^ 2) ≤ E)
    (hsmall : windowHeightBudget N (weightMass N w) q L E < 1) : q = 1 := by
  let f : ℕ → ℚ := fun j => P.eval (j : ℚ) - (g j : ℚ)
  have hphase : ∀ j : ℕ, f j + (g j : ℚ) = P.eval (j : ℚ) := by
    intro j
    simp only [f, sub_add_cancel]
  obtain ⟨m, _hm, hmin, hprime, hroot⟩ := exists_rational_phase_height_bounds
    hw hMass g P hdeg hg q hq hInt a L hL hlarge E hE
  have hheight := height_bounds_to_uniform N (weightMass N w) q L m hL E hprime hroot
  obtain ⟨z, hz⟩ := exists_integer_error_multiple f g P hphase q hInt
  exact power_modulus_one_of_small_heights (Icc 1 N) m q k (mem_Icc.mpr ⟨le_rfl, hN⟩)
    (rational_error_annihilator_mod_power (Icc 1 N) m f g z P q u k hq hu hmin hphase hz hPmod)
    (windowHeightBudget N (weightMass N w) q L E) hsmall hheight.1 hheight.2
theorem exact_reduction_step_modulus_one (q u k d X W : ℕ)
    (hq : 0 < q) (hu : u.Coprime q) (hred : q ∣ reductionModulus k d)
    (w : ℕ → ℕ) (hw : AntitoneOn w (Set.Iio (d + 1)))
    (hmass : weightMass (d + 1) w = d + 1)
    (B E : ℝ) (hB : coefficientL1 (flatPolynomial (d + 1) w) ≤ B)
    (hcenter : centerEnergy k u q X ≤ E)
    (hsize : ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) + ((d + 1 : ℕ) : ℝ) ^ 2 ≤ X)
    (hW : (16 : ℝ) ≤ W)
    (hlarge : 1024 * ((d + 1 : ℕ) : ℝ) ^ 8 * ((d + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
    (hsmall : windowHeightBudget (d + 1) (d + 1) q W (E / 4) < 1) : q = 1 := by
  obtain ⟨P, hdegree, hInt, hmod⟩ := exists_rational_reduction_phase q u k d hq hred
  have hdeg : P.natDegree < weightMass (d + 1) w := by omega
  have hmodNat : ∀ n : ℕ, ∃ A : ℤ, (q : ℚ) * P.eval (n : ℚ) = (A : ℚ) ∧
      (q : ℤ) ∣ A - (u : ℤ) * (n : ℤ) ^ k := by
    intro n
    simpa only [Int.cast_natCast] using hmod (n : ℤ)
  have hsize' : ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) +
      ((d + 1 : ℕ) : ℝ) * weightMass (d + 1) w ≤ X := by
    rw [hmass]
    simpa only [pow_two] using hsize
  obtain ⟨a, L, g, hWL, _ha, hg, henergy⟩ := exists_reduced_phase_long_window
    (d + 1) w P hdeg q u k X W hq hmodNat B E hB hcenter hsize'
  have hLR : (W : ℝ) ≤ L := by exact_mod_cast hWL
  have hL : (16 : ℝ) ≤ L := hW.trans hLR
  have hlargeL : 1024 * ((d + 1 : ℕ) : ℝ) ^ 8 * ((d + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * L :=
    hlarge.trans (mul_le_mul_of_nonneg_left hLR Real.pi_pos.le)
  have hT := windowHeightBudget_antitone_length (d + 1) (d + 1) q W L (by omega) hq hW hWL (E / 4)
  apply rational_phase_window_modulus_one hw (by omega) hmass.le g P hdeg hg q u k hq hu
    hInt hmodNat a L hL hlargeL (E / 4) henergy
  rw [hmass]
  exact hT.trans_lt hsmall
end E345Port
end
section
namespace E345Port
theorem energyHeightConstant_mono (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) (E : ℝ) :
    energyHeightConstant N E ≤ energyHeightConstant M E := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hMR : (0 : ℝ) < M := hNR.trans_le (by exact_mod_cast hNM)
  have hfrac : Real.pi / (64 * (M : ℝ)) ≤ Real.pi / (64 * (N : ℝ)) :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hNM) (by norm_num))
  have hlog := Real.log_le_log (by positivity : 0 < Real.pi / (64 * (M : ℝ))) hfrac
  unfold energyHeightConstant
  exact max_le_max le_rfl (by linarith)
theorem conductorCoefficient_mono (N M k : ℕ) (hNM : N ≤ M) :
    conductorCoefficient N k ≤ conductorCoefficient M k := by
  have hlog : (Nat.log 2 N : ℝ) ≤ Nat.log 2 M := by exact_mod_cast Nat.log_mono_right hNM
  unfold conductorCoefficient
  gcongr
theorem log_bound_for_all_reductions (q k : ℕ) (hq : 0 < q) (H : ℝ)
    (hinitial : Real.log (q : ℝ) ≤ H * k)
    (hproper : ∀ d : ℕ, 0 < d → d < k → Real.log (reductionModulus k d : ℝ) ≤ H * d) :
    ∀ d : ℕ, 0 < d → d ≤ k → q ∣ reductionModulus k d → Real.log (q : ℝ) ≤ H * d := by
  intro d hd hdk hred
  by_cases h : d = k
  · simpa only [h] using hinitial
  · have hdlt : d < k := lt_of_le_of_ne hdk h
    have hqg : q ≤ reductionModulus k d := Nat.le_of_dvd (reductionModulus_pos hdlt) hred
    exact (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hqg)).trans (hproper d hd hdlt)
end E345Port
end
section
namespace E345Port
theorem centerEnergy_gt_of_flat_family (q u k X W : ℕ)
    (hq : 1 < q) (hu : u.Coprime q) (hk : 0 < k) (B E H : ℝ) (hH : 0 ≤ H)
    (hflat : ∀ d : ℕ, 0 < d → d ≤ k → ∃ w : ℕ → ℕ,
      AntitoneOn w (Set.Iio (d + 1)) ∧ weightMass (d + 1) w = d + 1 ∧
        coefficientL1 (flatPolynomial (d + 1) w) ≤ B)
    (hlog : ∀ d : ℕ, 0 < d → d ≤ k → q ∣ reductionModulus k d →
      Real.log (q : ℝ) ≤ H * d)
    (hsize : ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) + ((k + 1 : ℕ) : ℝ) ^ 2 ≤ X)
    (hW : (16 : ℝ) ≤ W)
    (hlarge : 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
    (hcontract : conductorCoefficient (k + 1) k *
      ((2 * H + 2 * energyHeightConstant (k + 1) (E / 4) +
        16 * Real.log ((k + 1 : ℕ) : ℝ)) / Real.log W) ≤ 1 / 4) :
    E < centerEnergy k u q X := by
  by_contra hnot
  have hcenter : centerEnergy k u q X ≤ E := le_of_not_gt hnot
  let d := minimalReductionDegree q k
  have hd : 0 < d := minimalReductionDegree_pos hq hk
  have hdk : d ≤ k := minimalReductionDegree_le_self q k
  have hred : q ∣ reductionModulus k d := minimalReductionDegree_spec q k
  have hq0 : 0 < q := by omega
  obtain ⟨w, hw, hmass, hB⟩ := hflat d hd hdk
  let R := energyHeightConstant (k + 1) (E / 4)
  let K := Real.log ((k + 1 : ℕ) : ℝ)
  let C := conductorCoefficient (k + 1) k
  let a := (2 * H + 2 * R + 16 * K) / Real.log W
  let T := windowHeightBudget (d + 1) (d + 1) q W (E / 4)
  have hR : 0 ≤ R := le_max_left _ _
  have hK : 0 ≤ K := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 1 by omega))
  have hlogW : 0 < Real.log (W : ℝ) := Real.log_pos (by linarith)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hC : 1 ≤ C := conductorCoefficient_ge_one _ _
  have hCa : C * a ≤ 1 / 4 := hcontract
  have hCN : conductorCoefficient (d + 1) k ≤ C :=
    conductorCoefficient_mono _ _ _ (Nat.succ_le_succ hdk)
  have hT : T ≤ a * d := by
    apply windowHeightBudget_le_linear_degree d (d + 1) q W hd hq0 hW le_rfl
    · exact energyHeightConstant_mono _ _ (by omega) (Nat.succ_le_succ hdk) (E / 4)
    · exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ hdk)
    · exact hlog d hd hdk hred
  have hT0 : 0 ≤ T := windowHeightBudget_nonneg _ _ _ _ _
  have hbudget : conductorCoefficient (d + 1) k * T ≤ (d : ℝ) / 4 := by
    calc
      _ ≤ C * (a * d) := mul_le_mul hCN hT hT0 (le_trans (by norm_num) hC)
      _ = (C * a) * d := by ring
      _ ≤ (1 / 4 : ℝ) * d := mul_le_mul_of_nonneg_right hCa (Nat.cast_nonneg _)
      _ = _ := by ring
  have hTfactor : T ≤ conductorCoefficient (d + 1) k * T := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (conductorCoefficient_ge_one (d + 1) k) hT0
  have hTquarter : T ≤ (d : ℝ) / 4 := hTfactor.trans hbudget
  have hsmall : T ≤ k := by
    have hdkR : (d : ℝ) ≤ k := by exact_mod_cast hdk
    linarith
  have hsizeD : ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) + ((d + 1 : ℕ) : ℝ) ^ 2 ≤ X := by
    have hquad : (((d + 1 : ℕ) : ℝ) ^ 2) ≤ (((k + 1 : ℕ) : ℝ) ^ 2) := by
      gcongr
    linarith
  have hlargeD : 1024 * ((d + 1 : ℕ) : ℝ) ^ 8 * ((d + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W := by
    refine le_trans ?_ hlarge
    gcongr
  obtain ⟨M, hM, hMbound⟩ := exists_exact_reduction_step q u k d X W hq0 hu hk hdk hred
    w hw hmass B E hB hcenter hsizeD hW hlargeD hsmall
  have hdM : (d : ℝ) ≤ M := by exact_mod_cast minimalReductionDegree_le hM
  have hdsmall : (d : ℝ) < 2 := by
    change (M : ℝ) < conductorCoefficient (d + 1) k * T + 1 at hMbound
    linarith
  have hd1 : d = 1 := by
    have : d < 2 := by exact_mod_cast hdsmall
    omega
  have hTone : T < 1 := by rw [hd1] at hTquarter; norm_num at hTquarter; linarith
  have hqone := exact_reduction_step_modulus_one q u k d X W hq0 hu hred w hw hmass
    B E hB hcenter hsizeD hW hlargeD hTone
  omega
end E345Port
end
section
namespace E345Port
theorem factorial_conductor_log_bound (q k : ℕ) (hq : 0 < q) (hk : 0 < k)
    (hdiv : q ∣ k.factorial * (k + 1).factorial) :
    Real.log (q : ℝ) ≤ 3 * (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by
  have hfirst : k.factorial ≤ (k + 1) ^ k :=
    k.factorial_le_pow.trans (Nat.pow_le_pow_left (Nat.le_succ k) k)
  have hprod : k.factorial * (k + 1).factorial ≤ (k + 1) ^ (k + (k + 1)) := by
    rw [pow_add]
    exact Nat.mul_le_mul hfirst (k + 1).factorial_le_pow
  have hpow : (k + 1) ^ (k + (k + 1)) ≤ (k + 1) ^ (3 * k) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hqpow : q ≤ (k + 1) ^ (3 * k) :=
    (Nat.le_of_dvd (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hdiv).trans (hprod.trans hpow)
  have hlog := Real.log_le_log (by exact_mod_cast hq) (show (q : ℝ) ≤ ((k + 1) ^ (3 * k) : ℕ) by exact_mod_cast hqpow)
  simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hlog
noncomputable def goodConductorEnvelope (Y k : ℕ) : ℝ :=
  Real.log ((2 * k : ℕ) : ℝ) +
    4 * ((Nat.log 2 (2 * Y) + 2 : ℕ) : ℝ) * (harmonic (2 * Y) : ℝ) * Real.log (k : ℝ) +
    3 * Real.log ((k + 1 : ℕ) : ℝ)
theorem goodConductorEnvelope_nonneg (Y k : ℕ) (hk : 0 < k) :
    0 ≤ goodConductorEnvelope Y k := by
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hlogk1 : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 1 by omega))
  have hlog2k : 0 ≤ Real.log ((2 * k : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * k by omega))
  have hhar : 0 ≤ (harmonic (2 * Y) : ℝ) := by exact_mod_cast harmonic_nonneg (2 * Y)
  unfold goodConductorEnvelope
  positivity
theorem exists_good_conductor_degree (Y : ℕ) (hY : 0 < Y) :
    ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧
      ∀ q : ℕ, 0 < q → q ∣ k.factorial * (k + 1).factorial →
        ∀ d : ℕ, 0 < d → d ≤ k → q ∣ reductionModulus k d →
          Real.log (q : ℝ) ≤ goodConductorEnvelope Y k * d := by
  obtain ⟨k, hkY, hk2Y, hgood⟩ := exists_good_reduction_degree Y hY
  have hk : 0 < k := hY.trans_le hkY
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hlogk1 : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 1 by omega))
  have hlog2k : 0 ≤ Real.log ((2 * k : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * k by omega))
  have hhar : 0 ≤ (harmonic (2 * Y) : ℝ) := by exact_mod_cast harmonic_nonneg (2 * Y)
  have hrest : 0 ≤ Real.log ((2 * k : ℕ) : ℝ) +
      4 * ((Nat.log 2 (2 * Y) + 2 : ℕ) : ℝ) * (harmonic (2 * Y) : ℝ) * Real.log (k : ℝ) := by positivity
  refine ⟨k, hkY, hk2Y, ?_⟩
  intro q hq hdiv
  apply log_bound_for_all_reductions q k hq (goodConductorEnvelope Y k)
  · have h := factorial_conductor_log_bound q k hq hk hdiv
    unfold goodConductorEnvelope
    have hmul := mul_nonneg hrest (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    nlinarith
  · intro d hd hdk
    have h := hgood d hd hdk
    unfold goodConductorEnvelope
    have hmul := mul_nonneg hlogk1 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    nlinarith
end E345Port
end
section
namespace E345Port
noncomputable def centerWindowExponent (k : ℕ) (E H : ℝ) : ℝ :=
  4 * conductorCoefficient (k + 1) k *
    (2 * H + 2 * energyHeightConstant (k + 1) (E / 4) + 16 * Real.log ((k + 1 : ℕ) : ℝ))
noncomputable def sufficientCenterWindow (k : ℕ) (E H : ℝ) : ℕ :=
  Nat.ceil (16 + 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 / Real.pi +
    Real.exp (centerWindowExponent k E H))
noncomputable def sufficientCenterPrefix (k W : ℕ) (B E : ℝ) : ℕ :=
  Nat.ceil (((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) + ((k + 1 : ℕ) : ℝ) ^ 2)
theorem sufficientCenterWindow_ge_sixteen (k : ℕ) (E H : ℝ) :
    (16 : ℝ) ≤ sufficientCenterWindow k E H := by
  have h := Nat.le_ceil (16 + 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 / Real.pi +
    Real.exp (centerWindowExponent k E H))
  change _ ≤ (sufficientCenterWindow k E H : ℝ) at h
  have hpos : 0 ≤ 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 / Real.pi := by positivity
  have hexp := (Real.exp_pos (centerWindowExponent k E H)).le
  linarith
theorem sufficientCenterWindow_large (k : ℕ) (E H : ℝ) :
    1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤
      Real.pi * sufficientCenterWindow k E H := by
  have h := Nat.le_ceil (16 + 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 / Real.pi +
    Real.exp (centerWindowExponent k E H))
  change _ ≤ (sufficientCenterWindow k E H : ℝ) at h
  have hexp := (Real.exp_pos (centerWindowExponent k E H)).le
  have hdiv : 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 / Real.pi ≤
      sufficientCenterWindow k E H := by linarith
  have hmul := (div_le_iff₀ Real.pi_pos).mp hdiv
  simpa only [mul_comm] using hmul
theorem sufficientCenterWindow_contracts (k : ℕ) (E H : ℝ) :
    conductorCoefficient (k + 1) k *
      ((2 * H + 2 * energyHeightConstant (k + 1) (E / 4) +
        16 * Real.log ((k + 1 : ℕ) : ℝ)) / Real.log (sufficientCenterWindow k E H)) ≤ 1 / 4 := by
  have hW := sufficientCenterWindow_ge_sixteen k E H
  have hlogW : 0 < Real.log (sufficientCenterWindow k E H : ℝ) := Real.log_pos (by linarith)
  have h := Nat.le_ceil (16 + 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 / Real.pi +
    Real.exp (centerWindowExponent k E H))
  change _ ≤ (sufficientCenterWindow k E H : ℝ) at h
  have hpos : 0 ≤ 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 / Real.pi := by positivity
  have hexp : Real.exp (centerWindowExponent k E H) ≤ sufficientCenterWindow k E H := by linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.log_exp] at hlog
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hlogW).mpr
  unfold centerWindowExponent at hlog
  nlinarith
theorem centerEnergy_gt_sufficientPrefix (q u k : ℕ) (hq : 1 < q) (hu : u.Coprime q)
    (hk : 0 < k) (B E H : ℝ) (hH : 0 ≤ H)
    (hflat : ∀ d : ℕ, 0 < d → d ≤ k → ∃ w : ℕ → ℕ,
      AntitoneOn w (Set.Iio (d + 1)) ∧ weightMass (d + 1) w = d + 1 ∧
        coefficientL1 (flatPolynomial (d + 1) w) ≤ B)
    (hlog : ∀ d : ℕ, 0 < d → d ≤ k → q ∣ reductionModulus k d → Real.log (q : ℝ) ≤ H * d) :
    E < centerEnergy k u q (sufficientCenterPrefix k (sufficientCenterWindow k E H) B E) := by
  exact centerEnergy_gt_of_flat_family q u k _ _ hq hu hk B E H hH hflat hlog
    (Nat.le_ceil _) (sufficientCenterWindow_ge_sixteen k E H)
    (sufficientCenterWindow_large k E H) (sufficientCenterWindow_contracts k E H)
theorem exists_good_degree_explicit_center_bound (Y : ℕ) (hY : 0 < Y) :
    ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧
      ∀ B E : ℝ,
        (∀ d : ℕ, 0 < d → d ≤ k → ∃ w : ℕ → ℕ,
          AntitoneOn w (Set.Iio (d + 1)) ∧ weightMass (d + 1) w = d + 1 ∧
            coefficientL1 (flatPolynomial (d + 1) w) ≤ B) →
        ∀ q u : ℕ, 1 < q → u.Coprime q → q ∣ k.factorial * (k + 1).factorial →
          E < centerEnergy k u q
            (sufficientCenterPrefix k (sufficientCenterWindow k E (goodConductorEnvelope Y k)) B E) := by
  obtain ⟨k, hkY, hk2Y, hgood⟩ := exists_good_conductor_degree Y hY
  have hk : 0 < k := hY.trans_le hkY
  refine ⟨k, hkY, hk2Y, ?_⟩
  intro B E hflat q u hq hu hdiv
  exact centerEnergy_gt_sufficientPrefix q u k hq hu hk B E (goodConductorEnvelope Y k)
    (goodConductorEnvelope_nonneg Y k hk) hflat (hgood q (by omega) hdiv)
end E345Port
end
section
namespace E345Port
noncomputable def logScale (k : ℕ) : ℝ := 1 + Real.log ((2 * k : ℕ) : ℝ)
theorem logScale_ge_one (k : ℕ) (hk : 0 < k) : 1 ≤ logScale k := by
  have h : 0 ≤ Real.log ((2 * k : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * k by omega))
  exact le_add_of_nonneg_right h
theorem natLog_two_le_real_log (n : ℕ) :
    (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
  Real.natLog_le_logb n 2
theorem conductorCoefficient_le_logScale (k : ℕ) (hk : 0 < k) :
    conductorCoefficient (k + 1) k ≤
      3 * (1 / Real.log 2 + 5) ^ 2 * logScale k ^ 2 := by
  let K := logScale k
  let A := 1 / Real.log 2 + 5
  have hK : 1 ≤ K := logScale_ge_one k hk
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hNlog : Real.log ((k + 1 : ℕ) : ℝ) ≤ K := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
      (show ((k + 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) by exact_mod_cast (show k + 1 ≤ 2 * k by omega))
    change _ ≤ 1 + Real.log ((2 * k : ℕ) : ℝ)
    linarith
  have hklog : Real.log (k : ℝ) ≤ K := by
    have h := Real.log_le_log (by exact_mod_cast hk)
      (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ k)
    exact h.trans hNlog
  have hN : (Nat.log 2 (k + 1) : ℝ) ≤ K / Real.log 2 :=
    (natLog_two_le_real_log (k + 1)).trans (div_le_div_of_nonneg_right hNlog hlog2.le)
  have hn : (Nat.log 2 k : ℝ) ≤ K / Real.log 2 :=
    (natLog_two_le_real_log k).trans (div_le_div_of_nonneg_right hklog hlog2.le)
  have hcommon : K / Real.log 2 + 5 ≤ A * K := by
    dsimp only [A]
    simp only [div_eq_mul_inv, one_mul]
    nlinarith
  have hA5 : (Nat.log 2 (k + 1) : ℝ) + 5 ≤ A * K := by linarith
  have hA1 : (Nat.log 2 (k + 1) : ℝ) + 1 ≤ A * K := by linarith
  have hB1 : (Nat.log 2 k : ℝ) + 1 ≤ A * K := by linarith
  have hprodA := mul_le_mul hA1 hA5 (by positivity : 0 ≤ (Nat.log 2 (k + 1) : ℝ) + 5)
    (mul_nonneg hA (by linarith : 0 ≤ K))
  have hprodB := mul_le_mul hA1 hB1 (by positivity : 0 ≤ (Nat.log 2 k : ℝ) + 1)
    (mul_nonneg hA (by linarith : 0 ≤ K))
  unfold conductorCoefficient
  change _ ≤ 3 * A ^ 2 * K ^ 2
  nlinarith
theorem goodConductorEnvelope_le_logScale (Y k : ℕ) (hk : 0 < k) (hYk : Y ≤ k) :
    goodConductorEnvelope Y k ≤ (4 / Real.log 2 + 12) * logScale k ^ 3 := by
  let K := logScale k
  let A := 1 / Real.log 2 + 2
  have hK : 1 ≤ K := logScale_ge_one k hk
  have hK0 : 0 ≤ K := by linarith
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hlog2k : Real.log ((2 * k : ℕ) : ℝ) ≤ K := by dsimp only [K, logScale]; linarith
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hlogkK : Real.log (k : ℝ) ≤ K :=
    (Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast (show k ≤ 2 * k by omega))).trans hlog2k
  have hlogk1 : Real.log ((k + 1 : ℕ) : ℝ) ≤ K :=
    (Real.log_le_log (by positivity) (by exact_mod_cast (show k + 1 ≤ 2 * k by omega))).trans hlog2k
  have hnum : (Nat.log 2 (2 * Y) : ℝ) ≤ K / Real.log 2 := by
    have hnat : Nat.log 2 (2 * Y) ≤ Nat.log 2 (2 * k) := Nat.log_mono_right (by omega)
    exact (show (Nat.log 2 (2 * Y) : ℝ) ≤ Nat.log 2 (2 * k) by exact_mod_cast hnat).trans
      ((natLog_two_le_real_log (2 * k)).trans (div_le_div_of_nonneg_right hlog2k hlog2.le))
  have hcoef : ((Nat.log 2 (2 * Y) + 2 : ℕ) : ℝ) ≤ A * K := by
    push_cast
    dsimp only [A]
    simp only [div_eq_mul_inv, one_mul] at hnum ⊢
    nlinarith
  have hhar0 : 0 ≤ (harmonic (2 * Y) : ℝ) := by exact_mod_cast harmonic_nonneg (2 * Y)
  have hhar : (harmonic (2 * Y) : ℝ) ≤ K := by
    refine (harmonic_le_one_add_log (2 * Y)).trans ?_
    by_cases hY : Y = 0
    · subst Y
      simp only [mul_zero, Nat.cast_zero, Real.log_zero, add_zero]
      exact hK
    · have hlog := Real.log_le_log
        (show (0 : ℝ) < ((2 * Y : ℕ) : ℝ) by exact_mod_cast (show 0 < 2 * Y by omega))
        (show ((2 * Y : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) by exact_mod_cast (show 2 * Y ≤ 2 * k by omega))
      change _ ≤ 1 + Real.log ((2 * k : ℕ) : ℝ)
      linarith
  have hmain : 4 * ((Nat.log 2 (2 * Y) + 2 : ℕ) : ℝ) *
      (harmonic (2 * Y) : ℝ) * Real.log (k : ℝ) ≤ 4 * A * K ^ 3 := by
    calc
      _ ≤ 4 * (A * K) * K * K := by gcongr
      _ = _ := by ring
  have hKcube : K ≤ K ^ 3 := by
    have hpow := pow_le_pow_right₀ hK (by decide : 1 ≤ (3 : ℕ))
    simpa only [pow_one] using hpow
  unfold goodConductorEnvelope
  change _ ≤ (4 / Real.log 2 + 12) * K ^ 3
  dsimp only [A] at hmain
  simp only [div_eq_mul_inv, one_mul] at hmain ⊢
  nlinarith
end E345Port
end
section
namespace E345Port
theorem energyHeightConstant_le_logScale (k : ℕ) (hk : 0 < k) :
    energyHeightConstant (k + 1) ((k : ℝ) ^ 2 / 4) ≤ (3 + Real.log 64) * logScale k := by
  let K := logScale k
  have hK : 1 ≤ K := logScale_ge_one k hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hlogk : Real.log (k : ℝ) ≤ K := by
    have h := Real.log_le_log hkR (show (k : ℝ) ≤ ((2 * k : ℕ) : ℝ) by exact_mod_cast (show k ≤ 2 * k by omega))
    dsimp only [K, logScale]
    linarith
  have hlogN : Real.log ((k + 1 : ℕ) : ℝ) ≤ K := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
      (show ((k + 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) by exact_mod_cast (show k + 1 ≤ 2 * k by omega))
    dsimp only [K, logScale]
    linarith
  have hpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by have := Real.one_le_pi_div_two; linarith)
  have hfour : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hsixtyfour : 0 ≤ Real.log (64 : ℝ) := Real.log_nonneg (by norm_num)
  have hE : Real.log ((k : ℝ) ^ 2 / 4) = 2 * Real.log k - Real.log 4 := by
    rw [Real.log_div (ne_of_gt (sq_pos_of_pos hkR)) (by norm_num), Real.log_pow]
    norm_num
  have hden : Real.log (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) =
      Real.log Real.pi - Real.log 64 - Real.log ((k + 1 : ℕ) : ℝ) := by
    rw [Real.log_div (ne_of_gt Real.pi_pos) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    ring
  unfold energyHeightConstant
  change max 0 _ ≤ (3 + Real.log 64) * K
  apply max_le
  · positivity
  · rw [hE, hden]
    have hmul := mul_nonneg hsixtyfour (sub_nonneg.mpr hK)
    nlinarith
noncomputable def centerExponentConstant : ℝ :=
  4 * (3 * (1 / Real.log 2 + 5) ^ 2) *
    (2 * (4 / Real.log 2 + 12) + 2 * (3 + Real.log 64) + 16)
theorem centerExponentConstant_nonneg : 0 ≤ centerExponentConstant := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog64 : 0 ≤ Real.log (64 : ℝ) := Real.log_nonneg (by norm_num)
  unfold centerExponentConstant
  positivity
theorem centerWindowExponent_le_logScale (Y k : ℕ) (hk : 0 < k) (hYk : Y ≤ k) :
    centerWindowExponent k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k) ≤
      centerExponentConstant * logScale k ^ 5 := by
  let K := logScale k
  let Cc := 3 * (1 / Real.log 2 + 5) ^ 2
  let Ch := 4 / Real.log 2 + 12
  let Cr := 3 + Real.log 64
  let Cd := 2 * Ch + 2 * Cr + 16
  have hK : 1 ≤ K := logScale_ge_one k hk
  have hK0 : 0 ≤ K := by linarith
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog64 : 0 ≤ Real.log (64 : ℝ) := Real.log_nonneg (by norm_num)
  have hCc : 0 ≤ Cc := by dsimp only [Cc]; positivity
  have hCh : 0 ≤ Ch := by dsimp only [Ch]; positivity
  have hCr : 0 ≤ Cr := by dsimp only [Cr]; positivity
  have hCd : 0 ≤ Cd := by dsimp only [Cd]; positivity
  have hc : conductorCoefficient (k + 1) k ≤ Cc * K ^ 2 := conductorCoefficient_le_logScale k hk
  have hh : goodConductorEnvelope Y k ≤ Ch * K ^ 3 := goodConductorEnvelope_le_logScale Y k hk hYk
  have hr : energyHeightConstant (k + 1) ((k : ℝ) ^ 2 / 4) ≤ Cr * K := energyHeightConstant_le_logScale k hk
  have hlogN : Real.log ((k + 1 : ℕ) : ℝ) ≤ K := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
      (show ((k + 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) by exact_mod_cast (show k + 1 ≤ 2 * k by omega))
    dsimp only [K, logScale]
    linarith
  have hlogN0 : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 1 by omega))
  have hh0 := goodConductorEnvelope_nonneg Y k hk
  have hr0 : 0 ≤ energyHeightConstant (k + 1) ((k : ℝ) ^ 2 / 4) := le_max_left _ _
  have hKcube : K ≤ K ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hK (by decide : 1 ≤ (3 : ℕ))
  have hlinear : (2 * Cr + 16) * K ≤ (2 * Cr + 16) * K ^ 3 :=
    mul_le_mul_of_nonneg_left hKcube (by positivity)
  have hD : 2 * goodConductorEnvelope Y k +
      2 * energyHeightConstant (k + 1) ((k : ℝ) ^ 2 / 4) + 16 * Real.log ((k + 1 : ℕ) : ℝ) ≤
        Cd * K ^ 3 := by
    dsimp only [Cd]
    nlinarith
  unfold centerWindowExponent
  calc
    _ ≤ 4 * (Cc * K ^ 2) * (Cd * K ^ 3) := by gcongr
    _ = centerExponentConstant * logScale k ^ 5 := by
      dsimp only [Cc, Ch, Cr, Cd, K, centerExponentConstant]
      ring
end E345Port
end
section
namespace E345Port
noncomputable def centerWindowLogConstant : ℝ := centerExponentConstant + 2048
theorem centerWindowLogConstant_nonneg : 0 ≤ centerWindowLogConstant := by
  unfold centerWindowLogConstant
  have := centerExponentConstant_nonneg
  linarith
theorem log_succ_le_logScale (k : ℕ) (hk : 0 < k) :
    Real.log ((k + 1 : ℕ) : ℝ) ≤ logScale k := by
  have h := Real.log_le_log (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
    (show ((k + 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) by exact_mod_cast (show k + 1 ≤ 2 * k by omega))
  unfold logScale
  linarith
theorem log_sufficientCenterWindow_le (Y k : ℕ) (hk : 0 < k) (hYk : Y ≤ k) :
    Real.log (sufficientCenterWindow k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k) : ℝ) ≤
      centerWindowLogConstant * logScale k ^ 5 := by
  let K := logScale k
  let A := centerExponentConstant + 12
  let Z := A * K ^ 5
  let R := 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 / Real.pi
  let V := centerWindowExponent k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k)
  let W := sufficientCenterWindow k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k)
  have hK : 1 ≤ K := logScale_ge_one k hk
  have hK0 : 0 ≤ K := by linarith
  have hK5 : 1 ≤ K ^ 5 := one_le_pow₀ hK
  have hKle : K ≤ K ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ hK (by decide : 1 ≤ (5 : ℕ))
  have hC : 0 ≤ centerExponentConstant := centerExponentConstant_nonneg
  have hA : 0 ≤ A := by dsimp only [A]; linarith
  have hZ : 0 ≤ Z := mul_nonneg hA (pow_nonneg hK0 _)
  have hV : V ≤ Z := by
    have h := centerWindowExponent_le_logScale Y k hk hYk
    dsimp only [V, Z, A]
    change _ ≤ (centerExponentConstant + 12) * K ^ 5
    nlinarith
  have h12 : 12 * K ≤ Z := by dsimp only [Z, A]; nlinarith
  have hN12 : ((k + 1 : ℕ) : ℝ) ^ 12 ≤ Real.exp (12 * K) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (log_succ_le_logScale k hk) (by norm_num)
  have hR0 : 0 ≤ R := by dsimp only [R]; positivity
  have hR : R ≤ 1024 * Real.exp Z := by
    have hpi : 1 ≤ Real.pi := by have := Real.one_le_pi_div_two; linarith
    calc
      R ≤ 1024 * ((k + 1 : ℕ) : ℝ) ^ 8 * ((k + 1 : ℕ) : ℝ) ^ 4 :=
        div_le_self (by positivity) hpi
      _ = 1024 * ((k + 1 : ℕ) : ℝ) ^ 12 := by ring
      _ ≤ 1024 * Real.exp (12 * K) := mul_le_mul_of_nonneg_left hN12 (by norm_num)
      _ ≤ 1024 * Real.exp Z := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h12) (by norm_num)
  have hexp1 : 1 ≤ Real.exp Z := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hZ
  have hceil : (W : ℝ) < 17 + R + Real.exp V := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 16 + R + Real.exp V by positivity)
    change (W : ℝ) < 16 + R + Real.exp V + 1 at h
    linarith
  have hWle : (W : ℝ) ≤ 1042 * Real.exp Z := by
    have hev := Real.exp_le_exp.mpr hV
    nlinarith
  have hWpos : (0 : ℝ) < W := by
    have h := sufficientCenterWindow_ge_sixteen k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k)
    change (16 : ℝ) ≤ W at h
    linarith
  have hlog := Real.log_le_log hWpos hWle
  rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos Z)), Real.log_exp] at hlog
  have hnum : Real.log (1042 : ℝ) ≤ 1042 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1042)
    linarith
  change Real.log (W : ℝ) ≤ centerWindowLogConstant * K ^ 5
  dsimp only [centerWindowLogConstant, Z, A] at *
  nlinarith
end E345Port
end
section
namespace E345Port
theorem sufficientCenterPrefix_pos (k W : ℕ) (B E : ℝ) (hE : 0 ≤ E) :
    0 < sufficientCenterPrefix k W B E := by
  have hpos : 0 < ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) + ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have h : (0 : ℝ) < (sufficientCenterPrefix k W B E : ℝ) := hpos.trans_le (Nat.le_ceil _)
  exact_mod_cast h
theorem log_sufficientCenterPrefix_le (k W : ℕ) (B E : ℝ) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    Real.log (sufficientCenterPrefix k W B E : ℝ) ≤
      Real.log 3 + Real.log ((W : ℝ) + 1) + 2 * Real.log (B + 1) +
        Real.log (E + 1) + 2 * Real.log ((k + 1 : ℕ) : ℝ) := by
  let D := (B + 1) ^ 2 * (E + 1)
  let N := ((k + 1 : ℕ) : ℝ) ^ 2
  let U := ((W : ℝ) + 1) * D * N
  have hD : 1 ≤ D := by
    dsimp only [D]
    have hb : (1 : ℝ) ≤ (B + 1) ^ 2 := by nlinarith
    have he : (1 : ℝ) ≤ E + 1 := by linarith
    nlinarith
  have hN : 1 ≤ N := by
    dsimp only [N]
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith
  have hbase : B ^ 2 * E / 4 + 1 ≤ D := by
    have hprod : 0 ≤ B ^ 2 * E := mul_nonneg (sq_nonneg B) hE
    have hcompare : (B ^ 2 + 1) * (E + 1) ≤ D := by
      dsimp only [D]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    nlinarith [sq_nonneg B]
  have hWD : 1 ≤ ((W : ℝ) + 1) * D := by
    have hw0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    have hw : (1 : ℝ) ≤ (W : ℝ) + 1 := by linarith
    nlinarith
  have hU1 : ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) ≤ U := by
    have h := mul_le_mul_of_nonneg_left hbase (show 0 ≤ (W : ℝ) + 1 by positivity)
    dsimp only [U]
    nlinarith
  have hUN : N ≤ U := by dsimp only [U]; nlinarith
  have hU : 1 ≤ U := hN.trans hUN
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) + N by dsimp only [N]; positivity)
  change (sufficientCenterPrefix k W B E : ℝ) < ((W : ℝ) + 1) * (B ^ 2 * E / 4 + 1) + N + 1 at hceil
  have hXU : (sufficientCenterPrefix k W B E : ℝ) ≤ 3 * U := by linarith
  have hXpos : (0 : ℝ) < sufficientCenterPrefix k W B E := by exact_mod_cast sufficientCenterPrefix_pos k W B E hE
  have hlog := Real.log_le_log hXpos hXU
  have hlogD : Real.log D = 2 * Real.log (B + 1) + Real.log (E + 1) := by
    dsimp only [D]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hlogU : Real.log U = Real.log ((W : ℝ) + 1) + Real.log D + 2 * Real.log ((k + 1 : ℕ) : ℝ) := by
    dsimp only [U, N]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by linarith), Real.log_pow]
    norm_num
  rw [Real.log_mul (by norm_num) (by linarith), hlogU, hlogD] at hlog
  linarith
noncomputable def centerPrefixLogConstant : ℝ := centerWindowLogConstant + 9
theorem centerPrefixLogConstant_nonneg : 0 ≤ centerPrefixLogConstant := by
  unfold centerPrefixLogConstant
  have := centerWindowLogConstant_nonneg
  linarith
theorem log_sufficientCenterPrefix_square_le (Y k : ℕ) (hk : 0 < k) (hYk : Y ≤ k)
    (B : ℝ) (hB : 0 ≤ B) :
    Real.log (sufficientCenterPrefix k
      (sufficientCenterWindow k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k)) B ((k : ℝ) ^ 2) : ℝ) ≤
      2 * Real.log (B + 1) + centerPrefixLogConstant * logScale k ^ 5 := by
  let W := sufficientCenterWindow k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k)
  let K := logScale k
  have hK : 1 ≤ K := logScale_ge_one k hk
  have hK5 : 1 ≤ K ^ 5 := one_le_pow₀ hK
  have hKle : K ≤ K ^ 5 := by simpa only [pow_one] using pow_le_pow_right₀ hK (by decide : 1 ≤ (5 : ℕ))
  have hW : (1 : ℝ) ≤ W := by have h := sufficientCenterWindow_ge_sixteen k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k); change (16 : ℝ) ≤ W at h; linarith
  have hWplus : Real.log ((W : ℝ) + 1) ≤ Real.log 2 + Real.log (W : ℝ) := by
    have h := Real.log_le_log (by positivity : 0 < (W : ℝ) + 1) (show (W : ℝ) + 1 ≤ 2 * W by linarith)
    rwa [Real.log_mul (by norm_num) (by linarith)] at h
  have hEplus : Real.log ((k : ℝ) ^ 2 + 1) ≤ 2 * Real.log ((k + 1 : ℕ) : ℝ) := by
    have hsq : (k : ℝ) ^ 2 + 1 ≤ (((k + 1 : ℕ) : ℝ)) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h := Real.log_le_log (by positivity : 0 < (k : ℝ) ^ 2 + 1) hsq
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hN := log_succ_le_logScale k hk
  have hlogW := log_sufficientCenterWindow_le Y k hk hYk
  have h3 : Real.log (3 : ℝ) ≤ 3 := by have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have h2 : Real.log (2 : ℝ) ≤ 2 := by have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h := log_sufficientCenterPrefix_le k W B ((k : ℝ) ^ 2) hB (sq_nonneg _)
  change Real.log (sufficientCenterPrefix k W B ((k : ℝ) ^ 2) : ℝ) ≤
    2 * Real.log (B + 1) + centerPrefixLogConstant * K ^ 5
  dsimp only [centerPrefixLogConstant]
  change Real.log (W : ℝ) ≤ centerWindowLogConstant * K ^ 5 at hlogW
  change Real.log ((k + 1 : ℕ) : ℝ) ≤ K at hN
  nlinarith
end E345Port
end
section
namespace E345Port
noncomputable def centerPrefixPowerConstant (C : ℝ) : ℝ := 2 * C + centerPrefixLogConstant + 2
noncomputable def quasipolynomialCenterPrefix (k : ℕ) (C : ℝ) : ℕ :=
  Nat.ceil (Real.exp (centerPrefixPowerConstant C * logScale k ^ 6))
theorem log_sufficientCenterPrefix_exp_bound (Y k : ℕ) (hk : 0 < k) (hYk : Y ≤ k)
    (C : ℝ) (hC : 0 ≤ C) :
    Real.log (sufficientCenterPrefix k
      (sufficientCenterWindow k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k))
      (Real.exp (C * logScale k ^ 6)) ((k : ℝ) ^ 2) : ℝ) ≤
        centerPrefixPowerConstant C * logScale k ^ 6 := by
  let K := logScale k
  have hK : 1 ≤ K := logScale_ge_one k hk
  have hK6 : 1 ≤ K ^ 6 := one_le_pow₀ hK
  have hK56 : K ^ 5 ≤ K ^ 6 := pow_le_pow_right₀ hK (by decide)
  have hB1 : 1 ≤ Real.exp (C * K ^ 6) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (mul_nonneg hC (pow_nonneg (by linarith) _))
  have hlogB : Real.log (Real.exp (C * K ^ 6) + 1) ≤ Real.log 2 + C * K ^ 6 := by
    have h := Real.log_le_log (by positivity : 0 < Real.exp (C * K ^ 6) + 1)
      (show Real.exp (C * K ^ 6) + 1 ≤ 2 * Real.exp (C * K ^ 6) by linarith)
    rwa [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hpoly := mul_le_mul_of_nonneg_left hK56 centerPrefixLogConstant_nonneg
  have h := log_sufficientCenterPrefix_square_le Y k hk hYk (Real.exp (C * K ^ 6)) (Real.exp_pos _).le
  change _ ≤ centerPrefixPowerConstant C * K ^ 6
  unfold centerPrefixPowerConstant
  change Real.log (sufficientCenterPrefix k
    (sufficientCenterWindow k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k))
    (Real.exp (C * K ^ 6)) ((k : ℝ) ^ 2) : ℝ) ≤ _ at h
  nlinarith
theorem sufficientCenterPrefix_le_quasipolynomial (Y k : ℕ) (hk : 0 < k) (hYk : Y ≤ k)
    (C : ℝ) (hC : 0 ≤ C) :
    sufficientCenterPrefix k
      (sufficientCenterWindow k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k))
      (Real.exp (C * logScale k ^ 6)) ((k : ℝ) ^ 2) ≤ quasipolynomialCenterPrefix k C := by
  have hpos : (0 : ℝ) < (sufficientCenterPrefix k
      (sufficientCenterWindow k ((k : ℝ) ^ 2) (goodConductorEnvelope Y k))
      (Real.exp (C * logScale k ^ 6)) ((k : ℝ) ^ 2) : ℝ) := by
    exact_mod_cast sufficientCenterPrefix_pos k _ _ _ (sq_nonneg (k : ℝ))
  have h := (Real.log_le_iff_le_exp hpos).mp (log_sufficientCenterPrefix_exp_bound Y k hk hYk C hC)
  have hceil := h.trans (Nat.le_ceil _)
  change _ ≤ (quasipolynomialCenterPrefix k C : ℝ) at hceil
  exact_mod_cast hceil
theorem centerEnergy_mono (k u q : ℕ) {X Z : ℕ} (hXZ : X ≤ Z) :
    centerEnergy k u q X ≤ centerEnergy k u q Z := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hXZ)
  intro n _ _
  exact centerTerm_nonneg k u q n
theorem exists_good_quasipolynomial_center_bound (Y : ℕ) (hY : 0 < Y) (C : ℝ) (hC : 0 ≤ C) :
    ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧
      ((∀ d : ℕ, 0 < d → d ≤ k → ∃ w : ℕ → ℕ,
        AntitoneOn w (Set.Iio (d + 1)) ∧ weightMass (d + 1) w = d + 1 ∧
          coefficientL1 (flatPolynomial (d + 1) w) ≤ Real.exp (C * logScale k ^ 6)) →
      ∀ q u : ℕ, 1 < q → u.Coprime q → q ∣ k.factorial * (k + 1).factorial →
        (k : ℝ) ^ 2 < centerEnergy k u q (quasipolynomialCenterPrefix k C)) := by
  obtain ⟨k, hkY, hk2Y, hgood⟩ := exists_good_degree_explicit_center_bound Y hY
  have hk : 0 < k := hY.trans_le hkY
  refine ⟨k, hkY, hk2Y, ?_⟩
  intro hflat q u hq hu hdiv
  have h := hgood (Real.exp (C * logScale k ^ 6)) ((k : ℝ) ^ 2) hflat q u hq hu hdiv
  exact h.trans_le (centerEnergy_mono k u q (sufficientCenterPrefix_le_quasipolynomial Y k hk hkY C hC))
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem unit_circle_radial_norm (z : ℂ) (hz : ‖z‖ = 1) (r : ℝ) (hr : 0 ≤ r) :
    (1 + r) * ‖1 - z‖ ≤ 2 * ‖1 - (r : ℂ) * z‖ := by
  have hcircle : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hz
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    nlinarith
  have hre : -1 ≤ z.re := by
    have h := (abs_le.mp (by simpa only [hz] using Complex.abs_re_le_norm z)).1
    exact h
  have ha : ‖1 - z‖ ^ 2 = 2 - 2 * z.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith
  have hb : ‖1 - (r : ℂ) * z‖ ^ 2 = 1 + r ^ 2 - 2 * r * z.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h := congrArg (fun x : ℝ => r ^ 2 * x) hcircle
    nlinarith
  have hproduct : 0 ≤ (1 - r) ^ 2 * (1 + z.re) := mul_nonneg (sq_nonneg _) (by linarith)
  have hsquare : ((1 + r) * ‖1 - z‖) ^ 2 ≤ (2 * ‖1 - (r : ℂ) * z‖) ^ 2 := by
    rw [mul_pow, mul_pow, ha, hb]
    nlinarith
  have hleft : 0 ≤ (1 + r) * ‖1 - z‖ := mul_nonneg (by linarith) (norm_nonneg _)
  have hright : 0 ≤ 2 * ‖1 - (r : ℂ) * z‖ := by positivity
  nlinarith
theorem unit_circle_radial_ratio (z : ℂ) (hz : ‖z‖ = 1) (r : ℝ) (hr : 0 ≤ r) :
    ‖1 - z‖ ≤ (2 / (1 + r)) * ‖1 - (r : ℂ) * z‖ := by
  have h := unit_circle_radial_norm z hz r hr
  have hp : 0 < 1 + r := by linarith
  calc
    ‖1 - z‖ ≤ (2 * ‖1 - (r : ℂ) * z‖) / (1 + r) := (le_div_iff₀ hp).mpr (by nlinarith)
    _ = _ := by ring
noncomputable def radialFlatProduct (N : ℕ) (w : ℕ → ℕ) (r : ℝ) (z : ℂ) : ℂ :=
  ∏ i ∈ range N, (1 - (r : ℂ) * z ^ (i + 1)) ^ w i
theorem radialFlatProduct_norm (N : ℕ) (w : ℕ → ℕ) (r : ℝ) (z : ℂ) :
    ‖radialFlatProduct N w r z‖ =
      ∏ i ∈ range N, ‖1 - (r : ℂ) * z ^ (i + 1)‖ ^ w i := by
  simp only [radialFlatProduct, norm_prod, norm_pow]
theorem flatPolynomial_norm_le_radial (N : ℕ) (w : ℕ → ℕ)
    (z : ℂ) (hz : ‖z‖ = 1) (r : ℝ) (hr : 0 ≤ r) :
    ‖((flatPolynomial N w).map (Int.castRingHom ℂ)).eval z‖ ≤
      (2 / (1 + r)) ^ weightMass N w * ‖radialFlatProduct N w r z‖ := by
  have hC : 0 ≤ 2 / (1 + r) := by positivity
  simp only [flatPolynomial, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, eval_prod, eval_pow, eval_sub, eval_one, eval_X,
    norm_prod, norm_pow]
  calc
    _ ≤ ∏ i ∈ range N, ((2 / (1 + r)) * ‖1 - (r : ℂ) * z ^ (i + 1)‖) ^ w i := by
      apply Finset.prod_le_prod
      · intro i _
        positivity
      · intro i _
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact unit_circle_radial_ratio (z ^ (i + 1)) (by simp only [norm_pow, hz, one_pow]) r hr
    _ = _ := by
      simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, radialFlatProduct_norm, weightMass]
end E345Port
end
section
namespace E345Port
open Finset
theorem unit_radial_factor_ne_zero (z : ℂ) (hz : ‖z‖ = 1) (r : ℝ)
    (hr : 0 ≤ r) (hr1 : r < 1) : 1 - (r : ℂ) * z ≠ 0 := by
  intro h
  have heq := congrArg norm (sub_eq_zero.mp h)
  simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, hz, mul_one] at heq
  linarith
theorem unit_radial_log_hasSum (z : ℂ) (hz : ‖z‖ = 1) (r : ℝ)
    (hr : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun m : ℕ => (r ^ m / (m : ℝ)) * (z ^ m).re)
      (-Real.log ‖1 - (r : ℂ) * z‖) := by
  have hnorm : ‖(r : ℂ) * z‖ < 1 := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, hz, mul_one] using hr1
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hnorm)
  convert! h using 1
  · funext m
    rw [mul_pow, ← Complex.ofReal_pow]
    change _ = (((r ^ m : ℝ) : ℂ) * z ^ m / ((m : ℝ) : ℂ)).re
    rw [Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp only [Complex.neg_re, Complex.log_re]
theorem log_radialFlatProduct (N : ℕ) (w : ℕ → ℕ) (z : ℂ) (hz : ‖z‖ = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    Real.log ‖radialFlatProduct N w r z‖ =
      ∑ i ∈ range N, (w i : ℝ) * Real.log ‖1 - (r : ℂ) * z ^ (i + 1)‖ := by
  rw [radialFlatProduct_norm, Real.log_prod]
  · apply sum_congr rfl
    intro i _
    exact Real.log_pow _ _
  · intro i _
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr
      (unit_radial_factor_ne_zero (z ^ (i + 1)) (by simp only [norm_pow, hz, one_pow]) r hr hr1))
theorem radialFlatProduct_log_hasSum (N : ℕ) (w : ℕ → ℕ) (z : ℂ) (hz : ‖z‖ = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun m : ℕ => (r ^ m / (m : ℝ)) *
      ∑ i ∈ range N, (w i : ℝ) * (z ^ ((i + 1) * m)).re)
      (-Real.log ‖radialFlatProduct N w r z‖) := by
  have hsum := hasSum_sum (s := range N) (f := fun i m : ℕ =>
    (w i : ℝ) * ((r ^ m / (m : ℝ)) * ((z ^ (i + 1)) ^ m).re))
    (fun i _ => (unit_radial_log_hasSum (z ^ (i + 1))
      (by simp only [norm_pow, hz, one_pow]) r hr hr1).mul_left (w i : ℝ))
  convert! hsum using 1
  · funext m
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← pow_mul]
    ring
  · rw [log_radialFlatProduct N w z hz r hr hr1, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
end E345Port
end
section
namespace E345Port
open Finset
def flatCosineNonnegative (N : ℕ) (w : ℕ → ℕ) (a : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ a + ∑ i ∈ range N, (w i : ℝ) * (z ^ (i + 1)).re
theorem radialFlatProduct_ne_zero (N : ℕ) (w : ℕ → ℕ) (z : ℂ) (hz : ‖z‖ = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) : radialFlatProduct N w r z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact pow_ne_zero _ (unit_radial_factor_ne_zero (z ^ (i + 1))
    (by simp only [norm_pow, hz, one_pow]) r hr hr1)
theorem radial_log_upper_of_cosine (N : ℕ) (w : ℕ → ℕ) (a : ℝ)
    (hcos : flatCosineNonnegative N w a) (z : ℂ) (hz : ‖z‖ = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    Real.log ‖radialFlatProduct N w r z‖ ≤ a * Real.log (1 / (1 - r)) := by
  have hnorm : ‖1 - (r : ℂ) * 1‖ = 1 - r := by
    have heq : (1 - (r : ℂ) * 1) = ((1 - r : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr1)]
  have hb : HasSum (fun m : ℕ => r ^ m / (m : ℝ)) (-Real.log (1 - r)) := by
    have h := unit_radial_log_hasSum (1 : ℂ) (by norm_num) r hr hr1
    rw [hnorm] at h
    simpa only [one_pow, Complex.one_re, mul_one] using h
  have hsum := radialFlatProduct_log_hasSum N w z hz r hr hr1
  have hleft := hb.mul_left (-a)
  have hpoint : ∀ m : ℕ, (-a) * (r ^ m / (m : ℝ)) ≤
      (r ^ m / (m : ℝ)) * ∑ i ∈ range N, (w i : ℝ) * (z ^ ((i + 1) * m)).re := by
    intro m
    have h := hcos (z ^ m) (by simp only [norm_pow, hz, one_pow])
    have heq : (∑ i ∈ range N, (w i : ℝ) * ((z ^ m) ^ (i + 1)).re) =
        ∑ i ∈ range N, (w i : ℝ) * (z ^ ((i + 1) * m)).re := by
      apply sum_congr rfl
      intro i _
      rw [← pow_mul, Nat.mul_comm m (i + 1)]
    rw [heq] at h
    have hnonneg : 0 ≤ r ^ m / (m : ℝ) := div_nonneg (pow_nonneg hr _) (Nat.cast_nonneg _)
    have hm := mul_le_mul_of_nonneg_left (show -a ≤ ∑ i ∈ range N, (w i : ℝ) * (z ^ ((i + 1) * m)).re by linarith) hnonneg
    nlinarith
  have hbound := hasSum_le hpoint hleft hsum
  rw [Real.log_div one_ne_zero (ne_of_gt (sub_pos.mpr hr1)), Real.log_one, zero_sub]
  nlinarith
theorem flatPolynomial_sup_norm_from_cosine (N : ℕ) (w : ℕ → ℕ) (a : ℝ)
    (hcos : flatCosineNonnegative N w a) (z : ℂ) (hz : ‖z‖ = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    ‖((flatPolynomial N w).map (Int.castRingHom ℂ)).eval z‖ ≤
      Real.exp ((weightMass N w : ℝ) * Real.log (2 / (1 + r)) + a * Real.log (1 / (1 - r))) := by
  have hrad : ‖radialFlatProduct N w r z‖ ≤ Real.exp (a * Real.log (1 / (1 - r))) :=
    (Real.log_le_iff_le_exp (norm_pos_iff.mpr (radialFlatProduct_ne_zero N w z hz r hr hr1))).mp
      (radial_log_upper_of_cosine N w a hcos z hz r hr hr1)
  have h := (flatPolynomial_norm_le_radial N w z hz r hr).trans
    (mul_le_mul_of_nonneg_left hrad (by positivity : 0 ≤ (2 / (1 + r)) ^ weightMass N w))
  have hpow : (2 / (1 + r)) ^ weightMass N w =
      Real.exp ((weightMass N w : ℝ) * Real.log (2 / (1 + r))) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity : 0 < 2 / (1 + r))]
  rw [hpow, ← Real.exp_add] at h
  exact h
theorem flatPolynomial_sup_norm_mass_bound (N : ℕ) (w : ℕ → ℕ) (a : ℝ)
    (hcos : flatCosineNonnegative N w a) (hJ : 0 < weightMass N w)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖((flatPolynomial N w).map (Int.castRingHom ℂ)).eval z‖ ≤
      Real.exp (1 + a * Real.log (weightMass N w : ℝ)) := by
  let J : ℝ := weightMass N w
  let r := 1 - 1 / J
  have hJ1 : 1 ≤ J := by dsimp only [J]; exact_mod_cast (show 1 ≤ weightMass N w from hJ)
  have hJpos : 0 < J := by linarith
  have hr : 0 ≤ r := by
    dsimp only [r]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hJ1
    norm_num only [one_div_one] at h
    exact sub_nonneg.mpr h
  have hr1 : r < 1 := by dsimp only [r]; have h := one_div_pos.mpr hJpos; linarith
  have hp : 0 < 1 + r := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) hp)
  have hratio : J * (2 / (1 + r) - 1) ≤ 1 := by
    have hJr : J * r = J - 1 := by dsimp only [r]; field_simp [ne_of_gt hJpos]
    calc
      _ = (2 * J - J * (1 + r)) / (1 + r) := by field_simp [ne_of_gt hp]
      _ ≤ 1 := (div_le_iff₀ hp).mpr (by nlinarith)
  have hscale : J * Real.log (2 / (1 + r)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hlog hJpos.le).trans hratio
  have hinv : 1 / (1 - r) = J := by dsimp only [r]; field_simp [ne_of_gt hJpos]; ring
  have h := flatPolynomial_sup_norm_from_cosine N w a hcos z hz r hr hr1
  rw [hinv] at h
  exact h.trans (Real.exp_le_exp.mpr (by change J * Real.log (2 / (1 + r)) + _ ≤ _; linarith))
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem complex_coefficient_norm_le_unit_bound (p : ℂ[X]) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ M) (j : ℕ) : ‖p.coeff j‖ ≤ M := by
  have hf : CircleIntegrable (fun z : ℂ => ‖p.eval z‖ ^ 2) 0 1 :=
    (p.continuous.norm.pow 2).continuousOn.circleIntegrable'
  have havg : Real.circleAverage (fun z : ℂ => ‖p.eval z‖ ^ 2) 0 1 ≤ M ^ 2 := by
    apply Real.circleAverage_mono_on_of_le_circle hf
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right, abs_one] using hz
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound z hz1) 2
  rw [← p.sum_sq_norm_coeff_eq_circleAverage] at havg
  by_cases hj : p.coeff j = 0
  · simpa only [hj, norm_zero] using hM
  · have hmem : j ∈ p.support := mem_support_iff.mpr hj
    have hterm : ‖p.coeff j‖ ^ 2 ≤ ∑ i ∈ p.support, ‖p.coeff i‖ ^ 2 :=
      single_le_sum (fun i _ => sq_nonneg ‖p.coeff i‖) hmem
    have hn : 0 ≤ ‖p.coeff j‖ := norm_nonneg _
    nlinarith
theorem coefficientL1_le_unit_bound (p : ℤ[X]) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ z : ℂ, ‖z‖ = 1 → ‖(p.map (Int.castRingHom ℂ)).eval z‖ ≤ M) :
    coefficientL1 p ≤ ((p.natDegree : ℝ) + 1) * M := by
  unfold coefficientL1
  calc
    _ ≤ ∑ _i ∈ range (p.natDegree + 1), M := by
      apply sum_le_sum
      intro i _
      have h := complex_coefficient_norm_le_unit_bound (p.map (Int.castRingHom ℂ)) M hM hbound i
      simpa only [coeff_map, Int.coe_castRingHom, Complex.norm_intCast] using h
    _ = _ := by simp
theorem coefficientL1_flat_from_cosine (N : ℕ) (w : ℕ → ℕ) (a : ℝ)
    (hcos : flatCosineNonnegative N w a) (hJ : 0 < weightMass N w) :
    coefficientL1 (flatPolynomial N w) ≤
      ((N : ℝ) * weightMass N w + 1) * Real.exp (1 + a * Real.log (weightMass N w : ℝ)) := by
  have h := coefficientL1_le_unit_bound (flatPolynomial N w)
    (Real.exp (1 + a * Real.log (weightMass N w : ℝ))) (Real.exp_pos _).le
    (fun z hz => flatPolynomial_sup_norm_mass_bound N w a hcos hJ z hz)
  have hdegree : ((flatPolynomial N w).natDegree : ℝ) ≤ (N : ℝ) * weightMass N w := by
    exact_mod_cast flatPolynomial_natDegree_le N w
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
end E345Port
end
section
namespace E345Port
noncomputable def flatNormConstant : ℝ := (2 : ℝ) ^ 32 + 5
theorem flatNormConstant_nonneg : 0 ≤ flatNormConstant := by unfold flatNormConstant; positivity
theorem flat_coefficient_norm_from_cosine (J : ℕ) (hJ : 0 < J) (w : ℕ → ℕ) (a : ℝ)
    (hmass : weightMass J w = J) (hcos : flatCosineNonnegative J w a)
    (ha : a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5) :
    coefficientL1 (flatPolynomial J w) ≤
      Real.exp (flatNormConstant * (1 + Real.log (J : ℝ)) ^ 6) := by
  let L := Real.log (J : ℝ)
  let K := 1 + L
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J from hJ)
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hL : 0 ≤ L := Real.log_nonneg hJ1
  have hK : 1 ≤ K := by dsimp only [K]; linarith
  have hK0 : 0 ≤ K := by linarith
  have hK6 : 1 ≤ K ^ 6 := one_le_pow₀ hK
  have hKle : K ≤ K ^ 6 := by simpa only [pow_one] using pow_le_pow_right₀ hK (by decide : 1 ≤ (6 : ℕ))
  have hcoef := coefficientL1_flat_from_cosine J w a hcos (by omega)
  rw [hmass] at hcoef
  have hsize : (J : ℝ) * J + 1 ≤ ((J : ℝ) + 1) ^ 2 := by nlinarith
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogJ1 : Real.log ((J : ℝ) + 1) ≤ 1 + L := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (J : ℝ) + 1)
      (show (J : ℝ) + 1 ≤ 2 * J by linarith)
    rw [Real.log_mul (by norm_num) (ne_of_gt hJpos)] at h
    dsimp only [L]
    linarith
  have haL : a * L ≤ (2 : ℝ) ^ 32 * K ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_right ha hL
    have h2 : K ^ 5 * L ≤ K ^ 6 := by
      have h := mul_le_mul_of_nonneg_left (show L ≤ K by dsimp only [K]; linarith) (pow_nonneg hK0 5)
      simpa only [← pow_succ] using h
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2 : ℝ) ^ 32 by positivity)
    dsimp only [K, L] at h1 h3 ⊢
    nlinarith
  have hexponent : 2 * Real.log ((J : ℝ) + 1) + 1 + a * L ≤ flatNormConstant * K ^ 6 := by
    unfold flatNormConstant
    nlinarith
  calc
    coefficientL1 (flatPolynomial J w) ≤ ((J : ℝ) * J + 1) * Real.exp (1 + a * L) := hcoef
    _ ≤ ((J : ℝ) + 1) ^ 2 * Real.exp (1 + a * L) :=
      mul_le_mul_of_nonneg_right hsize (Real.exp_pos _).le
    _ = Real.exp (2 * Real.log ((J : ℝ) + 1) + 1 + a * L) := by
      have hp : ((J : ℝ) + 1) ^ 2 = Real.exp (2 * Real.log ((J : ℝ) + 1)) := by
        rw [show 2 * Real.log ((J : ℝ) + 1) = Real.log ((J : ℝ) + 1) + Real.log ((J : ℝ) + 1) by ring,
          Real.exp_add, Real.exp_log (by positivity : 0 < (J : ℝ) + 1), pow_two]
      rw [hp, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr hexponent
theorem flat_coefficient_norm_below_degree (k J : ℕ) (hk : 0 < k) (hJ : 0 < J)
    (hJk : J ≤ k + 1) (w : ℕ → ℕ) (a : ℝ)
    (hmass : weightMass J w = J) (hcos : flatCosineNonnegative J w a)
    (ha : a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5) :
    coefficientL1 (flatPolynomial J w) ≤ Real.exp (flatNormConstant * logScale k ^ 6) := by
  have hlog : 1 + Real.log (J : ℝ) ≤ logScale k := by
    have h := Real.log_le_log (by exact_mod_cast hJ)
      (show (J : ℝ) ≤ ((2 * k : ℕ) : ℝ) by exact_mod_cast (show J ≤ 2 * k by omega))
    unfold logScale
    linarith
  have hnonneg : 0 ≤ 1 + Real.log (J : ℝ) := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ J by exact_mod_cast (show 1 ≤ J from hJ))
    linarith
  exact (flat_coefficient_norm_from_cosine J hJ w a hmass hcos ha).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hlog 6) flatNormConstant_nonneg))
end E345Port
end
section
namespace E345Port
open Finset
theorem flatCosineNonnegative_of_real (N : ℕ) (w : ℕ → ℕ) (a : ℝ)
    (hcos : ∀ θ : ℝ, 0 ≤ a + ∑ i ∈ range N,
      (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) :
    flatCosineNonnegative N w a := by
  intro z hz
  obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff z).mp hz
  have heq : (∑ i ∈ range N, (w i : ℝ) *
      (Complex.exp ((θ : ℂ) * Complex.I) ^ (i + 1)).re) =
      ∑ i ∈ range N, (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ) := by
    apply sum_congr rfl
    intro i _
    rw [← Complex.exp_nat_mul]
    have harg : ((i + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
        ((((i + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [heq]
  exact hcos θ
theorem flat_family_from_cosine_existence
    (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
      AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
      (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ range J, (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
      a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5)
    (k : ℕ) (hk : 0 < k) :
    ∀ d : ℕ, 0 < d → d ≤ k → ∃ w : ℕ → ℕ,
      AntitoneOn w (Set.Iio (d + 1)) ∧ weightMass (d + 1) w = d + 1 ∧
        coefficientL1 (flatPolynomial (d + 1) w) ≤ Real.exp (flatNormConstant * logScale k ^ 6) := by
  intro d _hd hdk
  obtain ⟨w, a, hw, hmass, hcos, ha⟩ := hinput (d + 1) (Nat.succ_pos _)
  exact ⟨w, hw, hmass, flat_coefficient_norm_below_degree k (d + 1) hk (Nat.succ_pos _)
    (Nat.succ_le_succ hdk) w a hmass (flatCosineNonnegative_of_real (d + 1) w a hcos) ha⟩
theorem exists_good_center_bound_from_cosine_existence
    (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
      AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
      (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ range J, (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
      a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5)
    (Y : ℕ) (hY : 0 < Y) :
    ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧ ∀ q u : ℕ,
      1 < q → u.Coprime q → q ∣ k.factorial * (k + 1).factorial →
        (k : ℝ) ^ 2 < centerEnergy k u q (quasipolynomialCenterPrefix k flatNormConstant) := by
  obtain ⟨k, hkY, hk2Y, hcenter⟩ :=
    exists_good_quasipolynomial_center_bound Y hY flatNormConstant flatNormConstant_nonneg
  refine ⟨k, hkY, hk2Y, ?_⟩
  exact hcenter (flat_family_from_cosine_existence hinput k (hY.trans_le hkY))
end E345Port
end
section
open Function AddAction
open scoped Pointwise
namespace Finset
variable {ι α : Type*}
section AddGroup
variable [AddGroup α] [DecidableEq α] {s t : Finset α} {a : α}
end AddGroup
variable [AddCommGroup α] [DecidableEq α] {s t : Finset α} {a : α}
end Finset
end
section
open Real Filter
open scoped Topology
namespace Erdos345Envelope
end Erdos345Envelope
open Finset Real
namespace Erdos345Envelope
end Erdos345Envelope
end
open Filter Erdos345Envelope in
theorem OMA.solution : OMA.R_Erdos345_erdos_345_R1_H2_R1_H2_R1.H1 :=
  fun hinput Y hY => E345Port.exists_good_center_bound_from_cosine_existence hinput Y hY
