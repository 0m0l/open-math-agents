import OMAReductions.R_Erdos345_erdos_345_R1_H2_R1_H2_R1
import Mathlib

/-! The combinatorial half of the Erdős 345 construction: from the cosine input and the center bound,
an interval of sums of distinct k-th powers, with the center bound threaded as hypothesis hcb.
Ported from the formalization of Howe, Huffman, Kohlmeyer and Kruer, "Infinitely many decreases in the
thresholds for sums of distinct powers" (2026), at Ghuffy1/erdos345, commit
78012848fd02d20ffd2d2dec70fdc7408483f201, adapted to this Mathlib; unused declarations and comments removed. -/
section
theorem ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h
theorem ite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h
theorem dite_eq_right {α : Sort*} {p : Prop} [Decidable p] {x : p → α} {y : ¬p → α}
    (h : ¬p) : (if h : p then x h else y h) = y h := dif_neg h
def Set.equivOfEq {α : Type*} {s t : Set α} (h : s = t) : s ≃ t := Equiv.setCongr h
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
theorem normalizedMoment_pos (N : ℕ) (a : ℕ → ℕ) : 0 < normalizedMoment N a := by
  apply prod_pos
  intro i _
  exact pow_pos (Nat.succ_pos i) _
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
end E345Port
end
section
namespace E345Port
def representedUpTo (k B m : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ b ∈ S, 0 < b ∧ b ≤ B) ∧ ∑ b ∈ S, b ^ k = m
def representedInterval (k B a L : ℕ) : Prop :=
  ∀ m : ℕ, a ≤ m → m ≤ a + L → representedUpTo k B m
theorem succ_pow_mul_sub_le (k b : ℕ) (hk : k ≤ b) :
    (b + 1) ^ k * (b - k) ≤ b ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega : k ≤ b)
    have hstep : b - k = b - (k + 1) + 1 := by omega
    have hfactor : (b + 1) * (b - (k + 1)) ≤ b * (b - k) := by
      rw [hstep]
      nlinarith [Nat.sub_le b (k + 1)]
    calc
      (b + 1) ^ (k + 1) * (b - (k + 1)) =
          (b + 1) ^ k * ((b + 1) * (b - (k + 1))) := by ring
      _ ≤ (b + 1) ^ k * (b * (b - k)) :=
        Nat.mul_le_mul_left _ hfactor
      _ = b * ((b + 1) ^ k * (b - k)) := by ring
      _ ≤ b * b ^ (k + 1) := Nat.mul_le_mul_left b hprev
      _ = b ^ (k + 1 + 1) := by ring
theorem next_power_le_twice {k b : ℕ} (hb : 0 < b) (hk : 2 * k ≤ b) :
    (b + 1) ^ k ≤ 2 * b ^ k := by
  have hprev := succ_pow_mul_sub_le k b (by omega)
  have hfactor : b ≤ 2 * (b - k) := by omega
  have hmul := Nat.mul_le_mul_left ((b + 1) ^ k) hfactor
  have hbound : (b + 1) ^ k * b ≤ (2 * b ^ k) * b := by
    rw [pow_succ] at hprev
    nlinarith
  by_contra h
  have hstrict := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge h) hb
  exact (Nat.not_lt_of_ge hbound) hstrict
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
theorem flatQuotient_coeff_nonneg (N : ℕ) (a : ℕ → ℕ) (j : ℕ) :
    0 ≤ (flatQuotient N a).coeff j := by
  simp only [flatQuotient, coeff_map]
  exact Nat.cast_nonneg _
theorem flatQuotient_eval_one (N : ℕ) (a : ℕ → ℕ) :
    (flatQuotient N a).eval 1 = (normalizedMoment N a : ℤ) := by
  rw [flatQuotient_eq_product]
  simp [normalizedMoment, eval_prod, eval_finsetSum]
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
theorem flatPolynomial_ne_zero (N : ℕ) (a : ℕ → ℕ) : flatPolynomial N a ≠ 0 := by
  intro h
  have hc := flatPolynomial_coeff_zero N a
  rw [h, coeff_zero] at hc
  exact zero_ne_one hc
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
theorem X_sub_one_power_dvd_flatPolynomial (N : ℕ) (a : ℕ → ℕ) :
    ((X - 1 : ℤ[X]) ^ weightMass N a) ∣ flatPolynomial N a := by
  refine ⟨(C (-1)) ^ weightMass N a * flatQuotient N a, ?_⟩
  rw [flatPolynomial_factor]
  have heq : (1 - X : ℤ[X]) = C (-1) * (X - 1) := by simp
  rw [heq, mul_pow]
  ring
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
theorem shiftAction_annihilates_of_difference {R : Type*} [CommRing R]
    (p : R[X]) (f : ℕ → R) (s : ℕ) (hdiv : (X - 1 : R[X]) ^ s ∣ p)
    (hdiff : iteratedDifference s f = 0) : shiftAction p f = 0 := by
  obtain ⟨Q, hQ⟩ := hdiv
  rw [hQ, mul_comm, shiftAction_mul, shiftAction_difference_power, hdiff,
    shiftAction_zero_sequence]
theorem flatPolynomial_annihilates_power {R : Type*} [CommRing R]
    (N : ℕ) (a : ℕ → ℕ) (k : ℕ) (hk : k < weightMass N a) (c : R) :
    shiftAction ((flatPolynomial N a).map (Int.castRingHom R))
      (fun n : ℕ => c * (n : R) ^ k) = 0 := by
  let p := (flatPolynomial N a).map (Int.castRingHom R)
  have hdiv : (X - 1 : R[X]) ^ weightMass N a ∣ p := by
    have h := Polynomial.map_dvd (Int.castRingHom R) (X_sub_one_power_dvd_flatPolynomial N a)
    simpa only [Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_one] using h
  have hz := shiftAction_annihilates_of_difference p (fun n : ℕ => (n : R) ^ k)
    (weightMass N a) hdiv (iteratedDifference_power_vanish k _ hk)
  change shiftAction p (c • (fun n : ℕ => (n : R) ^ k)) = 0
  rw [map_smul, hz, smul_zero]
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
open Finset
noncomputable def centerTerm (k u q n : ℕ) : ℝ :=
  Real.sin (Real.pi * (u : ℝ) * (n : ℝ) ^ k / (q : ℝ)) ^ 2
noncomputable def centerEnergy (k u q X : ℕ) : ℝ := ∑ n ∈ range X, centerTerm k u q n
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
theorem sineEnergy_nonneg (f : ℕ → ℝ) (X : ℕ) : 0 ≤ sineEnergy f X :=
  sum_nonneg (fun _ _ => sq_nonneg _)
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
theorem exists_flat_power_recurrence (N : ℕ) (a : ℕ → ℕ) (k : ℕ)
    (hk : k < weightMass N a) (α : ℝ) (X : ℕ)
    (hX : (flatPolynomial N a).natDegree ≤ X) :
    ∃ b L : ℕ, ∃ g : ℕ → ℤ,
      b + L ≤ X - (flatPolynomial N a).natDegree ∧
      ((X - (flatPolynomial N a).natDegree : ℕ) : ℝ) /
          (coefficientL1 (flatPolynomial N a) ^ 2 * sineEnergy (fun n => α * (n : ℝ) ^ k) X / 4 + 1)
        - 1 ≤ (L : ℝ) ∧
      shiftAction (flatPolynomial N a) g = 0 ∧
      (∀ j < (flatPolynomial N a).natDegree + L,
        g (b + j) = round (α * ((b + j : ℕ) : ℝ) ^ k)) ∧
      (∑ j ∈ range ((flatPolynomial N a).natDegree + L),
        (α * ((b + j : ℕ) : ℝ) ^ k - (g (b + j) : ℝ)) ^ 2)
        ≤ sineEnergy (fun n => α * (n : ℝ) ^ k) X / 4 := by
  apply exists_rounded_recurrence (flatPolynomial N a) (flatPolynomial_coeff_zero N a) _
    (fun n => α * (n : ℝ) ^ k) (X - (flatPolynomial N a).natDegree) X
    (by omega)
  · intro n _
    exact congrFun (flatPolynomial_annihilates_power N a k hk α) n
  · rw [flatPolynomial_leadingCoeff, ← pow_mul, Nat.mul_comm (weightMass N a) 2, pow_mul]
    norm_num
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem shiftAction_C {R : Type*} [CommRing R] (c : R) (f : ℕ → R) :
    shiftAction (C c) f = c • f := by
  funext n
  simp [shiftAction_sum]
theorem shiftAction_one_sub_X_power {R : Type*} [CommRing R] (f : ℕ → R) (s : ℕ) :
    shiftAction ((1 - X : R[X]) ^ s) f = (-1 : R) ^ s • iteratedDifference s f := by
  have heq : (1 - X : R[X]) ^ s = C ((-1 : R) ^ s) * (X - 1) ^ s := by
    have hlin : (1 - X : R[X]) = C (-1) * (X - 1) := by simp
    rw [hlin, mul_pow, map_pow]
  rw [heq, shiftAction_mul, shiftAction_C, shiftAction_difference_power]
theorem coefficientL1_flatQuotient (N : ℕ) (a : ℕ → ℕ) :
    coefficientL1 (flatQuotient N a) = (normalizedMoment N a : ℝ) := by
  have heval := eval_eq_sum_range (p := flatQuotient N a) (1 : ℤ)
  simp only [one_pow, mul_one] at heval
  calc
    coefficientL1 (flatQuotient N a) =
        ∑ i ∈ range ((flatQuotient N a).natDegree + 1), ((flatQuotient N a).coeff i : ℝ) := by
      apply sum_congr rfl
      intro i _
      apply abs_of_nonneg
      exact_mod_cast flatQuotient_coeff_nonneg N a i
    _ = (((flatQuotient N a).eval (1 : ℤ) : ℤ) : ℝ) := by exact_mod_cast heval.symm
    _ = (normalizedMoment N a : ℝ) := by rw [flatQuotient_eval_one]; rfl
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
theorem chebyshevCoefficientMass_sq_le {D : ℕ} (c : Fin D → ℂ) :
    chebyshevCoefficientMass c ^ 2 ≤ (D : ℝ) * ∑ j, ‖c j‖ ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin D))
    (fun _ => (1 : ℝ)) (fun j => ‖c j‖)
  simpa only [chebyshevCoefficientMass, one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using h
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
theorem shiftedChebyshevSeries_sampled_energy_lower {D : ℕ} (hD : 0 < D)
    (c : Fin D → ℂ) (L : ℕ) (hL : 0 < L) :
    (Real.pi / (32 * (D : ℝ)) - 4 * (D : ℝ) ^ 3 / L) * (∑ j, ‖c j‖ ^ 2) ≤
      (1 / (L : ℝ)) * ∑ n ∈ range L, ‖shiftedChebyshevSeries c ((n : ℝ) / L)‖ ^ 2 := by
  have herror := (abs_le.mp (shiftedChebyshevSeries_sampling_error c L hL)).1
  have hlow := shiftedChebyshevSeries_continuous_energy_lower hD c
  have hB := mul_le_mul_of_nonneg_left (chebyshevCoefficientMass_sq_le c)
    (by positivity : 0 ≤ 4 * (D : ℝ) ^ 2 / L)
  ring_nf at herror hlow hB ⊢
  nlinarith
theorem shiftedChebyshevSeries_sampled_half_energy_lower {D : ℕ} (hD : 0 < D)
    (c : Fin D → ℂ) (L : ℕ) (hL : 0 < L)
    (hlarge : 256 * (D : ℝ) ^ 4 ≤ Real.pi * L) :
    Real.pi / (64 * (D : ℝ)) * (∑ j, ‖c j‖ ^ 2) ≤
      (1 / (L : ℝ)) * ∑ n ∈ range L, ‖shiftedChebyshevSeries c ((n : ℝ) / L)‖ ^ 2 := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have he : 4 * (D : ℝ) ^ 3 / L ≤ Real.pi / (64 * (D : ℝ)) := by
    apply (div_le_div_iff₀ hLR (by positivity : 0 < 64 * (D : ℝ))).mpr
    nlinarith [hlarge]
  have h := shiftedChebyshevSeries_sampled_energy_lower hD c L hL
  have hcoef : Real.pi / (64 * (D : ℝ)) ≤
      Real.pi / (32 * (D : ℝ)) - 4 * (D : ℝ) ^ 3 / L := by
    have hp : Real.pi / (32 * (D : ℝ)) = 2 * (Real.pi / (64 * (D : ℝ))) := by ring
    linarith
  exact (mul_le_mul_of_nonneg_right hcoef (sum_nonneg (fun _ _ => sq_nonneg _))).trans h
end E345Port
end
section
namespace E345Port
open Finset Complex
open scoped ComplexConjugate
noncomputable def chebyshevMixingCost (R D : ℕ) (δ : ℝ) : ℝ :=
  4 * R * (D : ℝ) ^ 2 + (R : ℝ) ^ 2 * (1 + 4 * (D : ℝ) ^ 2) * (2 / δ)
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
theorem scaled_chebyshev_samples {D : ℕ} (P : ℂ[X]) (d : Fin D → ℂ)
    (L : ℕ) (hL : 0 < L)
    (hd : P.comp (C (L : ℂ) * X) = ∑ j, d j • shiftedChebyshev ℂ j) (n : ℕ) :
    shiftedChebyshevSeries d ((n : ℝ) / L) = P.eval (n : ℂ) := by
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hL
  have hx : (L : ℂ) * (((n : ℝ) / L : ℝ) : ℂ) = n := by push_cast; field_simp
  have h := congrArg (fun Q : ℂ[X] => Q.eval (((n : ℝ) / L : ℝ) : ℂ)) hd
  simp only [eval_comp, eval_mul, eval_C, eval_X, hx, eval_finsetSum, eval_smul, smul_eq_mul] at h
  exact h.symm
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
end E345Port
end
section
namespace E345Port
open Finset
def conductorCoefficient (N k : ℕ) : ℝ :=
  2 * (((Nat.log 2 N : ℝ) + 1) * ((Nat.log 2 N : ℝ) + 5)) +
    ((Nat.log 2 N : ℝ) + 1) * ((Nat.log 2 k : ℝ) + 1)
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
end E345Port
end
section
namespace E345Port
noncomputable def goodConductorEnvelope (Y k : ℕ) : ℝ :=
  Real.log ((2 * k : ℕ) : ℝ) +
    4 * ((Nat.log 2 (2 * Y) + 2 : ℕ) : ℝ) * (harmonic (2 * Y) : ℝ) * Real.log (k : ℝ) +
    3 * Real.log ((k + 1 : ℕ) : ℝ)
end E345Port
end
section
namespace E345Port
noncomputable def centerWindowExponent (k : ℕ) (E H : ℝ) : ℝ :=
  4 * conductorCoefficient (k + 1) k *
    (2 * H + 2 * energyHeightConstant (k + 1) (E / 4) + 16 * Real.log ((k + 1 : ℕ) : ℝ))
end E345Port
end
section
namespace E345Port
noncomputable def logScale (k : ℕ) : ℝ := 1 + Real.log ((2 * k : ℕ) : ℝ)
theorem logScale_ge_one (k : ℕ) (hk : 0 < k) : 1 ≤ logScale k := by
  have h : 0 ≤ Real.log ((2 * k : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * k by omega))
  exact le_add_of_nonneg_right h
end E345Port
end
section
namespace E345Port
noncomputable def centerExponentConstant : ℝ :=
  4 * (3 * (1 / Real.log 2 + 5) ^ 2) *
    (2 * (4 / Real.log 2 + 12) + 2 * (3 + Real.log 64) + 16)
theorem centerExponentConstant_nonneg : 0 ≤ centerExponentConstant := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog64 : 0 ≤ Real.log (64 : ℝ) := Real.log_nonneg (by norm_num)
  unfold centerExponentConstant
  positivity
end E345Port
end
section
namespace E345Port
noncomputable def centerWindowLogConstant : ℝ := centerExponentConstant + 2048
theorem centerWindowLogConstant_nonneg : 0 ≤ centerWindowLogConstant := by
  unfold centerWindowLogConstant
  have := centerExponentConstant_nonneg
  linarith
end E345Port
end
section
namespace E345Port
noncomputable def centerPrefixLogConstant : ℝ := centerWindowLogConstant + 9
theorem centerPrefixLogConstant_nonneg : 0 ≤ centerPrefixLogConstant := by
  unfold centerPrefixLogConstant
  have := centerWindowLogConstant_nonneg
  linarith
end E345Port
end
section
namespace E345Port
noncomputable def centerPrefixPowerConstant (C : ℝ) : ℝ := 2 * C + centerPrefixLogConstant + 2
noncomputable def quasipolynomialCenterPrefix (k : ℕ) (C : ℝ) : ℕ :=
  Nat.ceil (Real.exp (centerPrefixPowerConstant C * logScale k ^ 6))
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
end E345Port
end
section
namespace E345Port
theorem centerPrefixPowerConstant_nonneg (C : ℝ) (hC : 0 ≤ C) :
    0 ≤ centerPrefixPowerConstant C := by
  unfold centerPrefixPowerConstant
  have := centerPrefixLogConstant_nonneg
  linarith
theorem quasipolynomialCenterPrefix_pos (k : ℕ) (C : ℝ) :
    0 < quasipolynomialCenterPrefix k C := by
  have h : (0 : ℝ) < (quasipolynomialCenterPrefix k C : ℝ) :=
    (Real.exp_pos _).trans_le (Nat.le_ceil _)
  exact_mod_cast h
theorem log_quasipolynomialCenterPrefix_le (k : ℕ) (hk : 0 < k) (C : ℝ) (hC : 0 ≤ C) :
    Real.log (quasipolynomialCenterPrefix k C : ℝ) ≤
      (centerPrefixPowerConstant C + 1) * logScale k ^ 6 := by
  let A := centerPrefixPowerConstant C * logScale k ^ 6
  have hA : 0 ≤ A := mul_nonneg (centerPrefixPowerConstant_nonneg C hC)
    (pow_nonneg (le_trans (by norm_num) (logScale_ge_one k hk)) _)
  have he : 1 ≤ Real.exp A := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hA
  have hceil := Nat.ceil_lt_add_one (Real.exp_pos A).le
  change (quasipolynomialCenterPrefix k C : ℝ) < Real.exp A + 1 at hceil
  have hbound : (quasipolynomialCenterPrefix k C : ℝ) ≤ 2 * Real.exp A := by linarith
  have hpos : (0 : ℝ) < quasipolynomialCenterPrefix k C := by exact_mod_cast quasipolynomialCenterPrefix_pos k C
  have hlog := Real.log_le_log hpos hbound
  rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hK6 : 1 ≤ logScale k ^ 6 := one_le_pow₀ (logScale_ge_one k hk)
  dsimp only [A] at hlog
  nlinarith
theorem eventually_logScale_ge (R : ℝ) : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → R ≤ logScale k := by
  refine ⟨Nat.ceil (Real.exp R) + 1, ?_⟩
  intro k hk
  have hkpos : 0 < k := by omega
  have hceil := Nat.le_ceil (Real.exp R)
  have hnat : Nat.ceil (Real.exp R) ≤ k := by omega
  have hcast : (Nat.ceil (Real.exp R) : ℝ) ≤ k := by exact_mod_cast hnat
  have hlog := Real.log_le_log (Real.exp_pos R) (hceil.trans hcast)
  rw [Real.log_exp] at hlog
  have hsecond := Real.log_le_log (show (0 : ℝ) < k by exact_mod_cast hkpos)
    (show (k : ℝ) ≤ ((2 * k : ℕ) : ℝ) by exact_mod_cast (show k ≤ 2 * k by omega))
  unfold logScale
  linarith
end E345Port
end
section
namespace E345Port
open Filter
open scoped Topology
theorem tendsto_logScale_atTop : Tendsto logScale atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨N, hN⟩ := eventually_logScale_ge b
  exact eventually_atTop.mpr ⟨N, hN⟩
theorem exp_logScale (k : ℕ) (hk : 0 < k) :
    Real.exp (logScale k) = 2 * Real.exp 1 * (k : ℝ) := by
  unfold logScale
  rw [Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < ((2 * k : ℕ) : ℝ))]
  push_cast
  ring
theorem logScale_pow_div_identity (k n : ℕ) (hk : 0 < k) :
    logScale k ^ n / (k : ℝ) =
      (2 * Real.exp 1) * (logScale k ^ n * Real.exp (-logScale k)) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  rw [Real.exp_neg, exp_logScale k hk]
  field_simp
theorem tendsto_logScale_pow_div (n : ℕ) :
    Tendsto (fun k : ℕ => logScale k ^ n / (k : ℝ)) atTop (𝓝 0) := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp tendsto_logScale_atTop
  have hm := ht.const_mul (2 * Real.exp 1)
  simp only [mul_zero] at hm
  apply hm.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (logScale_pow_div_identity k n (by omega)).symm
theorem eventually_logScale_pow_small (n : ℕ) (C D : ℝ) (hD : 0 < D) :
    ∀ᶠ k : ℕ in atTop, C * logScale k ^ n ≤ D * (k : ℝ) := by
  have ht := (tendsto_logScale_pow_div n).const_mul C
  simp only [mul_zero] at ht
  have he := ht.eventually (gt_mem_nhds hD)
  filter_upwards [he, eventually_ge_atTop 1] with k hk hk1
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hratio : C * logScale k ^ n / (k : ℝ) < D := by
    convert! hk using 1
    ring
  exact ((div_lt_iff₀ hkR).mp hratio).le
theorem eventually_sixth_power_below_eighth (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C * logScale k ^ 6 ≤ logScale k ^ 8 / 4 := by
  obtain ⟨N, hN⟩ := eventually_logScale_ge (max 1 (4 * C))
  filter_upwards [eventually_ge_atTop N] with k hk
  have hK1 : 1 ≤ logScale k := (le_max_left _ _).trans (hN k hk)
  have hKC : 4 * C ≤ logScale k := (le_max_right _ _).trans (hN k hk)
  have hK2 : 4 * C ≤ logScale k ^ 2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hK2 (pow_nonneg (by linarith : 0 ≤ logScale k) 6)
  have hp : logScale k ^ 6 * logScale k ^ 2 = logScale k ^ 8 := by ring
  rw [hp] at hm
  nlinarith
end E345Port
end
section
namespace E345Port
open Filter
theorem degree_le_exp_logScale (k : ℕ) (hk : 0 < k) : (k : ℝ) ≤ Real.exp (logScale k) := by
  have he : 1 ≤ Real.exp (1 : ℝ) := (Real.one_le_exp_iff).mpr (by norm_num)
  have hm := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) k)
  rw [exp_logScale k hk]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]
theorem monomial_exp_logScale_bound (k a b : ℕ) (hk : 0 < k) (C D : ℝ) (hD : 0 ≤ D) :
    D * (k : ℝ) ^ a * logScale k ^ b * Real.exp (C * logScale k ^ 6) ≤
      Real.exp ((D + (a : ℝ) + b + C) * logScale k ^ 6) := by
  let K := logScale k
  have hK : 1 ≤ K := logScale_ge_one k hk
  have hK0 : 0 ≤ K := by linarith
  have hDexp : D ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  have hkexp : (k : ℝ) ^ a ≤ Real.exp K ^ a :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (degree_le_exp_logScale k hk) a
  have hKexp : K ^ b ≤ Real.exp K ^ b :=
    pow_le_pow_left₀ hK0 (by linarith [Real.add_one_le_exp K]) b
  have hm : D * (k : ℝ) ^ a * K ^ b * Real.exp (C * K ^ 6) ≤
      Real.exp D * Real.exp K ^ a * Real.exp K ^ b * Real.exp (C * K ^ 6) := by
    gcongr
  have heq : Real.exp D * Real.exp K ^ a * Real.exp K ^ b * Real.exp (C * K ^ 6) =
      Real.exp (D + (a : ℝ) * K + (b : ℝ) * K + C * K ^ 6) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  have hK6 : 1 ≤ K ^ 6 := one_le_pow₀ hK
  have hK16 : K ≤ K ^ 6 := by simpa only [pow_one] using pow_le_pow_right₀ hK (show 1 ≤ 6 by decide)
  have hD6 := mul_le_mul_of_nonneg_left hK6 hD
  have ha6 := mul_le_mul_of_nonneg_left hK16 (Nat.cast_nonneg (α := ℝ) a)
  have hb6 := mul_le_mul_of_nonneg_left hK16 (Nat.cast_nonneg (α := ℝ) b)
  exact (hm.trans_eq heq).trans (Real.exp_le_exp.mpr (by dsimp only [K]; nlinarith))
theorem eventually_monomial_exp_dominated (a b : ℕ) (C D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ k : ℕ in atTop,
      D * (k : ℝ) ^ a * logScale k ^ b * Real.exp (C * logScale k ^ 6) ≤
        Real.exp (logScale k ^ 8 / 4) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_sixth_power_below_eighth (D + (a : ℝ) + b + C)] with k hk hbound
  exact (monomial_exp_logScale_bound k a b (by omega) C D hD).trans (Real.exp_le_exp.mpr hbound)
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem polynomial_of_vanishing_difference (f : ℕ → ℤ) (k : ℕ)
    (hf : iteratedDifference (k + 1) f = 0) :
    ∃ P : ℚ[X], ∃ u : ℤ, P.natDegree ≤ k ∧ integerValuedPolynomial P ∧
      (∀ n : ℕ, P.eval (n : ℚ) = (f n : ℚ)) ∧ P.coeff k = (u : ℚ) / k.factorial := by
  let A : ℕ → ℤ := fun j => iteratedDifference j f 0
  have htail : ∀ j : ℕ, k < j → A j = 0 := by
    intro j hj
    have heq : j = (k + 1) + (j - (k + 1)) := by omega
    dsimp only [A]
    rw [heq, iteratedDifference_add, hf]
    exact iteratedDifference_zero_of_prefix 0 _ _ (fun i _ => rfl)
  have htr : truncateCoefficients A k = A := by
    funext j
    by_cases hj : j ≤ k
    · simp only [truncateCoefficients, ite_eq_left hj]
    · simp only [truncateCoefficients, ite_eq_right hj, htail j (by omega)]
  refine ⟨newtonPolynomial (fun j => (A j : ℚ)) k, A k,
    newtonPolynomial_natDegree_le _ _, newtonPolynomial_integerValued A k, ?_, ?_⟩
  · intro n
    rw [newtonPolynomial_eval_nat]
    have h := newton_forward_formula f n
    change newtonEval A n = f n at h
    rw [← htr, newtonEval_truncate_eq_sum] at h
    exact_mod_cast h
  · rw [newtonPolynomial_coeff_top]
    rfl
theorem flat_quotient_vanishing_difference (N : ℕ) (w : ℕ → ℕ) (g : ℕ → ℤ)
    (hg : shiftAction (flatPolynomial N w) g = 0) :
    iteratedDifference (weightMass N w) (shiftAction (flatQuotient N w) g) = 0 := by
  rw [flatPolynomial_factor, shiftAction_mul, shiftAction_one_sub_X_power] at hg
  funext n
  have h := congrFun hg n
  change (-1 : ℤ) ^ weightMass N w *
    iteratedDifference (weightMass N w) (shiftAction (flatQuotient N w) g) n = 0 at h
  change iteratedDifference (weightMass N w) (shiftAction (flatQuotient N w) g) n = 0
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by decide))
theorem exists_flat_quotient_polynomial (N : ℕ) (w : ℕ → ℕ) (g : ℕ → ℤ) (k : ℕ)
    (hmass : weightMass N w = k + 1) (hg : shiftAction (flatPolynomial N w) g = 0) :
    ∃ P : ℚ[X], ∃ u : ℤ, P.natDegree ≤ k ∧ integerValuedPolynomial P ∧
      (∀ n : ℕ, P.eval (n : ℚ) = (shiftAction (flatQuotient N w) g n : ℚ)) ∧
      P.coeff k = (u : ℚ) / k.factorial := by
  have h := flat_quotient_vanishing_difference N w g hg
  rw [hmass] at h
  exact polynomial_of_vanishing_difference _ k h
end E345Port
end
section
namespace E345Port
open Finset Polynomial
noncomputable def polynomialShiftAction {R : Type*} [CommRing R] (Q P : R[X]) : R[X] :=
  ∑ i ∈ range (Q.natDegree + 1), C (Q.coeff i) * taylor (i : R) P
theorem polynomialShiftAction_eval {R : Type*} [CommRing R] (Q P : R[X]) (n : ℕ) :
    (polynomialShiftAction Q P).eval (n : R) =
      shiftAction Q (fun j : ℕ => P.eval (j : R)) n := by
  rw [polynomialShiftAction, eval_finsetSum, shiftAction_sum]
  apply sum_congr rfl
  intro i _
  simp only [eval_mul, eval_C, taylor_apply, eval_comp, eval_add, eval_X, Nat.cast_add]
theorem polynomialShiftAction_degree {R : Type*} [CommRing R]
    (Q P : R[X]) (k : ℕ) (hP : P.natDegree ≤ k) :
    (polynomialShiftAction Q P).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by simpa only [natDegree_taylor] using hP)
theorem taylor_coeff_of_natDegree_le {R : Type*} [CommRing R] (P : R[X]) (a : R)
    (k : ℕ) (hP : P.natDegree ≤ k) : (taylor a P).coeff k = P.coeff k := by
  by_cases h : P.natDegree = k
  · have hc := coeff_taylor_natDegree (r := a) (f := P)
    rw [h, leadingCoeff, h] at hc
    exact hc
  · have hlt : P.natDegree < k := by omega
    have ht : (taylor a P).natDegree < k := by simpa only [natDegree_taylor] using hlt
    rw [coeff_eq_zero_of_natDegree_lt ht, coeff_eq_zero_of_natDegree_lt hlt]
theorem polynomialShiftAction_top {R : Type*} [CommRing R]
    (Q P : R[X]) (k : ℕ) (hP : P.natDegree ≤ k) :
    (polynomialShiftAction Q P).coeff k = Q.eval 1 * P.coeff k := by
  rw [polynomialShiftAction, finsetSum_coeff]
  simp only [coeff_C_mul, taylor_coeff_of_natDegree_le P _ k hP]
  rw [← sum_mul, eval_eq_sum_range]
  simp only [one_pow, mul_one]
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem polynomial_sample_energy_lower (P : ℂ[X]) (k L : ℕ)
    (hP : P.natDegree ≤ k) (hL : 0 < L)
    (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * L) :
    (L : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
      (‖P.coeff k‖ * (L : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2 ≤
        ∑ n ∈ range L, ‖P.eval (n : ℂ)‖ ^ 2 := by
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hL
  have hdeg : P.degree < (k + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP))
  obtain ⟨c, _hc0, hc, hctop⟩ := exists_scaled_chebyshev_expansion P (L : ℂ) hLc
    (k + 1) (k + 1) le_rfl hdeg
  have htop := scaled_chebyshev_top_norm_lower P (L : ℂ) k (c ⟨k, by omega⟩)
    (by simpa only [Nat.add_sub_cancel] using hctop (Nat.succ_pos k))
  rw [Complex.norm_natCast] at htop
  have hsq := pow_le_pow_left₀
    (show 0 ≤ ‖P.coeff k‖ * (L : ℝ) ^ k / (4 : ℝ) ^ k by positivity) htop 2
  have hsingle : ‖c ⟨k, by omega⟩‖ ^ 2 ≤ ∑ j, ‖c j‖ ^ 2 :=
    single_le_sum (fun j _ => sq_nonneg ‖c j‖) (mem_univ _)
  have he := shiftedChebyshevSeries_sampled_half_energy_lower (Nat.succ_pos k) c L hL hlarge
  have hscale : 0 ≤ (L : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) := by positivity
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  calc
    _ ≤ (L : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) * (∑ j, ‖c j‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hsq.trans hsingle) hscale
    _ ≤ (L : ℝ) * ((1 / (L : ℝ)) *
        ∑ n ∈ range L, ‖shiftedChebyshevSeries c ((n : ℝ) / L)‖ ^ 2) := by
      have h := mul_le_mul_of_nonneg_left he hLR.le
      simpa only [mul_assoc] using h
    _ = ∑ n ∈ range L, ‖shiftedChebyshevSeries c ((n : ℝ) / L)‖ ^ 2 := by
      field_simp
    _ = _ := by
      apply sum_congr rfl
      intro n _
      rw [scaled_chebyshev_samples P c L hL hc n]
theorem real_polynomial_sample_energy_lower (P : ℝ[X]) (k L : ℕ)
    (hP : P.natDegree ≤ k) (hL : 0 < L)
    (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * L) :
    (L : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
      (|P.coeff k| * (L : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2 ≤
        ∑ n ∈ range L, (P.eval (n : ℝ)) ^ 2 := by
  have h := polynomial_sample_energy_lower (P.map (algebraMap ℝ ℂ)) k L
    (natDegree_map_le.trans hP) hL hlarge
  have heval (n : ℕ) : (P.map (algebraMap ℝ ℂ)).eval (n : ℂ) = (algebraMap ℝ ℂ) (P.eval (n : ℝ)) := by
    simpa only [map_natCast] using
      (eval_map_apply (f := algebraMap ℝ ℂ) (p := P) (n : ℝ))
  simp only [heval, coeff_map, norm_algebraMap', Real.norm_eq_abs, sq_abs] at h
  exact h
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem exists_inverse_error_polynomial (N : ℕ) (w : ℕ → ℕ) (g : ℕ → ℤ)
    (k : ℕ) (hmass : weightMass N w = k + 1)
    (hg : shiftAction (flatPolynomial N w) g = 0) (α : ℝ) :
    ∃ u : ℤ, ∃ P : ℝ[X], P.natDegree ≤ k ∧
      P.coeff k = (normalizedMoment N w : ℝ) *
        (α - (u : ℝ) / ((k.factorial * normalizedMoment N w : ℕ) : ℝ)) ∧
      ∀ n : ℕ, P.eval (n : ℝ) =
        shiftAction ((flatQuotient N w).map (Int.castRingHom ℝ))
          (fun j : ℕ => α * (j : ℝ) ^ k - (g j : ℝ)) n := by
  obtain ⟨B, u, hB, _hInt, hBeval, hBtop⟩ := exists_flat_quotient_polynomial N w g k hmass hg
  let Q := (flatQuotient N w).map (Int.castRingHom ℝ)
  let F : ℝ[X] := C α * X ^ k
  let P := polynomialShiftAction Q F - B.map (algebraMap ℚ ℝ)
  have hF : F.natDegree ≤ k := by
    exact (natDegree_C_mul_le α (X ^ k)).trans (by simp)
  have hP : P.natDegree ≤ k := (natDegree_sub_le _ _).trans
    (max_le (polynomialShiftAction_degree Q F k hF) (natDegree_map_le.trans hB))
  have hQeval : Q.eval 1 = (normalizedMoment N w : ℝ) := by
    dsimp only [Q]
    rw [eval_one_map, flatQuotient_eval_one]
    simp only [Int.coe_castRingHom, Int.cast_natCast]
  have hBtopR : (B.map (algebraMap ℚ ℝ)).coeff k = (u : ℝ) / (k.factorial : ℝ) := by
    rw [coeff_map, hBtop]
    simp only [map_div₀, map_intCast, map_natCast]
  have hBevalR (n : ℕ) : (B.map (algebraMap ℚ ℝ)).eval (n : ℝ) =
      (shiftAction (flatQuotient N w) g n : ℝ) := by
    have h := congrArg (algebraMap ℚ ℝ) (hBeval n)
    have he := eval_map_apply (f := algebraMap ℚ ℝ) (p := B) (n : ℚ)
    rw [map_natCast] at he
    exact he.trans (by simpa only [map_intCast] using h)
  refine ⟨u, P, hP, ?_, ?_⟩
  · dsimp only [P]
    rw [coeff_sub, polynomialShiftAction_top Q F k hF, hQeval, hBtopR]
    have hFtop : F.coeff k = α := by simp [F]
    rw [hFtop]
    have hM : (normalizedMoment N w : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (normalizedMoment_pos N w)
    have hkfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    push_cast
    field_simp
  · intro n
    dsimp only [P]
    rw [eval_sub, polynomialShiftAction_eval, hBevalR]
    have hQg := shiftAction_map (Int.castRingHom ℝ) (flatQuotient N w) g n
    change shiftAction Q (fun j : ℕ => (g j : ℝ)) n =
      (shiftAction (flatQuotient N w) g n : ℝ) at hQg
    rw [← hQg]
    have heq : (fun j : ℕ => F.eval (j : ℝ)) = (fun j : ℕ => α * (j : ℝ) ^ k) := by
      funext j
      simp only [F, eval_mul, eval_C, eval_pow, eval_X]
    rw [heq]
    exact (congrFun (map_sub (shiftAction Q) (fun j : ℕ => α * (j : ℝ) ^ k) (fun j : ℕ => (g j : ℝ))) n).symm
theorem flatQuotient_natDegree_le (N : ℕ) (w : ℕ → ℕ) :
    (flatQuotient N w).natDegree ≤ (flatPolynomial N w).natDegree := by
  have hdiv : flatQuotient N w ∣ flatPolynomial N w := by
    refine ⟨(1 - X) ^ weightMass N w, ?_⟩
    rw [mul_comm]
    exact flatPolynomial_factor N w
  exact natDegree_le_of_dvd hdiv (flatPolynomial_ne_zero N w)
end E345Port
end
section
namespace E345Port
open Finset Polynomial
theorem shiftAction_window_energy_le (p : ℤ[X]) (f : ℕ → ℝ) (a L T : ℕ)
    (hLT : L + p.natDegree ≤ T) (E : ℝ)
    (hE : (∑ j ∈ range T, f (a + j) ^ 2) ≤ E) :
    (∑ j ∈ range L, (shiftAction (p.map (Int.castRingHom ℝ)) f (a + j)) ^ 2) ≤
      coefficientL1 p ^ 2 * E := by
  have heval (j : ℕ) : shiftAction (p.map (Int.castRingHom ℝ)) f (a + j) =
      ∑ i ∈ range (p.natDegree + 1), (p.coeff i : ℝ) * f (a + (j + i)) := by
    rw [shiftAction_sum_of_degree_lt _ _ (natDegree_map_le.trans_lt (Nat.lt_succ_self _))]
    simp only [coeff_map, Int.coe_castRingHom, Nat.add_assoc]
  have h := convolution_energy_le (fun i => (p.coeff i : ℝ)) (fun j => f (a + j)) p.natDegree L T hLT
  calc
    _ = ∑ j ∈ range L, (∑ i ∈ range (p.natDegree + 1), (p.coeff i : ℝ) * f (a + (j + i))) ^ 2 := by
      simp only [heval]
    _ ≤ coefficientL1 p ^ 2 * ∑ j ∈ range T, f (a + j) ^ 2 := h
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (sq_nonneg _)
theorem inverse_energy_from_flat_recurrence (N : ℕ) (w : ℕ → ℕ) (g : ℕ → ℤ)
    (k : ℕ) (hmass : weightMass N w = k + 1)
    (hg : shiftAction (flatPolynomial N w) g = 0) (α : ℝ) (a L T : ℕ)
    (hLT : L + (flatQuotient N w).natDegree ≤ T) (hL : 0 < L)
    (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * L)
    (E : ℝ) (hE : (∑ j ∈ range T, (α * ((a + j : ℕ) : ℝ) ^ k - (g (a + j) : ℝ)) ^ 2) ≤ E) :
    ∃ u : ℤ, (L : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
      (|α - (u : ℝ) / ((k.factorial * normalizedMoment N w : ℕ) : ℝ)| *
        (L : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2 ≤ E := by
  obtain ⟨u, P, hP, htop, heval⟩ := exists_inverse_error_polynomial N w g k hmass hg α
  let R := taylor (a : ℝ) P
  have hR : R.natDegree ≤ k := by simpa only [R, natDegree_taylor] using hP
  have hRtop : R.coeff k = P.coeff k := taylor_coeff_of_natDegree_le P (a : ℝ) k hP
  have hRval (j : ℕ) : R.eval (j : ℝ) =
      shiftAction ((flatQuotient N w).map (Int.castRingHom ℝ))
        (fun n : ℕ => α * (n : ℝ) ^ k - (g n : ℝ)) (a + j) := by
    have h := heval (a + j)
    simpa only [R, taylor_apply, eval_comp, eval_add, eval_X, eval_C, Nat.cast_add, add_comm] using h
  have hconv := shiftAction_window_energy_le (flatQuotient N w)
    (fun n : ℕ => α * (n : ℝ) ^ k - (g n : ℝ)) a L T hLT E hE
  have henergy : (∑ j ∈ range L, R.eval (j : ℝ) ^ 2) ≤
      (normalizedMoment N w : ℝ) ^ 2 * E := by
    simpa only [hRval, coefficientL1_flatQuotient] using hconv
  have hlow := (real_polynomial_sample_energy_lower R k L hR hL hlarge).trans henergy
  rw [hRtop, htop, abs_mul] at hlow
  have hMpos : (0 : ℝ) < normalizedMoment N w := by exact_mod_cast normalizedMoment_pos N w
  rw [abs_of_pos hMpos] at hlow
  have heq : (L : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
      ((normalizedMoment N w : ℝ) * |α - (u : ℝ) / ((k.factorial * normalizedMoment N w : ℕ) : ℝ)| *
        (L : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2 =
      (normalizedMoment N w : ℝ) ^ 2 * ((L : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
      (|α - (u : ℝ) / ((k.factorial * normalizedMoment N w : ℕ) : ℝ)| *
        (L : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2) := by ring
  rw [heq] at hlow
  exact ⟨u, (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hMpos)).mp hlow⟩
end E345Port
end
section
namespace E345Port
theorem inverse_energy_mono_length (k : ℕ) (δ : ℝ) (W L : ℕ) (hWL : W ≤ L) :
    (W : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
      (|δ| * (W : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2 ≤
    (L : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
      (|δ| * (L : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2 := by
  gcongr
theorem flat_inverse_energy (N : ℕ) (w : ℕ → ℕ) (k X W : ℕ)
    (hw : AntitoneOn w (Set.Iio N)) (hmass : weightMass N w = k + 1)
    (α : ℝ) (hW : 0 < W)
    (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
    (hsize : ((W : ℝ) + 1) *
      (coefficientL1 (flatPolynomial N w) ^ 2 * sineEnergy (fun n => α * (n : ℝ) ^ k) X / 4 + 1) +
        (flatPolynomial N w).natDegree ≤ X) :
    0 < k.factorial * normalizedMoment N w ∧
      k.factorial * normalizedMoment N w ∣ k.factorial * (k + 1).factorial ∧
      ∃ u : ℤ, (W : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
        (|α - (u : ℝ) / ((k.factorial * normalizedMoment N w : ℕ) : ℝ)| *
          (W : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2 ≤ sineEnergy (fun n => α * (n : ℝ) ^ k) X / 4 := by
  let D := (flatPolynomial N w).natDegree
  let F := sineEnergy (fun n => α * (n : ℝ) ^ k) X
  let A := coefficientL1 (flatPolynomial N w) ^ 2 * F / 4 + 1
  have hF : 0 ≤ F := sineEnergy_nonneg _ _
  have hA : 0 < A := by dsimp only [A]; positivity
  have hD : D ≤ X := by
    have hnonneg : 0 ≤ ((W : ℝ) + 1) * A := by positivity
    have hDR : (D : ℝ) ≤ X := by change ((W : ℝ) + 1) * A + (D : ℝ) ≤ X at hsize; linarith
    exact_mod_cast hDR
  have hfrac : (W : ℝ) + 1 ≤ ((X - D : ℕ) : ℝ) / A := by
    apply (le_div_iff₀ hA).mpr
    rw [Nat.cast_sub hD]
    change ((W : ℝ) + 1) * A + (D : ℝ) ≤ X at hsize
    linarith
  obtain ⟨a, L, g, _ha, hL, hg, _hmatch, henergy⟩ :=
    exists_flat_power_recurrence N w k (by omega) α X hD
  have hWL : W ≤ L := by
    have hR : (W : ℝ) ≤ L := by change _ / A - 1 ≤ (L : ℝ) at hL; linarith
    exact_mod_cast hR
  have hLpos : 0 < L := hW.trans_le hWL
  have hlargeL : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * L :=
    hlarge.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hWL) Real.pi_pos.le)
  have hLT : L + (flatQuotient N w).natDegree ≤ D + L := by
    have h := flatQuotient_natDegree_le N w
    dsimp only [D]
    omega
  obtain ⟨u, hu⟩ := inverse_energy_from_flat_recurrence N w g k hmass hg α a L (D + L)
    hLT hLpos hlargeL (F / 4) henergy
  have hMdiv := normalizedMoment_dvd_factorial hw
  rw [hmass] at hMdiv
  refine ⟨mul_pos (Nat.factorial_pos k) (normalizedMoment_pos N w),
    Nat.mul_dvd_mul_left k.factorial hMdiv, u, ?_⟩
  exact (inverse_energy_mono_length k
    (α - (u : ℝ) / ((k.factorial * normalizedMoment N w : ℕ) : ℝ)) W L hWL).trans hu
end E345Port
end
section
namespace E345Port
noncomputable def flatInverseRadius (k W : ℕ) (E : ℝ) : ℝ :=
  (4 : ℝ) ^ k / (W : ℝ) ^ k * Real.sqrt (16 * ((k + 1 : ℕ) : ℝ) * E / (Real.pi * W))
theorem abs_le_flatInverseRadius (k W : ℕ) (hW : 0 < W) (δ E : ℝ) (hE : 0 ≤ E)
    (henergy : (W : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
      (|δ| * (W : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2 ≤ E / 4) :
    |δ| ≤ flatInverseRadius k W E := by
  let A := (W : ℝ) ^ k / (4 : ℝ) ^ k
  let c := (W : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ)))
  let R := 16 * ((k + 1 : ℕ) : ℝ) * E / (Real.pi * W)
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hA : 0 < A := by dsimp only [A]; positivity
  have hc : 0 < c := by dsimp only [c]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hscale : (E / 4) / c = R := by dsimp only [c, R]; field_simp; ring
  have henergy' : c * (|δ| * A) ^ 2 ≤ E / 4 := by
    calc
      _ = (W : ℝ) * (Real.pi / (64 * ((k + 1 : ℕ) : ℝ))) *
          (|δ| * (W : ℝ) ^ k / (4 : ℝ) ^ k) ^ 2 := by dsimp only [A, c]; ring
      _ ≤ _ := henergy
  have hquad : (|δ| * A) ^ 2 ≤ R := by
    rw [← hscale]
    exact (le_div_iff₀ hc).mpr (by nlinarith)
  have hsqrt : |δ| * A ≤ Real.sqrt R := by
    have h := Real.sq_sqrt hR
    have hpos := Real.sqrt_nonneg R
    nlinarith [mul_nonneg (abs_nonneg δ) hA.le]
  calc
    |δ| ≤ Real.sqrt R / A := (le_div_iff₀ hA).mpr hsqrt
    _ = flatInverseRadius k W E := by
      dsimp only [R, A, flatInverseRadius]
      field_simp
theorem flat_inverse_of_energy_le (N : ℕ) (w : ℕ → ℕ) (k X W : ℕ)
    (hw : AntitoneOn w (Set.Iio N)) (hmass : weightMass N w = k + 1)
    (α E : ℝ) (henergy : sineEnergy (fun n => α * (n : ℝ) ^ k) X ≤ E)
    (hW : 0 < W) (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
    (hsize : ((W : ℝ) + 1) * (coefficientL1 (flatPolynomial N w) ^ 2 * E / 4 + 1) +
      (flatPolynomial N w).natDegree ≤ X) :
    0 < k.factorial * normalizedMoment N w ∧
      k.factorial * normalizedMoment N w ∣ k.factorial * (k + 1).factorial ∧
      ∃ u : ℤ, |α - (u : ℝ) / ((k.factorial * normalizedMoment N w : ℕ) : ℝ)| ≤
        flatInverseRadius k W E := by
  have hE : 0 ≤ E := (sineEnergy_nonneg _ _).trans henergy
  have hsize' : ((W : ℝ) + 1) *
      (coefficientL1 (flatPolynomial N w) ^ 2 * sineEnergy (fun n => α * (n : ℝ) ^ k) X / 4 + 1) +
        (flatPolynomial N w).natDegree ≤ X := by
    have h := mul_le_mul_of_nonneg_left henergy (sq_nonneg (coefficientL1 (flatPolynomial N w)))
    have h' := mul_le_mul_of_nonneg_left (show coefficientL1 (flatPolynomial N w) ^ 2 *
        sineEnergy (fun n => α * (n : ℝ) ^ k) X / 4 + 1 ≤
      coefficientL1 (flatPolynomial N w) ^ 2 * E / 4 + 1 by linarith)
      (show 0 ≤ (W : ℝ) + 1 by positivity)
    linarith
  obtain ⟨hB, hdiv, u, hu⟩ := flat_inverse_energy N w k X W hw hmass α hW hlarge hsize'
  refine ⟨hB, hdiv, u, ?_⟩
  exact abs_le_flatInverseRadius k W hW _ E hE (hu.trans (by linarith))
end E345Port
end
section
namespace E345Port
noncomputable def gridNear (q : ℕ) (c r : ℝ) : Finset ℕ :=
  (Finset.range q).filter (fun h => |(h : ℝ) / q - c| ≤ r)
theorem mem_gridNear (q h : ℕ) (c r : ℝ) :
    h ∈ gridNear q c r ↔ h < q ∧ |(h : ℝ) / q - c| ≤ r := by
  classical
  simp only [gridNear, Finset.mem_filter, Finset.mem_range]
noncomputable def centerNumerators (B : ℕ) : Finset ℤ := Finset.Icc (-(B : ℤ)) (2 * (B : ℤ))
noncomputable def commonRationalArcs (q B : ℕ) (r : ℝ) : Finset ℕ :=
  (centerNumerators B).biUnion (fun u => gridNear q ((u : ℝ) / B) r)
theorem mem_commonRationalArcs_of_near (q B h : ℕ) (hq : 0 < q) (hB : 0 < B)
    (hh : h < q) (r : ℝ) (hr : r ≤ 1) (u : ℤ)
    (hnear : |(h : ℝ) / q - (u : ℝ) / B| ≤ r) :
    h ∈ commonRationalArcs q B r := by
  classical
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hhR : (h : ℝ) < q := by exact_mod_cast hh
  have hα0 : 0 ≤ (h : ℝ) / q := by positivity
  have hα1 : (h : ℝ) / q < 1 := (div_lt_one hqR).mpr hhR
  have hbounds := abs_le.mp hnear
  have hul : -(B : ℝ) ≤ (u : ℝ) := by
    have hu : (-1 : ℝ) ≤ (u : ℝ) / B := by linarith
    have hu' := (le_div_iff₀ hBR).mp hu
    nlinarith
  have huu : (u : ℝ) ≤ 2 * B := by
    have hu : (u : ℝ) / B ≤ 2 := by linarith
    exact (div_le_iff₀ hBR).mp hu
  have humem : u ∈ centerNumerators B := by
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast hul
    · exact_mod_cast huu
  apply Finset.mem_biUnion.mpr
  exact ⟨u, humem, (mem_gridNear q h ((u : ℝ) / B) r).mpr ⟨hh, hnear⟩⟩
end E345Port
end
section
namespace E345Port
noncomputable def naturalWindow (a b : ℝ) : Finset ℕ := Finset.Icc ⌈a⌉₊ ⌊b⌋₊
theorem mem_naturalWindow (a b : ℝ) (hb : 0 ≤ b) (n : ℕ) :
    n ∈ naturalWindow a b ↔ a ≤ n ∧ (n : ℝ) ≤ b := by
  simp only [naturalWindow, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hb]
theorem naturalWindow_card_half_length (a b : ℝ) (ha : 0 ≤ a) (hlen : 2 ≤ b - a) :
    (b - a) / 2 ≤ ((naturalWindow a b).card : ℝ) := by
  let m := ⌈a⌉₊
  let n := ⌊b⌋₊
  have hm : (m : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
  have hn : b < (n : ℝ) + 1 := Nat.lt_floor_add_one b
  have hmnR : (m : ℝ) ≤ n := by linarith
  have hmn : m ≤ n := by exact_mod_cast hmnR
  have hcard : ((naturalWindow a b).card : ℝ) = (n : ℝ) + 1 - m := by
    change (((Finset.Icc m n).card : ℕ) : ℝ) = _
    rw [Nat.card_Icc, Nat.cast_sub (show m ≤ n + 1 by omega), Nat.cast_add, Nat.cast_one]
  rw [hcard]
  linarith
end E345Port
end
section
namespace E345Port
noncomputable def finiteSineEnergy (R : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ R, Real.sin (Real.pi * f n) ^ 2
noncomputable def finiteCosineMean (R : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ R, Real.cos (Real.pi * f n) ^ 2) / R.card
theorem finiteSineEnergy_nonneg (R : Finset ℕ) (f : ℕ → ℝ) :
    0 ≤ finiteSineEnergy R f := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
theorem finiteSineEnergy_le_card (R : Finset ℕ) (f : ℕ → ℝ) :
    finiteSineEnergy R f ≤ R.card := by
  calc
    _ ≤ ∑ _n ∈ R, (1 : ℝ) := Finset.sum_le_sum (fun n _ => by
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * f n),
        sq_nonneg (Real.cos (Real.pi * f n))])
    _ = _ := by simp
theorem finiteCosineMean_nonneg (R : Finset ℕ) (f : ℕ → ℝ) :
    0 ≤ finiteCosineMean R f :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
theorem finiteCosineMean_eq_one_sub (R : Finset ℕ) (hR : R.Nonempty) (f : ℕ → ℝ) :
    finiteCosineMean R f = 1 - finiteSineEnergy R f / R.card := by
  have hM : (R.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hR).ne'
  have hsum : finiteSineEnergy R f +
      (∑ n ∈ R, Real.cos (Real.pi * f n) ^ 2) = R.card := by
    rw [finiteSineEnergy, ← Finset.sum_add_distrib]
    simp only [Real.sin_sq_add_cos_sq, Finset.sum_const, nsmul_eq_mul, mul_one]
  dsimp only [finiteCosineMean]
  field_simp
  linarith
theorem finiteCosineMean_pow_le (R : Finset ℕ) (hR : R.Nonempty) (f : ℕ → ℝ) (t : ℕ) :
    finiteCosineMean R f ^ t ≤
      Real.exp (-(t : ℝ) * finiteSineEnergy R f / R.card) := by
  have h : finiteCosineMean R f ≤ Real.exp (-(finiteSineEnergy R f / R.card)) := by
    rw [finiteCosineMean_eq_one_sub R hR f]
    exact Real.one_sub_le_exp_neg _
  calc
    _ ≤ Real.exp (-(finiteSineEnergy R f / R.card)) ^ t :=
      pow_le_pow_left₀ (finiteCosineMean_nonneg R f) h t
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
theorem finiteCosineMean_pow_le_of_energy (R : Finset ℕ) (hR : R.Nonempty)
    (f : ℕ → ℝ) (t : ℕ) (H : ℝ) (hH : H ≤ finiteSineEnergy R f) :
    finiteCosineMean R f ^ t ≤ Real.exp (-(t : ℝ) * H / R.card) := by
  refine (finiteCosineMean_pow_le R hR f t).trans (Real.exp_le_exp.mpr ?_)
  have hM : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left hH (neg_nonpos.mpr (Nat.cast_nonneg _))) hM
theorem sum_cosineMean_pow_le_of_energy (R S : Finset ℕ) (hR : R.Nonempty)
    (f : ℕ → ℕ → ℝ) (t : ℕ) (H : ℝ)
    (hH : ∀ h ∈ S, H ≤ finiteSineEnergy R (f h)) :
    (∑ h ∈ S, finiteCosineMean R (f h) ^ t) ≤
      S.card * Real.exp (-(t : ℝ) * H / R.card) := by
  calc
    _ ≤ ∑ _h ∈ S, Real.exp (-(t : ℝ) * H / R.card) :=
      Finset.sum_le_sum (fun h hh => finiteCosineMean_pow_le_of_energy R hR (f h) t H (hH h hh))
    _ = _ := by simp
end E345Port
end
section
namespace E345Port
theorem finiteSineEnergy_mono (R S : Finset ℕ) (hRS : R ⊆ S) (f : ℕ → ℝ) :
    finiteSineEnergy R f ≤ finiteSineEnergy S f :=
  Finset.sum_le_sum_of_subset_of_nonneg hRS (fun _ _ _ => sq_nonneg _)
theorem finiteSineEnergy_le_add_missing (R S : Finset ℕ) (f : ℕ → ℝ) :
    finiteSineEnergy S f ≤ finiteSineEnergy R f + (S \ R).card := by
  classical
  let A := S ∩ R
  have hAS : A ⊆ S := Finset.inter_subset_left
  have hAR : A ⊆ R := Finset.inter_subset_right
  have hdiff : S \ A = S \ R := by ext n; simp [A]
  have hsplit : finiteSineEnergy (S \ A) f + finiteSineEnergy A f =
      finiteSineEnergy S f := Finset.sum_sdiff hAS
  rw [hdiff] at hsplit
  have hbound := add_le_add (finiteSineEnergy_le_card (S \ R) f)
    (finiteSineEnergy_mono A R hAR f)
  linarith
theorem prefixEnergy_le_population_add_missing (R : Finset ℕ) (f : ℕ → ℝ) (V : ℕ) :
    sineEnergy f V ≤ finiteSineEnergy R f + ((Finset.range V) \ R).card :=
  finiteSineEnergy_le_add_missing R (Finset.range V) f
theorem populationEnergy_ge_prefix_sub_missing (R : Finset ℕ) (f : ℕ → ℝ)
    (V : ℕ) (D H : ℝ) (hmissing : (((Finset.range V) \ R).card : ℝ) ≤ D)
    (hprefix : H ≤ sineEnergy f V) :
    H - D ≤ finiteSineEnergy R f := by
  have h := prefixEnergy_le_population_add_missing R f V
  linarith
end E345Port
end
section
namespace E345Port
theorem sin_square_sub_integer (x : ℝ) (z : ℤ) :
    Real.sin (Real.pi * (x - z)) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
  have harg : Real.pi * (x - z) = Real.pi * x - (z : ℝ) * Real.pi := by ring
  rw [harg, Real.sin_sub_int_mul_pi, mul_pow]
  have hs : ((-1 : ℝ) ^ z) ^ 2 = 1 := by
    change (((-1 : ℝ) ^ z) ^ (2 : ℤ)) = 1
    rw [← zpow_mul, Int.mul_comm z 2, zpow_mul]
    norm_num
  rw [hs, one_mul]
theorem sine_square_lower_on_phase_window (x : ℝ) (z : ℤ)
    (hl : (z : ℝ) + 1 / 8 ≤ x) (hu : x ≤ (z : ℝ) + 1 / 4) :
    (1 : ℝ) / 16 ≤ Real.sin (Real.pi * x) ^ 2 := by
  let y := x - z
  have hy0 : 0 ≤ y := by dsimp only [y]; linarith
  have hy : y ≤ 1 / 4 := by dsimp only [y]; linarith
  have hyL : 1 / 8 ≤ y := by dsimp only [y]; linarith
  have hangle : |Real.pi * y| ≤ Real.pi / 2 := by
    rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hy0)]
    nlinarith [Real.pi_pos]
  have hs := Real.mul_abs_le_abs_sin hangle
  have hscale : 2 / Real.pi * |Real.pi * y| = 2 * y := by
    rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hy0)]
    field_simp
  rw [hscale] at hs
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * y) hs 2
  rw [sq_abs] at hsq
  have hp := sin_square_sub_integer x z
  change Real.sin (Real.pi * y) ^ 2 = Real.sin (Real.pi * x) ^ 2 at hp
  have hyL2 : (1 : ℝ) / 4 ≤ 2 * y := by linarith only [hyL]
  have hlo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hyL2 2
  norm_num at hlo
  exact hp ▸ hlo.trans hsq
theorem finiteSineEnergy_phase_window_lower (R : Finset ℕ) (f : ℕ → ℝ)
    (z : ℤ) (hphase : ∀ n ∈ R, (z : ℝ) + 1 / 8 ≤ f n ∧ f n ≤ (z : ℝ) + 1 / 4) :
    (R.card : ℝ) / 16 ≤ finiteSineEnergy R f := by
  calc
    _ = ∑ _n ∈ R, (1 : ℝ) / 16 := by simp [div_eq_mul_inv]
    _ ≤ _ := Finset.sum_le_sum (fun n hn =>
      sine_square_lower_on_phase_window (f n) z (hphase n hn).1 (hphase n hn).2)
theorem naturalWindow_energy_lower (R : Finset ℕ) (f : ℕ → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hlen : 2 ≤ b - a) (hsub : naturalWindow a b ⊆ R)
    (z : ℤ) (hphase : ∀ n ∈ naturalWindow a b,
      (z : ℝ) + 1 / 8 ≤ f n ∧ f n ≤ (z : ℝ) + 1 / 4) :
    (b - a) / 32 ≤ finiteSineEnergy R f := by
  have hc := naturalWindow_card_half_length a b ha hlen
  have he := finiteSineEnergy_phase_window_lower (naturalWindow a b) f z hphase
  have hm := finiteSineEnergy_mono (naturalWindow a b) R hsub f
  linarith
end E345Port
end
section
namespace E345Port
theorem phaseWindows_pairwise_disjoint (J : Finset ℕ) (f : ℕ → ℝ)
    (a b : ℕ → ℝ) (z : ℕ → ℤ) (hz : Set.InjOn z (J : Set ℕ))
    (hphase : ∀ j ∈ J, ∀ n ∈ naturalWindow (a j) (b j),
      (z j : ℝ) + 1 / 8 ≤ f n ∧ f n ≤ (z j : ℝ) + 1 / 4) :
    (J : Set ℕ).PairwiseDisjoint (fun j => naturalWindow (a j) (b j)) := by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro n hni hnj
  have hiB := hphase i hi n hni
  have hjB := hphase j hj n hnj
  have hne : z i ≠ z j := fun he => hij (hz hi hj he)
  have hsep : z i + 1 ≤ z j ∨ z j + 1 ≤ z i := by omega
  rcases hsep with hsep | hsep
  · have hR : (z i : ℝ) + 1 ≤ z j := by exact_mod_cast hsep
    linarith
  · have hR : (z j : ℝ) + 1 ≤ z i := by exact_mod_cast hsep
    linarith
theorem stacked_naturalWindow_energy_lower (R J : Finset ℕ) (f : ℕ → ℝ)
    (a b : ℕ → ℝ) (z : ℕ → ℤ) (hz : Set.InjOn z (J : Set ℕ))
    (ha : ∀ j ∈ J, 0 ≤ a j) (hlen : ∀ j ∈ J, 2 ≤ b j - a j)
    (hsub : ∀ j ∈ J, naturalWindow (a j) (b j) ⊆ R)
    (hphase : ∀ j ∈ J, ∀ n ∈ naturalWindow (a j) (b j),
      (z j : ℝ) + 1 / 8 ≤ f n ∧ f n ≤ (z j : ℝ) + 1 / 4) :
    (∑ j ∈ J, (b j - a j)) / 32 ≤ finiteSineEnergy R f := by
  have hdisj := phaseWindows_pairwise_disjoint J f a b z hz hphase
  have hsum : (∑ j ∈ J, finiteSineEnergy (naturalWindow (a j) (b j)) f) =
      finiteSineEnergy (J.biUnion (fun j => naturalWindow (a j) (b j))) f := by
    unfold finiteSineEnergy
    rw [Finset.sum_biUnion hdisj]
  have hu : J.biUnion (fun j => naturalWindow (a j) (b j)) ⊆ R := by
    intro n hn
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
    exact hsub j hj hnj
  calc
    _ = ∑ j ∈ J, (b j - a j) / 32 := by rw [Finset.sum_div]
    _ ≤ ∑ j ∈ J, finiteSineEnergy (naturalWindow (a j) (b j)) f :=
      Finset.sum_le_sum (fun j hj => naturalWindow_energy_lower _ f (a j) (b j)
        (ha j hj) (hlen j hj) (fun _ h => h) (z j) (hphase j hj))
    _ = _ := hsum
    _ ≤ _ := finiteSineEnergy_mono _ R hu f
end E345Port
end
section
namespace E345Port
theorem rpow_increment_lower (x y p : ℝ) (hx : 0 < x) (hxy : x < y)
    (hy : 1 ≤ y) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (y - x) / y ≤ y ^ p - x ^ p := by
  have hy0 : 0 < y := hx.trans hxy
  have hs := (Real.concaveOn_rpow hp0 hp1).le_slope_of_hasDerivAt hx.le hy0.le hxy
    (Real.hasDerivAt_rpow_const (Or.inl hy0.ne'))
  rw [slope_def_field] at hs
  have hm := (le_div_iff₀ (sub_pos.mpr hxy)).mp hs
  have hyPow : 1 ≤ y ^ p := Real.one_le_rpow hy hp0
  have hc : p / y ≤ p * y ^ (p - 1) := by
    rw [Real.rpow_sub_one hy0.ne']
    calc
      p / y = p * (1 / y) := by ring
      _ ≤ p * (y ^ p / y) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hyPow hy0.le) hp0
  calc
    p * (y - x) / y = (p / y) * (y - x) := by ring
    _ ≤ (p * y ^ (p - 1)) * (y - x) :=
      mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hxy.le)
    _ ≤ _ := hm
noncomputable def powerWindowLower (r : ℝ) (k j : ℕ) : ℝ :=
  r * ((j : ℝ) + 1 / 8) ^ ((k : ℝ)⁻¹)
noncomputable def powerWindowUpper (r : ℝ) (k j : ℕ) : ℝ :=
  r * ((j : ℝ) + 1 / 4) ^ ((k : ℝ)⁻¹)
theorem powerWindowLower_nonneg (r : ℝ) (hr : 0 ≤ r) (k j : ℕ) :
    0 ≤ powerWindowLower r k j := by
  unfold powerWindowLower
  positivity
theorem powerWindow_length_lower (r : ℝ) (hr : 0 ≤ r) (k j : ℕ)
    (hk : 0 < k) (hj : 1 ≤ j) :
    r / (8 * (k : ℝ) * ((j : ℝ) + 1)) ≤
      powerWindowUpper r k j - powerWindowLower r k j := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  let p := (k : ℝ)⁻¹
  let x := (j : ℝ) + 1 / 8
  let y := (j : ℝ) + 1 / 4
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hp1 : p ≤ 1 := by dsimp only [p]; exact inv_le_one_of_one_le₀ hk1
  have hinc := rpow_increment_lower x y p (by dsimp only [x]; positivity)
    (by dsimp only [x, y]; linarith) (by dsimp only [y]; linarith) hp0 hp1
  have hd : 0 < 8 * (k : ℝ) * ((j : ℝ) + 1 / 4) := by positivity
  have hden : 8 * (k : ℝ) * ((j : ℝ) + 1 / 4) ≤
      8 * (k : ℝ) * ((j : ℝ) + 1) := by nlinarith
  have hrat : 1 / (8 * (k : ℝ) * ((j : ℝ) + 1)) ≤ p * (y - x) / y := by
    calc
      _ ≤ 1 / (8 * (k : ℝ) * ((j : ℝ) + 1 / 4)) :=
        div_le_div_of_nonneg_left (by norm_num) hd hden
      _ = _ := by dsimp only [p, x, y]; field_simp; ring
  have hm := mul_le_mul_of_nonneg_left (hrat.trans hinc) hr
  simpa only [powerWindowUpper, powerWindowLower, mul_sub, mul_one_div] using hm
theorem powerWindow_phase (r : ℝ) (hr : 0 < r) (k j n : ℕ) (hk : 0 < k)
    (hn : n ∈ naturalWindow (powerWindowLower r k j) (powerWindowUpper r k j)) :
    (j : ℝ) + 1 / 8 ≤ ((n : ℝ) / r) ^ k ∧
      ((n : ℝ) / r) ^ k ≤ (j : ℝ) + 1 / 4 := by
  have hb : 0 ≤ powerWindowUpper r k j := by unfold powerWindowUpper; positivity
  obtain ⟨hl, hu⟩ := (mem_naturalWindow _ _ hb n).mp hn
  have hlo : ((j : ℝ) + 1 / 8) ^ ((k : ℝ)⁻¹) ≤ (n : ℝ) / r :=
    (le_div_iff₀ hr).mpr (by simpa only [powerWindowLower, mul_comm] using hl)
  have hup : (n : ℝ) / r ≤ ((j : ℝ) + 1 / 4) ^ ((k : ℝ)⁻¹) :=
    (div_le_iff₀ hr).mpr (by simpa only [powerWindowUpper, mul_comm] using hu)
  have hlo' := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hlo k
  have hup' := pow_le_pow_left₀ (show 0 ≤ (n : ℝ) / r by positivity) hup k
  rw [Real.rpow_inv_natCast_pow (by positivity) (Nat.ne_of_gt hk)] at hlo' hup'
  exact ⟨hlo', hup'⟩
end E345Port
end
section
namespace E345Port
theorem unit_rpow_tangent (x p : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : x ^ p ≤ 1 - p * (1 - x) := by
  have hs := (Real.concaveOn_rpow hp0 hp1).le_slope_of_hasDerivAt hx.le (by norm_num) hx1
    (Real.hasDerivAt_rpow_const (Or.inl (by norm_num : (1 : ℝ) ≠ 0)))
  simp only [Real.one_rpow, mul_one, slope_def_field] at hs
  have hm := (le_div_iff₀ (sub_pos.mpr hx1)).mp hs
  linarith
theorem quarter_root_le_one_sub_inv (k : ℕ) (hk : 20 ≤ k) :
    (1 / 4 : ℝ) ^ ((k : ℝ)⁻¹) ≤ 1 - (k : ℝ)⁻¹ := by
  have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  let p := (k : ℝ)⁻¹
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hp20 : p ≤ 1 / 20 := by
    dsimp only [p]
    exact (inv_le_comm₀ hk0 (by norm_num)).mpr (by simpa only [one_div, inv_inv] using hkR)
  have hp1 : p ≤ 1 := by linarith
  have hb : (1 / 4 : ℝ) ≤ (13 / 20 : ℝ) ^ 3 := by norm_num
  have hroot := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) hb hp0
  rw [← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 13 / 20)] at hroot
  have ht := unit_rpow_tangent (13 / 20) p (by norm_num) (by norm_num) hp0 hp1
  have ht3 := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) ht 3
  have hp2 : p ^ 2 ≤ p / 20 := by
    have hm := mul_le_mul_of_nonneg_left hp20 hp0
    nlinarith only [hm]
  have hp3 : 0 ≤ p ^ 3 := pow_nonneg hp0 _
  have hb3 : (1 - p * (1 - 13 / 20)) ^ 3 ≤ 1 - p := by
    nlinarith only [hp0, hp2, hp3]
  exact hroot.trans (ht3.trans hb3)
end E345Port
end
section
namespace E345Port
def unreservedEndpoint (N k : ℕ) : ℕ := N - N / k
def unreservedPopulation (N k : ℕ) : Finset ℕ :=
  Finset.Icc 1 (unreservedEndpoint N k) \ Finset.Icc 2 257
theorem mem_unreservedPopulation (N k n : ℕ) :
    n ∈ unreservedPopulation N k ↔ n ≤ unreservedEndpoint N k ∧ (n = 1 ∨ 258 ≤ n) := by
  simp only [unreservedPopulation, Finset.mem_sdiff, Finset.mem_Icc]
  omega
theorem unreservedEndpoint_cast (N k : ℕ) :
    (unreservedEndpoint N k : ℝ) = (N : ℝ) - ((N / k : ℕ) : ℝ) := by
  exact Nat.cast_sub (Nat.div_le_self N k)
theorem unreservedEndpoint_ge_three_quarters (N k : ℕ) (hk : 4 ≤ k) :
    3 * (N : ℝ) / 4 ≤ unreservedEndpoint N k := by
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hdiv : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k := Nat.cast_div_le
  have hratio : (N : ℝ) / k ≤ (N : ℝ) / 4 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hkR
  rw [unreservedEndpoint_cast]
  linarith
theorem quarter_root_endpoint_le (N k : ℕ) (hk : 20 ≤ k) :
    (N : ℝ) * (1 / 4 : ℝ) ^ ((k : ℝ)⁻¹) ≤ unreservedEndpoint N k := by
  have hroot := mul_le_mul_of_nonneg_left (quarter_root_le_one_sub_inv k hk) (Nat.cast_nonneg N)
  have hdiv : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k := Nat.cast_div_le
  calc
    _ ≤ (N : ℝ) * (1 - (k : ℝ)⁻¹) := hroot
    _ = (N : ℝ) - (N : ℝ) / k := by ring
    _ ≤ (N : ℝ) - ((N / k : ℕ) : ℝ) := by linarith
    _ = _ := (unreservedEndpoint_cast N k).symm
theorem unreservedPopulation_contains_band (N k : ℕ) :
    Finset.Icc 258 (unreservedEndpoint N k) ⊆ unreservedPopulation N k := by
  intro n hn
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  exact (mem_unreservedPopulation N k n).mpr ⟨hu, Or.inr hl⟩
theorem unreservedPopulation_nonempty (N k : ℕ) (hU : 1 ≤ unreservedEndpoint N k) :
    (unreservedPopulation N k).Nonempty :=
  ⟨1, (mem_unreservedPopulation N k 1).mpr ⟨hU, Or.inl rfl⟩⟩
theorem unreservedPopulation_missing_le (N k V : ℕ) (hV : V ≤ unreservedEndpoint N k + 1) :
    ((Finset.range V) \ unreservedPopulation N k).card ≤ 257 := by
  have hsub : (Finset.range V) \ unreservedPopulation N k ⊆ (Finset.range 258).erase 1 := by
    intro n hn
    obtain ⟨hnV, hnR⟩ := Finset.mem_sdiff.mp hn
    have hnV' := Finset.mem_range.mp hnV
    rw [mem_unreservedPopulation] at hnR
    apply Finset.mem_erase.mpr
    constructor
    · omega
    · apply Finset.mem_range.mpr
      omega
  have hc := Finset.card_le_card hsub
  simpa using hc
end E345Port
end
section
namespace E345Port
theorem rpow_increment_lower_small (x y p : ℝ) (hx : 0 < x) (hxy : x < y)
    (hy : y ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (y - x) ≤ y ^ p - x ^ p := by
  have hy0 : 0 < y := hx.trans hxy
  have hs := (Real.concaveOn_rpow hp0 hp1).le_slope_of_hasDerivAt hx.le hy0.le hxy
    (Real.hasDerivAt_rpow_const (Or.inl hy0.ne'))
  rw [slope_def_field] at hs
  have hm := (le_div_iff₀ (sub_pos.mpr hxy)).mp hs
  have hyPow : 1 ≤ y ^ (p - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy0 hy (by linarith)
  have hc := mul_le_mul_of_nonneg_left hyPow hp0
  have hc' := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hxy.le)
  nlinarith only [hm, hc']
theorem firstPowerWindow_length_lower (r : ℝ) (hr : 0 ≤ r) (k : ℕ) (hk : 0 < k) :
    r / (8 * (k : ℝ)) ≤ powerWindowUpper r k 0 - powerWindowLower r k 0 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := rpow_increment_lower_small (1 / 8) (1 / 4) ((k : ℝ)⁻¹)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) (inv_le_one_of_one_le₀ hk1)
  have hm := mul_le_mul_of_nonneg_left h hr
  simp only [powerWindowUpper, powerWindowLower, Nat.cast_zero, zero_add]
  convert! hm using 1 <;> ring
theorem firstPowerWindow_lower_ge (r : ℝ) (hr : 0 ≤ r) (k : ℕ) (hk : 0 < k) :
    r / 8 ≤ powerWindowLower r k 0 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (1 / 8 : ℝ) ≤ (1 / 8 : ℝ) ^ ((k : ℝ)⁻¹) := by
    have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 8)
      (by norm_num : (1 / 8 : ℝ) ≤ 1) (inv_le_one_of_one_le₀ hk1)
    simpa only [Real.rpow_one] using h
  have hm := mul_le_mul_of_nonneg_left hp hr
  simpa only [powerWindowLower, Nat.cast_zero, zero_add, mul_one_div] using hm
theorem firstPowerWindow_energy_lower (R : Finset ℕ) (A U k : ℕ) (hk : 0 < k)
    (r : ℝ) (hr : 0 < r) (hsize : 16 * (k : ℝ) ≤ r)
    (hA : (A : ℝ) ≤ r / 8) (hU : r * (1 / 4 : ℝ) ^ ((k : ℝ)⁻¹) ≤ U)
    (hpopulation : Finset.Icc A U ⊆ R) :
    r / (256 * (k : ℝ)) ≤ finiteSineEnergy R (fun n => ((n : ℝ) / r) ^ k) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hlen := firstPowerWindow_length_lower r hr.le k hk
  have hlen2 : 2 ≤ powerWindowUpper r k 0 - powerWindowLower r k 0 := by
    have hd : 0 < 8 * (k : ℝ) := by positivity
    have h : 2 ≤ r / (8 * (k : ℝ)) := (le_div_iff₀ hd).mpr (by linarith)
    exact h.trans hlen
  have hsub : naturalWindow (powerWindowLower r k 0) (powerWindowUpper r k 0) ⊆ R := by
    intro n hn
    have hb : 0 ≤ powerWindowUpper r k 0 := by unfold powerWindowUpper; positivity
    obtain ⟨hl, hu⟩ := (mem_naturalWindow _ _ hb n).mp hn
    have hnA : (A : ℝ) ≤ n := hA.trans ((firstPowerWindow_lower_ge r hr.le k hk).trans hl)
    have hnU : (n : ℝ) ≤ U := by
      have htop : powerWindowUpper r k 0 ≤ U := by
        simpa only [powerWindowUpper, Nat.cast_zero, zero_add] using hU
      exact hu.trans htop
    exact hpopulation (Finset.mem_Icc.mpr ⟨by exact_mod_cast hnA, by exact_mod_cast hnU⟩)
  have hphase : ∀ n ∈ naturalWindow (powerWindowLower r k 0) (powerWindowUpper r k 0),
      (0 : ℝ) + 1 / 8 ≤ ((n : ℝ) / r) ^ k ∧ ((n : ℝ) / r) ^ k ≤ 0 + 1 / 4 := by
    intro n hn
    simpa only [Nat.cast_zero] using powerWindow_phase r hr k 0 n hk hn
  have he := naturalWindow_energy_lower R (fun n => ((n : ℝ) / r) ^ k)
    (powerWindowLower r k 0) (powerWindowUpper r k 0)
    (powerWindowLower_nonneg r hr.le k 0) hlen2 hsub 0 (by simpa only [Int.cast_zero] using hphase)
  have hd := div_le_div_of_nonneg_right hlen (by norm_num : (0 : ℝ) ≤ 32)
  have hf := hd.trans he
  convert! hf using 1
  ring
theorem large_scale_energy_lower (R : Finset ℕ) (A U N k : ℕ) (hk : 0 < k)
    (r : ℝ) (hrN : (N : ℝ) / 2 ≤ r) (hrtop : r ≤ N)
    (hNk : 32 * (k : ℝ) ≤ N) (hNA : 16 * (A : ℝ) ≤ N)
    (hU : (N : ℝ) * (1 / 4 : ℝ) ^ ((k : ℝ)⁻¹) ≤ U)
    (hpopulation : Finset.Icc A U ⊆ R) :
    (N : ℝ) / (512 * (k : ℝ)) ≤ finiteSineEnergy R (fun n => ((n : ℝ) / r) ^ k) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : 0 < r := by linarith
  have hsize : 16 * (k : ℝ) ≤ r := by linarith
  have hA : (A : ℝ) ≤ r / 8 := by linarith
  have htop : r * (1 / 4 : ℝ) ^ ((k : ℝ)⁻¹) ≤ U :=
    (mul_le_mul_of_nonneg_right hrtop (Real.rpow_nonneg (by norm_num) _)).trans hU
  have he := firstPowerWindow_energy_lower R A U k hk r hr hsize hA htop hpopulation
  have hcmp : (N : ℝ) / (512 * (k : ℝ)) ≤ r / (256 * (k : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hrN, hkR]
  exact hcmp.trans he
end E345Port
end
section
namespace E345Port
theorem powerWindowLower_ge_scale (r : ℝ) (hr : 0 ≤ r) (k j : ℕ) (hj : 1 ≤ j) :
    r ≤ powerWindowLower r k j := by
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : 1 ≤ ((j : ℝ) + 1 / 8) ^ ((k : ℝ)⁻¹) :=
    Real.one_le_rpow (by linarith) (by positivity)
  simpa only [powerWindowLower, mul_one] using mul_le_mul_of_nonneg_left hp hr
theorem powerWindowUpper_le_bound (r : ℝ) (hr : 0 ≤ r) (k j Y : ℕ) (hjY : j ≤ Y) :
    powerWindowUpper r k j ≤ r * ((Y : ℝ) + 1) ^ ((k : ℝ)⁻¹) := by
  have hjYR : (j : ℝ) ≤ Y := by exact_mod_cast hjY
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)) hr
theorem powerWindow_subset_population (R : Finset ℕ) (A U k j Y : ℕ)
    (r : ℝ) (hr : 0 ≤ r) (hj : 1 ≤ j) (hjY : j ≤ Y)
    (hA : (A : ℝ) ≤ r) (hU : r * ((Y : ℝ) + 1) ^ ((k : ℝ)⁻¹) ≤ U)
    (hpopulation : Finset.Icc A U ⊆ R) :
    naturalWindow (powerWindowLower r k j) (powerWindowUpper r k j) ⊆ R := by
  intro n hn
  have hb : 0 ≤ powerWindowUpper r k j := by unfold powerWindowUpper; positivity
  obtain ⟨hl, hu⟩ := (mem_naturalWindow _ _ hb n).mp hn
  have hnA : (A : ℝ) ≤ n := hA.trans ((powerWindowLower_ge_scale r hr k j hj).trans hl)
  have hnU : (n : ℝ) ≤ U := hu.trans ((powerWindowUpper_le_bound r hr k j Y hjY).trans hU)
  apply hpopulation
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hnA, by exact_mod_cast hnU⟩
theorem powerWindow_length_ge_two (r : ℝ) (hr : 0 ≤ r) (k j Y : ℕ)
    (hk : 0 < k) (hj : 1 ≤ j) (hjY : j ≤ Y)
    (hsize : 16 * (k : ℝ) * ((Y : ℝ) + 1) ≤ r) :
    2 ≤ powerWindowUpper r k j - powerWindowLower r k j := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hjYR : (j : ℝ) ≤ Y := by exact_mod_cast hjY
  have hd : 0 < 8 * (k : ℝ) * ((j : ℝ) + 1) := by positivity
  have hn : 2 * (8 * (k : ℝ) * ((j : ℝ) + 1)) ≤ r := by nlinarith
  exact ((le_div_iff₀ hd).mpr hn).trans (powerWindow_length_lower r hr k j hk hj)
theorem powerWindows_energy_lower (R : Finset ℕ) (A U k Y : ℕ) (hk : 0 < k)
    (r : ℝ) (hr : 0 < r)
    (hsize : 16 * (k : ℝ) * ((Y : ℝ) + 1) ≤ r)
    (hA : (A : ℝ) ≤ r) (hU : r * ((Y : ℝ) + 1) ^ ((k : ℝ)⁻¹) ≤ U)
    (hpopulation : Finset.Icc A U ⊆ R) :
    r / (256 * (k : ℝ)) * (∑ j ∈ Finset.Icc 1 Y, 1 / ((j : ℝ) + 1)) ≤
      finiteSineEnergy R (fun n => ((n : ℝ) / r) ^ k) := by
  let J := Finset.Icc 1 Y
  let a := powerWindowLower r k
  let b := powerWindowUpper r k
  let z := fun j : ℕ => (j : ℤ)
  have hz : Set.InjOn z (J : Set ℕ) := by
    intro i _ j _ hij
    change (i : ℤ) = (j : ℤ) at hij
    exact_mod_cast hij
  have hphase : ∀ j ∈ J, ∀ n ∈ naturalWindow (a j) (b j),
      (z j : ℝ) + 1 / 8 ≤ ((n : ℝ) / r) ^ k ∧
      ((n : ℝ) / r) ^ k ≤ (z j : ℝ) + 1 / 4 := by
    intro j _ n hn
    simpa only [z, Int.cast_natCast] using powerWindow_phase r hr k j n hk hn
  have henergy := stacked_naturalWindow_energy_lower R J (fun n => ((n : ℝ) / r) ^ k)
    a b z hz (fun j _ => powerWindowLower_nonneg r hr.le k j)
    (fun j hj => powerWindow_length_ge_two r hr.le k j Y hk
      (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 hsize)
    (fun j hj => powerWindow_subset_population R A U k j Y r hr.le
      (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 hA hU hpopulation) hphase
  have hsum : r / (8 * (k : ℝ)) * (∑ j ∈ J, 1 / ((j : ℝ) + 1)) ≤
      ∑ j ∈ J, (b j - a j) := by
    calc
      _ = ∑ j ∈ J, r / (8 * (k : ℝ) * ((j : ℝ) + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [div_mul_div_comm, mul_one]
      _ ≤ _ := Finset.sum_le_sum (fun j hj => powerWindow_length_lower r hr.le k j hk
        (Finset.mem_Icc.mp hj).1)
  have hdiv := div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 32)
  have hfinal := hdiv.trans henergy
  convert! hfinal using 1
  dsimp only [J]
  ring
end E345Port
end
section
namespace E345Port
theorem reciprocal_window_sum (Y : ℕ) :
    (∑ j ∈ Finset.Icc 1 Y, 1 / ((j : ℝ) + 1)) = (harmonic (Y + 1) : ℝ) - 1 := by
  induction Y with
  | zero => simp [harmonic]
  | succ Y ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, harmonic_succ (Y + 1)]
    push_cast
    ring
theorem reciprocal_window_sum_log_lower (Y : ℕ) :
    Real.log ((Y : ℝ) + 2) - 1 ≤ ∑ j ∈ Finset.Icc 1 Y, 1 / ((j : ℝ) + 1) := by
  rw [reciprocal_window_sum]
  have h := log_add_one_le_harmonic (Y + 1)
  push_cast at h
  have he : (Y : ℝ) + 1 + 1 = (Y : ℝ) + 2 := by ring
  rw [he] at h
  linarith
theorem powerWindows_log_energy_lower (R : Finset ℕ) (A U k Y : ℕ) (hk : 0 < k)
    (r : ℝ) (hr : 0 < r)
    (hsize : 16 * (k : ℝ) * ((Y : ℝ) + 1) ≤ r)
    (hA : (A : ℝ) ≤ r) (hU : r * ((Y : ℝ) + 1) ^ ((k : ℝ)⁻¹) ≤ U)
    (hpopulation : Finset.Icc A U ⊆ R) :
    r / (256 * (k : ℝ)) * (Real.log ((Y : ℝ) + 2) - 1) ≤
      finiteSineEnergy R (fun n => ((n : ℝ) / r) ^ k) := by
  exact (mul_le_mul_of_nonneg_left (reciprocal_window_sum_log_lower Y) (by positivity)).trans
    (powerWindows_energy_lower R A U k Y hk r hr hsize hA hU hpopulation)
end E345Port
end
section
namespace E345Port
noncomputable def stackWindowCount (r : ℝ) (k : ℕ) : ℕ := ⌊r / (1000 * (k : ℝ))⌋₊
theorem stackWindowCount_size (r : ℝ) (k : ℕ) (hk : 0 < k) (hr : 1000 * (k : ℝ) ≤ r) :
    16 * (k : ℝ) * ((stackWindowCount r k : ℝ) + 1) ≤ r := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hr0 : 0 ≤ r := by linarith
  have hfloor : (stackWindowCount r k : ℝ) ≤ r / (1000 * (k : ℝ)) :=
    Nat.floor_le (by positivity)
  have hm := (le_div_iff₀ (show 0 < 1000 * (k : ℝ) by positivity)).mp hfloor
  nlinarith
theorem stackWindowCount_le (r : ℝ) (k N : ℕ) (hk : 0 < k) (hr : 0 ≤ r)
    (hrN : r ≤ N) : stackWindowCount r k ≤ N := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : (1 : ℝ) ≤ 1000 * k := by linarith
  have hfloor : (stackWindowCount r k : ℝ) ≤ r / (1000 * (k : ℝ)) :=
    Nat.floor_le (by positivity)
  have h := hfloor.trans ((div_le_self hr hd).trans hrN)
  exact_mod_cast h
theorem stackWindowCount_log (r : ℝ) (k : ℕ) (hk : 0 < k) (hr : 0 < r) :
    Real.log (r / (1000 * (k : ℝ))) ≤ Real.log ((stackWindowCount r k : ℝ) + 2) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hfloor : r / (1000 * (k : ℝ)) < (stackWindowCount r k : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  exact Real.log_le_log (by positivity) (by linarith)
theorem middle_scale_energy_lower (R : Finset ℕ) (A U N k : ℕ) (hk : 0 < k)
    (r : ℝ) (hr : 1000 * (k : ℝ) ≤ r) (hrN : r ≤ (N : ℝ) / 2)
    (hroot : ((N : ℝ) + 1) ^ ((k : ℝ)⁻¹) ≤ 3 / 2)
    (hU : 3 * (N : ℝ) / 4 ≤ U) (hA : (A : ℝ) ≤ r)
    (hpopulation : Finset.Icc A U ⊆ R) :
    r / (256 * (k : ℝ)) * (Real.log (r / (1000 * (k : ℝ))) - 1) ≤
      finiteSineEnergy R (fun n => ((n : ℝ) / r) ^ k) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hr0 : 0 < r := by linarith
  have hYN := stackWindowCount_le r k N hk hr0.le (by linarith)
  have hrootY : ((stackWindowCount r k : ℝ) + 1) ^ ((k : ℝ)⁻¹) ≤ 3 / 2 := by
    apply le_trans (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) hroot
    exact_mod_cast Nat.add_le_add_right hYN 1
  have htop : r * ((stackWindowCount r k : ℝ) + 1) ^ ((k : ℝ)⁻¹) ≤ U := by
    have h := mul_le_mul_of_nonneg_left hrootY hr0.le
    nlinarith
  have he := powerWindows_log_energy_lower R A U k (stackWindowCount r k) hk r hr0
    (stackWindowCount_size r k hk hr) hA htop hpopulation
  have hl := stackWindowCount_log r k hk hr0
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right hl 1)
    (show 0 ≤ r / (256 * (k : ℝ)) by positivity)
  exact hm.trans he
end E345Port
end
section
namespace E345Port
theorem sum_cosineMean_pow_split (R S A : Finset ℕ) (hR : R.Nonempty) (hAS : A ⊆ S)
    (f : ℕ → ℕ → ℝ) (t : ℕ) (Hhigh Hlow : ℝ)
    (hhigh : ∀ h ∈ S \ A, Hhigh ≤ finiteSineEnergy R (f h))
    (hlow : ∀ h ∈ A, Hlow ≤ finiteSineEnergy R (f h)) :
    (∑ h ∈ S, finiteCosineMean R (f h) ^ t) ≤
      S.card * Real.exp (-(t : ℝ) * Hhigh / R.card) +
      A.card * Real.exp (-(t : ℝ) * Hlow / R.card) := by
  classical
  have hsplit : (∑ h ∈ S \ A, finiteCosineMean R (f h) ^ t) +
      (∑ h ∈ A, finiteCosineMean R (f h) ^ t) =
      ∑ h ∈ S, finiteCosineMean R (f h) ^ t := Finset.sum_sdiff hAS
  calc
    _ = (∑ h ∈ S \ A, finiteCosineMean R (f h) ^ t) +
        (∑ h ∈ A, finiteCosineMean R (f h) ^ t) := hsplit.symm
    _ ≤ (S \ A).card * Real.exp (-(t : ℝ) * Hhigh / R.card) +
        A.card * Real.exp (-(t : ℝ) * Hlow / R.card) :=
      add_le_add (sum_cosineMean_pow_le_of_energy R (S \ A) hR f t Hhigh hhigh)
        (sum_cosineMean_pow_le_of_energy R A hR f t Hlow hlow)
    _ ≤ _ := by
      have hc : (((S \ A).card : ℕ) : ℝ) ≤ S.card := by
        exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : S \ A ⊆ S)
      exact add_le_add (mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)) le_rfl
def nonzeroFrequencies (q : ℕ) : Finset ℕ := (Finset.range q).erase 0
noncomputable def powerCollisionSum (R : Finset ℕ) (k q t : ℕ) : ℝ :=
  ∑ h ∈ nonzeroFrequencies q,
    finiteCosineMean R (fun n => (h : ℝ) / q * (n : ℝ) ^ k) ^ t
theorem mem_nonzeroFrequencies (q h : ℕ) :
    h ∈ nonzeroFrequencies q ↔ h ≠ 0 ∧ h < q := by
  simp only [nonzeroFrequencies, Finset.mem_erase, Finset.mem_range]
theorem card_nonzeroFrequencies_le (q : ℕ) : (nonzeroFrequencies q).card ≤ q := by
  exact (Finset.card_le_card (Finset.erase_subset 0 (Finset.range q))).trans_eq (Finset.card_range q)
end E345Port
end
section
namespace E345Port
def smallNumeratorFrequencies (q A : ℕ) : Finset ℕ :=
  (nonzeroFrequencies q).filter (fun h => min h (q - h) ≤ A)
theorem mem_smallNumeratorFrequencies (q A h : ℕ) :
    h ∈ smallNumeratorFrequencies q A ↔ h ≠ 0 ∧ h < q ∧ min h (q - h) ≤ A := by
  simp only [smallNumeratorFrequencies, Finset.mem_filter, mem_nonzeroFrequencies]
  tauto
theorem near_integer_implies_small_numerator (q h : ℕ) (hq : 0 < q) (hh : h < q)
    (r : ℝ) (z : ℤ) (hnear : |(h : ℝ) / q - z| ≤ r) :
    min h (q - h) ≤ ⌊(q : ℝ) * r⌋₊ := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hb := abs_le.mp hnear
  rcases le_or_gt z 0 with hz | hz
  · have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    have hs : (h : ℝ) ≤ (q : ℝ) * r := by
      have ht : (h : ℝ) / q ≤ r := by linarith
      have := (div_le_iff₀ hqR).mp ht
      nlinarith
    exact (min_le_left _ _).trans (Nat.le_floor hs)
  · have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (show (1 : ℤ) ≤ z by omega)
    have hs : ((q - h : ℕ) : ℝ) ≤ (q : ℝ) * r := by
      rw [Nat.cast_sub hh.le]
      have ht : 1 - (h : ℝ) / q ≤ r := by linarith
      have ht' : (q : ℝ) - h ≤ r * q := by
        have := (le_div_iff₀ hqR).mp (show 1 - r ≤ (h : ℝ) / q by linarith)
        nlinarith
      nlinarith
    exact (min_le_right _ _).trans (Nat.le_floor hs)
theorem nonzero_integerArcs_subset_smallNumerators (q : ℕ) (hq : 0 < q) (r : ℝ) :
    nonzeroFrequencies q ∩ commonRationalArcs q 1 r ⊆
      smallNumeratorFrequencies q ⌊(q : ℝ) * r⌋₊ := by
  intro h hh
  obtain ⟨hhS, hhA⟩ := Finset.mem_inter.mp hh
  obtain ⟨hn, hhq⟩ := (mem_nonzeroFrequencies q h).mp hhS
  change h ∈ (centerNumerators 1).biUnion (fun z => gridNear q ((z : ℝ) / (1 : ℕ)) r) at hhA
  obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hhA
  have hz' : h < q ∧ |(h : ℝ) / q - (z : ℝ) / ((1 : ℕ) : ℝ)| ≤ r :=
    (mem_gridNear q h ((z : ℝ) / ((1 : ℕ) : ℝ)) r).mp hz
  have hnear : |(h : ℝ) / q - (z : ℝ)| ≤ r := by
    simpa only [Nat.cast_one, div_one] using hz'.2
  exact (mem_smallNumeratorFrequencies q _ h).mpr
    ⟨hn, hhq, near_integer_implies_small_numerator q h hq hhq r z hnear⟩
end E345Port
end
section
namespace E345Port
noncomputable def positivePhaseScale (q h k : ℕ) : ℝ :=
  ((q : ℝ) / h) ^ ((k : ℝ)⁻¹)
theorem positivePhaseScale_pos (q h k : ℕ) (hq : 0 < q) (hh : 0 < h) :
    0 < positivePhaseScale q h k := by
  unfold positivePhaseScale
  apply Real.rpow_pos_of_pos
  positivity
theorem positivePhaseScale_pow (q h k : ℕ) (hq : 0 < q) (hh : 0 < h) (hk : 0 < k) :
    positivePhaseScale q h k ^ k = (q : ℝ) / h := by
  unfold positivePhaseScale
  exact Real.rpow_inv_natCast_pow (by positivity) (Nat.ne_of_gt hk)
theorem power_phase_eq_scaled (q h k n : ℕ) (hq : 0 < q) (hh : 0 < h) (hk : 0 < k) :
    (h : ℝ) / q * (n : ℝ) ^ k = ((n : ℝ) / positivePhaseScale q h k) ^ k := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hh
  rw [div_pow, positivePhaseScale_pow q h k hq hh hk]
  field_simp
theorem finiteSineEnergy_eq_scaled (R : Finset ℕ) (q h k : ℕ)
    (hq : 0 < q) (hh : 0 < h) (hk : 0 < k) :
    finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k) =
      finiteSineEnergy R (fun n => ((n : ℝ) / positivePhaseScale q h k) ^ k) := by
  unfold finiteSineEnergy
  apply Finset.sum_congr rfl
  intro n _
  dsimp only
  rw [power_phase_eq_scaled q h k n hq hh hk]
theorem sine_square_complement_numerator (q h k n : ℕ) (hq : 0 < q) (hh : h ≤ q) :
    Real.sin (Real.pi * ((q - h : ℕ) : ℝ) / q * (n : ℝ) ^ k) ^ 2 =
      Real.sin (Real.pi * (h : ℝ) / q * (n : ℝ) ^ k) ^ 2 := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  let x := (h : ℝ) / q * (n : ℝ) ^ k
  let z : ℤ := (n ^ k : ℕ)
  have harg : Real.pi * ((q - h : ℕ) : ℝ) / q * (n : ℝ) ^ k =
      -(Real.pi * (x - (z : ℝ))) := by
    dsimp only [x, z]
    rw [Nat.cast_sub hh, Int.cast_natCast, Nat.cast_pow]
    field_simp
    ring
  rw [harg, Real.sin_neg, neg_sq, sin_square_sub_integer]
  dsimp only [x]
  congr 2
  ring
theorem finiteSineEnergy_complement_numerator (R : Finset ℕ) (q h k : ℕ)
    (hq : 0 < q) (hh : h ≤ q) :
    finiteSineEnergy R (fun n => ((q - h : ℕ) : ℝ) / q * (n : ℝ) ^ k) =
      finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k) := by
  unfold finiteSineEnergy
  apply Finset.sum_congr rfl
  intro n _
  simpa only [mul_div_assoc, mul_assoc] using sine_square_complement_numerator q h k n hq hh
theorem finiteSineEnergy_min_numerator (R : Finset ℕ) (q h k : ℕ)
    (hq : 0 < q) (hh : h ≤ q) :
    finiteSineEnergy R (fun n => ((min h (q - h) : ℕ) : ℝ) / q * (n : ℝ) ^ k) =
      finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k) := by
  by_cases he : h ≤ q - h
  · simp only [min_eq_left he]
  · rw [min_eq_right (le_of_not_ge he)]
    exact finiteSineEnergy_complement_numerator R q h k hq hh
end E345Port
end
section
namespace E345Port
theorem positivePhaseScale_ge (q h k : ℕ) (hq : 0 < q) (hh : 0 < h) (hk : 0 < k)
    (s : ℝ) (hs : 0 ≤ s) (hbudget : (h : ℝ) * s ^ k ≤ q) :
    s ≤ positivePhaseScale q h k := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  apply (pow_le_pow_iff_left₀ hs (positivePhaseScale_pos q h k hq hh).le (Nat.ne_of_gt hk)).mp
  rw [positivePhaseScale_pow q h k hq hh hk]
  exact (le_div_iff₀ hhR).mpr (by nlinarith only [hbudget])
theorem positivePhaseScale_le (q h k : ℕ) (hq : 0 < q) (hh : 0 < h) (hk : 0 < k)
    (s : ℝ) (hs : 0 ≤ s) (hbudget : (q : ℝ) ≤ h * s ^ k) :
    positivePhaseScale q h k ≤ s := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  apply (pow_le_pow_iff_left₀ (positivePhaseScale_pos q h k hq hh).le hs (Nat.ne_of_gt hk)).mp
  rw [positivePhaseScale_pow q h k hq hh hk]
  exact (div_le_iff₀ hhR).mpr (by nlinarith only [hbudget])
theorem positivePhaseScale_le_base (c h k : ℕ) (hc : 0 < c) (hh : 0 < h) (hk : 0 < k) :
    positivePhaseScale (c ^ k) h k ≤ c := by
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  apply positivePhaseScale_le (c ^ k) h k (pow_pos hc _) hh hk (c : ℝ) (Nat.cast_nonneg _)
  have hp : 0 ≤ (c : ℝ) ^ k := by positivity
  simpa only [Nat.cast_pow, one_mul] using mul_le_mul_of_nonneg_right hhR hp
end E345Port
end
section
namespace E345Port
noncomputable def windowEnergyFloor (N k : ℕ) (s : ℝ) : ℝ :=
  min ((N : ℝ) / (512 * (k : ℝ)))
    (s / (256 * (k : ℝ)) * (Real.log (s / (1000 * (k : ℝ))) - 1))
theorem uniform_scaled_energy_lower (R : Finset ℕ) (A U N k : ℕ) (hk : 0 < k)
    (s r : ℝ) (hs : 1000 * (k : ℝ) ≤ s) (hsr : s ≤ r) (hrN : r ≤ N)
    (hlog : 1 ≤ Real.log (s / (1000 * (k : ℝ))))
    (hA : (A : ℝ) ≤ s) (hNk : 32 * (k : ℝ) ≤ N) (hNA : 16 * (A : ℝ) ≤ N)
    (hroot : ((N : ℝ) + 1) ^ ((k : ℝ)⁻¹) ≤ 3 / 2)
    (hfirst : (N : ℝ) * (1 / 4 : ℝ) ^ ((k : ℝ)⁻¹) ≤ U)
    (hmiddle : 3 * (N : ℝ) / 4 ≤ U) (hpopulation : Finset.Icc A U ⊆ R) :
    windowEnergyFloor N k s ≤ finiteSineEnergy R (fun n => ((n : ℝ) / r) ^ k) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := hs0.trans_le hsr
  by_cases hrhalf : r ≤ (N : ℝ) / 2
  · have he := middle_scale_energy_lower R A U N k hk r (hs.trans hsr) hrhalf
      hroot hmiddle (hA.trans hsr) hpopulation
    have hratio : s / (1000 * (k : ℝ)) ≤ r / (1000 * (k : ℝ)) := by gcongr
    have hl : Real.log (s / (1000 * (k : ℝ))) ≤ Real.log (r / (1000 * (k : ℝ))) :=
      Real.log_le_log (by positivity) hratio
    have hp : s / (256 * (k : ℝ)) * (Real.log (s / (1000 * (k : ℝ))) - 1) ≤
        r / (256 * (k : ℝ)) * (Real.log (r / (1000 * (k : ℝ))) - 1) := by
      exact mul_le_mul (by gcongr) (sub_le_sub_right hl 1) (sub_nonneg.mpr hlog) (by positivity)
    exact (min_le_right _ _).trans (hp.trans he)
  · have he := large_scale_energy_lower R A U N k hk r (le_of_not_ge hrhalf)
      hrN hNk hNA hfirst hpopulation
    exact (min_le_left _ _).trans he
theorem small_numerator_energy_lower (R : Finset ℕ) (A U N c k : ℕ)
    (hc : 0 < c) (hcN : c ≤ N) (hk : 0 < k) (s ρ : ℝ)
    (hs : 1000 * (k : ℝ) ≤ s) (hρ : 0 ≤ ρ) (hρs : ρ * s ^ k ≤ 1)
    (hlog : 1 ≤ Real.log (s / (1000 * (k : ℝ))))
    (hA : (A : ℝ) ≤ s) (hNk : 32 * (k : ℝ) ≤ N) (hNA : 16 * (A : ℝ) ≤ N)
    (hroot : ((N : ℝ) + 1) ^ ((k : ℝ)⁻¹) ≤ 3 / 2)
    (hfirst : (N : ℝ) * (1 / 4 : ℝ) ^ ((k : ℝ)⁻¹) ≤ U)
    (hmiddle : 3 * (N : ℝ) / 4 ≤ U) (hpopulation : Finset.Icc A U ⊆ R)
    (h : ℕ) (hh : h ∈ smallNumeratorFrequencies (c ^ k) ⌊((c ^ k : ℕ) : ℝ) * ρ⌋₊) :
    windowEnergyFloor N k s ≤
      finiteSineEnergy R (fun n => (h : ℝ) / (c ^ k : ℕ) * (n : ℝ) ^ k) := by
  let q := c ^ k
  let m := min h (q - h)
  obtain ⟨hh0, hhq, hmBound⟩ := (mem_smallNumeratorFrequencies q _ h).mp hh
  have hq : 0 < q := pow_pos hc _
  have hm : 0 < m := lt_min (Nat.pos_of_ne_zero hh0) (Nat.sub_pos_of_lt hhq)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hs0 : 0 < s := by linarith
  have hmρ : (m : ℝ) ≤ (q : ℝ) * ρ :=
    (by exact_mod_cast hmBound : (m : ℝ) ≤ (⌊(q : ℝ) * ρ⌋₊ : ℝ)).trans
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hρ))
  have hmPower : (m : ℝ) * s ^ k ≤ q := by
    calc
      _ ≤ ((q : ℝ) * ρ) * s ^ k := mul_le_mul_of_nonneg_right hmρ (pow_nonneg hs0.le _)
      _ = (q : ℝ) * (ρ * s ^ k) := by ring
      _ ≤ (q : ℝ) * 1 := mul_le_mul_of_nonneg_left hρs (Nat.cast_nonneg _)
      _ = _ := mul_one _
  have hsr := positivePhaseScale_ge q m k hq hm hk s hs0.le hmPower
  have hrN : positivePhaseScale q m k ≤ N :=
    (positivePhaseScale_le_base c m k hc hm hk).trans (by exact_mod_cast hcN)
  have he := uniform_scaled_energy_lower R A U N k hk s (positivePhaseScale q m k)
    hs hsr hrN hlog hA hNk hNA hroot hfirst hmiddle hpopulation
  rw [← finiteSineEnergy_eq_scaled R q m k hq hm hk] at he
  exact he.trans_eq (finiteSineEnergy_min_numerator R q h k hq hhq.le)
end E345Port
end
section
namespace E345Port
theorem rpow_inv_le_of_log_budget (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (k : ℕ) (hk : 0 < k) (hlog : Real.log x ≤ (k : ℝ) * Real.log y) :
    x ^ ((k : ℝ)⁻¹) ≤ y := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Real.rpow_def_of_pos hx, ← Real.exp_log hy]
  apply Real.exp_le_exp.mpr
  have h : Real.log x / (k : ℝ) ≤ Real.log y :=
    (div_le_iff₀ hkR).mpr (by nlinarith only [hlog])
  simpa only [div_eq_mul_inv] using h
theorem unreserved_small_numerator_energy_lower (N c k : ℕ)
    (hc : 0 < c) (hcN : c ≤ N) (hk : 20 ≤ k) (s ρ : ℝ)
    (hs : 1000 * (k : ℝ) ≤ s) (hρ : 0 ≤ ρ) (hρs : ρ * s ^ k ≤ 1)
    (hlog : 1 ≤ Real.log (s / (1000 * (k : ℝ))))
    (hA : (258 : ℝ) ≤ s) (hNk : 32 * (k : ℝ) ≤ N) (hNA : (4128 : ℝ) ≤ N)
    (hroot : Real.log ((N : ℝ) + 1) ≤ (k : ℝ) * Real.log (3 / 2))
    (h : ℕ) (hh : h ∈ smallNumeratorFrequencies (c ^ k) ⌊((c ^ k : ℕ) : ℝ) * ρ⌋₊) :
    windowEnergyFloor N k s ≤
      finiteSineEnergy (unreservedPopulation N k)
        (fun n => (h : ℝ) / (c ^ k : ℕ) * (n : ℝ) ^ k) := by
  have hk0 : 0 < k := by omega
  apply small_numerator_energy_lower (unreservedPopulation N k) 258 (unreservedEndpoint N k)
    N c k hc hcN hk0 s ρ hs hρ hρs hlog hA hNk
  · norm_num
    exact_mod_cast hNA
  · exact rpow_inv_le_of_log_budget ((N : ℝ) + 1) (3 / 2) (by positivity) (by norm_num) k hk0 hroot
  · exact quarter_root_endpoint_le N k hk
  · exact unreservedEndpoint_ge_three_quarters N k (by omega)
  · exact unreservedPopulation_contains_band N k
  · exact hh
end E345Port
end
section
namespace E345Port
noncomputable def lowEnergyGrid (q k V : ℕ) (H : ℝ) : Finset ℕ :=
  (Finset.range q).filter (fun h =>
    sineEnergy (fun n => (h : ℝ) / q * (n : ℝ) ^ k) V ≤ H)
theorem mem_lowEnergyGrid (q k V h : ℕ) (H : ℝ) :
    h ∈ lowEnergyGrid q k V H ↔ h < q ∧
      sineEnergy (fun n => (h : ℝ) / q * (n : ℝ) ^ k) V ≤ H := by
  classical
  simp only [lowEnergyGrid, Finset.mem_filter, Finset.mem_range]
end E345Port
end
section
namespace E345Port
open Finset
theorem sine_square_perturbation (x y : ℝ) :
    Real.sin (Real.pi * x) ^ 2 ≤ 2 * Real.sin (Real.pi * y) ^ 2 +
      2 * Real.pi ^ 2 * (x - y) ^ 2 := by
  have h := Real.abs_sin_sub_sin_le (Real.pi * x) (Real.pi * y)
  rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos] at h
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  simp only [sq_abs, mul_pow] at hs
  nlinarith [sq_nonneg (Real.sin (Real.pi * x) - 2 * Real.sin (Real.pi * y))]
theorem sineEnergy_perturbation (f g : ℕ → ℝ) (X : ℕ) :
    sineEnergy f X ≤ 2 * sineEnergy g X +
      2 * Real.pi ^ 2 * ∑ n ∈ range X, (f n - g n) ^ 2 := by
  unfold sineEnergy
  calc
    _ ≤ ∑ n ∈ range X, (2 * Real.sin (Real.pi * g n) ^ 2 +
        2 * Real.pi ^ 2 * (f n - g n) ^ 2) :=
      sum_le_sum (fun n _ => sine_square_perturbation (f n) (g n))
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
theorem power_phase_squared_distance_sum_le (α β : ℝ) (k X : ℕ) :
    (∑ n ∈ range X, (α * (n : ℝ) ^ k - β * (n : ℝ) ^ k) ^ 2) ≤
      (X : ℝ) * (α - β) ^ 2 * ((X : ℝ) ^ k) ^ 2 := by
  calc
    _ = ∑ n ∈ range X, (α - β) ^ 2 * ((n : ℝ) ^ k) ^ 2 := by
      apply sum_congr rfl
      intro n _
      ring
    _ ≤ ∑ _n ∈ range X, (α - β) ^ 2 * ((X : ℝ) ^ k) ^ 2 := by
      apply sum_le_sum
      intro n hn
      have hnX : (n : ℝ) ≤ X := by exact_mod_cast (mem_range.mp hn).le
      gcongr
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring
theorem power_sineEnergy_perturbation (α β : ℝ) (k X : ℕ) :
    sineEnergy (fun n => α * (n : ℝ) ^ k) X ≤
      2 * sineEnergy (fun n => β * (n : ℝ) ^ k) X +
        2 * Real.pi ^ 2 * (X : ℝ) * (α - β) ^ 2 * ((X : ℝ) ^ k) ^ 2 := by
  have h := sineEnergy_perturbation (fun n => α * (n : ℝ) ^ k) (fun n => β * (n : ℝ) ^ k) X
  have he := mul_le_mul_of_nonneg_left (power_phase_squared_distance_sum_le α β k X)
    (show 0 ≤ 2 * Real.pi ^ 2 by positivity)
  nlinarith
theorem sineEnergy_mono (f : ℕ → ℝ) {X Y : ℕ} (hXY : X ≤ Y) :
    sineEnergy f X ≤ sineEnergy f Y := by
  apply sum_le_sum_of_subset_of_nonneg (range_mono hXY)
  intro n _ _
  exact sq_nonneg _
end E345Port
end
section
namespace E345Port
open Finset
theorem power_sineEnergy_abs (α : ℝ) (k X : ℕ) :
    sineEnergy (fun n => α * (n : ℝ) ^ k) X =
      sineEnergy (fun n => |α| * (n : ℝ) ^ k) X := by
  by_cases hα : 0 ≤ α
  · rw [abs_of_nonneg hα]
  · rw [abs_of_neg (lt_of_not_ge hα)]
    unfold sineEnergy
    apply sum_congr rfl
    intro n _
    rw [show Real.pi * ((-α) * (n : ℝ) ^ k) = -(Real.pi * (α * (n : ℝ) ^ k)) by ring,
      Real.sin_neg, neg_sq]
theorem rational_sineEnergy_eq_center (β : ℚ) (k X : ℕ) :
    sineEnergy (fun n => (β : ℝ) * (n : ℝ) ^ k) X =
      centerEnergy k β.num.natAbs β.den X := by
  have hden : (0 : ℝ) < β.den := by exact_mod_cast β.den_pos
  have habs : |(β : ℝ)| = (β.num.natAbs : ℝ) / (β.den : ℝ) := by
    rw [Rat.cast_def, abs_div, abs_of_pos hden, Nat.cast_natAbs, Int.cast_abs]
  rw [power_sineEnergy_abs, habs]
  unfold sineEnergy centerEnergy centerTerm
  apply sum_congr rfl
  intro n _
  congr 2
  ring
theorem rational_fraction_den_dvd (u : ℤ) (B : ℕ) : ((u : ℚ) / B).den ∣ B := by
  have h := Rat.den_dvd u (B : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast] at h
  exact_mod_cast h
theorem rational_fraction_den_gt_one (u : ℤ) (B : ℕ) (hB : 0 < B)
    (hnot : ¬(B : ℤ) ∣ u) : 1 < ((u : ℚ) / B).den := by
  have hden : ((u : ℚ) / B).den ≠ 1 := by
    intro h
    have heq := Rat.den_div_intCast_eq_one_iff u (B : ℤ) (by exact_mod_cast Nat.ne_of_gt hB)
    rw [Int.cast_natCast] at heq
    exact hnot (heq.mp h)
  have hpos := ((u : ℚ) / B).den_pos
  omega
theorem rational_center_energy_gt (k X B : ℕ) (hB : 0 < B) (E : ℝ)
    (hcenter : ∀ q v : ℕ, 1 < q → v.Coprime q → q ∣ B → E < centerEnergy k v q X)
    (u : ℤ) (hnot : ¬(B : ℤ) ∣ u) :
    E < sineEnergy (fun n => ((u : ℝ) / B) * (n : ℝ) ^ k) X := by
  let β : ℚ := (u : ℚ) / B
  have hq : 1 < β.den := rational_fraction_den_gt_one u B hB hnot
  have hd : β.den ∣ B := rational_fraction_den_dvd u B
  have h := hcenter β.den β.num.natAbs hq β.reduced hd
  rw [← rational_sineEnergy_eq_center β k X] at h
  simpa only [β, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using h
end E345Port
end
section
namespace E345Port
theorem low_energy_center_numerator_divisible (k X B : ℕ) (hB : 0 < B)
    (E H r α : ℝ)
    (hcenter : ∀ q v : ℕ, 1 < q → v.Coprime q → q ∣ B → E < centerEnergy k v q X)
    (henergy : sineEnergy (fun n => α * (n : ℝ) ^ k) X ≤ H)
    (u : ℤ) (hnear : |α - (u : ℝ) / B| ≤ r)
    (hbudget : 2 * H + 2 * Real.pi ^ 2 * (X : ℝ) * r ^ 2 * ((X : ℝ) ^ k) ^ 2 ≤ E) :
    (B : ℤ) ∣ u := by
  by_contra hnot
  have hhigh := rational_center_energy_gt k X B hB E hcenter u hnot
  have hlow := power_sineEnergy_perturbation ((u : ℝ) / B) α k X
  have hr : 0 ≤ r := (abs_nonneg _).trans hnear
  have hsq : ((u : ℝ) / B - α) ^ 2 ≤ r ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hnear 2
    simpa only [sq_abs, sub_sq_comm] using h
  have herror := mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ 2 * Real.pi ^ 2 * (X : ℝ) * ((X : ℝ) ^ k) ^ 2 by positivity)
  nlinarith
theorem integer_near_of_numerator_divisible (B : ℕ) (hB : 0 < B) (u : ℤ)
    (hdiv : (B : ℤ) ∣ u) (α r : ℝ) (hnear : |α - (u : ℝ) / B| ≤ r) :
    ∃ z : ℤ, |α - (z : ℝ)| ≤ r := by
  obtain ⟨z, hz⟩ := hdiv
  refine ⟨z, ?_⟩
  have hBR : (B : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hB
  have hquot : (u : ℝ) / B = (z : ℝ) := by
    rw [hz, Int.cast_mul, Int.cast_natCast]
    field_simp
  simpa only [hquot] using hnear
theorem low_energy_near_factorial_center_is_near_integer (k X B : ℕ) (hB : 0 < B)
    (hBdiv : B ∣ k.factorial * (k + 1).factorial) (E H r α : ℝ)
    (hcenter : ∀ q v : ℕ, 1 < q → v.Coprime q → q ∣ k.factorial * (k + 1).factorial →
      E < centerEnergy k v q X)
    (henergy : sineEnergy (fun n => α * (n : ℝ) ^ k) X ≤ H)
    (u : ℤ) (hnear : |α - (u : ℝ) / B| ≤ r)
    (hbudget : 2 * H + 2 * Real.pi ^ 2 * (X : ℝ) * r ^ 2 * ((X : ℝ) ^ k) ^ 2 ≤ E) :
    ∃ z : ℤ, |α - (z : ℝ)| ≤ r := by
  have hdiv := low_energy_center_numerator_divisible k X B hB E H r α
    (fun q v hq hv hd => hcenter q v hq hv (hd.trans hBdiv)) henergy u hnear hbudget
  exact integer_near_of_numerator_divisible B hB u hdiv α r hnear
theorem flat_inverse_integer_center (N : ℕ) (w : ℕ → ℕ) (k V W X : ℕ)
    (hw : AntitoneOn w (Set.Iio N)) (hmass : weightMass N w = k + 1)
    (α H E : ℝ) (henergy : sineEnergy (fun n => α * (n : ℝ) ^ k) V ≤ H)
    (hXV : X ≤ V) (hW : 0 < W)
    (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
    (hsize : ((W : ℝ) + 1) * (coefficientL1 (flatPolynomial N w) ^ 2 * H / 4 + 1) +
      (flatPolynomial N w).natDegree ≤ V)
    (hcenter : ∀ q v : ℕ, 1 < q → v.Coprime q → q ∣ k.factorial * (k + 1).factorial →
      E < centerEnergy k v q X)
    (hbudget : 2 * H + 2 * Real.pi ^ 2 * (X : ℝ) * (flatInverseRadius k W H) ^ 2 *
      ((X : ℝ) ^ k) ^ 2 ≤ E) :
    ∃ z : ℤ, |α - (z : ℝ)| ≤ flatInverseRadius k W H := by
  obtain ⟨hB, hBdiv, u, hnear⟩ := flat_inverse_of_energy_le N w k V W hw hmass α H
    henergy hW hlarge hsize
  have htrim := (sineEnergy_mono (fun n => α * (n : ℝ) ^ k) hXV).trans henergy
  exact low_energy_near_factorial_center_is_near_integer k X (k.factorial * normalizedMoment N w)
    hB hBdiv E H (flatInverseRadius k W H) α hcenter htrim u hnear hbudget
end E345Port
end
section
namespace E345Port
theorem lowEnergyGrid_subset_integerArcs (N : ℕ) (w : ℕ → ℕ)
    (q k V W X : ℕ) (hq : 0 < q)
    (hw : AntitoneOn w (Set.Iio N)) (hmass : weightMass N w = k + 1)
    (H E : ℝ) (hXV : X ≤ V) (hW : 0 < W)
    (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
    (hsize : ((W : ℝ) + 1) * (coefficientL1 (flatPolynomial N w) ^ 2 * H / 4 + 1) +
      (flatPolynomial N w).natDegree ≤ V)
    (hcenter : ∀ b u : ℕ, 1 < b → u.Coprime b → b ∣ k.factorial * (k + 1).factorial →
      E < centerEnergy k u b X)
    (hbudget : 2 * H + 2 * Real.pi ^ 2 * (X : ℝ) * (flatInverseRadius k W H) ^ 2 *
      ((X : ℝ) ^ k) ^ 2 ≤ E)
    (hr : flatInverseRadius k W H ≤ 1) :
    lowEnergyGrid q k V H ⊆ commonRationalArcs q 1 (flatInverseRadius k W H) := by
  intro h hh
  obtain ⟨hhq, hhE⟩ := (mem_lowEnergyGrid q k V h H).mp hh
  obtain ⟨z, hz⟩ := flat_inverse_integer_center N w k V W X hw hmass ((h : ℝ) / q)
    H E hhE hXV hW hlarge hsize hcenter hbudget
  exact mem_commonRationalArcs_of_near q 1 h hq (by decide) hhq _ hr z (by simpa using hz)
end E345Port
end
section
namespace E345Port
theorem powerCollisionSum_le_exceptional_count (R : Finset ℕ) (hR : R.Nonempty)
    (q k t V L : ℕ) (D H Hlow : ℝ)
    (hmissing : (((Finset.range V) \ R).card : ℝ) ≤ D)
    (hcount : (nonzeroFrequencies q ∩ lowEnergyGrid q k V H).card ≤ L)
    (hlow : ∀ h ∈ nonzeroFrequencies q, h ∈ lowEnergyGrid q k V H →
      Hlow ≤ finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k)) :
    powerCollisionSum R k q t ≤
      (q : ℝ) * Real.exp (-(t : ℝ) * (H - D) / R.card) +
      (L : ℝ) * Real.exp (-(t : ℝ) * Hlow / R.card) := by
  classical
  let S := nonzeroFrequencies q
  let A := S ∩ lowEnergyGrid q k V H
  let f := fun h n : ℕ => (h : ℝ) / q * (n : ℝ) ^ k
  have hhigh : ∀ h ∈ S \ A, H - D ≤ finiteSineEnergy R (f h) := by
    intro h hh
    obtain ⟨hhS, hhA⟩ := Finset.mem_sdiff.mp hh
    have hhq : h < q := ((mem_nonzeroFrequencies q h).mp hhS).2
    have hnlow : h ∉ lowEnergyGrid q k V H := by
      intro hl
      exact hhA (Finset.mem_inter.mpr ⟨hhS, hl⟩)
    have hprefix : H ≤ sineEnergy (f h) V := by
      by_contra hnot
      have hle : sineEnergy (f h) V ≤ H := le_of_lt (lt_of_not_ge hnot)
      exact hnlow ((mem_lowEnergyGrid q k V h H).mpr ⟨hhq, hle⟩)
    exact populationEnergy_ge_prefix_sub_missing R (f h) V D H hmissing hprefix
  have hlowA : ∀ h ∈ A, Hlow ≤ finiteSineEnergy R (f h) := by
    intro h hh
    obtain ⟨hhS, hhL⟩ := Finset.mem_inter.mp hh
    exact hlow h hhS hhL
  have hs := sum_cosineMean_pow_split R S A hR Finset.inter_subset_left f t (H - D)
    Hlow hhigh hlowA
  have hScard : (S.card : ℝ) ≤ q := by exact_mod_cast card_nonzeroFrequencies_le q
  have hAcard : (A.card : ℝ) ≤ L := by
    exact_mod_cast hcount
  have hbounds := add_le_add
    (mul_le_mul_of_nonneg_right hScard (Real.exp_nonneg (-(t : ℝ) * (H - D) / R.card)))
    (mul_le_mul_of_nonneg_right hAcard (Real.exp_nonneg (-(t : ℝ) * Hlow / R.card)))
  exact hs.trans hbounds
end E345Port
end
section
namespace E345Port
theorem unreservedPopulation_subset_prefix (N k : ℕ) :
    unreservedPopulation N k ⊆ Finset.range (unreservedEndpoint N k + 1) := by
  intro n hn
  apply Finset.mem_range.mpr
  have h := ((mem_unreservedPopulation N k n).mp hn).1
  omega
theorem population_energy_le_prefix (R : Finset ℕ) (V : ℕ) (hR : R ⊆ Finset.range V)
    (f : ℕ → ℝ) : finiteSineEnergy R f ≤ sineEnergy f V :=
  finiteSineEnergy_mono R (Finset.range V) hR f
theorem nonzero_lowEnergyGrid_empty (R : Finset ℕ) (q k V : ℕ) (hq : 0 < q)
    (H ρ : ℝ) (hR : R ⊆ Finset.range V)
    (hinclusion : lowEnergyGrid q k V H ⊆ commonRationalArcs q 1 ρ)
    (hsmall : ∀ h ∈ smallNumeratorFrequencies q ⌊(q : ℝ) * ρ⌋₊,
      H < finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k)) :
    nonzeroFrequencies q ∩ lowEnergyGrid q k V H = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro h hh
  obtain ⟨hhS, hhE⟩ := Finset.mem_inter.mp hh
  have hhsmall := nonzero_integerArcs_subset_smallNumerators q hq ρ
    (Finset.mem_inter.mpr ⟨hhS, hinclusion hhE⟩)
  have hlow := ((mem_lowEnergyGrid q k V h H).mp hhE).2
  have hle := (population_energy_le_prefix R V hR
    (fun n => (h : ℝ) / q * (n : ℝ) ^ k)).trans hlow
  exact (hsmall h hhsmall).not_ge hle
theorem flatInverseRadius_nonneg (k W : ℕ) (H : ℝ) : 0 ≤ flatInverseRadius k W H := by
  unfold flatInverseRadius
  positivity
theorem unreserved_lowEnergyGrid_empty (N c k F W X : ℕ) (w : ℕ → ℕ)
    (hc : 0 < c) (hcN : c ≤ N) (hk : 20 ≤ k)
    (hw : AntitoneOn w (Set.Iio F)) (hmass : weightMass F w = k + 1)
    (H E s : ℝ) (hXV : X ≤ unreservedEndpoint N k + 1) (hW : 0 < W)
    (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
    (hsize : ((W : ℝ) + 1) * (coefficientL1 (flatPolynomial F w) ^ 2 * H / 4 + 1) +
      (flatPolynomial F w).natDegree ≤ unreservedEndpoint N k + 1)
    (hcenter : ∀ b u : ℕ, 1 < b → u.Coprime b → b ∣ k.factorial * (k + 1).factorial →
      E < centerEnergy k u b X)
    (hbudget : 2 * H + 2 * Real.pi ^ 2 * (X : ℝ) * (flatInverseRadius k W H) ^ 2 *
      ((X : ℝ) ^ k) ^ 2 ≤ E)
    (hρ : flatInverseRadius k W H ≤ 1)
    (hs : 1000 * (k : ℝ) ≤ s) (hρs : flatInverseRadius k W H * s ^ k ≤ 1)
    (hlog : 1 ≤ Real.log (s / (1000 * (k : ℝ))))
    (hA : (258 : ℝ) ≤ s) (hNk : 32 * (k : ℝ) ≤ N) (hNA : (4128 : ℝ) ≤ N)
    (hroot : Real.log ((N : ℝ) + 1) ≤ (k : ℝ) * Real.log (3 / 2))
    (hfloor : H < windowEnergyFloor N k s) :
    nonzeroFrequencies (c ^ k) ∩
      lowEnergyGrid (c ^ k) k (unreservedEndpoint N k + 1) H = ∅ := by
  apply nonzero_lowEnergyGrid_empty (unreservedPopulation N k) (c ^ k) k
    (unreservedEndpoint N k + 1) (pow_pos hc _) H (flatInverseRadius k W H)
    (unreservedPopulation_subset_prefix N k)
  · exact lowEnergyGrid_subset_integerArcs F w (c ^ k) k (unreservedEndpoint N k + 1)
      W X (pow_pos hc _) hw hmass H E hXV hW hlarge
      (by simpa only [Nat.cast_add, Nat.cast_one] using hsize) hcenter hbudget hρ
  · intro h hh
    exact hfloor.trans_le (unreserved_small_numerator_energy_lower N c k hc hcN hk s
      (flatInverseRadius k W H) hs (flatInverseRadius_nonneg k W H) hρs hlog hA hNk hNA hroot h hh)
theorem powerCollisionSum_le_of_empty_exceptional (R : Finset ℕ) (hR : R.Nonempty)
    (q k t V : ℕ) (H D : ℝ)
    (hmissing : (((Finset.range V) \ R).card : ℝ) ≤ D)
    (hempty : nonzeroFrequencies q ∩ lowEnergyGrid q k V H = ∅) :
    powerCollisionSum R k q t ≤ (q : ℝ) * Real.exp (-(t : ℝ) * (H - D) / R.card) := by
  have hc : (nonzeroFrequencies q ∩ lowEnergyGrid q k V H).card ≤ 0 := by simp only [hempty, Finset.card_empty, le_refl]
  have hs : ∀ h ∈ nonzeroFrequencies q, h ∈ lowEnergyGrid q k V H →
      (0 : ℝ) ≤ finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k) :=
    fun h _ _ => finiteSineEnergy_nonneg R _
  have h := powerCollisionSum_le_exceptional_count R hR q k t V 0 D H 0 hmissing hc hs
  simpa only [Nat.cast_zero, zero_mul, add_zero] using h
theorem unreserved_collisionSum_le (N q k t : ℕ) (hk : 20 ≤ k)
    (hNk : 32 * (k : ℝ) ≤ N) (H : ℝ)
    (hempty : nonzeroFrequencies q ∩ lowEnergyGrid q k (unreservedEndpoint N k + 1) H = ∅) :
    powerCollisionSum (unreservedPopulation N k) k q t ≤
      (q : ℝ) * Real.exp (-(t : ℝ) * (H - 257) / (unreservedPopulation N k).card) := by
  have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hk
  have hU := unreservedEndpoint_ge_three_quarters N k (by omega)
  have hU1 : 1 ≤ unreservedEndpoint N k := by
    have h : (1 : ℝ) ≤ unreservedEndpoint N k := by linarith
    exact_mod_cast h
  apply powerCollisionSum_le_of_empty_exceptional (unreservedPopulation N k)
    (unreservedPopulation_nonempty N k hU1) q k t (unreservedEndpoint N k + 1) H 257
  · exact_mod_cast unreservedPopulation_missing_le N k (unreservedEndpoint N k + 1) le_rfl
  · exact hempty
end E345Port
end
section
namespace E345Port
theorem flatInverseRadius_le_power (k W : ℕ) (hW : 0 < W) (H : ℝ)
    (hbudget : 16 * ((k + 1 : ℕ) : ℝ) * H ≤ Real.pi * W) :
    flatInverseRadius k W H ≤ ((4 : ℝ) / W) ^ k := by
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hs : Real.sqrt (16 * ((k + 1 : ℕ) : ℝ) * H / (Real.pi * W)) ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    exact (div_le_one (by positivity)).mpr hbudget
  have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ (4 : ℝ) ^ k / (W : ℝ) ^ k by positivity)
  simpa only [flatInverseRadius, mul_one, div_pow] using hm
theorem flatInverseRadius_eighth_scale (k W : ℕ) (hW : 0 < W) (H : ℝ)
    (hbudget : 16 * ((k + 1 : ℕ) : ℝ) * H ≤ Real.pi * W) :
    flatInverseRadius k W H * ((W : ℝ) / 8) ^ k ≤ 1 := by
  have hWR : (W : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hW
  calc
    _ ≤ ((4 : ℝ) / W) ^ k * ((W : ℝ) / 8) ^ k :=
      mul_le_mul_of_nonneg_right (flatInverseRadius_le_power k W hW H hbudget) (by positivity)
    _ = (1 / 2 : ℝ) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp
      norm_num
    _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem flatInverseRadius_le_one (k W : ℕ) (hW : 4 ≤ W) (H : ℝ)
    (hbudget : 16 * ((k + 1 : ℕ) : ℝ) * H ≤ Real.pi * W) :
    flatInverseRadius k W H ≤ 1 := by
  have hW0 : 0 < W := by omega
  have hWR : (4 : ℝ) ≤ W := by exact_mod_cast hW
  have hbase : (4 : ℝ) / W ≤ 1 := (div_le_one (by positivity)).mpr hWR
  exact (flatInverseRadius_le_power k W hW0 H hbudget).trans
    (pow_le_one₀ (by positivity) hbase)
end E345Port
end
section
namespace E345Port
theorem log_sixteen_ge_two : (2 : ℝ) ≤ Real.log 16 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  have he : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
    norm_num
  linarith
theorem coarseWindowScale_conditions (k W : ℕ) (hk : 20 ≤ k) (H : ℝ) (hH : 0 ≤ H)
    (hW : 128000 * (k : ℝ) * (H + 1) ≤ W) :
    1000 * (k : ℝ) ≤ (W : ℝ) / 8 ∧ (258 : ℝ) ≤ (W : ℝ) / 8 ∧
      2 ≤ Real.log (((W : ℝ) / 8) / (1000 * (k : ℝ))) := by
  have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hbase : 128000 * (k : ℝ) ≤ W := by nlinarith [mul_nonneg hk0.le hH]
  have hratio : (16 : ℝ) ≤ ((W : ℝ) / 8) / (1000 * (k : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  refine ⟨by linarith, by linarith, ?_⟩
  exact log_sixteen_ge_two.trans (Real.log_le_log (by norm_num) hratio)
theorem coarseWindowFloor_gt (N k W : ℕ) (hk : 20 ≤ k) (H : ℝ) (hH : 0 ≤ H)
    (hWN : W ≤ N) (hW : 128000 * (k : ℝ) * (H + 1) ≤ W) :
    H < windowEnergyFloor N k ((W : ℝ) / 8) := by
  have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hWN' : (W : ℝ) ≤ N := by exact_mod_cast hWN
  have hkH : 0 ≤ (k : ℝ) * H := mul_nonneg hk0.le hH
  have hn : H < (N : ℝ) / (512 * (k : ℝ)) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith
  have hw : H < ((W : ℝ) / 8) / (256 * (k : ℝ)) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith
  have hlog := (coarseWindowScale_conditions k W hk H hH hW).2.2
  have hs0 : 0 ≤ ((W : ℝ) / 8) / (256 * (k : ℝ)) := by positivity
  have hm := mul_le_mul_of_nonneg_left (show 1 ≤
      Real.log (((W : ℝ) / 8) / (1000 * (k : ℝ))) - 1 by linarith) hs0
  have hs : H < ((W : ℝ) / 8) / (256 * (k : ℝ)) *
      (Real.log (((W : ℝ) / 8) / (1000 * (k : ℝ))) - 1) := by
    exact hw.trans_le (by simpa only [mul_one] using hm)
  exact lt_min hn hs
theorem coarseWindowRadius_budget (k W : ℕ) (hk : 20 ≤ k) (H : ℝ) (hH : 0 ≤ H)
    (hW : 128000 * (k : ℝ) * (H + 1) ≤ W) :
    16 * ((k + 1 : ℕ) : ℝ) * H ≤ Real.pi * W := by
  have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hπW := mul_le_mul_of_nonneg_right Real.two_le_pi (Nat.cast_nonneg (α := ℝ) W)
  have hkH := mul_nonneg hk0 hH
  push_cast
  nlinarith
end E345Port
end
section
namespace E345Port
theorem nat_mul_exp_le_exp (n : ℕ) (x y : ℝ) (h : Real.log (n : ℝ) + x ≤ y) :
    (n : ℝ) * Real.exp x ≤ Real.exp y := by
  by_cases hn : n = 0
  · simp only [hn, Nat.cast_zero, zero_mul]
    exact Real.exp_nonneg y
  · have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    calc
      _ = Real.exp (Real.log (n : ℝ) + x) := by rw [Real.exp_add, Real.exp_log hnR]
      _ ≤ _ := Real.exp_le_exp.mpr h
end E345Port
end
section
namespace E345Port
theorem coarse_unreserved_frequency_bound (N c k F W X : ℕ) (w : ℕ → ℕ)
    (hc : 0 < c) (hcN : c ≤ N) (hk : 20 ≤ k)
    (hw : AntitoneOn w (Set.Iio F)) (hmass : weightMass F w = k + 1)
    (H E : ℝ) (hH : 0 ≤ H) (hWN : W ≤ N)
    (hW : 128000 * (k : ℝ) * (H + 1) ≤ W)
    (hXV : X ≤ unreservedEndpoint N k + 1)
    (hlarge : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * W)
    (hsize : ((W : ℝ) + 1) * (coefficientL1 (flatPolynomial F w) ^ 2 * H / 4 + 1) +
      (flatPolynomial F w).natDegree ≤ unreservedEndpoint N k + 1)
    (hcenter : ∀ b u : ℕ, 1 < b → u.Coprime b → b ∣ k.factorial * (k + 1).factorial →
      E < centerEnergy k u b X)
    (hbudget : 2 * H + 2 * Real.pi ^ 2 * (X : ℝ) * (flatInverseRadius k W H) ^ 2 *
      ((X : ℝ) ^ k) ^ 2 ≤ E)
    (hroot : Real.log ((N : ℝ) + 1) ≤ (k : ℝ) * Real.log (3 / 2)) :
    (nonzeroFrequencies (c ^ k) ∩ lowEnergyGrid (c ^ k) k (unreservedEndpoint N k + 1) H = ∅) ∧
    ∀ t : ℕ, powerCollisionSum (unreservedPopulation N k) k (c ^ k) t ≤
      ((c ^ k : ℕ) : ℝ) *
        Real.exp (-(t : ℝ) * (H - 257) / (unreservedPopulation N k).card) := by
  have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hbase : 128000 * (k : ℝ) ≤ W := by nlinarith [mul_nonneg hk0 hH]
  have hW4 : 4 ≤ W := by
    have h : (4 : ℝ) ≤ W := by linarith
    exact_mod_cast h
  have hW0 : 0 < W := by omega
  have hWN' : (W : ℝ) ≤ N := by exact_mod_cast hWN
  have hNk : 32 * (k : ℝ) ≤ N := by linarith
  have hNA : (4128 : ℝ) ≤ N := by linarith
  have hscale := coarseWindowScale_conditions k W hk H hH hW
  have hradius := coarseWindowRadius_budget k W hk H hH hW
  have hempty := unreserved_lowEnergyGrid_empty N c k F W X w hc hcN hk hw hmass H E
    ((W : ℝ) / 8) hXV hW0 hlarge hsize hcenter hbudget
    (flatInverseRadius_le_one k W hW4 H hradius) hscale.1
    (flatInverseRadius_eighth_scale k W hW0 H hradius) (by linarith [hscale.2.2])
    hscale.2.1 hNk hNA hroot (coarseWindowFloor_gt N k W hk H hH hWN hW)
  exact ⟨hempty, fun t => unreserved_collisionSum_le N (c ^ k) k t hk hNk H hempty⟩
end E345Port
end
section
namespace E345Port
noncomputable def fourierN (k : ℕ) : ℕ := ⌈Real.exp (logScale k ^ 8)⌉₊
noncomputable def fourierW (k : ℕ) : ℕ := ⌈Real.exp (logScale k ^ 8 / 2)⌉₊
noncomputable def fourierH (k : ℕ) : ℝ := 65536 * (k : ℝ) * logScale k ^ 8 + 514
theorem fourierN_pos (k : ℕ) : 0 < fourierN k := by
  have h : (0 : ℝ) < fourierN k := (Real.exp_pos _).trans_le (Nat.le_ceil _)
  exact_mod_cast h
theorem fourierW_pos (k : ℕ) : 0 < fourierW k := by
  have h : (0 : ℝ) < fourierW k := (Real.exp_pos _).trans_le (Nat.le_ceil _)
  exact_mod_cast h
theorem fourierW_le_N (k : ℕ) : fourierW k ≤ fourierN k := by
  apply Nat.ceil_mono
  apply Real.exp_le_exp.mpr
  have h : 0 ≤ logScale k ^ 8 := by positivity
  linarith
theorem fourierH_nonneg (k : ℕ) : 0 ≤ fourierH k := by unfold fourierH; positivity
theorem fourierH_add_one_le (k : ℕ) (hk : 0 < k) :
    fourierH k + 1 ≤ 66051 * (k : ℝ) * logScale k ^ 8 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK8 : 1 ≤ logScale k ^ 8 := one_le_pow₀ (logScale_ge_one k hk)
  have hp : 1 ≤ (k : ℝ) * logScale k ^ 8 := by nlinarith
  unfold fourierH
  nlinarith
theorem fourierN_bounds (k : ℕ) :
    Real.exp (logScale k ^ 8) ≤ (fourierN k : ℝ) ∧
      (fourierN k : ℝ) ≤ 2 * Real.exp (logScale k ^ 8) := by
  have hA : 0 ≤ logScale k ^ 8 := by positivity
  have he : 1 ≤ Real.exp (logScale k ^ 8) := (Real.one_le_exp_iff).mpr hA
  have hc := Nat.ceil_lt_add_one (Real.exp_pos (logScale k ^ 8)).le
  exact ⟨Nat.le_ceil _, by dsimp only [fourierN]; linarith⟩
theorem fourierW_bounds (k : ℕ) :
    Real.exp (logScale k ^ 8 / 2) ≤ (fourierW k : ℝ) ∧
      (fourierW k : ℝ) + 1 ≤ 3 * Real.exp (logScale k ^ 8 / 2) := by
  have hA : 0 ≤ logScale k ^ 8 / 2 := by positivity
  have he : 1 ≤ Real.exp (logScale k ^ 8 / 2) := (Real.one_le_exp_iff).mpr hA
  have hc := Nat.ceil_lt_add_one (Real.exp_pos (logScale k ^ 8 / 2)).le
  exact ⟨Nat.le_ceil _, by dsimp only [fourierW]; linarith⟩
theorem log_fourierN_add_one_le (k : ℕ) :
    Real.log ((fourierN k : ℝ) + 1) ≤ logScale k ^ 8 + 2 := by
  have hA : 0 ≤ logScale k ^ 8 := by positivity
  have he : 1 ≤ Real.exp (logScale k ^ 8) := (Real.one_le_exp_iff).mpr hA
  have hc := Nat.ceil_lt_add_one (Real.exp_pos (logScale k ^ 8)).le
  have hbound : (fourierN k : ℝ) + 1 ≤ 3 * Real.exp (logScale k ^ 8) := by
    dsimp only [fourierN]
    linarith
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < (fourierN k : ℝ) + 1) hbound
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hl
  have hlog3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  linarith
end E345Port
end
section
namespace E345Port
theorem flat_radius_perturbation_le_eight (k X W : ℕ) (hk : 0 < k) (hX : 0 < X)
    (hW : 0 < W) (H : ℝ)
    (hheight : 16 * ((k + 1 : ℕ) : ℝ) * H ≤ Real.pi * W)
    (hWX : 8 * (X : ℝ) ^ 2 ≤ W) :
    2 * Real.pi ^ 2 * (X : ℝ) * (flatInverseRadius k W H) ^ 2 *
      ((X : ℝ) ^ k) ^ 2 ≤ 8 := by
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hbase : (4 : ℝ) * X / W ≤ 1 / (2 * X) := by
    apply (div_le_div_iff₀ hWR (by positivity)).mpr
    nlinarith only [hWX]
  have hbase1 : (4 : ℝ) * X / W ≤ 1 :=
    hbase.trans ((div_le_one (by positivity)).mpr (by linarith))
  have hp : ((4 : ℝ) * X / W) ^ k ≤ 1 / (2 * X) :=
    (pow_le_of_le_one (by positivity) hbase1 (Nat.ne_of_gt hk)).trans hbase
  have hnear : flatInverseRadius k W H * (X : ℝ) ^ k ≤ 1 / (2 * X) := by
    calc
      _ ≤ ((4 : ℝ) / W) ^ k * (X : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (flatInverseRadius_le_power k W hW H hheight) (by positivity)
      _ = ((4 : ℝ) * X / W) ^ k := by rw [← mul_pow]; congr 1; ring
      _ ≤ _ := hp
  have hsquare := pow_le_pow_left₀
    (mul_nonneg (flatInverseRadius_nonneg k W H) (by positivity)) hnear 2
  have hm := mul_le_mul_of_nonneg_left hsquare
    (show 0 ≤ 2 * Real.pi ^ 2 * (X : ℝ) by positivity)
  have hcollapse : 2 * Real.pi ^ 2 * (X : ℝ) * (1 / (2 * X)) ^ 2 =
      Real.pi ^ 2 / (2 * X) := by field_simp
  have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hfinal : Real.pi ^ 2 / (2 * X) ≤ 8 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  rw [hcollapse] at hm
  nlinarith only [hm, hfinal]
theorem perturbation_budget_of_separation (k X W : ℕ) (hk : 0 < k) (hX : 0 < X)
    (hW : 0 < W) (H E : ℝ)
    (hheight : 16 * ((k + 1 : ℕ) : ℝ) * H ≤ Real.pi * W)
    (hWX : 8 * (X : ℝ) ^ 2 ≤ W) (hmargin : 2 * H + 8 ≤ E) :
    2 * H + 2 * Real.pi ^ 2 * (X : ℝ) * (flatInverseRadius k W H) ^ 2 *
      ((X : ℝ) ^ k) ^ 2 ≤ E := by
  have h := flat_radius_perturbation_le_eight k X W hk hX hW H hheight hWX
  linarith
end E345Port
end
section
namespace E345Port
open Filter
theorem eventually_fourier_energy_margin :
    ∀ᶠ k : ℕ in atTop, 2 * fourierH k + 8 ≤ (k : ℝ) ^ 2 := by
  filter_upwards [eventually_logScale_pow_small 8 262144 1 (by norm_num),
    eventually_ge_atTop 2048] with k hK hk
  have hkR : (2048 : ℝ) ≤ k := by exact_mod_cast hk
  have hprod := mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg (α := ℝ) k)
  have hsq : (2048 : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by gcongr
  unfold fourierH
  nlinarith
theorem eventually_fourier_root_budget :
    ∀ᶠ k : ℕ in atTop,
      Real.log ((fourierN k : ℝ) + 1) ≤ (k : ℝ) * Real.log (3 / 2) := by
  have hL : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  filter_upwards [eventually_logScale_pow_small 8 2 (Real.log (3 / 2)) hL,
    eventually_logScale_pow_small 0 4 (Real.log (3 / 2)) hL] with k hK hconst
  have hb := log_fourierN_add_one_le k
  simp only [pow_zero, mul_one] at hconst
  nlinarith
theorem exp_quarter_le_exp_half (k : ℕ) :
    Real.exp (logScale k ^ 8 / 4) ≤ Real.exp (logScale k ^ 8 / 2) := by
  apply Real.exp_le_exp.mpr
  have h : 0 ≤ logScale k ^ 8 := by positivity
  linarith
theorem eventually_fourier_coarse_window :
    ∀ᶠ k : ℕ in atTop, 128000 * (k : ℝ) * (fourierH k + 1) ≤ fourierW k := by
  filter_upwards [eventually_monomial_exp_dominated 2 8 0 (128000 * 66051) (by norm_num),
    eventually_ge_atTop 1] with k hm hk
  simp only [zero_mul, Real.exp_zero, mul_one] at hm
  have hh := mul_le_mul_of_nonneg_left (fourierH_add_one_le k (by omega))
    (show 0 ≤ 128000 * (k : ℝ) by positivity)
  calc
    _ ≤ 128000 * (k : ℝ) * (66051 * (k : ℝ) * logScale k ^ 8) := hh
    _ = (128000 * 66051) * (k : ℝ) ^ 2 * logScale k ^ 8 := by ring
    _ ≤ Real.exp (logScale k ^ 8 / 4) := hm
    _ ≤ Real.exp (logScale k ^ 8 / 2) := exp_quarter_le_exp_half k
    _ ≤ _ := (fourierW_bounds k).1
theorem eventually_fourier_chebyshev_length :
    ∀ᶠ k : ℕ in atTop,
      256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * fourierW k := by
  filter_upwards [eventually_monomial_exp_dominated 4 0 0 4096 (by norm_num),
    eventually_ge_atTop 1] with k hm hk
  simp only [zero_mul, pow_zero, Real.exp_zero, mul_one] at hm
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (((k + 1 : ℕ) : ℝ)) ^ 4 ≤ (2 * (k : ℝ)) ^ 4 := by
    gcongr
    push_cast
    linarith
  have hp' : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ 4096 * (k : ℝ) ^ 4 := by nlinarith only [hp]
  have hW := (exp_quarter_le_exp_half k).trans (fourierW_bounds k).1
  have hpi : (fourierW k : ℝ) ≤ Real.pi * fourierW k := by
    have h := mul_le_mul_of_nonneg_right Real.two_le_pi (Nat.cast_nonneg (α := ℝ) (fourierW k))
    nlinarith [Nat.cast_nonneg (α := ℝ) (fourierW k)]
  exact hp'.trans (hm.trans (hW.trans hpi))
theorem eventually_fourier_center_separation (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop,
      8 * (quasipolynomialCenterPrefix k C : ℝ) ^ 2 ≤ fourierW k := by
  let A := centerPrefixPowerConstant C + 1
  filter_upwards [eventually_monomial_exp_dominated 0 0 (2 * A) 8 (by norm_num),
    eventually_ge_atTop 1] with k hm hk
  simp only [pow_zero, mul_one] at hm
  have hXpos : (0 : ℝ) < quasipolynomialCenterPrefix k C := by
    exact_mod_cast quasipolynomialCenterPrefix_pos k C
  have hX : (quasipolynomialCenterPrefix k C : ℝ) ≤ Real.exp (A * logScale k ^ 6) :=
    (Real.log_le_iff_le_exp hXpos).mp (log_quasipolynomialCenterPrefix_le k (by omega) C hC)
  have hs := pow_le_pow_left₀ hXpos.le hX 2
  have heq : Real.exp (A * logScale k ^ 6) ^ 2 = Real.exp ((2 * A) * logScale k ^ 6) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [heq] at hs
  exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 8)).trans
    (hm.trans ((exp_quarter_le_exp_half k).trans (fourierW_bounds k).1))
end E345Port
end
section
namespace E345Port
open Filter
theorem eventually_inverse_factor_bound (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop,
      Real.exp (C * logScale k ^ 6) ^ 2 * fourierH k / 4 + 1 ≤
        Real.exp (logScale k ^ 8 / 4) := by
  filter_upwards [eventually_monomial_exp_dominated 1 8 (2 * C) 66051 (by norm_num),
    eventually_ge_atTop 1] with k hm hk
  simp only [pow_one] at hm
  let B := Real.exp (C * logScale k ^ 6)
  have hB : 1 ≤ B := by
    apply Real.one_le_exp_iff.mpr
    exact mul_nonneg hC (pow_nonneg (by linarith [logScale_ge_one k (by omega)]) 6)
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have hBH : 0 ≤ B ^ 2 * fourierH k := mul_nonneg (sq_nonneg B) (fourierH_nonneg k)
  have hM : B ^ 2 * fourierH k / 4 + 1 ≤ B ^ 2 * (fourierH k + 1) := by nlinarith
  have heq : B ^ 2 = Real.exp ((2 * C) * logScale k ^ 6) := by
    dsimp only [B]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ B ^ 2 * (fourierH k + 1) := hM
    _ ≤ B ^ 2 * (66051 * (k : ℝ) * logScale k ^ 8) :=
      mul_le_mul_of_nonneg_left (fourierH_add_one_le k (by omega)) (sq_nonneg B)
    _ = 66051 * (k : ℝ) * logScale k ^ 8 * Real.exp ((2 * C) * logScale k ^ 6) := by rw [heq]; ring
    _ ≤ _ := hm
theorem eventually_fourier_degree_bound :
    ∀ᶠ k : ℕ in atTop, (((k + 1 : ℕ) : ℝ)) ^ 2 ≤ Real.exp (logScale k ^ 8 / 4) := by
  filter_upwards [eventually_monomial_exp_dominated 2 0 0 4 (by norm_num),
    eventually_ge_atTop 1] with k hm hk
  simp only [pow_zero, zero_mul, Real.exp_zero, mul_one] at hm
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h : (((k + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
    have hle : ((k + 1 : ℕ) : ℝ) ≤ 2 * k := by push_cast; linarith
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ)) hle 2
    nlinarith only [hp]
  exact h.trans hm
theorem eventually_exp_quarter_ge_eight :
    ∀ᶠ k : ℕ in atTop, 8 ≤ Real.exp (logScale k ^ 8 / 4) := by
  have h := eventually_monomial_exp_dominated 0 0 0 8 (by norm_num)
  simpa only [pow_zero, zero_mul, Real.exp_zero, mul_one] using h
theorem eventually_fourier_inverse_size (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop, ∀ w : ℕ → ℕ,
      weightMass (k + 1) w = k + 1 →
      coefficientL1 (flatPolynomial (k + 1) w) ≤ Real.exp (C * logScale k ^ 6) →
      ((fourierW k : ℝ) + 1) *
        (coefficientL1 (flatPolynomial (k + 1) w) ^ 2 * fourierH k / 4 + 1) +
        (flatPolynomial (k + 1) w).natDegree ≤ unreservedEndpoint (fourierN k) k + 1 := by
  filter_upwards [eventually_inverse_factor_bound C hC, eventually_fourier_degree_bound,
    eventually_exp_quarter_ge_eight, eventually_ge_atTop 4] with k hfactor hdegree hQ8 hk
  intro w hmass hnorm
  let A := logScale k ^ 8
  let Q := Real.exp (A / 4)
  let R := Real.exp (A / 2)
  let M := coefficientL1 (flatPolynomial (k + 1) w) ^ 2 * fourierH k / 4 + 1
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hQ0 : 0 ≤ Q := (Real.exp_pos _).le
  have hR1 : 1 ≤ R := Real.one_le_exp_iff.mpr (by positivity)
  have hH0 := fourierH_nonneg k
  have hM0 : 0 ≤ M := by dsimp only [M]; positivity
  have hnorm2 := pow_le_pow_left₀ (coefficientL1_nonneg _) hnorm 2
  have hM : M ≤ Q := by
    have h := mul_le_mul_of_nonneg_right hnorm2 (fourierH_nonneg k)
    dsimp only [M, Q, A]
    linarith
  have hdNat : (flatPolynomial (k + 1) w).natDegree ≤ (k + 1) ^ 2 := by
    simpa only [hmass, pow_two] using flatPolynomial_natDegree_le (k + 1) w
  have hdCast : ((flatPolynomial (k + 1) w).natDegree : ℝ) ≤ (((k + 1 : ℕ) : ℝ)) ^ 2 := by
    exact_mod_cast hdNat
  have hd : ((flatPolynomial (k + 1) w).natDegree : ℝ) ≤ Q := hdCast.trans hdegree
  have hW : (fourierW k : ℝ) + 1 ≤ 3 * R := (fourierW_bounds k).2
  have hstart : ((fourierW k : ℝ) + 1) * M +
      (flatPolynomial (k + 1) w).natDegree ≤ 3 * R * Q + Q := by gcongr
  have hsum : 3 * R * Q + Q ≤ 4 * R * Q := by nlinarith only [hR1, hQ0]
  have heq : R * Q * Q = Real.exp A := by
    dsimp only [R, Q]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hscale := mul_le_mul_of_nonneg_left hQ8 (show 0 ≤ R * Q by positivity)
  change R * Q * 8 ≤ R * Q * Q at hscale
  rw [heq] at hscale
  have hhalf : 4 * R * Q ≤ (fourierN k : ℝ) / 2 := by
    have hn := (fourierN_bounds k).1
    change Real.exp A ≤ (fourierN k : ℝ) at hn
    nlinarith only [hscale, hn]
  have hU := unreservedEndpoint_ge_three_quarters (fourierN k) k hk
  change ((fourierW k : ℝ) + 1) * M + (flatPolynomial (k + 1) w).natDegree ≤ _
  have hm := hstart.trans (hsum.trans hhalf)
  linarith
theorem eventually_fourier_center_prefix (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop,
      quasipolynomialCenterPrefix k C ≤ unreservedEndpoint (fourierN k) k + 1 := by
  filter_upwards [eventually_fourier_center_separation C hC, eventually_ge_atTop 4] with k hsep hk
  let X := quasipolynomialCenterPrefix k C
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast quasipolynomialCenterPrefix_pos k C
  have hXsq : (X : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
  have hWN : (fourierW k : ℝ) ≤ fourierN k := by exact_mod_cast fourierW_le_N k
  have hU := unreservedEndpoint_ge_three_quarters (fourierN k) k hk
  have h : (X : ℝ) ≤ ((unreservedEndpoint (fourierN k) k + 1 : ℕ) : ℝ) := by
    push_cast
    change 8 * (X : ℝ) ^ 2 ≤ _ at hsep
    nlinarith
  exact_mod_cast h
end E345Port
end
section
namespace E345Port
open Filter
structure FourierParameterConditions (C : ℝ) (k : ℕ) (w : ℕ → ℕ) : Prop where
  degree_large : 20 ≤ k
  coarse_window : 128000 * (k : ℝ) * (fourierH k + 1) ≤ fourierW k
  center_inside : quasipolynomialCenterPrefix k C ≤ unreservedEndpoint (fourierN k) k + 1
  sampling_length : 256 * ((k + 1 : ℕ) : ℝ) ^ 4 ≤ Real.pi * fourierW k
  inverse_size : ((fourierW k : ℝ) + 1) *
    (coefficientL1 (flatPolynomial (k + 1) w) ^ 2 * fourierH k / 4 + 1) +
    (flatPolynomial (k + 1) w).natDegree ≤ unreservedEndpoint (fourierN k) k + 1
  perturbation : 2 * fourierH k + 2 * Real.pi ^ 2 * (quasipolynomialCenterPrefix k C : ℝ) *
    (flatInverseRadius k (fourierW k) (fourierH k)) ^ 2 *
    ((quasipolynomialCenterPrefix k C : ℝ) ^ k) ^ 2 ≤ (k : ℝ) ^ 2
  root_budget : Real.log ((fourierN k : ℝ) + 1) ≤ (k : ℝ) * Real.log (3 / 2)
theorem eventually_fourier_parameter_conditions (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop, ∀ w : ℕ → ℕ,
      weightMass (k + 1) w = k + 1 →
      coefficientL1 (flatPolynomial (k + 1) w) ≤ Real.exp (C * logScale k ^ 6) →
      FourierParameterConditions C k w := by
  filter_upwards [eventually_ge_atTop 20, eventually_fourier_coarse_window,
    eventually_fourier_center_prefix C hC, eventually_fourier_chebyshev_length,
    eventually_fourier_inverse_size C hC, eventually_fourier_energy_margin,
    eventually_fourier_center_separation C hC, eventually_fourier_root_budget]
    with k hk hcoarse hinside hlength hsize henergy hsep hroot
  intro w hmass hnorm
  refine ⟨hk, hcoarse, hinside, hlength, hsize w hmass hnorm, ?_, hroot⟩
  apply perturbation_budget_of_separation k (quasipolynomialCenterPrefix k C)
    (fourierW k) (by omega) (quasipolynomialCenterPrefix_pos k C) (fourierW_pos k)
    (fourierH k) ((k : ℝ) ^ 2)
  · exact coarseWindowRadius_budget k (fourierW k) hk (fourierH k) (fourierH_nonneg k) hcoarse
  · exact hsep
  · exact henergy
end E345Port
end
section
namespace E345Port
theorem log_fourierN_le (k : ℕ) : Real.log (fourierN k : ℝ) ≤ logScale k ^ 8 + 2 := by
  have hNpos : (0 : ℝ) < fourierN k := by exact_mod_cast fourierN_pos k
  exact (Real.log_le_log hNpos (by linarith : (fourierN k : ℝ) ≤ (fourierN k : ℝ) + 1)).trans
    (log_fourierN_add_one_le k)
end E345Port
end
section
namespace E345Port
open Filter
theorem population_energy_gt_of_empty (R : Finset ℕ) (q k V : ℕ) (H D : ℝ)
    (hmissing : (((Finset.range V) \ R).card : ℝ) ≤ D)
    (hempty : nonzeroFrequencies q ∩ lowEnergyGrid q k V H = ∅)
    (h : ℕ) (hh : h ∈ nonzeroFrequencies q) :
    H - D < finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k) := by
  have hhq := ((mem_nonzeroFrequencies q h).mp hh).2
  have hprefix : H < sineEnergy (fun n => (h : ℝ) / q * (n : ℝ) ^ k) V := by
    by_contra hnot
    have hm : h ∈ nonzeroFrequencies q ∩ lowEnergyGrid q k V H :=
      Finset.mem_inter.mpr ⟨hh, (mem_lowEnergyGrid q k V h H).mpr ⟨hhq, le_of_not_gt hnot⟩⟩
    rw [hempty] at hm
    exact Finset.notMem_empty h hm
  have hp := prefixEnergy_le_population_add_missing R
    (fun n => (h : ℝ) / q * (n : ℝ) ^ k) V
  linarith
theorem uniform_energy_of_parameters (C : ℝ) (k : ℕ) (w : ℕ → ℕ)
    (hp : FourierParameterConditions C k w)
    (hw : AntitoneOn w (Set.Iio (k + 1))) (hmass : weightMass (k + 1) w = k + 1)
    (hcenter : ∀ b u : ℕ, 1 < b → u.Coprime b → b ∣ k.factorial * (k + 1).factorial →
      (k : ℝ) ^ 2 < centerEnergy k u b (quasipolynomialCenterPrefix k C))
    (c : ℕ) (hc : 0 < c) (hcN : c ≤ fourierN k) (h : ℕ)
    (hh : h ∈ nonzeroFrequencies (c ^ k)) :
    fourierH k - 257 < finiteSineEnergy (unreservedPopulation (fourierN k) k)
      (fun n => (h : ℝ) / (c ^ k : ℕ) * (n : ℝ) ^ k) := by
  have hempty := (coarse_unreserved_frequency_bound (fourierN k) c k (k + 1)
    (fourierW k) (quasipolynomialCenterPrefix k C) w hc hcN hp.degree_large hw hmass
    (fourierH k) ((k : ℝ) ^ 2) (fourierH_nonneg k) (fourierW_le_N k) hp.coarse_window
    hp.center_inside hp.sampling_length hp.inverse_size hcenter hp.perturbation hp.root_budget).1
  apply population_energy_gt_of_empty (unreservedPopulation (fourierN k) k) (c ^ k) k
    (unreservedEndpoint (fourierN k) k + 1) (fourierH k) 257 _ hempty h hh
  exact_mod_cast unreservedPopulation_missing_le (fourierN k) k
    (unreservedEndpoint (fourierN k) k + 1) le_rfl
end E345Port
end
section
namespace E345Port
noncomputable def uniformMean {α 𝕂 : Type*} [Fintype α] [Field 𝕂] [CharZero 𝕂]
    (f : α → 𝕂) : 𝕂 := (∑ a, f a) / (Fintype.card α : 𝕂)
theorem uniformMean_const {α 𝕂 : Type*} [Fintype α] [Nonempty α] [Field 𝕂] [CharZero 𝕂]
    (c : 𝕂) : uniformMean (fun _ : α => c) = c := by
  have hc : (Fintype.card α : 𝕂) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty α›).ne'
  simp only [uniformMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
theorem uniformMean_add {α 𝕂 : Type*} [Fintype α] [Field 𝕂] [CharZero 𝕂]
    (f g : α → 𝕂) : uniformMean (fun a => f a + g a) = uniformMean f + uniformMean g := by
  simp only [uniformMean, Finset.sum_add_distrib, add_div]
theorem uniformMean_sum {α β 𝕂 : Type*} [Fintype α] [Fintype β] [Field 𝕂] [CharZero 𝕂]
    (f : α → β → 𝕂) : uniformMean (fun a => ∑ b, f a b) = ∑ b, uniformMean (fun a => f a b) := by
  simp only [uniformMean, Finset.sum_div]
  rw [Finset.sum_comm]
theorem uniformMean_finset_sum {α β 𝕂 : Type*} [Fintype α] [Field 𝕂] [CharZero 𝕂]
    (S : Finset β) (f : α → β → 𝕂) :
    uniformMean (fun a => ∑ b ∈ S, f a b) = ∑ b ∈ S, uniformMean (fun a => f a b) := by
  simp only [uniformMean, Finset.sum_div]
  rw [Finset.sum_comm]
theorem uniformMean_mul_const {α 𝕂 : Type*} [Fintype α] [Field 𝕂] [CharZero 𝕂]
    (f : α → 𝕂) (c : 𝕂) : uniformMean (fun a => f a * c) = uniformMean f * c := by
  simp only [uniformMean]
  rw [← Finset.sum_mul]
  ring
theorem uniformMean_nonneg {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ uniformMean f := by
  apply div_nonneg (Finset.sum_nonneg (fun a _ => hf a)) (Nat.cast_nonneg _)
theorem uniformMean_mono {α : Type*} [Fintype α] (f g : α → ℝ) (hfg : ∀ a, f a ≤ g a) :
    uniformMean f ≤ uniformMean g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => hfg a)) (Nat.cast_nonneg _)
theorem uniformMean_pi_prod {ι κ 𝕂 : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Field 𝕂] [CharZero 𝕂] (f : ι → κ → 𝕂) :
    uniformMean (fun ω : ι → κ => ∏ i, f i (ω i)) = ∏ i, uniformMean (f i) := by
  classical
  simp only [uniformMean, Fintype.card_fun, Nat.cast_pow, ← Fintype.prod_sum,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
theorem uniformMean_ite_eq {α 𝕂 : Type*} [Fintype α] [DecidableEq α]
    [Field 𝕂] [CharZero 𝕂] (a₀ : α) (x : 𝕂) :
    uniformMean (fun a : α => if a = a₀ then x else 1) =
      1 - (1 - x) / (Fintype.card α : 𝕂) := by
  have hcN : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a₀⟩
  have hc : (Fintype.card α : 𝕂) ≠ 0 := by exact_mod_cast hcN.ne'
  have hsum : (∑ a : α, if a = a₀ then x else 1) = (Fintype.card α : 𝕂) + (x - 1) := by
    calc
      _ = ∑ a : α, (1 + if a = a₀ then x - 1 else 0) := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases h : a = a₀ <;> simp [h]
      _ = _ := by simp [Finset.sum_add_distrib]
  unfold uniformMean
  rw [hsum]
  field_simp
  ring
end E345Port
end
section
namespace E345Port
open scoped ComplexConjugate
theorem cyclic_character_sum {q : ℕ} [NeZero q] (x : ZMod q) :
    (∑ h : ZMod q, ZMod.stdAddChar (h * x)) = if x = 0 then (q : ℂ) else 0 := by
  classical
  by_cases hx : x = 0
  · simp [hx, ZMod.card]
  · rw [ite_eq_right hx]
    have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hx)
    simpa only [AddChar.mulShift_apply, mul_comm] using h
noncomputable def cyclicFourier {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (h : ZMod q) : ℂ :=
  ∑ x : ZMod q, f x * ZMod.stdAddChar (h * x)
theorem cyclicFourier_zero {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    cyclicFourier f 0 = ∑ x, f x := by simp [cyclicFourier]
theorem cyclic_character_pair {q : ℕ} [NeZero q] (h x y : ZMod q) (a b : ℂ) :
    (a * ZMod.stdAddChar (h * x)) * conj (b * ZMod.stdAddChar (h * y)) =
      (a * conj b) * ZMod.stdAddChar (h * (x - y)) := by
  rw [map_mul (starRingEnd ℂ) b (ZMod.stdAddChar (h * y))]
  rw [← AddChar.map_neg_eq_conj (ZMod.stdAddChar : AddChar (ZMod q) ℂ) (h * y)]
  have heq : h * (x - y) = h * x + -(h * y) := by ring
  rw [heq, AddChar.map_add_eq_mul]
  ring
theorem cyclic_parseval_complex {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ h : ZMod q, cyclicFourier f h * conj (cyclicFourier f h)) =
      (q : ℂ) * ∑ x : ZMod q, f x * conj (f x) := by
  classical
  have hexpand (h : ZMod q) : cyclicFourier f h * conj (cyclicFourier f h) =
      ∑ x : ZMod q, ∑ y : ZMod q, (f x * conj (f y)) * ZMod.stdAddChar (h * (x - y)) := by
    unfold cyclicFourier
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    exact cyclic_character_pair h x y (f x) (f y)
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : ZMod q, ∑ y : ZMod q,
        (f x * conj (f y)) * (∑ h : ZMod q, ZMod.stdAddChar (h * (x - y))) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
    _ = ∑ x : ZMod q, (q : ℂ) * (f x * conj (f x)) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [cyclic_character_sum, sub_eq_zero, mul_ite, mul_zero]
      simp [mul_comm]
    _ = _ := (Finset.mul_sum _ _ _).symm
theorem cyclic_parseval {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ h : ZMod q, ‖cyclicFourier f h‖ ^ 2) = (q : ℝ) * ∑ x : ZMod q, ‖f x‖ ^ 2 := by
  have h := cyclic_parseval_complex f
  simp only [Complex.mul_conj'] at h
  exact_mod_cast h
end E345Port
end
section
namespace E345Port
theorem uniformMean_complex_cast {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    ((uniformMean f : ℝ) : ℂ) = uniformMean (fun ω => (f ω : ℂ)) := by
  unfold uniformMean
  push_cast
  rfl
noncomputable def residueMass {Ω : Type*} [Fintype Ω] {q : ℕ} [NeZero q]
    (X : Ω → ZMod q) (r : ZMod q) : ℝ :=
  uniformMean (fun ω => if X ω = r then 1 else 0)
def residueSupport {Ω : Type*} [Fintype Ω] {q : ℕ} [NeZero q]
    (X : Ω → ZMod q) : Finset (ZMod q) := Finset.univ.image X
theorem residueMass_sum {Ω : Type*} [Fintype Ω] [Nonempty Ω] {q : ℕ} [NeZero q]
    (X : Ω → ZMod q) : (∑ r : ZMod q, residueMass X r) = 1 := by
  unfold residueMass
  rw [← uniformMean_sum]
  have heq : (fun ω : Ω => ∑ r : ZMod q, if X ω = r then (1 : ℝ) else 0) = fun _ => 1 := by
    funext ω
    simp
  rw [heq, uniformMean_const]
theorem residueMass_zero_outside {Ω : Type*} [Fintype Ω] {q : ℕ} [NeZero q]
    (X : Ω → ZMod q) (r : ZMod q) (hr : r ∉ residueSupport X) : residueMass X r = 0 := by
  have hn : ∀ ω, X ω ≠ r := by
    intro ω h
    exact hr (Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, h⟩)
  simp [residueMass, uniformMean, hn]
theorem residueMass_sum_support {Ω : Type*} [Fintype Ω] [Nonempty Ω] {q : ℕ} [NeZero q]
    (X : Ω → ZMod q) : (∑ r ∈ residueSupport X, residueMass X r) = 1 := by
  refine Eq.trans ?_ (residueMass_sum X)
  apply Finset.sum_subset (Finset.subset_univ _)
  intro r _ hr
  exact residueMass_zero_outside X r hr
theorem residueMass_fourier {Ω : Type*} [Fintype Ω] {q : ℕ} [NeZero q]
    (X : Ω → ZMod q) (h : ZMod q) :
    cyclicFourier (fun r => (residueMass X r : ℂ)) h =
      uniformMean (fun ω => ZMod.stdAddChar (h * X ω)) := by
  unfold cyclicFourier
  calc
    _ = ∑ r : ZMod q, uniformMean (fun ω : Ω =>
        if X ω = r then ZMod.stdAddChar (h * r) else (0 : ℂ)) := by
      apply Finset.sum_congr rfl
      intro r _
      change ((uniformMean (fun ω : Ω => if X ω = r then (1 : ℝ) else 0) : ℝ) : ℂ) *
        ZMod.stdAddChar (h * r) = _
      rw [uniformMean_complex_cast, ← uniformMean_mul_const]
      congr 1
      funext ω
      split_ifs <;> simp
    _ = uniformMean (fun ω : Ω => ∑ r : ZMod q,
        if X ω = r then ZMod.stdAddChar (h * r) else (0 : ℂ)) := (uniformMean_sum _).symm
    _ = _ := by
      congr 1
      funext ω
      simp
end E345Port
end
section
namespace E345Port
theorem addChar_sum_product {ι A : Type*} [AddCommMonoid A]
    (ψ : AddChar A ℂ) (S : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ S, f i) = ∏ i ∈ S, ψ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
noncomputable def bitSum {ι : Type*} [Fintype ι] {q : ℕ} (a : ι → ZMod q)
    (ω : ι → Bool) : ZMod q := ∑ i, if ω i then a i else 0
theorem character_bitSum {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]
    (a : ι → ZMod q) (h : ZMod q) (ω : ι → Bool) :
    ZMod.stdAddChar (h * bitSum a ω) =
      ∏ i, if ω i then ZMod.stdAddChar (h * a i) else 1 := by
  unfold bitSum
  rw [Finset.mul_sum, addChar_sum_product]
  apply Finset.prod_congr rfl
  intro i _
  cases ω i <;> simp
theorem bitSum_fourier_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (a : ι → ZMod q) (h : ZMod q) :
    cyclicFourier (fun r => (residueMass (bitSum a) r : ℂ)) h =
      ∏ i, (1 + ZMod.stdAddChar (h * a i)) / 2 := by
  rw [residueMass_fourier]
  have heq : (fun ω : ι → Bool => ZMod.stdAddChar (h * bitSum a ω)) =
      (fun ω : ι → Bool => ∏ i, if ω i then ZMod.stdAddChar (h * a i) else 1) := by
    funext ω
    exact character_bitSum a h ω
  rw [heq, uniformMean_pi_prod (fun (i : ι) (b : Bool) =>
    if b then ZMod.stdAddChar (h * a i) else 1)]
  apply Finset.prod_congr rfl
  intro i _
  simp [uniformMean]
  ring
theorem half_character_norm (θ : ℝ) :
    ‖(1 + Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) / 2‖ ^ 2 = Real.cos θ ^ 2 := by
  rw [norm_div, div_pow]
  rw [show ‖(2 : ℂ)‖ ^ 2 = (4 : ℝ) by norm_num]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
    Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_add]
  have hs := Real.sin_sq_add_cos_sq (2 * θ)
  have hc := Real.cos_two_mul θ
  nlinarith
theorem half_stdAddChar_norm (q h a : ℕ) [NeZero q] :
    ‖(1 + ZMod.stdAddChar ((h : ZMod q) * (a : ZMod q))) / 2‖ ^ 2 =
      Real.cos (Real.pi * ((h : ℝ) / q * a)) ^ 2 := by
  have heq : ZMod.stdAddChar ((h : ZMod q) * (a : ZMod q)) =
      Complex.exp (((2 * (Real.pi * ((h : ℝ) / q * a)) : ℝ) : ℂ) * Complex.I) := by
    rw [← Nat.cast_mul]
    have hcast : ((h * a : ℕ) : ZMod q) = ((h * a : ℕ) : ℤ) := by simp
    rw [hcast, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [heq]
  exact half_character_norm _
end E345Port
end
section
namespace E345Port
noncomputable def residueCollision {Ω : Type*} [Fintype Ω] {q : ℕ} [NeZero q]
    (X : Ω → ZMod q) : ℝ :=
  ∑ h ∈ (Finset.univ : Finset (ZMod q)).erase 0,
    ‖cyclicFourier (fun r => (residueMass X r : ℂ)) h‖ ^ 2
theorem residueCollision_identity {Ω : Type*} [Fintype Ω] [Nonempty Ω] {q : ℕ} [NeZero q]
    (X : Ω → ZMod q) :
    residueCollision X + 1 = (q : ℝ) * ∑ r : ZMod q, residueMass X r ^ 2 := by
  have hz : cyclicFourier (fun r => (residueMass X r : ℂ)) (0 : ZMod q) = 1 := by
    rw [cyclicFourier_zero]
    exact_mod_cast residueMass_sum X
  have hnorm : (∑ r : ZMod q, ‖(residueMass X r : ℂ)‖ ^ 2) =
      ∑ r : ZMod q, residueMass X r ^ 2 := by
    apply Finset.sum_congr rfl
    intro r _
    simp
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (ZMod q))
    (fun h => ‖cyclicFourier (fun r => (residueMass X r : ℂ)) h‖ ^ 2) (Finset.mem_univ 0)
  rw [hz, norm_one, one_pow, cyclic_parseval, hnorm] at hsum
  exact hsum
theorem residueSupport_collision_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω] {q : ℕ} [NeZero q]
    (X : Ω → ZMod q) :
    (q : ℝ) ≤ (residueSupport X).card * (residueCollision X + 1) := by
  let S := residueSupport X
  have hsum : (∑ r ∈ S, residueMass X r) = 1 := residueMass_sum_support X
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun r => residueMass X r)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum] at hcs
  have hsub : (∑ r ∈ S, residueMass X r ^ 2) ≤ ∑ r : ZMod q, residueMass X r ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg (α := ℝ) S.card)
  have hbase : (1 : ℝ) ≤ S.card * ∑ r : ZMod q, residueMass X r ^ 2 := by nlinarith only [hcs, hmul]
  calc
    (q : ℝ) = (q : ℝ) * 1 := (mul_one _).symm
    _ ≤ (q : ℝ) * (S.card * ∑ r : ZMod q, residueMass X r ^ 2) :=
      mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg _)
    _ = S.card * ((q : ℝ) * ∑ r : ZMod q, residueMass X r ^ 2) := by ring
    _ = _ := by rw [← residueCollision_identity X]
theorem residueSupport_large_of_collision_le_three {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {q : ℕ} [NeZero q] (X : Ω → ZMod q) (hX : residueCollision X ≤ 3) :
    (q : ℝ) / 4 ≤ (residueSupport X).card := by
  have h := residueSupport_collision_bound X
  have hmul := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg (α := ℝ) (residueSupport X).card)
  nlinarith
end E345Port
end
section
namespace E345Port
theorem nonzero_zmod_sum_eq_nat {q : ℕ} [NeZero q] (f : ZMod q → ℝ) :
    (∑ z ∈ (Finset.univ : Finset (ZMod q)).erase 0, f z) =
      ∑ h ∈ nonzeroFrequencies q, f (h : ZMod q) := by
  classical
  symm
  apply Finset.sum_bij (fun (h : ℕ) (_ : h ∈ nonzeroFrequencies q) => (h : ZMod q))
  · intro h hh
    have hb := (mem_nonzeroFrequencies q h).mp hh
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    intro hz
    have he := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hb.2, ZMod.val_zero] at he
    exact hb.1 he
  · intro h hh l hl he
    have hhq := ((mem_nonzeroFrequencies q h).mp hh).2
    have hlq := ((mem_nonzeroFrequencies q l).mp hl).2
    have hv := congrArg ZMod.val he
    simpa only [ZMod.val_natCast_of_lt hhq, ZMod.val_natCast_of_lt hlq] using hv
  · intro z hz
    have hz0 := (Finset.mem_erase.mp hz).1
    refine ⟨z.val, ?_, ZMod.natCast_zmod_val z⟩
    apply (mem_nonzeroFrequencies q z.val).mpr
    exact ⟨fun h => hz0 ((ZMod.val_eq_zero z).mp h), ZMod.val_lt z⟩
  · intro h _
    rfl
end E345Port
end
section
namespace E345Port
def labelGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (ω : ι → Fin M) (j : Fin M) : Finset ι := Finset.univ.filter (fun i => ω i = j)
theorem mem_labelGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (ω : ι → Fin M) (j : Fin M) (i : ι) : i ∈ labelGroup ω j ↔ ω i = j := by
  simp only [labelGroup, Finset.mem_filter, Finset.mem_univ, true_and]
theorem labelGroup_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (ω : ι → Fin M) (j l : Fin M) (hjl : j ≠ l) : Disjoint (labelGroup ω j) (labelGroup ω l) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact hjl (((mem_labelGroup ω j i).mp hi).symm.trans ((mem_labelGroup ω l i).mp hj))
theorem label_product_mean {ι 𝕂 : Type*} [Fintype ι] [DecidableEq ι]
    [Field 𝕂] [CharZero 𝕂] {M : ℕ} (j : Fin M) (w : ι → 𝕂) :
    uniformMean (fun ω : ι → Fin M => ∏ i ∈ labelGroup ω j, w i) =
      ∏ i, (1 - (1 - w i) / (M : 𝕂)) := by
  have heq : (fun ω : ι → Fin M => ∏ i ∈ labelGroup ω j, w i) =
      (fun ω : ι → Fin M => ∏ i, if ω i = j then w i else 1) := by
    funext ω
    simp only [labelGroup, Finset.prod_filter]
  rw [heq, uniformMean_pi_prod (fun (i : ι) (a : Fin M) => if a = j then w i else 1)]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [Fintype.card_fin] using uniformMean_ite_eq j (w i)
theorem label_product_exp_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (j : Fin M) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    uniformMean (fun ω : ι → Fin M => ∏ i ∈ labelGroup ω j, w i) ≤
      Real.exp (-(∑ i, (1 - w i)) / (M : ℝ)) := by
  rw [label_product_mean]
  have hfactor : ∀ i, 0 ≤ 1 - (1 - w i) / (M : ℝ) := by
    intro i
    have h := uniformMean_nonneg (fun a : Fin M => if a = j then w i else 1) (by
      intro a
      split_ifs
      · exact hw i
      · norm_num)
    simpa only [uniformMean_ite_eq, Fintype.card_fin] using h
  calc
    _ ≤ ∏ i, Real.exp (-((1 - w i) / (M : ℝ))) := by
      apply Finset.prod_le_prod (fun i _ => hfactor i)
      intro i _
      exact Real.one_sub_le_exp_neg _
    _ = Real.exp (∑ i, -((1 - w i) / (M : ℝ))) := (Real.exp_sum _ _).symm
    _ = _ := by
      congr 1
      rw [Finset.sum_neg_distrib, ← Finset.sum_div]
      ring
theorem label_cosine_product_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (j : Fin M) (φ : ι → ℝ) :
    uniformMean (fun ω : ι → Fin M => ∏ i ∈ labelGroup ω j,
      Real.cos (Real.pi * φ i) ^ 2) ≤
      Real.exp (-(∑ i, Real.sin (Real.pi * φ i) ^ 2) / (M : ℝ)) := by
  have h := label_product_exp_bound j (fun i => Real.cos (Real.pi * φ i) ^ 2)
    (fun i => sq_nonneg _)
  have heq : ∀ i, 1 - Real.cos (Real.pi * φ i) ^ 2 = Real.sin (Real.pi * φ i) ^ 2 := by
    intro i
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * φ i)]
  simpa only [heq] using h
def sampledBases (R : Finset ℕ) {M : ℕ} (ω : R → Fin M) (j : Fin M) : Finset ℕ :=
  (labelGroup ω j).image (fun n => n.val)
theorem sampledBases_subset (R : Finset ℕ) {M : ℕ} (ω : R → Fin M) (j : Fin M) :
    sampledBases R ω j ⊆ R := by
  intro n hn
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
  exact i.prop
theorem sampledBases_disjoint (R : Finset ℕ) {M : ℕ} (ω : R → Fin M)
    (j l : Fin M) (hjl : j ≠ l) : Disjoint (sampledBases R ω j) (sampledBases R ω l) := by
  apply Finset.disjoint_left.mpr
  intro n hn hm
  obtain ⟨i, hi, hni⟩ := Finset.mem_image.mp hn
  obtain ⟨v, hv, hnv⟩ := Finset.mem_image.mp hm
  have hiv : i = v := Subtype.ext (hni.trans hnv.symm)
  subst v
  exact Finset.disjoint_left.mp (labelGroup_disjoint ω j l hjl) hi hv
theorem prod_sampledBases {𝕂 : Type*} [CommMonoid 𝕂] (R : Finset ℕ) {M : ℕ}
    (ω : R → Fin M) (j : Fin M) (w : ℕ → 𝕂) :
    (∏ n ∈ sampledBases R ω j, w n) = ∏ i ∈ labelGroup ω j, w i.val := by
  apply Finset.prod_image
  intro i _ v _ hiv
  exact Subtype.ext hiv
end E345Port
end
section
namespace E345Port
open Filter
open scoped Topology
theorem tendsto_fourier_decay_zero :
    Tendsto (fun k : ℕ => Real.exp (-(k : ℝ) * logScale k ^ 8)) atTop (𝓝 0) := by
  have hg : Tendsto (fun k : ℕ => (k : ℝ) * logScale k ^ 8) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (show Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hK : 1 ≤ logScale k ^ 8 := one_le_pow₀ (logScale_ge_one k (by omega))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg (α := ℝ) k)
  simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hg
theorem eventually_fourier_decay_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, Real.exp (-(k : ℝ) * logScale k ^ 8) < ε :=
  tendsto_fourier_decay_zero.eventually (gt_mem_nhds hε)
end E345Port
end
section
namespace E345Port
noncomputable def subsetCosineProduct (G : Finset ℕ) (k q h : ℕ) : ℝ :=
  ∏ n ∈ G, Real.cos (Real.pi * ((h : ℝ) / q * (n : ℝ) ^ k)) ^ 2
noncomputable def subsetCosineSum (G : Finset ℕ) (k q : ℕ) : ℝ :=
  ∑ h ∈ nonzeroFrequencies q, subsetCosineProduct G k q h
theorem subsetCosineProduct_nonneg (G : Finset ℕ) (k q h : ℕ) :
    0 ≤ subsetCosineProduct G k q h := Finset.prod_nonneg (fun _ _ => sq_nonneg _)
theorem subsetCosineSum_nonneg (G : Finset ℕ) (k q : ℕ) :
    0 ≤ subsetCosineSum G k q := Finset.sum_nonneg (fun h _ => subsetCosineProduct_nonneg G k q h)
theorem mean_sampled_cosineProduct_le (R : Finset ℕ) (k q h : ℕ) {M : ℕ} (j : Fin M) :
    uniformMean (fun ω : R → Fin M => subsetCosineProduct (sampledBases R ω j) k q h) ≤
      Real.exp (-finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k) / M) := by
  calc
    _ = uniformMean (fun ω : R → Fin M => ∏ i ∈ labelGroup ω j,
        Real.cos (Real.pi * ((h : ℝ) / q * (i.val : ℝ) ^ k)) ^ 2) := by
      congr 1
      funext ω
      exact prod_sampledBases R ω j _
    _ ≤ Real.exp (-(∑ i : R, Real.sin (Real.pi * ((h : ℝ) / q * (i.val : ℝ) ^ k)) ^ 2) / M) :=
      label_cosine_product_bound j (fun i : R => (h : ℝ) / q * (i.val : ℝ) ^ k)
    _ = _ := by
      have hs : (∑ i : R, Real.sin (Real.pi * ((h : ℝ) / q * (i.val : ℝ) ^ k)) ^ 2) =
          finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k) :=
        Finset.sum_coe_sort R (fun n : ℕ => Real.sin (Real.pi * ((h : ℝ) / q * (n : ℝ) ^ k)) ^ 2)
      rw [hs]
theorem mean_sampled_cosineSum_le (R : Finset ℕ) (k q : ℕ) {M : ℕ} (j : Fin M)
    (H : ℝ) (hH : ∀ h ∈ nonzeroFrequencies q,
      H ≤ finiteSineEnergy R (fun n => (h : ℝ) / q * (n : ℝ) ^ k)) :
    uniformMean (fun ω : R → Fin M => subsetCosineSum (sampledBases R ω j) k q) ≤
      (q : ℝ) * Real.exp (-H / M) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M from j.isLt.trans_le' (Nat.zero_le _))
  change uniformMean (fun ω : R → Fin M => ∑ h ∈ nonzeroFrequencies q,
    subsetCosineProduct (sampledBases R ω j) k q h) ≤ _
  rw [uniformMean_finset_sum]
  calc
    _ ≤ ∑ _h ∈ nonzeroFrequencies q, Real.exp (-H / M) := by
      apply Finset.sum_le_sum
      intro h hh
      apply (mean_sampled_cosineProduct_le R k q h j).trans
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (neg_le_neg (hH h hh)) hM.le
    _ = ((nonzeroFrequencies q).card : ℝ) * Real.exp (-H / M) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_nonzeroFrequencies_le q) (Real.exp_nonneg _)
theorem mean_label_cosine_decay_of_parameters (C : ℝ) (k : ℕ) (w : ℕ → ℕ)
    (hp : FourierParameterConditions C k w)
    (hw : AntitoneOn w (Set.Iio (k + 1))) (hmass : weightMass (k + 1) w = k + 1)
    (hcenter : ∀ b u : ℕ, 1 < b → u.Coprime b → b ∣ k.factorial * (k + 1).factorial →
      (k : ℝ) ^ 2 < centerEnergy k u b (quasipolynomialCenterPrefix k C))
    (c : ℕ) (hc : 0 < c) (hcN : c ≤ fourierN k) (j : Fin 8192) :
    uniformMean (fun ω : unreservedPopulation (fourierN k) k → Fin 8192 =>
      subsetCosineSum (sampledBases (unreservedPopulation (fourierN k) k) ω j) k (c ^ k)) ≤
        Real.exp (-(k : ℝ) * logScale k ^ 8) := by
  have he := mean_sampled_cosineSum_le (unreservedPopulation (fourierN k) k) k (c ^ k) j
    (fourierH k - 257) (fun h hh =>
      (uniform_energy_of_parameters C k w hp hw hmass hcenter c hc hcN h hh).le)
  have hk0 : 0 < k := by have := hp.degree_large; omega
  have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hlogc : Real.log (c : ℝ) ≤ logScale k ^ 8 + 2 :=
    (Real.log_le_log hcR (by exact_mod_cast hcN)).trans (log_fourierN_le k)
  have hlogq : Real.log ((c ^ k : ℕ) : ℝ) ≤ (k : ℝ) * (logScale k ^ 8 + 2) := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left hlogc hkR
  have hK8 : 1 ≤ logScale k ^ 8 := one_le_pow₀ (logScale_ge_one k hk0)
  have hKk := mul_le_mul_of_nonneg_left hK8 hkR
  have hbudget : Real.log ((c ^ k : ℕ) : ℝ) + -(fourierH k - 257) / (8192 : ℝ) ≤
      -(k : ℝ) * logScale k ^ 8 := by
    unfold fourierH
    nlinarith only [hlogq, hKk]
  exact he.trans (nat_mul_exp_le_exp (c ^ k) _ _ hbudget)
end E345Port
end
section
namespace E345Port
noncomputable def powerBitSum (G : Finset ℕ) (k q : ℕ) (ω : G → Bool) : ZMod q :=
  bitSum (fun i : G => ((i.val ^ k : ℕ) : ZMod q)) ω
theorem powerBit_fourier_norm (G : Finset ℕ) (k q h : ℕ) [NeZero q] :
    ‖cyclicFourier (fun r => (residueMass (powerBitSum G k q) r : ℂ)) (h : ZMod q)‖ ^ 2 =
      subsetCosineProduct G k q h := by
  change ‖cyclicFourier (fun r => (residueMass
    (bitSum (fun i : G => ((i.val ^ k : ℕ) : ZMod q))) r : ℂ)) (h : ZMod q)‖ ^ 2 = _
  rw [bitSum_fourier_product, norm_prod, ← Finset.prod_pow]
  have hterm (i : G) :
      ‖(1 + ZMod.stdAddChar ((h : ZMod q) * ((i.val ^ k : ℕ) : ZMod q))) / 2‖ ^ 2 =
        Real.cos (Real.pi * ((h : ℝ) / q * (i.val : ℝ) ^ k)) ^ 2 := by
    simpa only [Nat.cast_pow] using half_stdAddChar_norm q h (i.val ^ k)
  simp_rw [hterm]
  exact Finset.prod_coe_sort G (fun n : ℕ => Real.cos (Real.pi * ((h : ℝ) / q * (n : ℝ) ^ k)) ^ 2)
theorem powerBit_collision_eq (G : Finset ℕ) (k q : ℕ) [NeZero q] :
    residueCollision (powerBitSum G k q) = subsetCosineSum G k q := by
  unfold residueCollision
  rw [nonzero_zmod_sum_eq_nat]
  apply Finset.sum_congr rfl
  intro h _
  exact powerBit_fourier_norm G k q h
noncomputable def representedResidues (G : Finset ℕ) (k q : ℕ) : Finset (ZMod q) :=
  G.powerset.image (fun S => ∑ n ∈ S, ((n ^ k : ℕ) : ZMod q))
theorem powerBit_support_subset_represented (G : Finset ℕ) (k q : ℕ) [NeZero q] :
    residueSupport (powerBitSum G k q) ⊆ representedResidues G k q := by
  classical
  intro r hr
  obtain ⟨ω, _, hω⟩ := Finset.mem_image.mp hr
  let T : Finset G := Finset.univ.filter (fun i => ω i)
  let S : Finset ℕ := T.image (fun i => i.val)
  have hSG : S ⊆ G := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    exact i.prop
  have hsum : (∑ n ∈ S, ((n ^ k : ℕ) : ZMod q)) = powerBitSum G k q ω := by
    change (∑ n ∈ T.image (fun i => i.val), ((n ^ k : ℕ) : ZMod q)) = _
    rw [Finset.sum_image (by intro i _ j _ hij; exact Subtype.ext hij)]
    simp only [T, Finset.sum_filter, powerBitSum, bitSum]
  apply Finset.mem_image.mpr
  exact ⟨S, Finset.mem_powerset.mpr hSG, hsum.trans hω⟩
theorem representedResidues_large_of_cosineSum (G : Finset ℕ) (k q : ℕ) [NeZero q]
    (hsmall : subsetCosineSum G k q ≤ 3) :
    (q : ℝ) / 4 ≤ (representedResidues G k q).card := by
  have hc : residueCollision (powerBitSum G k q) ≤ 3 := by
    simpa only [powerBit_collision_eq] using hsmall
  have hs := residueSupport_large_of_collision_le_three (powerBitSum G k q) hc
  have hcard : ((residueSupport (powerBitSum G k q)).card : ℝ) ≤
      (representedResidues G k q).card := by
    exact_mod_cast Finset.card_le_card (powerBit_support_subset_represented G k q)
  exact hs.trans hcard
end E345Port
end
section
namespace E345Port
noncomputable def naturalResidueImage (A : Finset ℕ) (q : ℕ) : Finset (ZMod q) :=
  A.image (fun n : ℕ => (n : ZMod q))
theorem exists_new_residue_endpoint (A : Finset ℕ) (q : ℕ) (hq : 0 < q)
    (r : ZMod q) (hr : r ∈ naturalResidueImage A q) :
    ∃ n : ℕ, n ∈ A.image (fun a => a + q) ∧ n ∉ A ∧ (n : ZMod q) = r := by
  classical
  obtain ⟨a₀, ha₀, hr₀⟩ := Finset.mem_image.mp hr
  let S := A.filter (fun a : ℕ => (a : ZMod q) = r)
  have hS : S.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, hr₀⟩⟩
  let a := S.max' hS
  have haS : a ∈ S := Finset.max'_mem S hS
  have haA : a ∈ A := (Finset.mem_filter.mp haS).1
  have har : (a : ZMod q) = r := (Finset.mem_filter.mp haS).2
  have hnew : ((a + q : ℕ) : ZMod q) = r := by
    simpa only [Nat.cast_add, ZMod.natCast_self, add_zero] using har
  refine ⟨a + q, Finset.mem_image.mpr ⟨a, haA, rfl⟩, ?_, hnew⟩
  intro hn
  have hle := Finset.le_max' S (a + q) (Finset.mem_filter.mpr ⟨hn, hnew⟩)
  change a + q ≤ a at hle
  omega
theorem residue_endpoint_card_growth (A : Finset ℕ) (q : ℕ) (hq : 0 < q) :
    A.card + (naturalResidueImage A q).card ≤
      (A ∪ A.image (fun a => a + q)).card := by
  classical
  let R := naturalResidueImage A q
  choose f hf using (fun r : R => exists_new_residue_endpoint A q hq r.val r.prop)
  let D := (A.image (fun a => a + q)) \ A
  have hmap : ∀ r : R, f r ∈ D := by
    intro r
    exact Finset.mem_sdiff.mpr ⟨(hf r).1, (hf r).2.1⟩
  have hinj : Function.Injective f := by
    intro r s hrs
    apply Subtype.ext
    exact (hf r).2.2.symm.trans ((congrArg (fun n : ℕ => (n : ZMod q)) hrs).trans (hf s).2.2)
  let g : R → D := fun r => ⟨f r, hmap r⟩
  have hg : Function.Injective g := by
    intro r s hrs
    exact hinj (congrArg Subtype.val hrs)
  have hc : R.card ≤ D.card := Finset.card_le_card_of_injective hg
  have heq : (A ∪ A.image (fun a => a + q)).card = A.card + D.card := by
    rw [← Finset.union_sdiff_self_eq_union]
    apply Finset.card_union_of_disjoint
    apply Finset.disjoint_left.mpr
    intro n hn hm
    exact (Finset.mem_sdiff.mp hm).2 hn
  rw [heq]
  exact Nat.add_le_add_left hc _
end E345Port
end
section
namespace E345Port
def finitePowerSums (G : Finset ℕ) (k : ℕ) : Finset ℕ :=
  G.powerset.image (fun S => ∑ n ∈ S, n ^ k)
theorem zero_mem_finitePowerSums (G : Finset ℕ) (k : ℕ) :
    0 ∈ finitePowerSums G k := by
  classical
  exact Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
theorem finitePowerSums_mono {G H : Finset ℕ} (h : G ⊆ H) (k : ℕ) :
    finitePowerSums G k ⊆ finitePowerSums H k := by
  classical
  intro m hm
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hm
  exact Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hS).trans h), rfl⟩
theorem naturalResidueImage_finitePowerSums (G : Finset ℕ) (k q : ℕ) :
    naturalResidueImage (finitePowerSums G k) q = representedResidues G k q := by
  classical
  unfold naturalResidueImage finitePowerSums representedResidues
  rw [Finset.image_image]
  apply Finset.image_congr
  intro S _
  simp only [Function.comp_apply, Nat.cast_sum]
theorem finitePowerSums_insert (G : Finset ℕ) (k b : ℕ) (hb : b ∉ G) :
    finitePowerSums (insert b G) k =
      finitePowerSums G k ∪ (finitePowerSums G k).image (fun a => a + b ^ k) := by
  classical
  unfold finitePowerSums
  rw [Finset.powerset_insert, Finset.image_union, Finset.image_image]
  congr 1
  rw [Finset.image_image]
  apply Finset.image_congr
  intro S hS
  have hbS : b ∉ S := fun h => hb ((Finset.mem_powerset.mp hS) h)
  simp only [Function.comp_apply, Finset.sum_insert hbS, Nat.add_comm]
theorem finitePowerSums_insert_growth (G : Finset ℕ) (k b : ℕ)
    (hb0 : 0 < b) (hb : b ∉ G) :
    (finitePowerSums G k).card + (representedResidues G k (b ^ k)).card ≤
      (finitePowerSums (insert b G) k).card := by
  rw [finitePowerSums_insert G k b hb]
  have h := residue_endpoint_card_growth (finitePowerSums G k) (b ^ k) (by positivity)
  simpa only [naturalResidueImage_finitePowerSums] using h
theorem representedResidues_mono {G H : Finset ℕ} (h : G ⊆ H) (k q : ℕ) :
    representedResidues G k q ⊆ representedResidues H k q := by
  classical
  rw [← naturalResidueImage_finitePowerSums, ← naturalResidueImage_finitePowerSums]
  exact Finset.image_subset_image (finitePowerSums_mono h k)
theorem finitePowerSums_union_growth (G B : Finset ℕ) (k : ℕ)
    (hdisj : Disjoint G B) (hpos : ∀ b ∈ B, 0 < b) :
    (finitePowerSums G k).card +
      (∑ b ∈ B, (representedResidues G k (b ^ k)).card) ≤
      (finitePowerSums (G ∪ B) k).card := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [finitePowerSums]
  | @insert b B hb ih =>
    have hGB : Disjoint G B := hdisj.mono_right (Finset.subset_insert _ _)
    have hbG : b ∉ G := fun h => (Finset.disjoint_left.mp hdisj) h (Finset.mem_insert_self _ _)
    have hbGB : b ∉ G ∪ B := by simp only [Finset.mem_union, not_or]; exact ⟨hbG, hb⟩
    have hbase := ih hGB (fun c hc => hpos c (Finset.mem_insert_of_mem hc))
    have hnew := finitePowerSums_insert_growth (G ∪ B) k b
      (hpos b (Finset.mem_insert_self _ _)) hbGB
    have hres := Finset.card_le_card (representedResidues_mono
      (show G ⊆ G ∪ B from Finset.subset_union_left) k (b ^ k))
    have hset : G ∪ insert b B = insert b (G ∪ B) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [Finset.sum_insert hb, hset]
    omega
end E345Port
end
section
namespace E345Port
theorem exists_disjoint_subsets_of_uniform_card {ι α : Type*} [Fintype ι]
    [DecidableEq ι] [DecidableEq α] (F : ι → Finset α) (s : ℕ)
    (hF : ∀ i, Fintype.card ι * s ≤ (F i).card) :
    ∃ B : ι → Finset α, (∀ i, B i ⊆ F i) ∧ (∀ i, (B i).card = s) ∧
      ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
  classical
  let T : ι × Fin s → Finset α := fun x => F x.1
  have hhall : ∀ A : Finset (ι × Fin s), A.card ≤ (A.biUnion T).card := by
    intro A
    by_cases hA : A.Nonempty
    · obtain ⟨x, hx⟩ := hA
      calc
        A.card ≤ Fintype.card (ι × Fin s) := Finset.card_le_univ A
        _ = Fintype.card ι * s := by simp
        _ ≤ (F x.1).card := hF x.1
        _ ≤ (A.biUnion T).card := Finset.card_le_card (by
          intro a ha
          exact Finset.mem_biUnion.mpr ⟨x, hx, ha⟩)
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty,
        Finset.biUnion_empty]
      exact Nat.zero_le _
  obtain ⟨f, hf, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp hhall
  let B : ι → Finset α := fun i => Finset.univ.image (fun t : Fin s => f (i, t))
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i a ha
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ha
    exact hmem (i, t)
  · intro i
    have hinj : Function.Injective (fun t : Fin s => f (i, t)) := by
      intro t u htu
      exact congrArg Prod.snd (hf htu)
    change (Finset.univ.image (fun t : Fin s => f (i, t))).card = s
    rw [Finset.card_image_of_injective _ hinj]
    simp
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro a hai haj
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hai
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp haj
    exact hij (congrArg Prod.fst (hf (ht.trans hu.symm)))
end E345Port
end
section
namespace E345Port
theorem uniformMean_sub {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    uniformMean (fun ω => f ω - g ω) = uniformMean f - uniformMean g := by
  simp only [uniformMean, Finset.sum_sub_distrib, sub_div]
theorem uniformMean_pi_eval {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] (i₀ : ι) (f : κ → ℝ) :
    uniformMean (fun ω : ι → κ => f (ω i₀)) = uniformMean f := by
  have hp := uniformMean_pi_prod (fun (i : ι) (a : κ) => if i = i₀ then f a else (1 : ℝ))
  have hleft : (fun ω : ι → κ => ∏ i, if i = i₀ then f (ω i) else (1 : ℝ)) =
      (fun ω : ι → κ => f (ω i₀)) := by
    funext ω
    simp
  have hlocal (i : ι) : uniformMean (fun a : κ => if i = i₀ then f a else (1 : ℝ)) =
      if i = i₀ then uniformMean f else 1 := by
    by_cases hi : i = i₀ <;> simp [hi, uniformMean_const]
  rw [hleft] at hp
  simp_rw [hlocal] at hp
  simpa using hp
theorem uniformMean_pi_two {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] (i j : ι) (hij : i ≠ j) (f g : κ → ℝ) :
    uniformMean (fun ω : ι → κ => f (ω i) * g (ω j)) = uniformMean f * uniformMean g := by
  have hp := uniformMean_pi_prod (fun (l : ι) (a : κ) =>
    (if l = i then f a else (1 : ℝ)) * (if l = j then g a else 1))
  have hleft : (fun ω : ι → κ => ∏ l,
      (if l = i then f (ω l) else (1 : ℝ)) * (if l = j then g (ω l) else 1)) =
      (fun ω : ι → κ => f (ω i) * g (ω j)) := by
    funext ω
    rw [Finset.prod_mul_distrib]
    simp
  have hlocal (l : ι) : uniformMean (fun a : κ =>
      (if l = i then f a else (1 : ℝ)) * (if l = j then g a else 1)) =
      (if l = i then uniformMean f else 1) * (if l = j then uniformMean g else 1) := by
    by_cases hli : l = i
    · subst l
      simp [hij]
    · by_cases hlj : l = j
      · subst l
        simp [hli]
      · simp [hli, hlj, uniformMean_const]
  rw [hleft] at hp
  simp_rw [hlocal] at hp
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_eq'] at hp
  exact hp
end E345Port
end
section
namespace E345Port
def labelHit {M : ℕ} (j a : Fin M) : ℝ := if a = j then 1 else 0
noncomputable def centeredLabelHit {M : ℕ} (j a : Fin M) : ℝ := labelHit j a - 1 / (M : ℝ)
theorem mean_labelHit {M : ℕ} (j : Fin M) : uniformMean (labelHit j) = 1 / (M : ℝ) := by
  simp [uniformMean, labelHit]
theorem mean_centeredLabelHit {M : ℕ} (j : Fin M) : uniformMean (centeredLabelHit j) = 0 := by
  let _ : Nonempty (Fin M) := ⟨j⟩
  change uniformMean (fun a : Fin M => labelHit j a - (fun _ : Fin M => 1 / (M : ℝ)) a) = 0
  rw [uniformMean_sub, mean_labelHit, uniformMean_const, sub_self]
theorem mean_centeredLabelHit_square {M : ℕ} (j : Fin M) :
    uniformMean (fun a : Fin M => centeredLabelHit j a ^ 2) =
      (1 / (M : ℝ)) * (1 - 1 / (M : ℝ)) := by
  let _ : Nonempty (Fin M) := ⟨j⟩
  have heq : (fun a : Fin M => centeredLabelHit j a ^ 2) =
      (fun a : Fin M => labelHit j a * (1 - 2 / (M : ℝ)) + (1 / (M : ℝ)) ^ 2) := by
    funext a
    by_cases ha : a = j
    · simp only [centeredLabelHit, labelHit, ite_eq_left ha]
      ring
    · simp only [centeredLabelHit, labelHit, ite_eq_right ha, zero_mul, zero_add, zero_sub, neg_sq]
  rw [heq, uniformMean_add, uniformMean_mul_const, mean_labelHit, uniformMean_const]
  ring
theorem mean_centeredLabelHit_pair {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (j : Fin M) (a b : ι) :
    uniformMean (fun ω : ι → Fin M => centeredLabelHit j (ω a) * centeredLabelHit j (ω b)) =
      if a = b then (1 / (M : ℝ)) * (1 - 1 / (M : ℝ)) else 0 := by
  let _ : Nonempty (Fin M) := ⟨j⟩
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl]
    have heq : (fun ω : ι → Fin M => centeredLabelHit j (ω a) * centeredLabelHit j (ω a)) =
        (fun ω : ι → Fin M => centeredLabelHit j (ω a) ^ 2) := by funext ω; ring
    rw [heq, uniformMean_pi_eval a (fun x : Fin M => centeredLabelHit j x ^ 2), mean_centeredLabelHit_square]
  · rw [ite_eq_right hab, uniformMean_pi_two a b hab, mean_centeredLabelHit, mul_zero]
end E345Port
end
section
namespace E345Port
theorem uniformMean_const_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    uniformMean (fun ω => c * f ω) = c * uniformMean f := by
  simpa only [mul_comm] using uniformMean_mul_const f c
noncomputable def labelWeightSum {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (a : ι → ℝ) (ω : ι → Fin M) (j : Fin M) : ℝ := ∑ i ∈ labelGroup ω j, a i
theorem labelWeightSum_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (a : ι → ℝ) (ω : ι → Fin M) (j : Fin M) :
    labelWeightSum a ω j = ∑ i, a i * labelHit j (ω i) := by
  simp only [labelWeightSum, labelGroup, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : ω i = j <;> simp [labelHit, hi]
theorem centered_labelWeightSum {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (a : ι → ℝ) (ω : ι → Fin M) (j : Fin M) :
    labelWeightSum a ω j - (1 / (M : ℝ)) * ∑ i, a i =
      ∑ i, a i * centeredLabelHit j (ω i) := by
  rw [labelWeightSum_eq]
  simp only [centeredLabelHit, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul]
  ring
theorem labelWeight_variance {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (a : ι → ℝ) (j : Fin M) :
    uniformMean (fun ω : ι → Fin M =>
      (labelWeightSum a ω j - (1 / (M : ℝ)) * ∑ i, a i) ^ 2) =
        (1 / (M : ℝ)) * (1 - 1 / (M : ℝ)) * ∑ i, a i ^ 2 := by
  let _ : Nonempty (Fin M) := ⟨j⟩
  have heq : (fun ω : ι → Fin M =>
      (labelWeightSum a ω j - (1 / (M : ℝ)) * ∑ i, a i) ^ 2) =
      (fun ω : ι → Fin M => ∑ i, ∑ l,
        (a i * a l) * (centeredLabelHit j (ω i) * centeredLabelHit j (ω l))) := by
    funext ω
    rw [centered_labelWeightSum, pow_two, Fintype.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [heq]
  simp_rw [uniformMean_sum, uniformMean_const_mul, mean_centeredLabelHit_pair]
  simp only [mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem labelWeight_variance_le {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (a : ι → ℝ) (j : Fin M) :
    uniformMean (fun ω : ι → Fin M =>
      (labelWeightSum a ω j - (1 / (M : ℝ)) * ∑ i, a i) ^ 2) ≤
        (1 / (M : ℝ)) * ∑ i, a i ^ 2 := by
  rw [labelWeight_variance]
  have hp : (1 / (M : ℝ)) * (1 - 1 / (M : ℝ)) ≤ 1 / (M : ℝ) := by nlinarith [sq_nonneg (1 / (M : ℝ))]
  exact mul_le_mul_of_nonneg_right hp (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
end E345Port
end
section
namespace E345Port
theorem positive_power_sum_bound (U k : ℕ) :
    (∑ n ∈ Finset.Icc 1 U, (n : ℝ) ^ k) ≤
      ((U + 1 : ℕ) : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ k) (Set.Icc ((1 : ℕ) : ℝ) ((U + 1 : ℕ) : ℝ)) := by
    intro a ha b _ hab
    exact pow_le_pow_left₀ (by linarith [ha.1]) hab k
  have hi := hmono.sum_le_integral_Ico (show 1 ≤ U + 1 by omega)
  simp only [Nat.cast_one] at hi
  rw [integral_pow, one_pow] at hi
  have hi' : (∑ n ∈ Finset.Ico 1 (U + 1), (n : ℝ) ^ k) ≤
      (((U + 1 : ℕ) : ℝ) ^ (k + 1) - 1) / ((k + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hi
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hfinal : (∑ n ∈ Finset.Ico 1 (U + 1), (n : ℝ) ^ k) ≤
      ((U + 1 : ℕ) : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right
      (show ((U + 1 : ℕ) : ℝ) ^ (k + 1) - 1 ≤ ((U + 1 : ℕ) : ℝ) ^ (k + 1) by linarith) hk.le
    exact hi'.trans hdiv
  simpa only [Finset.Ico_add_one_right_eq_Icc] using hfinal
theorem unreservedEndpoint_add_one_le (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N) :
    unreservedEndpoint N k + 1 ≤ N := by
  have hdiv : 1 ≤ N / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hkN)
  have hle : N / k ≤ N := Nat.div_le_self N k
  unfold unreservedEndpoint
  omega
theorem unreserved_power_sum_bound (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N) (d : ℕ) :
    (∑ n ∈ unreservedPopulation N k, (n : ℝ) ^ d) ≤
      (N : ℝ) ^ (d + 1) / ((d + 1 : ℕ) : ℝ) := by
  have hsub : unreservedPopulation N k ⊆ Finset.Icc 1 (unreservedEndpoint N k) :=
    Finset.sdiff_subset
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => pow_nonneg (Nat.cast_nonneg (α := ℝ) n) d)
  have hpow : ((unreservedEndpoint N k + 1 : ℕ) : ℝ) ^ (d + 1) ≤ (N : ℝ) ^ (d + 1) := by
    gcongr
    exact_mod_cast unreservedEndpoint_add_one_le N k hk hkN
  exact hsum.trans ((positive_power_sum_bound (unreservedEndpoint N k) d).trans
    (div_le_div_of_nonneg_right hpow (by positivity)))
theorem unreserved_power_square_sum_bound (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N) :
    (∑ n ∈ unreservedPopulation N k, ((n : ℝ) ^ k) ^ 2) ≤ (N : ℝ) ^ (2 * k + 1) := by
  have hsum := unreserved_power_sum_bound N k hk hkN (2 * k)
  have hden : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * k + 1 by omega)
  have hdiv := div_le_self (pow_nonneg (Nat.cast_nonneg (α := ℝ) N) (2 * k + 1)) hden
  calc
    _ = ∑ n ∈ unreservedPopulation N k, (n : ℝ) ^ (2 * k) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [← pow_mul, Nat.mul_comm k 2]
    _ ≤ _ := hsum.trans hdiv
end E345Port
end
section
namespace E345Port
noncomputable def sampledPowerSum (R : Finset ℕ) (k : ℕ) {M : ℕ}
    (ω : R → Fin M) (j : Fin M) : ℝ := ∑ n ∈ sampledBases R ω j, (n : ℝ) ^ k
theorem sampledPowerSum_eq (R : Finset ℕ) (k : ℕ) {M : ℕ}
    (ω : R → Fin M) (j : Fin M) :
    sampledPowerSum R k ω j = labelWeightSum (fun i : R => (i.val : ℝ) ^ k) ω j := by
  apply Finset.sum_image
  intro i _ v _ hiv
  exact Subtype.ext hiv
theorem sampledPowerSum_variance_le (R : Finset ℕ) (k : ℕ) {M : ℕ} (j : Fin M) :
    uniformMean (fun ω : R → Fin M =>
      (sampledPowerSum R k ω j - (1 / (M : ℝ)) * ∑ n ∈ R, (n : ℝ) ^ k) ^ 2) ≤
        (1 / (M : ℝ)) * ∑ n ∈ R, ((n : ℝ) ^ k) ^ 2 := by
  have h := labelWeight_variance_le (fun i : R => (i.val : ℝ) ^ k) j
  have hs : (∑ i : R, (i.val : ℝ) ^ k) = ∑ n ∈ R, (n : ℝ) ^ k :=
    Finset.sum_coe_sort R (fun n : ℕ => (n : ℝ) ^ k)
  have hs2 : (∑ i : R, ((i.val : ℝ) ^ k) ^ 2) = ∑ n ∈ R, ((n : ℝ) ^ k) ^ 2 :=
    Finset.sum_coe_sort R (fun n : ℕ => ((n : ℝ) ^ k) ^ 2)
  simpa only [sampledPowerSum_eq, hs, hs2] using h
theorem unreserved_span_mean_le (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N)
    {M : ℕ} (j : Fin M) :
    (1 / (M : ℝ)) * (∑ n ∈ unreservedPopulation N k, (n : ℝ) ^ k) ≤
      (N : ℝ) ^ (k + 1) / ((M : ℝ) * k) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum := unreserved_power_sum_bound N k hk hkN k
  calc
    _ ≤ (1 / (M : ℝ)) * ((N : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (N : ℝ) ^ (k + 1) / ((M : ℝ) * ((k + 1 : ℕ) : ℝ)) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by push_cast; nlinarith)
theorem unreserved_span_variance_le (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N)
    {M : ℕ} (j : Fin M) :
    uniformMean (fun ω : unreservedPopulation N k → Fin M =>
      (sampledPowerSum (unreservedPopulation N k) k ω j -
        (1 / (M : ℝ)) * ∑ n ∈ unreservedPopulation N k, (n : ℝ) ^ k) ^ 2) ≤
          (N : ℝ) ^ (2 * k + 1) / M := by
  have h := sampledPowerSum_variance_le (unreservedPopulation N k) k j
  have hb := mul_le_mul_of_nonneg_left (unreserved_power_square_sum_bound N k hk hkN)
    (show 0 ≤ 1 / (M : ℝ) by positivity)
  exact h.trans (by simpa only [one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm] using hb)
end E345Port
end
section
namespace E345Port
noncomputable def eventIndicator (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0
theorem eventIndicator_nonneg (P : Prop) : 0 ≤ eventIndicator P := by
  classical
  unfold eventIndicator
  split_ifs <;> norm_num
theorem exists_lt_of_uniformMean_lt {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (a : ℝ) (hmean : uniformMean f < a) : ∃ ω, f ω < a := by
  by_contra h
  push Not at h
  have hm := uniformMean_mono (fun _ : Ω => a) f h
  rw [uniformMean_const] at hm
  linarith
theorem uniformMean_event_le {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (P : Ω → Prop)
    (B : ℝ) (hB : 0 < B) (hf : ∀ ω, 0 ≤ f ω)
    (hP : ∀ ω, P ω → B ≤ f ω) :
    uniformMean (fun ω => eventIndicator (P ω)) ≤ uniformMean f / B := by
  classical
  have hpoint : ∀ ω, eventIndicator (P ω) * B ≤ f ω := by
    intro ω
    by_cases h : P ω
    · simpa only [eventIndicator, ite_eq_left h, one_mul] using hP ω h
    · simpa only [eventIndicator, ite_eq_right h, zero_mul] using hf ω
  have hm := uniformMean_mono (fun ω => eventIndicator (P ω) * B) f hpoint
  rw [uniformMean_mul_const] at hm
  exact (le_div_iff₀ hB).mpr hm
theorem finite_bad_event_selection {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι]
    (P : ι → Ω → Prop)
    (hbad : (∑ i, uniformMean (fun ω => eventIndicator (P i ω))) < 1) :
    ∃ ω : Ω, ∀ i, ¬ P i ω := by
  classical
  have hm : uniformMean (fun ω => ∑ i, eventIndicator (P i ω)) < 1 := by
    rw [uniformMean_sum]
    exact hbad
  obtain ⟨ω, hω⟩ := exists_lt_of_uniformMean_lt _ 1 hm
  refine ⟨ω, ?_⟩
  intro i hi
  have hle : eventIndicator (P i ω) ≤ ∑ j, eventIndicator (P j ω) :=
    Finset.single_le_sum (fun j _ => eventIndicator_nonneg (P j ω)) (Finset.mem_univ i)
  have hI : eventIndicator (P i ω) = 1 := by simp only [eventIndicator, ite_eq_left hi]
  rw [hI] at hle
  linarith
end E345Port
end
section
namespace E345Port
theorem span_variance_ratio (N k M : ℕ) (hN : 0 < N) (hk : 0 < k) (hM : 0 < M) :
    ((N : ℝ) ^ (2 * k + 1) / M) / ((N : ℝ) ^ (k + 1) / ((M : ℝ) * k)) ^ 2 =
      (M : ℝ) * (k : ℝ) ^ 2 / N := by
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hp : (N : ℝ) ^ (2 * k + 1) = ((N : ℝ) ^ k) ^ 2 * N := by
    rw [show 2 * k + 1 = k * 2 + 1 by omega, pow_add, pow_mul, pow_one]
  rw [hp, pow_succ]
  field_simp
  ring
theorem mean_large_span_le (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N) {M : ℕ} (j : Fin M) :
    uniformMean (fun ω : unreservedPopulation N k → Fin M => eventIndicator
      (4 * ((N : ℝ) ^ (k + 1) / ((M : ℝ) * k)) ≤
        sampledPowerSum (unreservedPopulation N k) k ω j)) ≤
          (M : ℝ) * (k : ℝ) ^ 2 / N := by
  have hN : 0 < N := hk.trans_le hkN
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  let A := (N : ℝ) ^ (k + 1) / ((M : ℝ) * k)
  let μ := (1 / (M : ℝ)) * ∑ n ∈ unreservedPopulation N k, (n : ℝ) ^ k
  have hA : 0 < A := by dsimp only [A]; positivity
  have hμ : μ ≤ A := unreserved_span_mean_le N k hk hkN j
  have hpoint : ∀ ω : unreservedPopulation N k → Fin M,
      4 * A ≤ sampledPowerSum (unreservedPopulation N k) k ω j →
      A ^ 2 ≤ (sampledPowerSum (unreservedPopulation N k) k ω j - μ) ^ 2 := by
    intro ω hω
    have hdiff : A ≤ sampledPowerSum (unreservedPopulation N k) k ω j - μ := by linarith
    exact pow_le_pow_left₀ hA.le hdiff 2
  have hmark := uniformMean_event_le
    (fun ω : unreservedPopulation N k → Fin M => (sampledPowerSum (unreservedPopulation N k) k ω j - μ) ^ 2)
    (fun ω => 4 * A ≤ sampledPowerSum (unreservedPopulation N k) k ω j)
    (A ^ 2) (by positivity) (fun _ => sq_nonneg _) hpoint
  have hvar := unreserved_span_variance_le N k hk hkN j
  have hdiv := div_le_div_of_nonneg_right hvar (sq_nonneg A)
  have hratio := span_variance_ratio N k M hN hk hM
  exact hmark.trans (hdiv.trans_eq hratio)
end E345Port
end
section
namespace E345Port
open Filter
theorem degree_le_fourierN (k : ℕ) : k ≤ fourierN k := by
  by_cases hk : k = 0
  · simp only [hk, Nat.zero_le]
  · have hk0 : 0 < k := Nat.pos_of_ne_zero hk
    have hK : 1 ≤ logScale k := logScale_ge_one k hk0
    have hp : logScale k ≤ logScale k ^ 8 := by
      simpa only [pow_one] using pow_le_pow_right₀ hK (show 1 ≤ 8 by decide)
    have h := (degree_le_exp_logScale k hk0).trans
      ((Real.exp_le_exp.mpr hp).trans (fourierN_bounds k).1)
    exact_mod_cast h
theorem eventually_span_failure_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (8192 : ℝ) * (k : ℝ) ^ 2 / fourierN k < ε := by
  filter_upwards [eventually_monomial_exp_dominated 2 0 0 (16384 / ε) (by positivity)] with k hk
  simp only [pow_zero, zero_mul, Real.exp_zero, mul_one] at hk
  have hA : 0 ≤ logScale k ^ 8 := by positivity
  have hdom : (16384 / ε) * (k : ℝ) ^ 2 ≤ fourierN k :=
    hk.trans ((Real.exp_le_exp.mpr (by linarith : logScale k ^ 8 / 4 ≤ logScale k ^ 8)).trans
      (fourierN_bounds k).1)
  have hm := mul_le_mul_of_nonneg_right hdom hε.le
  have heq : (16384 / ε) * (k : ℝ) ^ 2 * ε = 16384 * (k : ℝ) ^ 2 := by
    field_simp
  rw [heq] at hm
  have hN : (0 : ℝ) < fourierN k := by exact_mod_cast fourierN_pos k
  have hh : (8192 : ℝ) * (k : ℝ) ^ 2 / fourierN k ≤ ε / 2 := by
    apply (div_le_iff₀ hN).mpr
    nlinarith
  exact hh.trans_lt (by linarith)
end E345Port
end
section
namespace E345Port
noncomputable def finiteRowMean {Ω Α : Type*} (S : Finset Α) (f : Ω → Α → ℝ) (ω : Ω) : ℝ :=
  (∑ a ∈ S, f ω a) / S.card
theorem mean_finiteRowMean {Ω Α : Type*} [Fintype Ω] (S : Finset Α) (f : Ω → Α → ℝ) :
    uniformMean (finiteRowMean S f) = (∑ a ∈ S, uniformMean (fun ω => f ω a)) / S.card := by
  unfold finiteRowMean
  simp only [div_eq_mul_inv]
  rw [uniformMean_mul_const, uniformMean_finset_sum]
theorem finiteRowMean_nonneg {Ω Α : Type*} (S : Finset Α) (f : Ω → Α → ℝ)
    (hf : ∀ ω a, a ∈ S → 0 ≤ f ω a) (ω : Ω) : 0 ≤ finiteRowMean S f ω := by
  exact div_nonneg (Finset.sum_nonneg (fun a ha => hf ω a ha)) (Nat.cast_nonneg _)
theorem mean_finiteRowMean_le {Ω Α : Type*} [Fintype Ω] (S : Finset Α) (hS : S.Nonempty)
    (f : Ω → Α → ℝ) (δ : ℝ) (hf : ∀ a ∈ S, uniformMean (fun ω => f ω a) ≤ δ) :
    uniformMean (finiteRowMean S f) ≤ δ := by
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  rw [mean_finiteRowMean]
  apply (div_le_iff₀ hcard).mpr
  have h := Finset.sum_le_sum hf
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using h
theorem eventIndicator_sum_card {Α : Type*} (S : Finset Α) (P : Α → Prop) [DecidablePred P] :
    (∑ a ∈ S, eventIndicator (P a)) = ((S.filter P).card : ℝ) := by
  classical
  calc
    _ = ∑ a ∈ S, if P a then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : P a <;> simp [eventIndicator, h]
    _ = _ := Finset.sum_boole P S
theorem complement_filter_half {Α : Type*} (S : Finset Α) (hS : S.Nonempty) (P : Α → Prop) [DecidablePred P]
    (hmean : (∑ a ∈ S, eventIndicator (P a)) / S.card < (1 : ℝ) / 2) :
    (S.card : ℝ) / 2 ≤ ((S.filter (fun a => ¬ P a)).card : ℝ) := by
  classical
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hsum : (∑ a ∈ S, eventIndicator (P a)) +
      (∑ a ∈ S, eventIndicator (¬ P a)) = S.card := by
    rw [← Finset.sum_add_distrib]
    have hp : ∀ a, eventIndicator (P a) + eventIndicator (¬ P a) = 1 := by
      intro a
      by_cases h : P a <;> simp [eventIndicator, h]
    simp only [hp, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [eventIndicator_sum_card] at hsum
  have hmul := (div_lt_iff₀ hcard).mp hmean
  rw [eventIndicator_sum_card] at hmul
  rw [eventIndicator_sum_card] at hsum
  linarith
theorem mean_bad_row_le {Ω Α : Type*} [Fintype Ω] (S : Finset Α) (hS : S.Nonempty)
    (P : Ω → Α → Prop) (δ : ℝ)
    (hP : ∀ a ∈ S, uniformMean (fun ω => eventIndicator (P ω a)) ≤ δ) :
    uniformMean (fun ω => eventIndicator
      ((1 : ℝ) / 2 ≤ finiteRowMean S (fun ω a => eventIndicator (P ω a)) ω)) ≤ 2 * δ := by
  have hm := mean_finiteRowMean_le S hS (fun ω a => eventIndicator (P ω a)) δ hP
  have hmark := uniformMean_event_le
    (finiteRowMean S (fun ω a => eventIndicator (P ω a)))
    (fun ω => (1 : ℝ) / 2 ≤ finiteRowMean S (fun ω a => eventIndicator (P ω a)) ω)
    (1 / 2) (by norm_num)
    (finiteRowMean_nonneg S _ (fun _ _ _ => eventIndicator_nonneg _)) (fun _ h => h)
  linarith
end E345Port
end
section
namespace E345Port
open Filter
theorem mean_bad_support_le_cosineMean (R : Finset ℕ) (k q : ℕ) [NeZero q]
    {M : ℕ} (j : Fin M) :
    uniformMean (fun ω : R → Fin M => eventIndicator
      (((representedResidues (sampledBases R ω j) k q).card : ℝ) < (q : ℝ) / 4)) ≤
        uniformMean (fun ω : R → Fin M => subsetCosineSum (sampledBases R ω j) k q) / 3 := by
  apply uniformMean_event_le _ _ 3 (by norm_num)
  · intro ω
    exact subsetCosineSum_nonneg _ _ _
  · intro ω hbad
    by_contra hnot
    have hsmall : subsetCosineSum (sampledBases R ω j) k q ≤ 3 := by linarith
    have hsupport := representedResidues_large_of_cosineSum (sampledBases R ω j) k q hsmall
    linarith
theorem mean_bad_support_of_parameters (C : ℝ) (k : ℕ) (w : ℕ → ℕ)
    (hp : FourierParameterConditions C k w)
    (hw : AntitoneOn w (Set.Iio (k + 1))) (hmass : weightMass (k + 1) w = k + 1)
    (hcenter : ∀ b u : ℕ, 1 < b → u.Coprime b → b ∣ k.factorial * (k + 1).factorial →
      (k : ℝ) ^ 2 < centerEnergy k u b (quasipolynomialCenterPrefix k C))
    (c : ℕ) (hc : 0 < c) (hcN : c ≤ fourierN k) (j : Fin 8192) :
    uniformMean (fun ω : unreservedPopulation (fourierN k) k → Fin 8192 => eventIndicator
      (((representedResidues (sampledBases (unreservedPopulation (fourierN k) k) ω j)
        k (c ^ k)).card : ℝ) < ((c ^ k : ℕ) : ℝ) / 4)) ≤
          Real.exp (-(k : ℝ) * logScale k ^ 8) / 3 := by
  let _ : NeZero (c ^ k) := ⟨Nat.ne_of_gt (pow_pos hc _)⟩
  exact (mean_bad_support_le_cosineMean (unreservedPopulation (fourierN k) k) k (c ^ k) j).trans
    (div_le_div_of_nonneg_right (mean_label_cosine_decay_of_parameters C k w hp hw hmass
      hcenter c hc hcN j) (by norm_num))
def CenterBound : Prop :=
  ∀ Y : ℕ, 0 < Y → ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧ ∀ q u : ℕ,
    1 < q → u.Coprime q → q ∣ k.factorial * (k + 1).factorial →
      (k : ℝ) ^ 2 < centerEnergy k u q (quasipolynomialCenterPrefix k flatNormConstant)
theorem good_degrees_label_support_small
    (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
      AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
      (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J,
        (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
      a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5)
    (hcb : CenterBound)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ Y : ℕ, K ≤ Y → ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧
      ∀ c : ℕ, 0 < c → c ≤ fourierN k → ∀ j : Fin 8192,
        uniformMean (fun ω : unreservedPopulation (fourierN k) k → Fin 8192 => eventIndicator
          (((representedResidues (sampledBases (unreservedPopulation (fourierN k) k) ω j)
            k (c ^ k)).card : ℝ) < ((c ^ k : ℕ) : ℝ) / 4)) < ε := by
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    (eventually_fourier_parameter_conditions flatNormConstant flatNormConstant_nonneg)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (eventually_fourier_decay_small ε hε)
  refine ⟨max 1 (max K₁ K₂), ?_⟩
  intro Y hY
  have hYpos : 0 < Y := by omega
  obtain ⟨k, hkY, hk2Y, hcenter⟩ := hcb Y hYpos
  have hkpos : 0 < k := hYpos.trans_le hkY
  obtain ⟨w, hw, hmass, hnorm⟩ := flat_family_from_cosine_existence hinput k hkpos k hkpos le_rfl
  have hp := hK₁ k (by omega) w hmass hnorm
  refine ⟨k, hkY, hk2Y, ?_⟩
  intro c hc hcN j
  have hb := mean_bad_support_of_parameters flatNormConstant k w hp hw hmass hcenter c hc hcN j
  have hsmall : Real.exp (-(k : ℝ) * logScale k ^ 8) / 3 ≤
      Real.exp (-(k : ℝ) * logScale k ^ 8) := by nlinarith [Real.exp_pos (-(k : ℝ) * logScale k ^ 8)]
  exact (hb.trans hsmall).trans_lt (hK₂ k (by omega))
end E345Port
end
section
namespace E345Port
def groupLabel (j : Fin 128) : Fin 8192 := ⟨j.val, by omega⟩
theorem groupLabel_injective : Function.Injective groupLabel := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun x : Fin 8192 => x.val) h
def supportBad (R : Finset ℕ) (k : ℕ) (ω : R → Fin 8192) (j : Fin 128) (c : ℕ) : Prop :=
  ((representedResidues (sampledBases R ω (groupLabel j)) k (c ^ k)).card : ℝ) <
    ((c ^ k : ℕ) : ℝ) / 4
noncomputable def supportBadFraction (R C : Finset ℕ) (k : ℕ)
    (ω : R → Fin 8192) (j : Fin 128) : ℝ :=
  finiteRowMean C (fun ω c => eventIndicator (supportBad R k ω j c)) ω
theorem select_groups_with_support_and_span (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N)
    (C : Finset ℕ) (hC : C.Nonempty)
    (hsupport : ∀ c ∈ C, ∀ j : Fin 128,
      uniformMean (fun ω : unreservedPopulation N k → Fin 8192 =>
        eventIndicator (supportBad (unreservedPopulation N k) k ω j c)) ≤ (1 : ℝ) / 4096)
    (hspan : (8192 : ℝ) * (k : ℝ) ^ 2 / N ≤ (1 : ℝ) / 4096) :
    ∃ ω : unreservedPopulation N k → Fin 8192, ∀ j : Fin 128,
      supportBadFraction (unreservedPopulation N k) C k ω j < (1 : ℝ) / 2 ∧
      sampledPowerSum (unreservedPopulation N k) k ω (groupLabel j) <
        4 * ((N : ℝ) ^ (k + 1) / ((8192 : ℝ) * k)) := by
  classical
  let R := unreservedPopulation N k
  let B := 4 * ((N : ℝ) ^ (k + 1) / ((8192 : ℝ) * k))
  let P := fun (z : Fin 128 × Bool) (ω : R → Fin 8192) =>
    if z.2 then B ≤ sampledPowerSum R k ω (groupLabel z.1)
    else (1 : ℝ) / 2 ≤ supportBadFraction R C k ω z.1
  have hprob : ∀ z : Fin 128 × Bool,
      uniformMean (fun ω : R → Fin 8192 => eventIndicator (P z ω)) ≤ (1 : ℝ) / 2048 := by
    rintro ⟨j, b⟩
    cases b
    · have hrow := mean_bad_row_le C hC (fun ω c => supportBad R k ω j c) (1 / 4096)
        (fun c hc => hsupport c hc j)
      change uniformMean (fun ω : R → Fin 8192 => eventIndicator
        ((1 : ℝ) / 2 ≤ supportBadFraction R C k ω j)) ≤ _
      exact hrow.trans (by norm_num)
    · have hs := (mean_large_span_le N k hk hkN (groupLabel j)).trans hspan
      change uniformMean (fun ω : R → Fin 8192 => eventIndicator
        (B ≤ sampledPowerSum R k ω (groupLabel j))) ≤ _
      exact hs.trans (by norm_num)
  have hsum : (∑ z : Fin 128 × Bool, uniformMean (fun ω : R → Fin 8192 => eventIndicator (P z ω))) < 1 := by
    have h := Finset.sum_le_sum (fun z (_ : z ∈ (Finset.univ : Finset (Fin 128 × Bool))) => hprob z)
    norm_num at h
    linarith
  obtain ⟨ω, hω⟩ := finite_bad_event_selection P hsum
  refine ⟨ω, ?_⟩
  intro j
  have hs := hω (j, false)
  have hb := hω (j, true)
  exact ⟨lt_of_not_ge hs, lt_of_not_ge hb⟩
theorem good_degrees_selected_groups
    (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
      AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
      (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J,
        (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
      a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5)
    (hcb : CenterBound) :
    ∃ K : ℕ, ∀ Y : ℕ, K ≤ Y → ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧
      ∀ C : Finset ℕ, C.Nonempty → (∀ c ∈ C, 0 < c ∧ c ≤ fourierN k) →
        ∃ G : Fin 128 → Finset ℕ,
          (∀ j, G j ⊆ unreservedPopulation (fourierN k) k) ∧
          (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧
          (∀ j, (∑ n ∈ G j, (n : ℝ) ^ k) <
            4 * ((fourierN k : ℝ) ^ (k + 1) / ((8192 : ℝ) * k))) ∧
          (∀ j, (C.card : ℝ) / 2 ≤
            ((C.filter (fun c => ((c ^ k : ℕ) : ℝ) / 4 ≤ (representedResidues (G j) k (c ^ k)).card)).card : ℝ)) := by
  classical
  obtain ⟨K₁, hK₁⟩ := good_degrees_label_support_small hinput hcb (1 / 4096) (by norm_num)
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (eventually_span_failure_small (1 / 4096) (by norm_num))
  refine ⟨max 20 (max K₁ K₂), ?_⟩
  intro Y hY
  obtain ⟨k, hkY, hk2Y, hsupport⟩ := hK₁ Y (by omega)
  have hk : 0 < k := by omega
  refine ⟨k, hkY, hk2Y, ?_⟩
  intro C hC hCN
  obtain ⟨ω, hω⟩ := select_groups_with_support_and_span (fourierN k) k hk (degree_le_fourierN k) C hC
    (fun c hc j => (hsupport c (hCN c hc).1 (hCN c hc).2 (groupLabel j)).le)
    (hK₂ k (by omega)).le
  let G := fun j : Fin 128 => sampledBases (unreservedPopulation (fourierN k) k) ω (groupLabel j)
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro j
    exact sampledBases_subset _ _ _
  · intro i j hij
    exact sampledBases_disjoint _ _ _ _ (fun h => hij (groupLabel_injective h))
  · intro j
    exact (hω j).2
  · intro j
    have hhalf := complement_filter_half C hC
      (supportBad (unreservedPopulation (fourierN k) k) k ω j) (hω j).1
    simpa only [supportBad, not_lt] using hhalf
end E345Port
end
section
namespace E345Port
def reserveCount (N k : ℕ) : ℕ := 512 * (N / (512 * k))
def reservedBases (N k : ℕ) : Finset ℕ := Finset.Icc (N - reserveCount N k + 1) N
theorem reserveCount_le_div (N k : ℕ) : reserveCount N k ≤ N / k := by
  unfold reserveCount
  rw [Nat.mul_comm 512 k, ← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _
theorem reserveCount_le (N k : ℕ) : reserveCount N k ≤ N :=
  (reserveCount_le_div N k).trans (Nat.div_le_self N k)
theorem reserveCount_pos (N k : ℕ) (hk : 0 < k) (hN : 512 * k ≤ N) : 0 < reserveCount N k := by
  have hd : 1 ≤ N / (512 * k) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hN)
  unfold reserveCount
  omega
theorem reservedBases_card (N k : ℕ) : (reservedBases N k).card = reserveCount N k := by
  have h := reserveCount_le N k
  rw [reservedBases, Nat.card_Icc]
  omega
theorem reservedBases_nonempty (N k : ℕ) (hk : 0 < k) (hN : 512 * k ≤ N) :
    (reservedBases N k).Nonempty := by
  rw [← Finset.card_pos, reservedBases_card]
  exact reserveCount_pos N k hk hN
theorem reservedBases_positive (N k c : ℕ) (hc : c ∈ reservedBases N k) : 0 < c ∧ c ≤ N := by
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hc
  exact ⟨by omega, hu⟩
theorem reservedBases_above_unreserved (N k c : ℕ) (hc : c ∈ reservedBases N k) :
    unreservedEndpoint N k < c := by
  have hS := reserveCount_le_div N k
  have hl := (Finset.mem_Icc.mp hc).1
  unfold unreservedEndpoint
  omega
theorem reservedBases_disjoint (N k : ℕ) :
    Disjoint (reservedBases N k) (unreservedPopulation N k) := by
  apply Finset.disjoint_left.mpr
  intro c hc hr
  have hl := reservedBases_above_unreserved N k c hc
  have hu := ((mem_unreservedPopulation N k c).mp hr).1
  omega
theorem reserveCount_lower (N k : ℕ) (hk : 0 < k) (hN : 2048 * k ≤ N) :
    3 * (N : ℝ) / (4 * (k : ℝ)) ≤ reserveCount N k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hrem := Nat.mod_lt N (show 0 < 512 * k by positivity)
  have heq := Nat.mod_add_div N (512 * k)
  have heqR : (N : ℝ) = ((N % (512 * k) : ℕ) : ℝ) + (reserveCount N k : ℝ) * k := by
    rw [reserveCount, Nat.cast_mul]
    have h := congrArg (fun a : ℕ => (a : ℝ)) heq
    push_cast at h
    nlinarith only [h]
  have hremR : ((N % (512 * k) : ℕ) : ℝ) < 512 * (k : ℝ) := by exact_mod_cast hrem
  have hNR : 2048 * (k : ℝ) ≤ N := by exact_mod_cast hN
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith
theorem reserved_power_lower (N k c : ℕ) (hk : 20 ≤ k) (hc : c ∈ reservedBases N k) :
    (N : ℝ) ^ k / 4 ≤ (c : ℝ) ^ k := by
  have hroot := quarter_root_endpoint_le N k hk
  have hcU : (unreservedEndpoint N k : ℝ) ≤ c := by
    exact_mod_cast (reservedBases_above_unreserved N k c hc).le
  have hpow := pow_le_pow_left₀
    (show 0 ≤ (N : ℝ) * (1 / 4 : ℝ) ^ ((k : ℝ)⁻¹) by positivity) (hroot.trans hcU) k
  rw [mul_pow, Real.rpow_inv_natCast_pow (by norm_num) (show k ≠ 0 by omega)] at hpow
  simpa only [div_eq_mul_inv, one_div, one_mul] using hpow
end E345Port
end
section
namespace E345Port
open Filter
theorem eventually_reserve_large : ∀ᶠ k : ℕ in atTop, 2048 * k ≤ fourierN k := by
  filter_upwards [eventually_monomial_exp_dominated 1 0 0 2048 (by norm_num)] with k hk
  simp only [pow_one, pow_zero, zero_mul, Real.exp_zero, mul_one] at hk
  have hA : 0 ≤ logScale k ^ 8 := by positivity
  have hN : (2048 : ℝ) * k ≤ fourierN k := hk.trans
    ((Real.exp_le_exp.mpr (by linarith : logScale k ^ 8 / 4 ≤ logScale k ^ 8)).trans (fourierN_bounds k).1)
  exact_mod_cast hN
theorem good_degrees_reserved_groups
    (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
      AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
      (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J,
        (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
      a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5)
    (hcb : CenterBound) :
    ∃ K : ℕ, ∀ Y : ℕ, K ≤ Y → ∃ k : ℕ,
      Y ≤ k ∧ k ≤ 2 * Y ∧ 20 ≤ k ∧ 2048 * k ≤ fourierN k ∧
      ∃ G : Fin 128 → Finset ℕ,
        (∀ j, G j ⊆ unreservedPopulation (fourierN k) k) ∧
        (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧
        (∀ j, (∑ n ∈ G j, (n : ℝ) ^ k) <
          4 * ((fourierN k : ℝ) ^ (k + 1) / ((8192 : ℝ) * k))) ∧
        (∀ j, (reserveCount (fourierN k) k : ℝ) / 2 ≤
          (((reservedBases (fourierN k) k).filter (fun c =>
            ((c ^ k : ℕ) : ℝ) / 4 ≤ (representedResidues (G j) k (c ^ k)).card)).card : ℝ)) := by
  classical
  obtain ⟨K₁, hK₁⟩ := good_degrees_selected_groups hinput hcb
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp eventually_reserve_large
  refine ⟨max 20 (max K₁ K₂), ?_⟩
  intro Y hY
  obtain ⟨k, hkY, hk2Y, hgroups⟩ := hK₁ Y (by omega)
  have hk20 : 20 ≤ k := by omega
  have hlarge : 2048 * k ≤ fourierN k := hK₂ k (by omega)
  have hk0 : 0 < k := by omega
  have hreserve : (reservedBases (fourierN k) k).Nonempty :=
    reservedBases_nonempty (fourierN k) k hk0 (by omega)
  obtain ⟨G, hsub, hdisj, hspan, hgood⟩ := hgroups (reservedBases (fourierN k) k) hreserve
    (fun c hc => reservedBases_positive (fourierN k) k c hc)
  refine ⟨k, hkY, hk2Y, hk20, hlarge, G, hsub, hdisj, hspan, ?_⟩
  intro j
  simpa only [reservedBases_card] using hgood j
end E345Port
end
section
namespace E345Port
def reserveGroupSize (N k : ℕ) : ℕ := N / (512 * k)
theorem reserved_good_allocation (N k : ℕ) (G : Fin 128 → Finset ℕ)
    (hgood : ∀ j, (reserveCount N k : ℝ) / 2 ≤
      (((reservedBases N k).filter (fun c =>
        ((c ^ k : ℕ) : ℝ) / 4 ≤ (representedResidues (G j) k (c ^ k)).card)).card : ℝ)) :
    ∃ B : Fin 128 → Finset ℕ,
      (∀ j, B j ⊆ reservedBases N k) ∧
      (∀ j, (B j).card = reserveGroupSize N k) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      ∀ j c, c ∈ B j →
        ((c ^ k : ℕ) : ℝ) / 4 ≤ (representedResidues (G j) k (c ^ k)).card := by
  classical
  let F := fun j : Fin 128 => (reservedBases N k).filter (fun c =>
    ((c ^ k : ℕ) : ℝ) / 4 ≤ (representedResidues (G j) k (c ^ k)).card)
  have hF : ∀ j, Fintype.card (Fin 128) * reserveGroupSize N k ≤ (F j).card := by
    intro j
    have h := hgood j
    change (reserveCount N k : ℝ) / 2 ≤ ((F j).card : ℝ) at h
    have hR : (reserveCount N k : ℝ) ≤ 2 * ((F j).card : ℝ) := by linarith
    have hN : reserveCount N k ≤ 2 * (F j).card := by exact_mod_cast hR
    simp only [Fintype.card_fin, reserveCount, reserveGroupSize] at *
    omega
  obtain ⟨B, hsub, hcard, hdisj⟩ :=
    exists_disjoint_subsets_of_uniform_card F (reserveGroupSize N k) hF
  refine ⟨B, ?_, hcard, hdisj, ?_⟩
  · intro j c hc
    exact (Finset.mem_filter.mp (hsub j hc)).1
  · intro j c hc
    exact (Finset.mem_filter.mp (hsub j hc)).2
end E345Port
end
section
namespace E345Port
theorem reserved_augmentation_card_lower (N k : ℕ) (G B : Finset ℕ)
    (hk : 20 ≤ k) (hB : B ⊆ reservedBases N k) (hdisj : Disjoint G B)
    (hgood : ∀ b ∈ B,
      ((b ^ k : ℕ) : ℝ) / 4 ≤ (representedResidues G k (b ^ k)).card) :
    (B.card : ℝ) * (N : ℝ) ^ k / 16 ≤ (finitePowerSums (G ∪ B) k).card := by
  have hgrowth := finitePowerSums_union_growth G B k hdisj
    (fun b hb => (reservedBases_positive N k b (hB hb)).1)
  have hR : ((finitePowerSums G k).card : ℝ) +
      (∑ b ∈ B, ((representedResidues G k (b ^ k)).card : ℝ)) ≤
      (finitePowerSums (G ∪ B) k).card := by exact_mod_cast hgrowth
  have heach (b : ℕ) (hb : b ∈ B) :
      (N : ℝ) ^ k / 16 ≤ (representedResidues G k (b ^ k)).card := by
    have hp := reserved_power_lower N k b hk (hB hb)
    have hs := hgood b hb
    simp only [Nat.cast_pow] at hs
    linarith
  have hsum := Finset.sum_le_sum heach
  have hsum' : (B.card : ℝ) * (N : ℝ) ^ k / 16 ≤
      ∑ b ∈ B, ((representedResidues G k (b ^ k)).card : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_div_assoc] using hsum
  have hz : (0 : ℝ) ≤ (finitePowerSums G k).card := Nat.cast_nonneg _
  linarith
theorem reserveGroupSize_lower (N k : ℕ) (hk : 0 < k) (hN : 2048 * k ≤ N) :
    3 * (N : ℝ) / (2048 * (k : ℝ)) ≤ reserveGroupSize N k := by
  have h := reserveCount_lower N k hk hN
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have heq : (reserveCount N k : ℝ) = 512 * (reserveGroupSize N k : ℝ) := by
    simp only [reserveCount, reserveGroupSize, Nat.cast_mul, Nat.cast_ofNat]
  rw [heq] at h
  apply (div_le_iff₀ (by positivity)).mpr
  have h' := (div_le_iff₀ (show (0 : ℝ) < 4 * k by positivity)).mp h
  nlinarith
theorem selected_span_le_reserve_third (N k : ℕ) (hk : 0 < k)
    (hN : 2048 * k ≤ N) :
    4 * ((N : ℝ) ^ (k + 1) / ((8192 : ℝ) * k)) ≤
      (reserveGroupSize N k : ℝ) * (N : ℝ) ^ k / 3 := by
  have hs := reserveGroupSize_lower N k hk hN
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hmul := mul_le_mul_of_nonneg_right hs (show (0 : ℝ) ≤ (N : ℝ) ^ k by positivity)
  rw [pow_succ]
  calc
    4 * ((N : ℝ) ^ k * N / ((8192 : ℝ) * k)) =
        (3 * (N : ℝ) / (2048 * k) * (N : ℝ) ^ k) / 3 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right hmul (by norm_num)
theorem reserved_augmentation_span_upper (N k : ℕ) (G B : Finset ℕ)
    (hk : 0 < k) (hN : 2048 * k ≤ N) (hdisj : Disjoint G B)
    (hB : B ⊆ reservedBases N k) (hcard : B.card = reserveGroupSize N k)
    (hspan : (∑ n ∈ G, (n : ℝ) ^ k) <
      4 * ((N : ℝ) ^ (k + 1) / ((8192 : ℝ) * k))) :
    (∑ n ∈ G ∪ B, (n : ℝ) ^ k) <
      (4 : ℝ) / 3 * (reserveGroupSize N k : ℝ) * (N : ℝ) ^ k := by
  have hG := hspan.trans_le (selected_span_le_reserve_third N k hk hN)
  have hBsum : (∑ n ∈ B, (n : ℝ) ^ k) ≤
      (reserveGroupSize N k : ℝ) * (N : ℝ) ^ k := by
    calc
      (∑ n ∈ B, (n : ℝ) ^ k) ≤ ∑ _n ∈ B, (N : ℝ) ^ k := by
        apply Finset.sum_le_sum
        intro n hn
        exact pow_le_pow_left₀ (Nat.cast_nonneg n)
          (by exact_mod_cast (reservedBases_positive N k n (hB hn)).2) k
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, hcard]
  rw [Finset.sum_union hdisj]
  linarith
end E345Port
end
section
namespace E345Port
def auxiliaryPair (j : Fin 128) : Finset ℕ := {2 * j.val + 2, 2 * j.val + 3}
theorem auxiliaryPair_subset (j : Fin 128) : auxiliaryPair j ⊆ Finset.Icc 2 257 := by
  intro n hn
  have hj := j.isLt
  simp only [auxiliaryPair, Finset.mem_insert, Finset.mem_singleton] at hn
  apply Finset.mem_Icc.mpr
  omega
theorem auxiliaryPair_disjoint (i j : Fin 128) (hij : i ≠ j) :
    Disjoint (auxiliaryPair i) (auxiliaryPair j) := by
  apply Finset.disjoint_left.mpr
  intro n hi hj
  simp only [auxiliaryPair, Finset.mem_insert, Finset.mem_singleton] at hi hj
  have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
  omega
theorem auxiliaryPair_powers_coprime (j : Fin 128) (k : ℕ) :
    Nat.Coprime ((2 * j.val + 2) ^ k) ((2 * j.val + 3) ^ k) := by
  apply Nat.Coprime.pow k k
  rw [Nat.coprime_iff_gcd_eq_one]
  have heq : 2 * j.val + 3 = 1 + (2 * j.val + 2) := by omega
  rw [heq, Nat.gcd_add_self_right, Nat.gcd_one_right]
theorem self_power_mem_finitePowerSums {G : Finset ℕ} {b : ℕ} (hb : b ∈ G) (k : ℕ) :
    b ^ k ∈ finitePowerSums G k := by
  apply Finset.mem_image.mpr
  refine ⟨{b}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hb), ?_⟩
  simp
theorem auxiliaryPair_no_proper_progression (G : Finset ℕ) (j : Fin 128) (k d a : ℕ)
    (h : ∀ n ∈ finitePowerSums (G ∪ auxiliaryPair j) k, n % d = a % d) : d = 1 := by
  have hzero := h 0 (zero_mem_finitePowerSums _ _)
  have hleft := h _ (self_power_mem_finitePowerSums
    (show 2 * j.val + 2 ∈ G ∪ auxiliaryPair j by simp [auxiliaryPair]) k)
  have hright := h _ (self_power_mem_finitePowerSums
    (show 2 * j.val + 3 ∈ G ∪ auxiliaryPair j by simp [auxiliaryPair]) k)
  have hl : d ∣ (2 * j.val + 2) ^ k := Nat.dvd_of_mod_eq_zero (hleft.trans hzero.symm)
  have hr : d ∣ (2 * j.val + 3) ^ k := Nat.dvd_of_mod_eq_zero (hright.trans hzero.symm)
  have hg := Nat.dvd_gcd hl hr
  rw [(auxiliaryPair_powers_coprime j k).gcd_eq_one] at hg
  exact Nat.dvd_one.mp hg
theorem reservedBases_auxiliary_disjoint (N k : ℕ) (hk : 20 ≤ k) (hN : 2048 * k ≤ N) :
    Disjoint (reservedBases N k) (Finset.Icc 2 257) := by
  apply Finset.disjoint_left.mpr
  intro n hn ha
  have hU := unreservedEndpoint_ge_three_quarters N k (by omega)
  have hnU : (unreservedEndpoint N k : ℝ) < n := by
    exact_mod_cast reservedBases_above_unreserved N k n hn
  have hnA : (n : ℝ) ≤ 257 := by exact_mod_cast (Finset.mem_Icc.mp ha).2
  have hNk : (2048 : ℝ) * k ≤ N := by exact_mod_cast hN
  have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hk
  linarith
theorem auxiliaryPair_span_le (N k : ℕ) (j : Fin 128) (hk : 2 ≤ k) (hN : 514 ≤ N) :
    (∑ n ∈ auxiliaryPair j, (n : ℝ) ^ k) ≤ (N : ℝ) ^ k / 2 := by
  have heach (n : ℕ) (hn : n ∈ auxiliaryPair j) : (n : ℝ) ^ k ≤ (N : ℝ) ^ k / 4 := by
    have hn257 := (Finset.mem_Icc.mp (auxiliaryPair_subset j hn)).2
    have hnN : (2 : ℝ) * n ≤ N := by exact_mod_cast (show 2 * n ≤ N by omega)
    have hp := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 * n by positivity) hnN k
    have hfour : (4 : ℝ) ≤ 2 ^ k := by
      convert! (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hk) using 1
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hfour (show (0 : ℝ) ≤ (n : ℝ) ^ k by positivity)
    rw [mul_pow] at hp
    linarith
  have hs := Finset.sum_le_sum heach
  have hc : (auxiliaryPair j).card = 2 := by simp [auxiliaryPair]
  simp only [Finset.sum_const, nsmul_eq_mul, hc, Nat.cast_ofNat] at hs
  linarith
end E345Port
end
section
namespace E345Port
theorem good_degrees_augmented_groups
    (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
      AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
      (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J,
        (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
      a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5)
    (hcb : CenterBound) :
    ∃ K : ℕ, ∀ Y : ℕ, K ≤ Y → ∃ k : ℕ,
      Y ≤ k ∧ k ≤ 2 * Y ∧ 20 ≤ k ∧ 2048 * k ≤ fourierN k ∧
      ∃ H : Fin 128 → Finset ℕ,
        (∀ j, H j ⊆ Finset.Icc 1 (fourierN k)) ∧
        (∀ i j, i ≠ j → Disjoint (H i) (H j)) ∧
        (∀ j, Disjoint (H j) (Finset.Icc 2 257)) ∧
        (∀ j, (reserveGroupSize (fourierN k) k : ℝ) * (fourierN k : ℝ) ^ k / 16 ≤
          (finitePowerSums (H j) k).card) ∧
        (∀ j, (∑ n ∈ H j, (n : ℝ) ^ k) <
          (4 : ℝ) / 3 * (reserveGroupSize (fourierN k) k : ℝ) * (fourierN k : ℝ) ^ k) := by
  classical
  obtain ⟨K, hK⟩ := good_degrees_reserved_groups hinput hcb
  refine ⟨K, ?_⟩
  intro Y hY
  obtain ⟨k, hkY, hk2Y, hk20, hlarge, G, hGsub, hGdisj, hGspan, hgood⟩ := hK Y hY
  obtain ⟨B, hBsub, hBcard, hBdisj, hBgood⟩ := reserved_good_allocation (fourierN k) k G hgood
  have hcross (i j : Fin 128) : Disjoint (G i) (B j) :=
    (reservedBases_disjoint (fourierN k) k).symm.mono (hGsub i) (hBsub j)
  refine ⟨k, hkY, hk2Y, hk20, hlarge, (fun j => G j ∪ B j), ?_, ?_, ?_, ?_, ?_⟩
  · intro j n hn
    rcases Finset.mem_union.mp hn with hn | hn
    · have h := (mem_unreservedPopulation (fourierN k) k n).mp (hGsub j hn)
      apply Finset.mem_Icc.mpr
      exact ⟨by omega, h.1.trans (Nat.sub_le _ _)⟩
    · have h := reservedBases_positive (fourierN k) k n (hBsub j hn)
      exact Finset.mem_Icc.mpr ⟨h.1, h.2⟩
  · intro i j hij
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hGdisj i j hij, hcross i j⟩, ⟨(hcross j i).symm, hBdisj i j hij⟩⟩
  · intro j
    apply Finset.disjoint_left.mpr
    intro n hn ha
    rcases Finset.mem_union.mp hn with hn | hn
    · exact (Finset.mem_sdiff.mp (hGsub j hn)).2 ha
    · exact (Finset.disjoint_left.mp (reservedBases_auxiliary_disjoint
        (fourierN k) k hk20 hlarge)) (hBsub j hn) ha
  · intro j
    have h := reserved_augmentation_card_lower (fourierN k) k (G j) (B j)
      hk20 (hBsub j) (hcross j j) (hBgood j)
    simpa only [hBcard] using h
  · intro j
    exact reserved_augmentation_span_upper (fourierN k) k (G j) (B j)
      (by omega) hlarge (hcross j j) (hBsub j) (hBcard j) (hGspan j)
end E345Port
end
section
namespace E345Port
theorem good_degrees_gcd_one_groups
    (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
      AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
      (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J,
        (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
      a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5)
    (hcb : CenterBound) :
    ∃ K : ℕ, ∀ Y : ℕ, K ≤ Y → ∃ k : ℕ,
      Y ≤ k ∧ k ≤ 2 * Y ∧ 20 ≤ k ∧ 2048 * k ≤ fourierN k ∧
      ∃ J : Fin 128 → Finset ℕ,
        (∀ j, J j ⊆ Finset.Icc 1 (fourierN k)) ∧
        (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧
        (∀ j, (reserveGroupSize (fourierN k) k : ℝ) * (fourierN k : ℝ) ^ k / 16 ≤
          (finitePowerSums (J j) k).card) ∧
        (∀ j, (∑ n ∈ J j, (n : ℝ) ^ k) <
          2 * (reserveGroupSize (fourierN k) k : ℝ) * (fourierN k : ℝ) ^ k) ∧
        (∀ (j : Fin 128) (d a : ℕ),
          (∀ n ∈ finitePowerSums (J j) k, n % d = a % d) → d = 1) := by
  classical
  obtain ⟨K, hK⟩ := good_degrees_augmented_groups hinput hcb
  refine ⟨K, ?_⟩
  intro Y hY
  obtain ⟨k, hkY, hk2Y, hk20, hlarge, H, hsub, hdisj, havoid, hcard, hspan⟩ := hK Y hY
  have hcross (i j : Fin 128) : Disjoint (H i) (auxiliaryPair j) :=
    (havoid i).mono_right (auxiliaryPair_subset j)
  have hN : 514 ≤ fourierN k := by omega
  have hs : 1 ≤ reserveGroupSize (fourierN k) k := by
    unfold reserveGroupSize
    apply (Nat.le_div_iff_mul_le (show 0 < 512 * k by omega)).mpr
    omega
  refine ⟨k, hkY, hk2Y, hk20, hlarge, (fun j => H j ∪ auxiliaryPair j), ?_, ?_, ?_, ?_, ?_⟩
  · intro j n hn
    rcases Finset.mem_union.mp hn with hn | hn
    · exact hsub j hn
    · have hp := Finset.mem_Icc.mp (auxiliaryPair_subset j hn)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i j hij
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hdisj i j hij, hcross i j⟩, ⟨(hcross j i).symm, auxiliaryPair_disjoint i j hij⟩⟩
  · intro j
    have hc : ((finitePowerSums (H j) k).card : ℝ) ≤
        (finitePowerSums (H j ∪ auxiliaryPair j) k).card := by
      exact_mod_cast Finset.card_le_card (finitePowerSums_mono
        (show H j ⊆ H j ∪ auxiliaryPair j from Finset.subset_union_left) k)
    exact (hcard j).trans hc
  · intro j
    rw [Finset.sum_union (hcross j j)]
    have ha := auxiliaryPair_span_le (fourierN k) k j (by omega) hN
    have hsR : (1 : ℝ) ≤ reserveGroupSize (fourierN k) k := by exact_mod_cast hs
    have hmul := mul_le_mul_of_nonneg_right hsR
      (show (0 : ℝ) ≤ (fourierN k : ℝ) ^ k by positivity)
    have hh := hspan j
    have ht : (0 : ℝ) ≤ (reserveGroupSize (fourierN k) k : ℝ) * (fourierN k : ℝ) ^ k := by
      positivity
    linarith
  · intro j d a h
    exact auxiliaryPair_no_proper_progression (H j) j k d a h
end E345Port
end
section
namespace E345Port
theorem finitePowerSums_le_span (G : Finset ℕ) (k m : ℕ)
    (hm : m ∈ finitePowerSums G k) : m ≤ ∑ n ∈ G, n ^ k := by
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hm
  exact Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hS)
theorem finitePowerSums_subset_interval (G : Finset ℕ) (k l : ℕ)
    (hspan : (∑ n ∈ G, n ^ k) ≤ l) :
    finitePowerSums G k ⊆ Finset.Icc 0 l := by
  intro m hm
  exact Finset.mem_Icc.mpr ⟨Nat.zero_le m, (finitePowerSums_le_span G k m hm).trans hspan⟩
theorem representedUpTo_of_group_sums {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ι → Finset ℕ) (k N : ℕ) (hsub : ∀ i, H i ⊆ Finset.Icc 1 N)
    (hdisj : ∀ i j, i ≠ j → Disjoint (H i) (H j))
    (a : ι → ℕ) (ha : ∀ i, a i ∈ finitePowerSums (H i) k) :
    representedUpTo k N (∑ i, a i) := by
  classical
  have hex : ∀ i, ∃ S : Finset ℕ, S ⊆ H i ∧ (∑ n ∈ S, n ^ k) = a i := by
    intro i
    obtain ⟨S, hS, heq⟩ := Finset.mem_image.mp (ha i)
    exact ⟨S, Finset.mem_powerset.mp hS, heq⟩
  choose S hS hsum using hex
  have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι) : Set ι) S := by
    intro i _ j _ hij
    exact (hdisj i j hij).mono (hS i) (hS j)
  refine ⟨Finset.univ.biUnion S, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, _, hni⟩ := Finset.mem_biUnion.mp hn
    exact Finset.mem_Icc.mp (hsub i (hS i hni))
  · rw [Finset.sum_biUnion hpair]
    exact Finset.sum_congr rfl (fun i _ => hsum i)
end E345Port
end
section
namespace E345Port
open scoped Pointwise
theorem mem_indexed_sumset {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A : ι → Finset ℕ) (m : ℕ) :
    m ∈ ∑ i ∈ I, A i ↔
      ∃ f : ι → ℕ, (∀ i ∈ I, f i ∈ A i) ∧ ∑ i ∈ I, f i = m := by
  change m ∈ ((∑ i ∈ I, A i : Finset ℕ) : Set ℕ) ↔ _
  rw [Finset.coe_sum, Set.mem_finsetSum]
  constructor
  · rintro ⟨f, hf, hsum⟩
    exact ⟨f, fun i hi => hf hi, hsum⟩
  · rintro ⟨f, hf, hsum⟩
    exact ⟨f, fun hi => hf _ hi, hsum⟩
theorem indexed_sumset_nonempty {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A : ι → Finset ℕ) (hA : ∀ i ∈ I, (A i).Nonempty) :
    (∑ i ∈ I, A i).Nonempty := by
  classical
  have hex : ∀ i, ∃ a : ℕ, i ∈ I → a ∈ A i := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨a, ha⟩ := hA i hi
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  choose f hf using hex
  exact ⟨∑ i ∈ I, f i, (mem_indexed_sumset I A _).mpr ⟨f, hf, rfl⟩⟩
theorem indexed_sumset_bound {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A : ι → Finset ℕ) (L : ι → ℕ)
    (hA : ∀ i ∈ I, A i ⊆ Finset.Icc 0 (L i)) :
    (∑ i ∈ I, A i) ⊆ Finset.Icc 0 (∑ i ∈ I, L i) := by
  intro m hm
  obtain ⟨f, hf, rfl⟩ := (mem_indexed_sumset I A m).mp hm
  apply Finset.mem_Icc.mpr
  exact ⟨Nat.zero_le _, Finset.sum_le_sum (fun i hi => (Finset.mem_Icc.mp (hA i hi (hf i hi))).2)⟩
theorem indexed_sumset_card_lower {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A : ι → Finset ℕ) (hA : ∀ i ∈ I, (A i).Nonempty) :
    (∑ i ∈ I, ((A i).card - 1)) + 1 ≤ (∑ i ∈ I, A i).card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hAi := hA i (Finset.mem_insert_self _ _)
    have hrest : ∀ j ∈ I, (A j).Nonempty := fun j hj => hA j (Finset.mem_insert_of_mem hj)
    have hI := indexed_sumset_nonempty I A hrest
    have hstep := cauchy_davenport_add_of_linearOrder_isCancelAdd hAi hI
    have hrec := ih hrest
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hpos := Finset.card_pos.mpr hAi
    omega
end E345Port
end
section
namespace E345Port
open scoped Pointwise
theorem endpoint_extension_card_growth (A S : Finset ℕ) (q : ℕ) (hq : 0 < q)
    (hA : A ⊆ S) (htranslate : A.image (fun a => a + q) ⊆ S) :
    A.card + (naturalResidueImage S q).card ≤ S.card := by
  classical
  let R := naturalResidueImage S q
  have hex : ∀ r : R, ∃ n : ℕ, n ∈ S ∧ n ∉ A ∧ (n : ZMod q) = r.val := by
    intro r
    by_cases hr : r.val ∈ naturalResidueImage A q
    · obtain ⟨n, hn, hnot, hcast⟩ := exists_new_residue_endpoint A q hq r.val hr
      exact ⟨n, htranslate hn, hnot, hcast⟩
    · obtain ⟨n, hn, hcast⟩ := Finset.mem_image.mp r.prop
      refine ⟨n, hn, ?_, hcast⟩
      intro hnA
      exact hr (Finset.mem_image.mpr ⟨n, hnA, hcast⟩)
  choose f hf using hex
  let D := S \ A
  have hmem (r : R) : f r ∈ D := Finset.mem_sdiff.mpr ⟨(hf r).1, (hf r).2.1⟩
  let g : R → D := fun r => ⟨f r, hmem r⟩
  have hg : Function.Injective g := by
    intro r s hrs
    apply Subtype.ext
    have hfs : f r = f s := congrArg Subtype.val hrs
    exact (hf r).2.2.symm.trans ((congrArg (fun n : ℕ => (n : ZMod q)) hfs).trans (hf s).2.2)
  have hc : R.card ≤ D.card := Finset.card_le_card_of_injective hg
  have hd : D.card + A.card = S.card := Finset.card_sdiff_add_card_eq_card hA
  change A.card + R.card ≤ S.card
  omega
end E345Port
end
section
namespace E345Port
theorem fiber_card_defect_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) (b : β) (d : ℕ)
    (hb : b ∈ S.image f) (hf : ∀ c ∈ S.image f, (S.filter (fun a => f a = c)).card ≤ d) :
    S.card + d ≤ (S.filter (fun a => f a = b)).card + (S.image f).card * d := by
  classical
  let R := S.image f
  have hsum : S.card = (S.filter (fun a => f a = b)).card +
      ∑ c ∈ R.erase b, (S.filter (fun a => f a = c)).card := by
    rw [Finset.card_eq_sum_card_image f S]
    exact (Finset.add_sum_erase R (fun c => (S.filter (fun a => f a = c)).card) hb).symm
  have hrest : (∑ c ∈ R.erase b, (S.filter (fun a => f a = c)).card) ≤ (R.erase b).card * d := by
    calc
      _ ≤ ∑ _c ∈ R.erase b, d := Finset.sum_le_sum (fun c hc => hf c (Finset.mem_of_mem_erase hc))
      _ = _ := by simp
  calc
    S.card + d ≤ (S.filter (fun a => f a = b)).card + ((R.erase b).card * d + d) := by omega
    _ = (S.filter (fun a => f a = b)).card + ((R.erase b).card + 1) * d := by ring
    _ = _ := by rw [Finset.card_erase_add_one hb]
theorem image_filter_preimage {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : β → γ) (c : γ) :
    (S.filter (fun a => g (f a) = c)).image f = (S.image f).filter (fun b => g b = c) := by
  ext b
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, hga⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, hga⟩
  · rintro ⟨⟨a, ha, rfl⟩, hga⟩
    exact ⟨a, ⟨ha, hga⟩, rfl⟩
theorem fiber_card_le_preimage_card {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : β → γ) (c : γ) :
    ((S.image f).filter (fun b => g b = c)).card ≤ (S.filter (fun a => g (f a) = c)).card := by
  rw [← image_filter_preimage]
  exact Finset.card_image_le
end E345Port
end
section
open Function AddAction
open scoped Pointwise
namespace Finset
variable {ι α : Type*}
section AddGroup
variable [AddGroup α] [DecidableEq α] {s t : Finset α} {a : α}
instance (s : Finset α) : DecidablePred (· ∈ stabilizer α (s : Set α)) :=
  fun a ↦ decidable_of_iff (a ∈ stabilizer α s) (by simp)
def addStab (s : Finset α) : Finset α := {a ∈ s - s | (a +ᵥ s) = s}
@[simp]
lemma mem_addStab (hs : s.Nonempty) : a ∈ s.addStab ↔ (a +ᵥ s) = s := by
  rw [addStab, mem_filter, mem_sub, and_iff_right_of_imp]
  obtain ⟨b, hb⟩ := hs
  exact fun h ↦ ⟨_, by rw [← h]; exact vadd_mem_vadd_finset hb, _, hb, add_sub_cancel_right _ _⟩
lemma addStab_subset_sub_right (ha : a ∈ s) : s.addStab ⊆ s - {a} := by
  refine fun b hb ↦ mem_sub.2 ⟨_, ?_, _, mem_singleton_self _, add_sub_cancel_right _ _⟩
  rw [mem_addStab ⟨a, ha⟩] at hb
  rw [← hb]
  exact vadd_mem_vadd_finset ha
@[simp]
lemma coe_addStab (hs : s.Nonempty) : (s.addStab : Set α) = stabilizer α (s : Set α) := by
  ext; simp [mem_addStab hs]
lemma mem_addStab_iff_subset_vadd_finset (hs : s.Nonempty) : a ∈ s.addStab ↔ s ⊆ (a +ᵥ s) := by
  rw [← mem_coe, coe_addStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_subset_vadd_finset]
lemma mem_addStab_iff_vadd_finset_subset (hs : s.Nonempty) : a ∈ s.addStab ↔ (a +ᵥ s) ⊆ s := by
  rw [← mem_coe, coe_addStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_vadd_finset_subset]
lemma mem_addStab' (hs : s.Nonempty) : a ∈ s.addStab ↔ ∀ ⦃b⦄, b ∈ s → (a +ᵥ b) ∈ s := by
  rw [← mem_coe, coe_addStab hs, SetLike.mem_coe, stabilizer_coe_finset, mem_stabilizer_finset']
@[simp]
lemma addStab_empty : addStab (∅ : Finset α) = ∅ := by simp [addStab]
lemma Nonempty.of_addStab : s.addStab.Nonempty → s.Nonempty := by
  simp_rw [nonempty_iff_ne_empty, not_imp_not]; rintro rfl; exact addStab_empty
@[simp]
lemma zero_mem_addStab : (0 : α) ∈ s.addStab ↔ s.Nonempty :=
  ⟨fun h ↦ Nonempty.of_addStab ⟨_, h⟩, fun h ↦ (mem_addStab h).2 <| zero_vadd _ _⟩
protected theorem Nonempty.zero_mem_addStab (h : s.Nonempty) : (0 : α) ∈ s.addStab := zero_mem_addStab.2 h
lemma Nonempty.addStab (h : s.Nonempty) : s.addStab.Nonempty := ⟨_, h.zero_mem_addStab⟩
lemma Nonempty.addStab_nontrivial (h : s.Nonempty) : s.addStab.Nontrivial ↔ s.addStab ≠ 0 :=
  nontrivial_iff_ne_singleton h.zero_mem_addStab
lemma subset_addStab_add_left (ht : t.Nonempty) : s.addStab ⊆ (s + t).addStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  simp_rw [subset_iff, mem_addStab hs, mem_addStab (hs.add ht)]
  rintro a h
  rw [← vadd_add_assoc, h]
@[simp]
lemma addStab_add (s : Finset α) : s.addStab + s = s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact add_empty _
  · simp only [← coe_inj, hs, coe_add, coe_addStab, stabilizer_add_self]
lemma add_subset_right_iff (ht : t.Nonempty) : s + t ⊆ t ↔ s ⊆ t.addStab := by
  simp_rw [← vadd_eq_add, ← biUnion_vadd_finset, biUnion_subset,
    ← mem_addStab_iff_vadd_finset_subset ht, subset_iff]
lemma vadd_addStab (ha : a ∈ s.addStab) : (a +ᵥ s.addStab) = s.addStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← mem_coe, coe_addStab hs, SetLike.mem_coe] at ha
  rw [← coe_inj, coe_vadd_finset, coe_addStab hs, vadd_coe_set ha]
@[simp]
lemma addStab_add_addStab (s : Finset α) : s.addStab + s.addStab = s.addStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · simp_rw [← vadd_eq_add, ← biUnion_vadd_finset, biUnion_congr rfl fun _ ↦ vadd_addStab,
      ← sup_eq_biUnion, sup_const hs.addStab]
lemma inter_addStab_subset_addStab_union : s.addStab ∩ t.addStab ⊆ (s ∪ t).addStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  intro x hx
  rw [mem_addStab (hs.mono subset_union_left), vadd_finset_union,
    (mem_addStab hs).mp (mem_of_mem_inter_left hx),
    (mem_addStab ht).mp (mem_of_mem_inter_right hx)]
end AddGroup
variable [AddCommGroup α] [DecidableEq α] {s t : Finset α} {a : α}
lemma subset_addStab_add_right (hs : s.Nonempty) : t.addStab ⊆ (s + t).addStab := by
  rw [add_comm]; exact subset_addStab_add_left hs
@[simp]
lemma add_addStab (s : Finset α) : s + s.addStab = s := by rw [add_comm]; exact addStab_add _
lemma vadd_finset_addStab_subset (ha : a ∈ s) : (a +ᵥ s.addStab) ⊆ s :=
  (vadd_finset_subset_vadd ha).trans s.add_addStab.subset
lemma add_subset_left_iff (hs : s.Nonempty) : s + t ⊆ s ↔ t ⊆ s.addStab := by
  rw [add_comm, add_subset_right_iff hs]
@[simp]
lemma addStab_vadd (a : α) (s : Finset α) : (a +ᵥ s).addStab = s.addStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [← coe_inj, coe_addStab hs, coe_addStab hs.vadd_finset, stabilizer_coe_finset,
    stabilizer_coe_finset, stabilizer_vadd_eq_right]
lemma addStab_image_coe_quotient (hs : s.Nonempty) :
    (s.image (↑) : Finset (α ⧸ stabilizer α (s : Set α))).addStab = 0 := by
  simp_rw [← coe_inj, coe_addStab (hs.image _), coe_image, coe_zero]
  rw [stabilizer_image_coe_quotient, AddSubgroup.coe_bot, Set.singleton_zero]
lemma preimage_image_quotientMk_stabilizer_eq_add_addStab (ht : t.Nonempty) (s : Finset α) :
    QuotientAddGroup.mk ⁻¹' (Set.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s) = s + t.addStab := by
  rw [QuotientAddGroup.preimage_image_mk_eq_add, coe_addStab ht, stabilizer_coe_finset]
lemma preimage_image_quotientMk_addStabilizer (s : Finset α) :
    QuotientAddGroup.mk ⁻¹' (Set.image ((↑) : α → α ⧸ stabilizer α (s : Set α)) s) = s := by
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [preimage_image_quotientMk_stabilizer_eq_add_addStab hs s, ← coe_add, add_addStab]
lemma pairwiseDisjoint_vadd_finset_addStab (s : Finset α) :
    (Set.range fun a : α ↦ (a +ᵥ s.addStab)).PairwiseDisjoint id := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  simp only [onFun, id_eq]
  simp_rw [← disjoint_coe, ← coe_injective.ne_iff, coe_vadd_finset, coe_addStab hs]
  exact fun h ↦ isBlock_addSubgroup h
lemma disjoint_vadd_finset_addStab_add_addStab :
    ¬(a +ᵥ s.addStab) ⊆ t + s.addStab → Disjoint (a +ᵥ s.addStab) (t + s.addStab) := by
  simp_rw [@not_imp_comm (_ ≤ _), ← vadd_eq_add, ← biUnion_vadd_finset, disjoint_biUnion_right,
    Classical.not_forall]
  rintro ⟨b, hb, h⟩
  rw [s.pairwiseDisjoint_vadd_finset_addStab.eq (Set.mem_range_self _) (Set.mem_range_self _) h]
  exact subset_biUnion_of_mem (· +ᵥ addStab s) hb
lemma card_addStab_dvd_card_add_addStab (s t : Finset α) : #t.addStab ∣ #(s + t.addStab) :=
  card_dvd_card_vadd_right <|
    t.pairwiseDisjoint_vadd_finset_addStab.subset <| Set.image_subset_range _ _
private def fintypeStabilizerOfAddStab (hs : s.Nonempty) : Fintype (stabilizer α s) where
  elems := s.addStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_addStab hs).1, Subtype.map_injective _ injective_id⟩
  complete a := mem_map.2
    ⟨⟨_, (mem_addStab hs).2 a.2⟩, mem_attach _ ⟨_, (mem_addStab hs).2 a.2⟩, Subtype.ext rfl⟩
lemma card_addStab_dvd_card_addStab (hs : s.Nonempty) (h : s.addStab ⊆ t.addStab) :
    #s.addStab ∣ #t.addStab := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  rw [← coe_subset, coe_addStab hs, coe_addStab ht, SetLike.coe_subset_coe] at h
  let : Fintype (stabilizer α s) := fintypeStabilizerOfAddStab hs
  let : Fintype (stabilizer α t) := fintypeStabilizerOfAddStab ht
  convert! AddSubgroup.card_dvd_of_le h using 1
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(s.addStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_addStab hs).1, Subtype.map_injective _ injective_id⟩)
    simp
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(t.addStab.attach.map
      ⟨Subtype.map id fun _ ↦ (mem_addStab ht).1, Subtype.map_injective _ injective_id⟩)
    simp
lemma card_addStab_add_card_image_coe' (s t : Finset α)
    [DecidableEq (α ⧸ stabilizer α (t : Set α))] :
    #t.addStab * #(Finset.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s) = #(s + t.addStab) := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientAddGroup.preimageMkEquivAddSubgroupProdSet _ (Set.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s)
  have that : ↥(stabilizer α (t : Set α)) = ↥t.addStab := by
    rw [← SetLike.coe_sort_coe, ← coe_addStab ht, Finset.coe_sort_coe]
  have temp := this.trans ((Equiv.cast that).prodCongr (Equiv.refl _))
  rw [preimage_image_quotientMk_stabilizer_eq_add_addStab ht] at temp
  simpa only [coe_sort_coe, ← coe_add, Fintype.card_prod, Fintype.card_coe, Fintype.card_ofFinset,
    toFinset_coe, mem_image, Set.mem_image, mem_coe, forall_const, eq_comm]
    using Fintype.card_congr temp
lemma card_add_card_eq_addStab_card_add_coe (s t : Finset α) :
    #(s + t) = #(s + t).addStab * #(Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s + t) : Set α)) (s + t)) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientAddGroup.preimageMkEquivAddSubgroupProdSet _ <|
    Set.image ((↑) : α → α ⧸ stabilizer α (↑(s + t) : Set α)) ↑(s + t)
  have that : ↥(stabilizer α (↑(s + t) : Set α)) = ↥(s + t).addStab := by
    rw [← SetLike.coe_sort_coe, ← coe_addStab (hs.add ht), Finset.coe_sort_coe]
  have temp := this.trans <| (Equiv.cast that).prodCongr (Equiv.refl _)
  rw [preimage_image_quotientMk_addStabilizer] at temp
  simpa [-coe_add] using Fintype.card_congr temp
end Finset
end
section
open Function AddAction
open scoped Pointwise
variable {α : Type*} [AddCommGroup α] [DecidableEq α] {s s' t t' C : Finset α} {a b : α}
namespace Finset
lemma addStab_add_ssubset_addStab (hs₁ : (s ∩ (a +ᵥ C.addStab)).Nonempty)
    (ht₁ : (t ∩ (b +ᵥ C.addStab)).Nonempty) (hab : ¬((a + b) +ᵥ C.addStab) ⊆ s + t) :
    (s ∩ (a +ᵥ C.addStab) + (t ∩ (b +ᵥ C.addStab))).addStab ⊂ C.addStab := by
  have hCne : C.Nonempty := by
    contrapose! hab
    simp only [hab, addStab_empty, vadd_finset_empty, empty_subset]
  obtain ⟨x, hx⟩ := hs₁
  obtain ⟨y, hy⟩ := ht₁
  obtain ⟨c, hc, hac⟩ := mem_vadd_finset.mp (mem_of_mem_inter_right hx)
  obtain ⟨d, hd, had⟩ := mem_vadd_finset.mp (mem_of_mem_inter_right hy)
  have hsubset : (s ∩ (a +ᵥ C.addStab) + (t ∩ (b +ᵥ C.addStab))).addStab ⊆ C.addStab := by
    have hxymem : x + y ∈ s ∩ (a +ᵥ C.addStab) + (t ∩ (b +ᵥ C.addStab)) := add_mem_add hx hy
    apply subset_trans (addStab_subset_sub_right hxymem)
    have : s ∩ (a +ᵥ C.addStab) + (t ∩ (b +ᵥ C.addStab)) ⊆ ((x + y) +ᵥ C.addStab) := by
      apply subset_trans (add_subset_add inter_subset_right inter_subset_right)
      rw [vadd_add_vadd_comm]
      rw [← hac, ← had, vadd_add_vadd_comm, vadd_assoc]
      apply vadd_finset_subset_vadd_finset
      rw [← vadd_vadd]
      rw [add_subset_iff]
      intro x hx y hy
      rw [vadd_addStab hd, vadd_addStab hc, mem_addStab hCne, ← vadd_vadd,
        (mem_addStab hCne).mp hy, (mem_addStab hCne).mp hx]
    apply subset_trans (sub_subset_sub_right this) _
    simp [singleton_add, sub_eq_neg_add, vadd_vadd, add_assoc]
  have : ((a + b) +ᵥ C.addStab) = ((a + c + (b + d)) +ᵥ C.addStab) := by
    rw [vadd_eq_iff_eq_neg_vadd, ← vadd_assoc, vadd_eq_add, add_assoc, add_comm c _, ← add_assoc, ←
      add_assoc, ← add_assoc, add_assoc _ a b, neg_add_cancel (a + b), zero_add, ← vadd_eq_add,
      vadd_assoc, vadd_addStab hc, vadd_addStab hd]
  have hsub : s ∩ (a +ᵥ C.addStab) + (t ∩ (b +ᵥ C.addStab)) ⊆ ((a + b) +ᵥ C.addStab) := by
    apply subset_trans (add_subset_add inter_subset_right inter_subset_right)
    simp only [vadd_add_vadd_comm, addStab_add_addStab, subset_refl]
  have hxy : x + y ∈ s ∩ (a +ᵥ C.addStab) + (t ∩ (b +ᵥ C.addStab)) := add_mem_add hx hy
  rw [this] at hsub
  rw [this] at hab
  obtain ⟨z, hz, hzst⟩ := not_subset.1 hab
  obtain ⟨w, hw, hwz⟩ := mem_vadd_finset.mp hz
  refine (Finset.ssubset_iff_of_subset hsubset).mpr ⟨w, hw, ?_⟩
  rw [mem_addStab' ⟨x + y, hxy⟩]
  push Not
  refine ⟨a + c + (b + d), by simp_all, ?_⟩
  rw [vadd_eq_add, add_comm w, ← vadd_eq_add (b := w), hwz]
  exact notMem_mono (add_subset_add inter_subset_left inter_subset_left) hzst
lemma addStab_union (hs₁ : (s ∩ (a +ᵥ C.addStab)).Nonempty) (ht₁ : (t ∩ (b +ᵥ C.addStab)).Nonempty)
    (hab : ¬((a + b) +ᵥ C.addStab) ⊆ s + t)
    (hC : Disjoint C (s ∩ (a +ᵥ C.addStab) + (t ∩ (b +ᵥ C.addStab)))) :
    (C ∪ (s ∩ (a +ᵥ C.addStab) + (t ∩ (b +ᵥ C.addStab)))).addStab =
      (s ∩ (a +ᵥ C.addStab) + (t ∩ (b +ᵥ C.addStab))).addStab := by
  obtain rfl | hCne := C.eq_empty_or_nonempty
  · simp
  refine
    ((subset_inter (addStab_add_ssubset_addStab hs₁ ht₁ hab).subset Subset.rfl).trans
          inter_addStab_subset_addStab_union).antisymm'
      fun x hx => ?_
  replace hx := (mem_addStab <| (hs₁.add ht₁).mono subset_union_right).mp hx
  rw [vadd_finset_union] at hx
  suffices hxC : x ∈ C.addStab by
    rw [(mem_addStab hCne).mp hxC] at hx
    rw [mem_addStab_iff_subset_vadd_finset (hs₁.add ht₁)]
    exact hC.symm.left_le_of_le_sup_left (le_sup_right.trans hx.ge)
  rw [mem_addStab_iff_vadd_finset_subset hCne]
  obtain h | h := disjoint_or_nonempty_inter (x +ᵥ C) (s ∩ (a +ᵥ C.addStab) + (t ∩ (b +ᵥ C.addStab)))
  · exact h.left_le_of_le_sup_right (le_sup_left.trans_eq hx)
  have hUn :
    ((C.biUnion fun y => (x +ᵥ (y +ᵥ C.addStab))) ∩
        (s ∩ (a +ᵥ C.addStab) + (t ∩ (b +ᵥ C.addStab)))).Nonempty := by
    have : (x +ᵥ C.biUnion fun y => (y +ᵥ C.addStab)) = C.biUnion fun y => (x +ᵥ (y +ᵥ C.addStab)) :=
      biUnion_image
    simpa [← this]
  simp_rw [biUnion_inter, biUnion_nonempty, ← vadd_assoc, vadd_eq_add] at hUn
  obtain ⟨y, hy, hyne⟩ := hUn
  have hxyCsubC : ((x + y) +ᵥ C.addStab) ⊆ (x +ᵥ C) := by
    rw [← vadd_eq_add, vadd_assoc, vadd_finset_subset_vadd_finset_iff]
    exact vadd_finset_addStab_subset hy
  have hxyC : Disjoint ((x + y) +ᵥ C.addStab) C := by
    convert! disjoint_vadd_finset_addStab_add_addStab fun hxyC => _
    · exact C.add_addStab.symm
    rw [add_addStab] at hxyC
    exact hyne.not_disjoint (hC.mono_left hxyC)
  have hxysub : ((x + y) +ᵥ C.addStab) ⊆ s ∩ (a +ᵥ C.addStab) + (t ∩ (b +ᵥ C.addStab)) :=
    hxyC.left_le_of_le_sup_left (hxyCsubC.trans <| subset_union_left.trans hx.subset)
  suffices s ∩ (a +ᵥ C.addStab) + (t ∩ (b +ᵥ C.addStab)) ⊂ ((a + b) +ᵥ C.addStab) by
    have := (card_le_card hxysub).not_gt ((card_lt_card this).trans_eq ?_)
    cases this
    simp_rw [card_vadd_finset]
  apply ssubset_of_subset_not_subset
  · refine (add_subset_add inter_subset_right inter_subset_right).trans ?_
    simp only [vadd_add_vadd_comm, addStab_add_addStab, subset_refl]
  · contrapose hab
    exact hab.trans (add_subset_add inter_subset_left inter_subset_left)
lemma add_aux1
    (ih : #(s' + (s' + t').addStab) + #(t' + (s' + t').addStab) ≤ #(s' + t') + #(s' + t').addStab)
    (hconv : #(s ∩ t) + #((s ∪ t) + C.addStab) ≤ #C + #C.addStab)
    (hnotconv :
      #(C ∪ (s' + t')) + #(C ∪ (s' + t')).addStab < #(s ∩ t) + #((s ∪ t) + (C ∪ (s' + t')).addStab))
    (hCun : (C ∪ (s' + t')).addStab = (s' + t').addStab) (hdisj : Disjoint C (s' + t')) :
    (#((s ∪ t) + C.addStab) - #((s ∪ t) + (s' + t').addStab) : ℤ) <
      #C.addStab - #(s' + (s' + t').addStab) - #(t' + (s' + t').addStab) := by
  set H := C.addStab
  set H' := (s' + t').addStab
  set C' := C ∪ (s' + t')
  zify at hconv hnotconv ih
  calc
    (#((s ∪ t) + H) - #((s ∪ t) + H') : ℤ) < #C + #H - #(s ∩ t) - (#C' + #H' - #(s ∩ t)) := by
      rw [← hCun]
      linarith [hconv, hnotconv]
    _ = #H - #(s' + t') - #H' := by
      rw [card_union_of_disjoint hdisj, Int.natCast_add]
      abel
    _ ≤ #H - #(s' + H') - #(t' + H') := by linarith [ih]
lemma disjoint_vadd_addStab (hst : s ⊆ t) (has : ¬(a +ᵥ s.addStab) ⊆ t) :
    Disjoint s (a +ᵥ s.addStab) := by
  suffices Disjoint (a +ᵥ s.addStab) (s + s.addStab) by
    simpa [add_comm, disjoint_comm, addStab_add]
  apply disjoint_vadd_finset_addStab_add_addStab
  rw [add_comm, addStab_add]
  contrapose has
  exact subset_trans has hst
lemma disjoint_add_sub_card_le {a : α} (b : α) {s t C : Finset α} (has : a ∈ s)
    (hsC : Disjoint t (a +ᵥ C.addStab))
    (hst : (s ∩ (a +ᵥ C.addStab) + (t ∩ (b +ᵥ C.addStab))).addStab ⊆ C.addStab) :
    (#C.addStab : ℤ) -
        #(s ∩ (a +ᵥ C.addStab) + (s ∩ (a +ᵥ C.addStab) + (t ∩ (b +ᵥ C.addStab))).addStab) ≤
      #((s ∪ t) + C.addStab) -
        #((s ∪ t) + (s ∩ (a +ᵥ C.addStab) + (t ∩ (b +ᵥ C.addStab))).addStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.addStab : ℤ) -
          #(s ∩ (a +ᵥ C.addStab) + (s ∩ (a +ᵥ C.addStab) + (t ∩ (b +ᵥ C.addStab))).addStab) =
        #((a +ᵥ C.addStab) \
            (s ∩ (a +ᵥ C.addStab) + (s ∩ (a +ᵥ C.addStab) + (t ∩ (b +ᵥ C.addStab))).addStab)) := by
      rw [card_sdiff_of_subset
          (subset_trans (add_subset_add_left hst)
            (subset_trans (add_subset_add_right inter_subset_right) _)),
        card_vadd_finset, Int.ofNat_sub]
      · apply le_trans (card_le_card (add_subset_add_left hst))
        apply
          le_trans (card_le_card inter_add_subset)
            (le_of_le_of_eq (card_le_card inter_subset_right) _)
        rw [vadd_add_assoc, addStab_add_addStab, card_vadd_finset]
      · simp only [vadd_add_assoc, addStab_add_addStab, Subset.rfl]
    _ ≤ #((s ∪ t) + C.addStab) -
          #((s ∪ t) + (s ∩ (a +ᵥ C.addStab) + (t ∩ (b +ᵥ C.addStab))).addStab) := by
      rw [← Int.ofNat_sub (card_le_card (add_subset_add_left hst)),
        ← card_sdiff_of_subset (add_subset_add_left hst)]
      norm_cast
      gcongr #?_
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply vadd_finset_subset_vadd (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_add.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_vadd_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_add_neg_iff_add_eq] at hxyd
      have hyC : y ∈ (a +ᵥ C.addStab) := by
        rw [hxyd, vadd_add_assoc, vadd_mem_vadd_finset_iff, ← addStab_add_addStab]
        apply add_mem_add hc ((mem_addStab hC).mpr (neg_vadd_eq_iff.mpr _))
        exact Eq.symm ((mem_addStab hC).mp (hst hd))
      replace hyst : y ∈ s := by
        apply or_iff_not_imp_right.mp (mem_union.mp hyst)
        contrapose hsC
        exact not_disjoint_iff.mpr ⟨y, hsC, hyC⟩
      rw [eq_add_neg_iff_add_eq, hcx] at hxyd
      rw [← hxyd]
      exact add_mem_add (mem_inter.mpr ⟨hyst, hyC⟩) hd
lemma inter_add_sub_card_le {a : α} {s t C : Finset α} (has : a ∈ s)
    (hst : (s ∩ (a +ᵥ C.addStab) + (t ∩ (a +ᵥ C.addStab))).addStab ⊆ C.addStab) :
    (#C.addStab : ℤ) -
          #(s ∩ (a +ᵥ C.addStab) + (s ∩ (a +ᵥ C.addStab) + (t ∩ (a +ᵥ C.addStab))).addStab) -
        #(t ∩ (a +ᵥ C.addStab) + (s ∩ (a +ᵥ C.addStab) + (t ∩ (a +ᵥ C.addStab))).addStab) ≤
      #((s ∪ t) + C.addStab) -
        #((s ∪ t) + (s ∩ (a +ᵥ C.addStab) + (t ∩ (a +ᵥ C.addStab))).addStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.addStab : ℤ) -
            #(s ∩ (a +ᵥ C.addStab) + (s ∩ (a +ᵥ C.addStab) + (t ∩ (a +ᵥ C.addStab))).addStab) -
          #(t ∩ (a +ᵥ C.addStab) + (s ∩ (a +ᵥ C.addStab) + (t ∩ (a +ᵥ C.addStab))).addStab) ≤
        #((a +ᵥ C.addStab) \
            ((s ∩ (a +ᵥ C.addStab) ∪ t ∩ (a +ᵥ C.addStab)) +
              (s ∩ (a +ᵥ C.addStab) + (t ∩ (a +ᵥ C.addStab))).addStab)) := by
      rw [card_sdiff_of_subset, Int.ofNat_sub (card_le_card _), card_vadd_finset]
      · grw [union_add, le_sub_iff_add_le, card_union_le]
        norm_num
      all_goals
        apply subset_trans (add_subset_add_left hst)
        rw [← union_inter_distrib_right]
        refine subset_trans (add_subset_add_right inter_subset_right) ?_
        simp only [vadd_add_assoc, addStab_add_addStab, Subset.rfl]
    _ ≤ #((s ∪ t) + C.addStab) -
          #((s ∪ t) + (s ∩ (a +ᵥ C.addStab) + (t ∩ (a +ᵥ C.addStab))).addStab) := by
      rw [← Int.ofNat_sub (card_le_card (add_subset_add_left hst)),
        ← card_sdiff_of_subset (add_subset_add_left hst)]
      norm_cast
      apply card_le_card
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply vadd_finset_subset_vadd (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      rw [← union_inter_distrib_right]
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_add.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_vadd_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_add_neg_iff_add_eq] at hxyd
      have hyC : y ∈ (a +ᵥ C.addStab) := by
        rw [hxyd, vadd_add_assoc, vadd_mem_vadd_finset_iff, ← addStab_add_addStab]
        apply add_mem_add hc ((mem_addStab hC).mpr (neg_vadd_eq_iff.mpr _))
        exact Eq.symm ((mem_addStab hC).mp (hst hd))
      rw [eq_add_neg_iff_add_eq, hcx] at hxyd
      rw [← hxyd]
      exact add_mem_add (mem_inter.mpr ⟨hyst, hyC⟩) hd
private lemma card_add_add_card_lt (hC : C.Nonempty) (hs : s' ⊆ s) (ht : t' ⊆ t)
    (hCst : C ⊆ s + t) (hCst' : Disjoint C (s' + t')) :
    #(s' + t') + #s' < #(s + t) + #s :=
  add_lt_add_of_lt_of_le
      (by
        rw [← tsub_pos_iff_lt, ← card_sdiff_of_subset (add_subset_add hs ht), card_pos]
        exact hC.mono (subset_sdiff.2 ⟨hCst, hCst'⟩)) <|
    card_le_card hs
variable (s t)
theorem add_kneser :
    #(s + (s + t).addStab) + #(t + (s + t).addStab)
      ≤ #(s + t) + #(s + t).addStab := by
  set n : ℕ := #(s + t) + #s with hn
  clear_value n
  induction n using Nat.strong_induction_on generalizing α with | h n ih =>
  subst hn
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  classical
  obtain hstab | hstab := ne_or_eq (s + t).addStab 0
  · have image_coe_add :
      ((s + t).image (↑) : Finset (α ⧸ stabilizer α (↑(s + t) : Set α))) =
        s.image (↑) + t.image (↑) :=
      image_add (QuotientAddGroup.mk' _ : α →+ α ⧸ stabilizer α (↑(s + t) : Set α))
    suffices hineq :
      #(s + t).addStab *
          (#(s.image (↑) : Finset (α ⧸ stabilizer α (↑(s + t) : Set α))) +
              #(t.image (↑) : Finset (α ⧸ stabilizer α (↑(s + t) : Set α))) -  1) ≤
        #(s + t) by
      rw [mul_tsub, mul_one, mul_add, tsub_le_iff_left, card_addStab_add_card_image_coe',
        card_addStab_add_card_image_coe'] at hineq
      convert! hineq using 1
      exact add_comm _ _
    refine le_of_le_of_eq (mul_le_mul_right ?_ _) (card_add_card_eq_addStab_card_add_coe s t).symm
    have := ih _ ?_ (s.image (↑) : Finset (α ⧸ stabilizer α (↑(s + t) : Set α))) (t.image (↑)) rfl
    · classical
      simpa only [← image_coe_add, addStab_image_coe_quotient (hs.add ht), add_zero,
        tsub_le_iff_right, card_zero] using this
    rw [← image_coe_add, card_add_card_eq_addStab_card_add_coe]
    exact
      add_lt_add_of_lt_of_le
        (lt_mul_left ((hs.add ht).image _).card_pos <|
          Finset.one_lt_card.2 ((hs.add ht).addStab_nontrivial.2 hstab))
        card_image_le
  simp only [hstab, add_zero, card_zero] at ih ⊢
  replace ih := fun s' t' h => @ih _ h α _ _ s' t' rfl
  obtain ⟨a, rfl⟩ | ⟨a, ha, b, hb, hab⟩ := hs.exists_eq_singleton_or_nontrivial
  · rw [card_singleton, card_singleton_add, add_comm]
  have : b - a ∉ t.addStab := by
    refine fun h => hab (Eq.symm (eq_of_sub_eq_zero ?_))
    replace h := subset_addStab_add_right hs h
    rw [hstab, mem_zero] at h
    exact h
  simp only [mem_addStab' ht, vadd_eq_add, Classical.not_forall, exists_prop] at this
  obtain ⟨c, hc, hbac⟩ := this
  set t' := ((a - c) +ᵥ t) with ht'
  clear_value t'
  rw [← neg_vadd_eq_iff] at ht'
  subst ht'
  rename' t' => t
  rw [mem_neg_vadd_finset_iff, vadd_eq_add, sub_add_cancel] at hc
  rw [sub_add_comm, mem_neg_vadd_finset_iff, vadd_eq_add, ← add_assoc, sub_add_sub_cancel',
    sub_self, zero_add] at hbac
  rw [vadd_finset_nonempty] at ht
  simp only [add_vadd_comm, addStab_vadd, card_vadd_finset] at *
  have hst : (s ∩ t).Nonempty := ⟨_, mem_inter.2 ⟨ha, hc⟩⟩
  have hsts : s ∩ t ⊂ s :=
    ⟨inter_subset_left, not_subset.2 ⟨_, hb, fun h => hbac <| inter_subset_right h⟩⟩
  clear! a b
  set convergent : Set (Finset α) :=
    {C | C ⊆ s + t ∧ #(s ∩ t) + #((s ∪ t) + C.addStab) ≤ #C + #C.addStab}
  have convergent_nonempty : convergent.Nonempty := by
    refine ⟨s ∩ t + (s ∪ t), inter_add_union_subset, (add_le_add_left (card_le_card <|
      subset_add_left _ <| zero_mem_addStab.2 <| hst.add <| hs.mono subset_union_left) _).trans <|
        ih (s ∩ t) (s ∪ t) ?_⟩
    exact add_lt_add_of_le_of_lt (card_le_card inter_add_union_subset) (card_lt_card hsts)
  let C := argminOn (fun C : Finset α => #C.addStab) _ convergent_nonempty
  set H := C.addStab with hH
  obtain ⟨hCst, hCcard⟩ : C ∈ convergent := argminOn_mem _ _ _
  have hCmin (D : Finset α) (hDH : D.addStab ⊂ H) : D ∉ convergent := fun hD ↦
    (card_lt_card hDH).not_ge <| argminOn_le (fun D : Finset α => #D.addStab) _ hD
  clear_value C
  clear convergent_nonempty
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp [hst.ne_empty] at hCcard
  obtain hCstab | hCstab := eq_singleton_or_nontrivial (zero_mem_addStab.2 hC)
  · simp only [hCstab, card_singleton, card_add_singleton, card_inter_add_card_union] at hCcard
    grw [hCcard, hCst]
  exfalso
  have : ¬s + t + H ⊆ s + t := by
    rw [add_subset_left_iff (hs.add ht), hstab, ← coe_subset, coe_zero]
    exact hCstab.coe.not_subset_singleton
  simp_rw [add_subset_iff_left, Classical.not_forall, mem_add] at this
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩ := this
  set s₁ := s ∩ (a +ᵥ H) with hs₁
  set s₂ := s ∩ (b +ᵥ H) with hs₂
  set t₁ := t ∩ (b +ᵥ H) with ht₁
  set t₂ := t ∩ (a +ᵥ H) with ht₂
  have hs₁s : s₁ ⊆ s := inter_subset_left
  have hs₂s : s₂ ⊆ s := inter_subset_left
  have ht₁t : t₁ ⊆ t := inter_subset_left
  have ht₂t : t₂ ⊆ t := inter_subset_left
  have has₁ : a ∈ s₁ := mem_inter.mpr ⟨ha, mem_vadd_finset.2 ⟨0, zero_mem_addStab.2 hC, add_zero _⟩⟩
  have hbt₁ : b ∈ t₁ := mem_inter.mpr ⟨hb, mem_vadd_finset.2 ⟨0, zero_mem_addStab.2 hC, add_zero _⟩⟩
  have hs₁ne : s₁.Nonempty := ⟨_, has₁⟩
  have ht₁ne : t₁.Nonempty := ⟨_, hbt₁⟩
  set C₁ := C ∪ (s₁ + t₁)
  set C₂ := C ∪ (s₂ + t₂)
  set H₁ := (s₁ + t₁).addStab with hH₁
  set H₂ := (s₂ + t₂).addStab
  have hC₁st : C₁ ⊆ s + t := union_subset hCst (add_subset_add hs₁s ht₁t)
  have hC₂st : C₂ ⊆ s + t := union_subset hCst (add_subset_add hs₂s ht₂t)
  have hstabH₁ : s₁ + t₁ ⊆ ((a + b) +ᵥ H) := by
    rw [hH, ← addStab_add_addStab C, ← vadd_add_vadd_comm]
    apply add_subset_add inter_subset_right inter_subset_right
  have hstabH₂ : s₂ + t₂ ⊆ ((a + b) +ᵥ H) := by
    rw [hH, ← addStab_add_addStab C, ← vadd_add_vadd_comm, add_comm s₂ t₂]
    apply add_subset_add inter_subset_right inter_subset_right
  have hCst₁ := disjoint_of_subset_right hstabH₁ (disjoint_vadd_addStab hCst hab)
  have hCst₂ := disjoint_of_subset_right hstabH₂ (disjoint_vadd_addStab hCst hab)
  have hst₁ : #(s₁ + t₁) + #s₁ < #(s + t) + #s :=
    card_add_add_card_lt hC hs₁s ht₁t hCst hCst₁
  have hst₂ : #(s₂ + t₂) + #s₂ < #(s + t) + #s :=
    card_add_add_card_lt hC hs₂s ht₂t hCst hCst₂
  have hC₁stab : C₁.addStab = H₁ := addStab_union hs₁ne ht₁ne hab hCst₁
  have hH₁H : H₁ ⊂ H := addStab_add_ssubset_addStab hs₁ne ht₁ne hab
  have aux1₁ :=
    add_aux1 (ih _ _ hst₁) hCcard
      (not_le.1 fun h => hCmin _ (hC₁stab.trans_ssubset hH₁H) ⟨hC₁st, h⟩) hC₁stab hCst₁
  obtain ht₂ | ht₂ne := t₂.eq_empty_or_nonempty
  · have aux₁_contr :=
      disjoint_add_sub_card_le b (hs₁s has₁) (disjoint_iff_inter_eq_empty.2 ht₂) hH₁H.subset
    linarith [aux1₁, aux₁_contr, Int.natCast_nonneg #(t₁ + (s₁ + t₁).addStab)]
  obtain hs₂ | hs₂ne := s₂.eq_empty_or_nonempty
  · have aux1₁_contr :
      (#C.addStab : ℤ) - #(t₁ + (s₁ + t₁).addStab) ≤
        #((s ∪ t) + C.addStab) - #((s ∪ t) + (s₁ + t₁).addStab) := by
      simpa [union_comm, add_comm s₁ t₁] using
        disjoint_add_sub_card_le a (ht₁t hbt₁) (disjoint_iff_inter_eq_empty.2 hs₂)
          (by rw [add_comm]; exact hH₁H.subset)
    linarith [aux1₁, aux1₁_contr, Int.natCast_nonneg #(s₁ + (s₁ + t₁).addStab)]
  have hC₂stab : C₂.addStab = H₂ := addStab_union hs₂ne ht₂ne (by rwa [add_comm]) hCst₂
  have hH₂H : H₂ ⊂ H := addStab_add_ssubset_addStab hs₂ne ht₂ne (by rwa [add_comm])
  have aux1₂ :=
    add_aux1 (ih _ _ hst₂) hCcard
      (not_le.1 fun h => hCmin _ (hC₂stab.trans_ssubset hH₂H) ⟨hC₂st, h⟩) hC₂stab hCst₂
  obtain habH | habH := eq_or_ne (a +ᵥ H) (b +ᵥ H)
  · rw [hH₁, hs₁, ht₁, ← habH, hH] at hH₁H
    refine aux1₁.not_ge ?_
    simp only [hs₁, ht₁, ← habH, inter_add_sub_card_le (hs₁s has₁) hH₁H.subset, H]
  set S := (a +ᵥ H) \ (s₁ ∪ t₂) with hS
  set T := (b +ᵥ H) \ (s₂ ∪ t₁) with hT
  have hST : Disjoint S T :=
    (C.pairwiseDisjoint_vadd_finset_addStab (Set.mem_range_self _) (Set.mem_range_self _)
          habH).mono
      sdiff_le sdiff_le
  have hSst : S ⊆ (a +ᵥ H) \ (s ∪ t) := by
    simp only [hS, hs₁, ht₂, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hTst : T ⊆ (b +ᵥ H) \ (s ∪ t) := by
    simp only [hT, hs₂, ht₁, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hSTst : Disjoint (S ∪ T) (s ∪ t) := (subset_sdiff.1 hSst).2.sup_left (subset_sdiff.1 hTst).2
  have hstconv : s + t ∉ convergent := by
    apply hCmin (s + t)
    rw [hstab]
    refine (hC.addStab_nontrivial.mp hCstab).symm.ssubset_of_subset ?_
    simp only [zero_subset, zero_mem_addStab, hC]
  simp only [Set.mem_ofPred_eq, Subset.rfl, true_and, not_le, hstab, add_zero, card_zero,
    convergent] at hstconv
  zify at hstconv
  have hSTcard : (#S : ℤ) + #T + #(s ∪ t) ≤ #((s ∪ t) + H) := by
    norm_cast
    conv_lhs => rw [← card_union_of_disjoint hST, ← card_union_of_disjoint hSTst, ← add_zero (s ∪ t)]
    refine card_le_card
      (union_subset (union_subset ?_ ?_) <| add_subset_add_left <| zero_subset.2 hC.zero_mem_addStab)
    · exact hSst.trans (sdiff_subset.trans <| vadd_finset_subset_vadd <| mem_union_left _ ha)
    · exact hTst.trans (sdiff_subset.trans <| vadd_finset_subset_vadd <| mem_union_right _ hb)
  have hH₁ne : H₁.Nonempty := (hs₁ne.add ht₁ne).addStab
  have hH₂ne : H₂.Nonempty := (hs₂ne.add ht₂ne).addStab
  have aux2₁ : (#s₁ : ℤ) + #t₁ + #H₁ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      add_subset_add_left hH₁H.subset).trans_lt aux1₁) <| dvd_sub
        (dvd_sub (card_addStab_dvd_card_addStab (hs₁ne.add ht₁ne) hH₁H.subset).natCast
          (card_addStab_dvd_card_add_addStab _ _).natCast) <|
        (card_addStab_dvd_card_add_addStab _ _).natCast).trans ?_
    rw [sub_sub]
    gcongr _ - (Nat.cast ?_ + Nat.cast ?_) <;> exact card_le_card_add_right hH₁ne
  have aux2₂ : (#s₂ : ℤ) + #t₂ + #H₂ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      add_subset_add_left hH₂H.subset).trans_lt aux1₂) <| dvd_sub
        (dvd_sub (card_addStab_dvd_card_addStab (hs₂ne.add ht₂ne) hH₂H.subset).natCast
          (card_addStab_dvd_card_add_addStab _ _).natCast) <|
        (card_addStab_dvd_card_add_addStab _ _).natCast).trans ?_
    rw [sub_sub]
    exact sub_le_sub_left (add_le_add (Nat.cast_le.2 <| card_le_card_add_right hH₂ne) <|
      Nat.cast_le.2 <| card_le_card_add_right hH₂ne) _
  have aux3₁ : (#S : ℤ) + #T + #s₁ + #t₁ - #H₁ < #H :=
    calc
      (#S : ℤ) + #T + #s₁ + #t₁ - #H₁
        < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s + t) + #(s₁ + t₁) := by
        have ih₁ :=
          (add_le_add (card_le_card_add_right hH₁ne) <| card_le_card_add_right hH₁ne).trans
            (ih _ _ hst₁)
        zify at ih₁
        linarith [hstconv, ih₁]
      _ ≤ #((s ∪ t) + H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₁ + t₁) ≤ #(s + t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₁] using card_le_card hC₁st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux3₂ : (#S : ℤ) + #T + #s₂ + #t₂ - #H₂ < #H :=
    calc
      (#S : ℤ) + #T + #s₂ + #t₂ - #H₂
       < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s + t) + #(s₂ + t₂) := by
        have ih₂ :=
          (add_le_add (card_le_card_add_right hH₂ne) <| card_le_card_add_right hH₂ne).trans
            (ih _ _ hst₂)
        zify at hstconv ih₂
        linarith [ih₂]
      _ ≤ #((s ∪ t) + H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₂ + t₂) ≤ #(s + t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₂] using card_le_card hC₂st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux4₁ : #H ≤ #S + (#s₁ + #t₂) := by
    grw [← card_vadd_finset a H, card_le_card_sdiff_add_card, card_union_le]
  have aux4₂ : #H ≤ #T + (#s₂ + #t₁) := by
    grw [← card_vadd_finset b H, card_le_card_sdiff_add_card, card_union_le]
  linarith [aux2₁, aux2₂, aux3₁, aux3₂, aux4₁, aux4₂]
end Finset
end
section
namespace E345Port
open scoped Pointwise
theorem group_sumset_nonempty {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
    (I : Finset ι) (A : ι → Finset G) (hA : ∀ i ∈ I, (A i).Nonempty) :
    (∑ i ∈ I, A i).Nonempty := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (hA i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hA j (Finset.mem_insert_of_mem hj)))
theorem sumset_add_idempotent {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
    (I : Finset ι) (hI : I.Nonempty) (A : ι → Finset G) (H : Finset G) (hH : H + H = H) :
    (∑ i ∈ I, (A i + H)) = (∑ i ∈ I, A i) + H := by
  induction I using Finset.induction_on with
  | empty => simp at hI
  | @insert i I hi ih =>
    by_cases hempty : I = ∅
    · subst I
      simp
    · have hI' : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ih hI']
      calc
        A i + H + ((∑ j ∈ I, A j) + H) = (A i + ∑ j ∈ I, A j) + (H + H) := by ac_rfl
        _ = _ := by rw [hH]
theorem stabilizer_subset_group_sumset {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
    (I : Finset ι) (hI : I.Nonempty) (A : ι → Finset G) (H : Finset G)
    (hA : ∀ i ∈ I, (A i).Nonempty) (hH : ∀ i ∈ I, H ⊆ (A i).addStab) :
    H ⊆ (∑ i ∈ I, A i).addStab := by
  obtain ⟨i, hi⟩ := hI
  rw [← Finset.add_sum_erase I A hi]
  exact (hH i hi).trans (Finset.subset_addStab_add_left
    (group_sumset_nonempty (I.erase i) A (fun j hj => hA j (Finset.mem_of_mem_erase hj))))
theorem multiple_kneser_fixed_stabilizer {ι G : Type*} [DecidableEq ι]
    [AddCommGroup G] [DecidableEq G] (I : Finset ι) (hI : I.Nonempty)
    (A : ι → Finset G) (H : Finset G)
    (hA : ∀ i ∈ I, (A i).Nonempty) (hH : ∀ i ∈ I, A i + H = A i)
    (hstab : (∑ i ∈ I, A i).addStab = H) :
    (∑ i ∈ I, (A i).card) + H.card ≤
      (∑ i ∈ I, A i).card + I.card * H.card := by
  induction I using Finset.induction_on with
  | empty => simp at hI
  | @insert i I hi ih =>
    by_cases hempty : I = ∅
    · subst I
      simp
    · have hI' : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      have hrest : ∀ j ∈ I, (A j).Nonempty := fun j hj => hA j (Finset.mem_insert_of_mem hj)
      have hAi := hA i (Finset.mem_insert_self _ _)
      have hprefix := group_sumset_nonempty I A hrest
      have hle : (∑ j ∈ I, A j).addStab ⊆ H := by
        rw [Finset.sum_insert hi] at hstab
        rw [← hstab, add_comm (A i)]
        exact Finset.subset_addStab_add_left hAi
      have hge : H ⊆ (∑ j ∈ I, A j).addStab := by
        apply stabilizer_subset_group_sumset I hI' A H hrest
        intro j hj
        apply (Finset.add_subset_left_iff (hrest j hj)).mp
        exact (hH j (Finset.mem_insert_of_mem hj)).le
      have hprefixstab : (∑ j ∈ I, A j).addStab = H := Finset.Subset.antisymm hle hge
      have hrec := ih hI' hrest (fun j hj => hH j (Finset.mem_insert_of_mem hj)) hprefixstab
      have hprefixH : (∑ j ∈ I, A j) + H = ∑ j ∈ I, A j := by
        rw [← hprefixstab, Finset.add_addStab]
      have hstep := Finset.add_kneser (A i) (∑ j ∈ I, A j)
      rw [Finset.sum_insert hi] at hstab
      rw [hstab, hH i (Finset.mem_insert_self _ _), hprefixH] at hstep
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
        Nat.add_mul, one_mul]
      omega
theorem multiple_kneser {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
    (I : Finset ι) (hI : I.Nonempty) (A : ι → Finset G)
    (hA : ∀ i ∈ I, (A i).Nonempty) :
    let H := (∑ i ∈ I, A i).addStab
    (∑ i ∈ I, (A i + H).card) ≤ (∑ i ∈ I, A i).card + (I.card - 1) * H.card := by
  classical
  dsimp only
  let S := ∑ i ∈ I, A i
  let H := S.addStab
  have hS : S.Nonempty := group_sumset_nonempty I A hA
  have hH : H.Nonempty := hS.addStab
  have hidem : H + H = H := Finset.addStab_add_addStab S
  have hsum : (∑ i ∈ I, (A i + H)) = S := by
    rw [sumset_add_idempotent I hI A H hidem]
    exact Finset.add_addStab S
  have hfixed (i : ι) (_hi : i ∈ I) : (A i + H) + H = A i + H := by
    rw [add_assoc, hidem]
  have hbound := multiple_kneser_fixed_stabilizer I hI (fun i => A i + H) H
    (fun i hi => (hA i hi).add hH) hfixed (by rw [hsum])
  rw [hsum] at hbound
  have hcard : 0 < I.card := Finset.card_pos.mpr hI
  have heq : I.card = (I.card - 1) + 1 := by omega
  rw [heq, Nat.add_mul, one_mul] at hbound
  change (∑ i ∈ I, (A i + H).card) ≤ S.card + (I.card - 1) * H.card
  omega
end E345Port
end
section
namespace E345Port
open scoped Classical Pointwise
theorem quotient_full_fiber_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (c : G ⧸ H) :
    ((Finset.univ : Finset G).filter (fun a => QuotientAddGroup.mk a = c)).card = Nat.card H := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  have h := Fintype.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet H ({c} : Set (G ⧸ H)))
  simpa only [Set.preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Fintype.card_prod,
    Fintype.card_unique, mul_one, Fintype.card_subtype] using h
theorem quotient_fiber_card_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (S : Finset G) (c : G ⧸ H) :
    (S.filter (fun a => QuotientAddGroup.mk a = c)).card ≤ Nat.card H := by
  classical
  rw [← quotient_full_fiber_card H c]
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.subset_univ _)
theorem quotient_fiber_defect_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (S : Finset G) (c : G ⧸ H)
    (hc : c ∈ S.image QuotientAddGroup.mk) :
    S.card + Nat.card H ≤ (S.filter (fun a => QuotientAddGroup.mk a = c)).card +
      (S.image (QuotientAddGroup.mk : G → G ⧸ H)).card * Nat.card H :=
  fiber_card_defect_bound S (QuotientAddGroup.mk : G → G ⧸ H) c (Nat.card H)
    hc (fun b _ => quotient_fiber_card_le H S b)
end E345Port
end
section
namespace E345Port
open scoped Classical Pointwise
theorem stabilizer_natCard {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (R : Finset G) (hR : R.Nonempty) :
    Nat.card (AddAction.stabilizer G (R : Set G)) = R.addStab.card := by
  have heq := Finset.coe_addStab hR
  have hc := Nat.card_congr (Set.equivOfEq heq)
  calc
    Nat.card (AddAction.stabilizer G (R : Set G)) = Nat.card R.addStab := hc.symm
    _ = R.addStab.card := Nat.card_eq_finsetCard _
theorem stabilizer_quotient_saturation_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (R S : Finset G) [DecidableEq (G ⧸ AddAction.stabilizer G (R : Set G))]
    (hR : R.Nonempty) :
    (S.image (QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (R : Set G))).card *
      Nat.card (AddAction.stabilizer G (R : Set G)) = (S + R.addStab).card := by
  rw [stabilizer_natCard R hR, Nat.mul_comm]
  convert! Finset.card_addStab_add_card_image_coe' S R using 1
theorem stabilizer_quotient_self_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (R : Finset G) [DecidableEq (G ⧸ AddAction.stabilizer G (R : Set G))]
    (hR : R.Nonempty) :
    R.card = (R.image (QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (R : Set G))).card *
      Nat.card (AddAction.stabilizer G (R : Set G)) := by
  simpa only [Finset.add_addStab] using (stabilizer_quotient_saturation_card R R hR).symm
theorem stabilizer_quotient_mem_image {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (R S : Finset G) [DecidableEq (G ⧸ AddAction.stabilizer G (R : Set G))]
    (hR : R.Nonempty) (g : G) :
    QuotientAddGroup.mk g ∈
        S.image (QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (R : Set G)) ↔
      g ∈ S + R.addStab := by
  classical
  constructor
  · intro hg
    obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp hg
    change (QuotientAddGroup.mk' (AddAction.stabilizer G (R : Set G))) s =
      (QuotientAddGroup.mk' (AddAction.stabilizer G (R : Set G))) g at heq
    obtain ⟨z, hz, hsz⟩ := (QuotientAddGroup.mk'_eq_mk' _).mp heq
    have hz' : z ∈ R.addStab := by
      change z ∈ (R.addStab : Set G)
      rw [Finset.coe_addStab hR]
      exact hz
    exact Finset.mem_add.mpr ⟨s, hs, z, hz', hsz⟩
  · intro hg
    obtain ⟨s, hs, z, hz, rfl⟩ := Finset.mem_add.mp hg
    apply Finset.mem_image.mpr
    refine ⟨s, hs, ?_⟩
    change (QuotientAddGroup.mk' (AddAction.stabilizer G (R : Set G))) s =
      (QuotientAddGroup.mk' (AddAction.stabilizer G (R : Set G))) (s + z)
    apply (QuotientAddGroup.mk'_eq_mk' _).mpr
    refine ⟨z, ?_, rfl⟩
    change z ∈ (AddAction.stabilizer G (R : Set G) : Set G)
    rw [← Finset.coe_addStab hR]
    exact hz
end E345Port
end
section
namespace E345Port
theorem image_filter_mem_preimage {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : β → γ) (P : Finset γ) :
    (S.filter (fun a => g (f a) ∈ P)).image f =
      (S.image f).filter (fun b => g b ∈ P) := by
  ext b
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, hp⟩
  · rintro ⟨⟨a, ha, rfl⟩, hp⟩
    exact ⟨a, ⟨ha, hp⟩, rfl⟩
theorem fiber_partition_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) (P : Finset β) :
    (S.filter (fun a => f a ∈ P)).card +
        (S.filter (fun a => f a ∈ S.image f \ P)).card = S.card := by
  have heq : S.filter (fun a => f a ∈ S.image f \ P) =
      S.filter (fun a => f a ∉ P) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, Finset.mem_image_of_mem f h.1, h.2⟩
  rw [heq]
  exact Finset.card_filter_add_card_filter_not ..
theorem fiber_region_card_eq_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) (P : Finset β) :
    (S.filter (fun a => f a ∈ P)).card =
      ∑ b ∈ P, (S.filter (fun a => f a = b)).card := by
  exact (Finset.sum_card_fiberwise_eq_card_filter S P f).symm
end E345Port
end
section
namespace E345Port
open scoped Classical Pointwise
theorem quotient_region_residue_image (S T : Finset ℕ) (q : ℕ) [NeZero q]
    (hR : (naturalResidueImage S q).Nonempty)
    (hsat : naturalResidueImage T q + (naturalResidueImage S q).addStab ⊆
      naturalResidueImage S q) :
    let R := naturalResidueImage S q
    let P := naturalResidueImage T q
    let H := AddAction.stabilizer (ZMod q) (R : Set (ZMod q))
    let U := S.filter (fun n : ℕ => QuotientAddGroup.mk (n : ZMod q) ∈
      P.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H))
    naturalResidueImage U q = P + R.addStab := by
  dsimp only
  rw [naturalResidueImage, image_filter_mem_preimage]
  ext r
  simp only [Finset.mem_filter]
  rw [stabilizer_quotient_mem_image _ _ hR]
  exact ⟨fun h => h.2, fun h => ⟨hsat h, h⟩⟩
theorem quotient_old_region_growth (S T : Finset ℕ) (q : ℕ) (hq : 0 < q) [NeZero q]
    (hR : (naturalResidueImage S q).Nonempty)
    (hT : T ⊆ S) (htrans : T.image (fun n => n + q) ⊆ S)
    (hsat : naturalResidueImage T q + (naturalResidueImage S q).addStab ⊆
      naturalResidueImage S q) :
    let R := naturalResidueImage S q
    let P := naturalResidueImage T q
    let H := AddAction.stabilizer (ZMod q) (R : Set (ZMod q))
    T.card + (P + R.addStab).card ≤
      (S.filter (fun n : ℕ => QuotientAddGroup.mk (n : ZMod q) ∈
        P.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H))).card := by
  dsimp only
  let R := naturalResidueImage S q
  let P := naturalResidueImage T q
  let H := AddAction.stabilizer (ZMod q) (R : Set (ZMod q))
  let U := S.filter (fun n : ℕ => QuotientAddGroup.mk (n : ZMod q) ∈
    P.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H))
  have hTU : T ⊆ U := by
    intro n hn
    exact Finset.mem_filter.mpr ⟨hT hn,
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hn)⟩
  have htranslate : T.image (fun n => n + q) ⊆ U := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    apply Finset.mem_filter.mpr
    refine ⟨htrans (Finset.mem_image_of_mem _ hm), ?_⟩
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hm)
  have hb := endpoint_extension_card_growth T U q hq hTU htranslate
  rw [quotient_region_residue_image S T q hR hsat] at hb
  exact hb
end E345Port
end
section
namespace E345Port
open scoped Pointwise
theorem image_indexed_sumset {ι M N : Type*} [DecidableEq ι]
    [AddCommMonoid M] [AddCommMonoid N] [DecidableEq M] [DecidableEq N]
    (I : Finset ι) (A : ι → Finset M) (f : M →+ N) :
    (∑ i ∈ I, A i).image f = ∑ i ∈ I, (A i).image f := by
  induction I using Finset.induction_on with
  | empty =>
    change ({0} : Finset M).image f = ({0} : Finset N)
    simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.image_add, ih]
theorem indexed_sumset_card_add {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A : ι → Finset ℕ) (hA : ∀ i ∈ I, (A i).Nonempty) :
    (∑ i ∈ I, (A i).card) + 1 ≤ (∑ i ∈ I, A i).card + I.card := by
  have h := indexed_sumset_card_lower I A hA
  have heq : (∑ i ∈ I, (A i).card) = (∑ i ∈ I, ((A i).card - 1)) + I.card := by
    calc
      _ = ∑ i ∈ I, ((A i).card - 1 + 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hp := Finset.card_pos.mpr (hA i hi)
        omega
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id]
  omega
theorem sum_of_input_fibers_subset {ι G : Type*} [DecidableEq ι] [AddCommMonoid G] [DecidableEq G]
    (I : Finset ι) (A : ι → Finset ℕ) (f : ℕ →+ G) (b : ι → G) :
    (∑ i ∈ I, (A i).filter (fun n => f n = b i)) ⊆
      (∑ i ∈ I, A i).filter (fun n => f n = ∑ i ∈ I, b i) := by
  classical
  intro n hn
  obtain ⟨a, ha, rfl⟩ := (mem_indexed_sumset I (fun i => (A i).filter (fun n => f n = b i)) n).mp hn
  apply Finset.mem_filter.mpr
  constructor
  · exact (mem_indexed_sumset I A _).mpr ⟨a, (fun i hi => (Finset.mem_filter.mp (ha i hi)).1), rfl⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (ha i hi)).2)
theorem sumset_fiber_card_bound {ι G : Type*} [DecidableEq ι] [AddCommMonoid G] [DecidableEq G]
    (I : Finset ι) (A : ι → Finset ℕ) (f : ℕ →+ G) (b : ι → G)
    (hb : ∀ i ∈ I, b i ∈ (A i).image f) :
    (∑ i ∈ I, ((A i).filter (fun n => f n = b i)).card) + 1 ≤
      ((∑ i ∈ I, A i).filter (fun n => f n = ∑ i ∈ I, b i)).card + I.card := by
  classical
  have hnon : ∀ i ∈ I, ((A i).filter (fun n => f n = b i)).Nonempty := by
    intro i hi
    obtain ⟨n, hn, hnb⟩ := Finset.mem_image.mp (hb i hi)
    exact ⟨n, Finset.mem_filter.mpr ⟨hn, hnb⟩⟩
  have hcard := Finset.card_le_card (sum_of_input_fibers_subset I A f b)
  exact (indexed_sumset_card_add I (fun i => (A i).filter (fun n => f n = b i)) hnon).trans
    (Nat.add_le_add_right hcard _)
end E345Port
end
section
namespace E345Port
open scoped Classical Pointwise
theorem quotient_sumset_fiber_bound {ι G : Type*} [DecidableEq ι]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (I : Finset ι) (A : ι → Finset ℕ) (f : ℕ →+ G) (H : AddSubgroup G) [DecidableEq (G ⧸ H)]
    (b : ι → G ⧸ H)
    (hb : ∀ i ∈ I, b i ∈ ((A i).image f).image (QuotientAddGroup.mk : G → G ⧸ H)) :
    (∑ i ∈ I, ((A i).image f).card) + I.card * Nat.card H + 1 ≤
      ((∑ i ∈ I, A i).filter (fun n => QuotientAddGroup.mk (f n) = ∑ i ∈ I, b i)).card + I.card +
        ∑ i ∈ I, (((A i).image f).image (QuotientAddGroup.mk : G → G ⧸ H)).card * Nat.card H := by
  classical
  have heach (i : ι) (hi : i ∈ I) :
      ((A i).image f).card + Nat.card H ≤
        ((A i).filter (fun n => QuotientAddGroup.mk (f n) = b i)).card +
          (((A i).image f).image (QuotientAddGroup.mk : G → G ⧸ H)).card * Nat.card H := by
    have hd := quotient_fiber_defect_bound H ((A i).image f) (b i) (hb i hi)
    have hl := fiber_card_le_preimage_card (A i) f (QuotientAddGroup.mk : G → G ⧸ H) (b i)
    exact hd.trans (Nat.add_le_add_right hl _)
  have hsum := Finset.sum_le_sum heach
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hsum
  have hb' (i : ι) (hi : i ∈ I) :
      b i ∈ (A i).image ((QuotientAddGroup.mk' H).comp f) := by
    change b i ∈ (A i).image (fun n => QuotientAddGroup.mk (f n))
    have hh := hb i hi
    rw [Finset.image_image] at hh
    exact hh
  have hc := sumset_fiber_card_bound I A ((QuotientAddGroup.mk' H).comp f) b hb'
  change (∑ i ∈ I, ((A i).filter (fun n => QuotientAddGroup.mk (f n) = b i)).card) + 1 ≤
    ((∑ i ∈ I, A i).filter (fun n => QuotientAddGroup.mk (f n) = ∑ i ∈ I, b i)).card + I.card at hc
  omega
theorem quotient_sumset_fiber_bound_of_mem {ι G : Type*} [DecidableEq ι]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (I : Finset ι) (A : ι → Finset ℕ) (f : ℕ →+ G) (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (c : G ⧸ H)
    (hc : c ∈ ((∑ i ∈ I, A i).image f).image (QuotientAddGroup.mk : G → G ⧸ H)) :
    (∑ i ∈ I, ((A i).image f).card) + I.card * Nat.card H + 1 ≤
      ((∑ i ∈ I, A i).filter (fun n => QuotientAddGroup.mk (f n) = c)).card + I.card +
        ∑ i ∈ I, (((A i).image f).image (QuotientAddGroup.mk : G → G ⧸ H)).card * Nat.card H := by
  classical
  have hci : c ∈ ∑ i ∈ I, ((A i).image f).image (QuotientAddGroup.mk' H) := by
    rw [← image_indexed_sumset I (fun i => (A i).image f) (QuotientAddGroup.mk' H),
      ← image_indexed_sumset I A f]
    exact hc
  change c ∈ ((∑ i ∈ I, ((A i).image f).image (QuotientAddGroup.mk' H) : Finset (G ⧸ H)) : Set (G ⧸ H)) at hci
  rw [Finset.coe_sum, Set.mem_finsetSum] at hci
  obtain ⟨b, hb, hsum⟩ := hci
  have h := quotient_sumset_fiber_bound I A f H b (fun i hi => hb hi)
  rw [hsum] at h
  exact h
end E345Port
end
section
namespace E345Port
open scoped Classical Pointwise
theorem stabilized_sumset_fiber_bound {ι G : Type*} [DecidableEq ι]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (I : Finset ι) (A : ι → Finset ℕ) (f : ℕ →+ G) (R : Finset G)
    [DecidableEq (G ⧸ AddAction.stabilizer G (R : Set G))]
    (hR : R.Nonempty) (himage : R = (∑ i ∈ I, A i).image f)
    (c : G ⧸ AddAction.stabilizer G (R : Set G))
    (hc : c ∈ R.image (QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (R : Set G))) :
    (∑ i ∈ I, ((A i).image f).card) +
        I.card * Nat.card (AddAction.stabilizer G (R : Set G)) + 1 ≤
      ((∑ i ∈ I, A i).filter (fun n => QuotientAddGroup.mk (f n) = c)).card +
        I.card + ∑ i ∈ I, ((A i).image f + R.addStab).card := by
  classical
  have hc' : c ∈ ((∑ i ∈ I, A i).image f).image
      (QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (R : Set G)) := by
    rw [← himage]
    exact hc
  have hb := quotient_sumset_fiber_bound_of_mem I A f (AddAction.stabilizer G (R : Set G)) c hc'
  have heq : (∑ i ∈ I, (((A i).image f).image
      (QuotientAddGroup.mk : G → G ⧸ AddAction.stabilizer G (R : Set G))).card *
        Nat.card (AddAction.stabilizer G (R : Set G))) =
      ∑ i ∈ I, ((A i).image f + R.addStab).card := by
    apply Finset.sum_congr rfl
    intro i hi
    exact stabilizer_quotient_saturation_card R ((A i).image f) hR
  rw [heq] at hb
  exact hb
end E345Port
end
section
namespace E345Port
theorem periodic_lifting_arithmetic (h d x z p r t k a s : ℕ)
    (hh : 0 < h) (ht : 0 < t) (hpr : p + t = r)
    (hz : z ≤ r * d + (h - 1) * d)
    (hbad : r * d + h ≤ x)
    (hk : k + (h + z) = x + h * d + 1)
    (hlift : a + p * d + t * k ≤ s) :
    a + x + 1 ≤ s + h := by
  have hh' : h - 1 + 1 = h := by omega
  have hz' : z + d ≤ r * d + h * d := by nlinarith
  have hdk : d ≤ k := by omega
  have ht' : t - 1 + 1 = t := by omega
  have hmul := Nat.mul_le_mul_left (t - 1) hdk
  nlinarith
end E345Port
end
section
namespace E345Port
open scoped Classical Pointwise
set_option maxHeartbeats 400000 in
theorem periodic_sumset_lifting {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (hI : I.Nonempty) (A : ι → Finset ℕ)
    (hA : ∀ i ∈ I, (A i).Nonempty) (T : Finset ℕ) (q : ℕ)
    (hq : 0 < q) [NeZero q]
    (hT : T ⊆ ∑ i ∈ I, A i)
    (htrans : T.image (fun n => n + q) ⊆ ∑ i ∈ I, A i)
    (hsat : naturalResidueImage T q + (naturalResidueImage (∑ i ∈ I, A i) q).addStab ⊆
      naturalResidueImage (∑ i ∈ I, A i) q)
    (hnew :
      let R := naturalResidueImage (∑ i ∈ I, A i) q
      let H := AddAction.stabilizer (ZMod q) (R : Set (ZMod q))
      (naturalResidueImage T q).image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H) ⊂
        R.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H)) :
    T.card + (∑ i ∈ I, (naturalResidueImage (A i) q).card) + 1 ≤
      (∑ i ∈ I, A i).card + I.card := by
  classical
  let S := ∑ i ∈ I, A i
  let X := fun i => naturalResidueImage (A i) q
  let R := naturalResidueImage S q
  let P := naturalResidueImage T q
  let H := AddAction.stabilizer (ZMod q) (R : Set (ZMod q))
  let π := (QuotientAddGroup.mk' H)
  let Rq := R.image π
  let Pq := P.image π
  let C := Rq \ Pq
  let d := Nat.card H
  let h := I.card
  let x := ∑ i ∈ I, (X i).card
  let z := ∑ i ∈ I, (X i + R.addStab).card
  let f := Nat.castAddMonoidHom (ZMod q)
  let φ := π.comp f
  have hR : R.Nonempty := by
    exact Finset.image_nonempty.mpr (indexed_sumset_nonempty I A hA)
  have hRsum : R = ∑ i ∈ I, X i := image_indexed_sumset I A f
  have hRcard : R.card = Rq.card * d := stabilizer_quotient_self_card R hR
  have hPcard : (P + R.addStab).card = Pq.card * d :=
    (stabilizer_quotient_saturation_card R P hR).symm
  have hz : z ≤ Rq.card * d + (h - 1) * d := by
    have hb := multiple_kneser I hI X (fun i hi => Finset.image_nonempty.mpr (hA i hi))
    dsimp only at hb
    rw [← hRsum] at hb
    change z ≤ R.card + (h - 1) * R.addStab.card at hb
    rw [hRcard, ← stabilizer_natCard R hR] at hb
    exact hb
  have hglobal : T.card + R.card ≤ S.card := endpoint_extension_card_growth T S q hq hT htrans
  change T.card + x + 1 ≤ S.card + h
  by_cases hbad : R.card + h ≤ x
  · have hnew' : Pq ⊂ Rq := hnew
    have hC : C.Nonempty := Finset.sdiff_nonempty.mpr hnew'.not_superset
    have ht : 0 < C.card := Finset.card_pos.mpr hC
    have hpr : Pq.card + C.card = Rq.card := by
      have hb := Finset.card_sdiff_add_card_eq_card hnew'.subset
      change C.card + Pq.card = Rq.card at hb
      omega
    have hbad' : Rq.card * d + h ≤ x := by simpa only [hRcard] using hbad
    have hh : 0 < h := Finset.card_pos.mpr hI
    have hh' : h - 1 + 1 = h := by omega
    have hz' : z + d ≤ Rq.card * d + h * d := by nlinarith [hz]
    have hsz : h + z ≤ x + h * d + 1 := by omega
    let k := x + h * d + 1 - (h + z)
    have hk : k + (h + z) = x + h * d + 1 := Nat.sub_add_cancel hsz
    have hphi : S.image φ = Rq := by
      change S.image (fun n : ℕ => QuotientAddGroup.mk (n : ZMod q)) =
        (S.image (fun n : ℕ => (n : ZMod q))).image π
      rw [Finset.image_image]
      rfl
    let O := S.filter (fun n => φ n ∈ Pq)
    let U := S.filter (fun n => φ n ∈ C)
    have hpart : O.card + U.card = S.card := by
      have hb := fiber_partition_card S φ Pq
      rw [hphi] at hb
      exact hb
    have hold : T.card + Pq.card * d ≤ O.card := by
      have hb := quotient_old_region_growth S T q hq hR hT htrans hsat
      change T.card + (P + R.addStab).card ≤ O.card at hb
      rw [hPcard] at hb
      exact hb
    have hfiber : ∀ c ∈ C, k ≤ (S.filter (fun n => φ n = c)).card := by
      intro c hc
      have hcr : c ∈ R.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H) := by
        change c ∈ Rq
        exact (Finset.mem_sdiff.mp hc).1
      have hb := stabilized_sumset_fiber_bound I A f R hR rfl c hcr
      change x + h * d + 1 ≤ (S.filter (fun n => φ n = c)).card + h + z at hb
      omega
    have hU : C.card * k ≤ U.card := by
      rw [show U.card = ∑ c ∈ C, (S.filter (fun n => φ n = c)).card from
        fiber_region_card_eq_sum S φ C]
      calc
        C.card * k = ∑ _c ∈ C, k := by simp
        _ ≤ _ := Finset.sum_le_sum hfiber
    apply periodic_lifting_arithmetic h d x z Pq.card Rq.card C.card k T.card S.card
      hh ht hpr hz hbad' hk
    omega
  · omega
end E345Port
end
section
namespace E345Port
open scoped Classical Pointwise
theorem quotient_new_class_of_generating {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (P B : Finset G) (hP : P.Nonempty) (hzero : 0 ∈ B)
    (hgen : AddSubgroup.closure (B : Set G) = ⊤)
    (hne : P + B ≠ Finset.univ) :
    let R := P + B
    let H := AddAction.stabilizer G (R : Set G)
    P.image (QuotientAddGroup.mk : G → G ⧸ H) ⊂
      R.image (QuotientAddGroup.mk : G → G ⧸ H) := by
  classical
  let R := P + B
  let H := AddAction.stabilizer G (R : Set G)
  let π := (QuotientAddGroup.mk' H)
  have hR : R.Nonempty := hP.add ⟨0, hzero⟩
  have hPR : P ⊆ R := by
    intro p hp
    exact Finset.mem_add.mpr ⟨p, hp, 0, hzero, add_zero p⟩
  have hsat : P + R.addStab ⊆ R := by
    calc
      P + R.addStab ⊆ R + R.addStab := Finset.add_subset_add hPR (Finset.Subset.refl _)
      _ = R := Finset.add_addStab R
  change P.image π ⊂ R.image π
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.image_subset_image hPR, ?_⟩
  intro heq
  have hRP : R = P + R.addStab := by
    apply Finset.Subset.antisymm
    · intro g hg
      apply (stabilizer_quotient_mem_image R P hR g).mp
      change π g ∈ P.image π
      rw [heq]
      exact Finset.mem_image_of_mem π hg
    · exact hsat
  have hfixed : R + B = R := by
    calc
      R + B = (P + R.addStab) + B := by rw [← hRP]
      _ = (P + B) + R.addStab := by ac_rfl
      _ = R := Finset.add_addStab R
  have hB : B ⊆ R.addStab := (Finset.add_subset_left_iff hR).mp hfixed.subset
  have hH : H = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply (AddSubgroup.closure_le H).2
    intro g hg
    change g ∈ (AddAction.stabilizer G (R : Set G) : Set G)
    rw [← Finset.coe_addStab hR]
    exact hB hg
  apply hne
  change R = Finset.univ
  apply Finset.eq_univ_of_forall
  intro g
  have hRcopy := hR
  obtain ⟨r, hr⟩ := hRcopy
  have hd : g - r ∈ R.addStab := by
    change g - r ∈ (R.addStab : Set G)
    rw [Finset.coe_addStab hR]
    change g - r ∈ H
    rw [hH]
    trivial
  rw [← Finset.add_addStab R]
  exact Finset.mem_add.mpr ⟨r, hr, g - r, hd, by abel⟩
end E345Port
end
section
namespace E345Port
open scoped Classical Pointwise
theorem integer_sumset_growth_of_generating {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A : ι → Finset ℕ) (j : ι) (hj : j ∈ I)
    (hA : ∀ i ∈ I, (A i).Nonempty) (q : ℕ) (hq : 0 < q) [NeZero q]
    (hzero : 0 ∈ A j) (hendpoint : q ∈ A j)
    (hgen : AddSubgroup.closure (naturalResidueImage (A j) q : Set (ZMod q)) = ⊤) :
    (∑ i ∈ I.erase j, A i).card +
        min q ((∑ i ∈ I, (naturalResidueImage (A i) q).card) + 1 - I.card) ≤
      (∑ i ∈ I, A i).card := by
  classical
  let T := ∑ i ∈ I.erase j, A i
  let S := ∑ i ∈ I, A i
  let P := naturalResidueImage T q
  let R := naturalResidueImage S q
  let B := naturalResidueImage (A j) q
  have hsum : S = T + A j := by
    change (∑ i ∈ I, A i) = (∑ i ∈ I.erase j, A i) + A j
    rw [← Finset.add_sum_erase I A hj, add_comm]
  have hT : T ⊆ S := by
    rw [hsum]
    intro t ht
    exact Finset.mem_add.mpr ⟨t, ht, 0, hzero, add_zero t⟩
  have htrans : T.image (fun n => n + q) ⊆ S := by
    rw [hsum]
    intro n hn
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_add.mpr ⟨t, ht, q, hendpoint, rfl⟩
  have hres : R = P + B := by
    change S.image (Nat.castAddMonoidHom (ZMod q)) =
      T.image (Nat.castAddMonoidHom (ZMod q)) + (A j).image (Nat.castAddMonoidHom (ZMod q))
    rw [hsum, Finset.image_add]
  have hP : P.Nonempty := Finset.image_nonempty.mpr
    (indexed_sumset_nonempty (I.erase j) A (fun i hi => hA i (Finset.mem_of_mem_erase hi)))
  have hR : R.Nonempty := Finset.image_nonempty.mpr (indexed_sumset_nonempty I A hA)
  have hglobal := endpoint_extension_card_growth T S q hq hT htrans
  by_cases hfull : R = Finset.univ
  · have hcard : R.card = q := by rw [hfull, Finset.card_univ, ZMod.card]
    change T.card + R.card ≤ S.card at hglobal
    rw [hcard] at hglobal
    exact (Nat.add_le_add_left (Nat.min_le_left _ _) T.card).trans hglobal
  · have hsat : P + R.addStab ⊆ R := by
      have hPR : P ⊆ R := Finset.image_subset_image hT
      calc
        P + R.addStab ⊆ R + R.addStab := Finset.add_subset_add hPR (Finset.Subset.refl _)
        _ = R := Finset.add_addStab R
    have hnew :
        let R' := naturalResidueImage S q
        let H := AddAction.stabilizer (ZMod q) (R' : Set (ZMod q))
        P.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H) ⊂
          R'.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ H) := by
      dsimp only
      change P.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ AddAction.stabilizer (ZMod q) (R : Set (ZMod q))) ⊂
        R.image (QuotientAddGroup.mk : ZMod q → ZMod q ⧸ AddAction.stabilizer (ZMod q) (R : Set (ZMod q)))
      rw [hres]
      apply quotient_new_class_of_generating P B hP
      · exact Finset.mem_image.mpr ⟨0, hzero, by simp⟩
      · exact hgen
      · rwa [← hres]
    have hb := periodic_sumset_lifting I ⟨j, hj⟩ A hA T q hq hT htrans hsat hnew
    change T.card + (∑ i ∈ I, (naturalResidueImage (A i) q).card) + 1 ≤ S.card + I.card at hb
    have htcard : T.card ≤ S.card := Finset.card_le_card hT
    have hmin := Nat.min_le_right q ((∑ i ∈ I, (naturalResidueImage (A i) q).card) + 1 - I.card)
    change T.card + min q ((∑ i ∈ I, (naturalResidueImage (A i) q).card) + 1 - I.card) ≤ S.card
    omega
end E345Port
end
section
namespace E345Port
theorem natural_gcd_mem_addSubgroup (q : ℕ) (H : AddSubgroup (ZMod q))
    (a b : ℕ) (ha : (a : ZMod q) ∈ H) (hb : (b : ZMod q) ∈ H) :
    (Nat.gcd a b : ZMod q) ∈ H := by
  have heq := congrArg (fun n : ℤ => (n : ZMod q)) (Nat.gcd_eq_gcd_ab a b)
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul] at heq
  rw [heq]
  have hs := H.add_mem (H.zsmul_mem ha (Nat.gcdA a b)) (H.zsmul_mem hb (Nat.gcdB a b))
  simpa only [zsmul_eq_mul, mul_comm] using hs
theorem natural_finset_gcd_mem_addSubgroup (q : ℕ) (H : AddSubgroup (ZMod q))
    (A : Finset ℕ) (hA : ∀ a ∈ A, (a : ZMod q) ∈ H) :
    ((A.gcd id : ℕ) : ZMod q) ∈ H := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.gcd_empty, Nat.cast_zero] using H.zero_mem
  | @insert a A ha ih =>
    rw [Finset.gcd_insert]
    exact natural_gcd_mem_addSubgroup q H a (A.gcd id)
      (hA a (Finset.mem_insert_self _ _))
      (ih (fun b hb => hA b (Finset.mem_insert_of_mem hb)))
theorem natural_residue_generates_of_gcd_one (A : Finset ℕ) (q : ℕ) [NeZero q]
    (hgcd : A.gcd id = 1) :
    AddSubgroup.closure (naturalResidueImage A q : Set (ZMod q)) = ⊤ := by
  let H := AddSubgroup.closure (naturalResidueImage A q : Set (ZMod q))
  have hA : ∀ a ∈ A, (a : ZMod q) ∈ H := by
    intro a ha
    apply AddSubgroup.subset_closure
    exact Finset.mem_image_of_mem _ ha
  have hone : (1 : ZMod q) ∈ H := by
    have h := natural_finset_gcd_mem_addSubgroup q H A hA
    simpa only [hgcd, Nat.cast_one] using h
  apply top_unique
  intro r _
  have hm := H.nsmul_mem hone r.val
  simpa only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] using hm
theorem natural_residue_generates_of_no_progression (A : Finset ℕ) (q : ℕ) [NeZero q]
    (hA : ∀ d a : ℕ, (∀ n ∈ A, n % d = a % d) → d = 1) :
    AddSubgroup.closure (naturalResidueImage A q : Set (ZMod q)) = ⊤ := by
  apply natural_residue_generates_of_gcd_one A q
  apply hA (A.gcd id) 0
  intro n hn
  have hd : (A.gcd id : ℕ) ∣ n := Finset.gcd_dvd (f := id) hn
  rw [Nat.mod_eq_zero_of_dvd hd, Nat.zero_mod]
end E345Port
end
section
namespace E345Port
theorem natCast_eq_on_closed_interval (q x y : ℕ) (hq : 0 < q)
    (hx : x ≤ q) (hy : y ≤ q) :
    (x : ZMod q) = (y : ZMod q) ↔
      x = y ∨ (x = 0 ∧ y = q) ∨ (x = q ∧ y = 0) := by
  constructor
  · intro h
    have hv : x % q = y % q := by
      simpa only [ZMod.val_natCast] using congrArg (fun z : ZMod q => z.val) h
    by_cases hxq : x = q
    · subst x
      by_cases hyq : y = q
      · exact Or.inl hyq.symm
      · rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega : y < q)] at hv
        exact Or.inr (Or.inr ⟨rfl, hv.symm⟩)
    · by_cases hyq : y = q
      · subst y
        rw [Nat.mod_eq_of_lt (by omega : x < q), Nat.mod_self] at hv
        exact Or.inr (Or.inl ⟨hv, rfl⟩)
      · rw [Nat.mod_eq_of_lt (by omega : x < q), Nat.mod_eq_of_lt (by omega : y < q)] at hv
        exact Or.inl hv
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact congrArg (fun n : ℕ => (n : ZMod q)) h
    · simp
    · simp
theorem naturalResidueImage_card_of_not_both_endpoints (A : Finset ℕ) (q : ℕ)
    (hq : 0 < q) (hA : A ⊆ Finset.Icc 0 q) (hends : ¬ (0 ∈ A ∧ q ∈ A)) :
    (naturalResidueImage A q).card = A.card := by
  classical
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have h := (natCast_eq_on_closed_interval q x y hq
    (Finset.mem_Icc.mp (hA hx)).2 (Finset.mem_Icc.mp (hA hy)).2).mp hxy
  rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact False.elim (hends ⟨hx, hy⟩)
  · exact False.elim (hends ⟨hy, hx⟩)
theorem naturalResidueImage_card_closed_interval (A : Finset ℕ) (q : ℕ)
    (hq : 0 < q) (hA : A ⊆ Finset.Icc 0 q) :
    (naturalResidueImage A q).card = if 0 ∈ A ∧ q ∈ A then A.card - 1 else A.card := by
  classical
  by_cases hends : 0 ∈ A ∧ q ∈ A
  · rw [ite_eq_left hends]
    have himage : naturalResidueImage A q = naturalResidueImage (A.erase q) q := by
      apply Finset.Subset.antisymm
      · intro r hr
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
        by_cases hxq : x = q
        · subst x
          exact Finset.mem_image.mpr ⟨0, Finset.mem_erase.mpr ⟨by omega, hends.1⟩, by simp⟩
        · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxq, hx⟩, rfl⟩
      · exact Finset.image_subset_image (Finset.erase_subset _ _)
    rw [himage, naturalResidueImage_card_of_not_both_endpoints (A.erase q) q hq
      ((Finset.erase_subset _ _).trans hA) (by simp), Finset.card_erase_of_mem hends.2]
  · rw [ite_eq_right hends]
    exact naturalResidueImage_card_of_not_both_endpoints A q hq hA hends
end E345Port
end
section
namespace E345Port
open scoped Classical Pointwise
theorem lev_integer_growth {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A : ι → Finset ℕ) (j : ι) (hj : j ∈ I)
    (hA : ∀ i ∈ I, (A i).Nonempty) (q : ℕ) (hq : 0 < q) [NeZero q]
    (hbound : ∀ i ∈ I, A i ⊆ Finset.Icc 0 q)
    (hzero : 0 ∈ A j) (hendpoint : q ∈ A j)
    (hprimitive : ∀ d a : ℕ, (∀ n ∈ A j, n % d = a % d) → d = 1) :
    (∑ i ∈ I.erase j, A i).card +
        min q ((∑ i ∈ I, if 0 ∈ A i ∧ q ∈ A i then (A i).card - 1 else (A i).card) +
          1 - I.card) ≤ (∑ i ∈ I, A i).card := by
  have hg := natural_residue_generates_of_no_progression (A j) q hprimitive
  have hb := integer_sumset_growth_of_generating I A j hj hA q hq hzero hendpoint hg
  have heq : (∑ i ∈ I, (naturalResidueImage (A i) q).card) =
      ∑ i ∈ I, if 0 ∈ A i ∧ q ∈ A i then (A i).card - 1 else (A i).card := by
    apply Finset.sum_congr rfl
    intro i hi
    exact naturalResidueImage_card_closed_interval (A i) q hq (hbound i hi)
  rwa [heq] at hb
theorem lev_uniform_growth {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A : ι → Finset ℕ) (j : ι) (hj : j ∈ I)
    (q n : ℕ) (hq : 0 < q) [NeZero q] (hn : 2 ≤ n)
    (hcard : ∀ i ∈ I, n ≤ (A i).card)
    (hbound : ∀ i ∈ I, A i ⊆ Finset.Icc 0 q)
    (hzero : 0 ∈ A j) (hendpoint : q ∈ A j)
    (hprimitive : ∀ d a : ℕ, (∀ v ∈ A j, v % d = a % d) → d = 1) :
    (∑ i ∈ I.erase j, A i).card + min q (I.card * (n - 2) + 1) ≤
      (∑ i ∈ I, A i).card := by
  have hA : ∀ i ∈ I, (A i).Nonempty := by
    intro i hi
    apply Finset.card_pos.mp
    have hc := hcard i hi
    omega
  have hb := lev_integer_growth I A j hj hA q hq hbound hzero hendpoint hprimitive
  let f := fun i => if 0 ∈ A i ∧ q ∈ A i then (A i).card - 1 else (A i).card
  have hsum : I.card * (n - 1) ≤ ∑ i ∈ I, f i := by
    calc
      I.card * (n - 1) = ∑ _i ∈ I, (n - 1) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have hc := hcard i hi
        dsimp only [f]
        split_ifs <;> omega
  have heq : I.card * (n - 1) = I.card * (n - 2) + I.card := by
    have heq' : n - 1 = (n - 2) + 1 := by omega
    rw [heq', Nat.mul_add, mul_one]
  have hm : I.card * (n - 2) + 1 ≤ (∑ i ∈ I, f i) + 1 - I.card := by omega
  have hmin := min_le_min_left q hm
  exact (Nat.add_le_add_left hmin _).trans hb
end E345Port
end
section
namespace E345Port
open scoped Pointwise
def natSetSpan (A : Finset ℕ) : ℕ := A.sup id
theorem le_natSetSpan {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) : a ≤ natSetSpan A :=
  Finset.le_sup (f := id) ha
theorem natSetSpan_mem {A : Finset ℕ} (hA : A.Nonempty) : natSetSpan A ∈ A := by
  simpa only [natSetSpan, Set.image_id, Finset.mem_coe] using
    (Finset.sup_mem_of_nonempty (f := id) hA)
theorem natSetSpan_upper (A : Finset ℕ) : A ⊆ Finset.Icc 0 (natSetSpan A) := by
  intro a ha
  exact Finset.mem_Icc.mpr ⟨Nat.zero_le a, le_natSetSpan ha⟩
theorem natSetSpan_le_of_bound {A : Finset ℕ} {L : ℕ} (hA : A ⊆ Finset.Icc 0 L) :
    natSetSpan A ≤ L := by
  apply Finset.sup_le
  intro a ha
  exact (Finset.mem_Icc.mp (hA ha)).2
theorem indexed_sumset_span {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (A : ι → Finset ℕ) (hA : ∀ i ∈ I, (A i).Nonempty) :
    natSetSpan (∑ i ∈ I, A i) = ∑ i ∈ I, natSetSpan (A i) := by
  apply le_antisymm
  · exact natSetSpan_le_of_bound (indexed_sumset_bound I A (fun i => natSetSpan (A i))
      (fun i _ => natSetSpan_upper (A i)))
  · apply le_natSetSpan
    exact (mem_indexed_sumset I A _).mpr
      ⟨fun i => natSetSpan (A i), (fun i hi => natSetSpan_mem (hA i hi)), rfl⟩
theorem card_le_natSetSpan_add_one (A : Finset ℕ) : A.card ≤ natSetSpan A + 1 := by
  have h := Finset.card_le_card (natSetSpan_upper A)
  simpa using h
end E345Port
end
section
namespace E345Port
open scoped Classical Pointwise
theorem sorted_prefix_growth_step (A : ℕ → Finset ℕ) (k n j : ℕ)
    (hn : 2 ≤ n) (hj : j < k)
    (hcard : ∀ i < k, n ≤ (A i).card)
    (hzero : ∀ i < k, 0 ∈ A i)
    (hprimitive : ∀ i < k, ∀ d a : ℕ, (∀ v ∈ A i, v % d = a % d) → d = 1)
    (hmono : ∀ i l, i ≤ l → l < k → natSetSpan (A i) ≤ natSetSpan (A l)) :
    (∑ i ∈ Finset.range j, A i).card +
        min (natSetSpan (A j)) ((j + 1) * (n - 2) + 1) ≤
      (∑ i ∈ Finset.range (j + 1), A i).card := by
  have hAj : (A j).Nonempty := ⟨0, hzero j hj⟩
  have hq : 0 < natSetSpan (A j) := by
    have hc := card_le_natSetSpan_add_one (A j)
    have hcn := hcard j hj
    omega
  let _ : NeZero (natSetSpan (A j)) := ⟨by omega⟩
  have hb := lev_uniform_growth (Finset.range (j + 1)) A j (by simp)
    (natSetSpan (A j)) n hq hn
    (fun i hi => hcard i (by have := Finset.mem_range.mp hi; omega))
    (fun i hi => by
      intro v hv
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,
        (le_natSetSpan hv).trans (hmono i j (by have := Finset.mem_range.mp hi; omega) hj)⟩)
    (hzero j hj) (natSetSpan_mem hAj) (hprimitive j hj)
  have herase : (Finset.range (j + 1)).erase j = Finset.range j := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_range]
    omega
  simpa only [Finset.card_range, herase] using hb
theorem sorted_prefix_card_lower (A : ℕ → Finset ℕ) (k n : ℕ)
    (hn : 2 ≤ n)
    (hcard : ∀ i < k, n ≤ (A i).card)
    (hzero : ∀ i < k, 0 ∈ A i)
    (hprimitive : ∀ i < k, ∀ d a : ℕ, (∀ v ∈ A i, v % d = a % d) → d = 1)
    (hmono : ∀ i l, i ≤ l → l < k → natSetSpan (A i) ≤ natSetSpan (A l)) :
    1 + (∑ j ∈ Finset.range k, min (natSetSpan (A j)) ((j + 1) * (n - 2) + 1)) ≤
      (∑ i ∈ Finset.range k, A i).card := by
  have hprefix : ∀ l ≤ k,
      1 + (∑ j ∈ Finset.range l, min (natSetSpan (A j)) ((j + 1) * (n - 2) + 1)) ≤
        (∑ i ∈ Finset.range l, A i).card := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro hl
      have hprev := ih (by omega)
      have hstep := sorted_prefix_growth_step A k n l hn (by omega) hcard hzero hprimitive hmono
      rw [Finset.sum_range_succ]
      omega
  exact hprefix k le_rfl
end E345Port
end
section
namespace E345Port
open scoped Classical Pointwise
theorem paired_span_min_bound (L : ℕ → ℕ) (h n : ℕ) (hn : 2 ≤ n)
    (hlower : ∀ i < 2 * h, n - 1 ≤ L i)
    (hupper : ∀ i < 2 * h, L i ≤ (h + 1) * (n - 2) + 1)
    (hpair : ∀ i < h, L i ≤ L (h + i)) :
    (∑ i ∈ Finset.range (2 * h), L i) + 2 * h * (n - 1) ≤
      2 * ∑ i ∈ Finset.range (2 * h), min (L i) ((i + 1) * (n - 2) + 1) := by
  let M := fun i => min (L i) ((i + 1) * (n - 2) + 1)
  have hlow : h * (n - 1) ≤ ∑ i ∈ Finset.range h, M i := by
    calc
      h * (n - 1) = ∑ _i ∈ Finset.range h, (n - 1) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hLi := hlower i (by omega)
        have hm : n - 1 ≤ (i + 1) * (n - 2) + 1 := by
          have heq : n - 1 = (n - 2) + 1 := by omega
          nlinarith [Nat.zero_le (i * (n - 2))]
        exact le_min hLi hm
  have hsat : (∑ i ∈ Finset.range h, M (h + i)) = ∑ i ∈ Finset.range h, L (h + i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hLi := hupper (h + i) (by omega)
    have hm : (h + 1) * (n - 2) ≤ (h + i + 1) * (n - 2) := by
      nlinarith [Nat.zero_le (i * (n - 2))]
    exact min_eq_left (hLi.trans (Nat.add_le_add_right hm 1))
  have hpairs : (∑ i ∈ Finset.range h, L i) ≤ ∑ i ∈ Finset.range h, L (h + i) :=
    Finset.sum_le_sum (fun i hi => hpair i (Finset.mem_range.mp hi))
  change (∑ i ∈ Finset.range (2 * h), L i) + 2 * h * (n - 1) ≤
    2 * ∑ i ∈ Finset.range (2 * h), M i
  rw [show 2 * h = h + h by omega, Finset.sum_range_add, Finset.sum_range_add, hsat]
  nlinarith
theorem sorted_prefix_density (A : ℕ → Finset ℕ) (h n : ℕ) (hn : 2 ≤ n)
    (hcard : ∀ i < 2 * h, n ≤ (A i).card)
    (hzero : ∀ i < 2 * h, 0 ∈ A i)
    (hprimitive : ∀ i < 2 * h, ∀ d a : ℕ, (∀ v ∈ A i, v % d = a % d) → d = 1)
    (hmono : ∀ i l, i ≤ l → l < 2 * h → natSetSpan (A i) ≤ natSetSpan (A l))
    (hupper : ∀ i < 2 * h, natSetSpan (A i) ≤ (h + 1) * (n - 2) + 1) :
    natSetSpan (∑ i ∈ Finset.range (2 * h), A i) + 2 * h * (n - 1) + 2 ≤
      2 * (∑ i ∈ Finset.range (2 * h), A i).card := by
  have hnon : ∀ i ∈ Finset.range (2 * h), (A i).Nonempty :=
    fun i hi => ⟨0, hzero i (Finset.mem_range.mp hi)⟩
  have hg := sorted_prefix_card_lower A (2 * h) n hn hcard hzero hprimitive hmono
  have hp := paired_span_min_bound (fun i => natSetSpan (A i)) h n hn
    (fun i hi => by
      have hc := hcard i hi
      have hs := card_le_natSetSpan_add_one (A i)
      omega) hupper (fun i hi => hmono i (h + i) (by omega) (by omega))
  rw [indexed_sumset_span (Finset.range (2 * h)) A hnon]
  nlinarith
end E345Port
end
section
namespace E345Port
theorem sum_range_even_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    (∑ i ∈ Finset.range (2 * k), f i) =
      (∑ i ∈ Finset.range k, f (2 * i)) + (∑ i ∈ Finset.range k, f (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ac_rfl
theorem alternating_span_balance (L : ℕ → ℕ) (k l : ℕ)
    (hmono : ∀ i j, i ≤ j → j < 2 * k → L i ≤ L j)
    (hbound : ∀ i < 2 * k, L i ≤ l) :
    (∑ i ∈ Finset.range k, L (2 * i)) ≤ (∑ i ∈ Finset.range k, L (2 * i + 1)) ∧
      (∑ i ∈ Finset.range k, L (2 * i + 1)) ≤ (∑ i ∈ Finset.range k, L (2 * i)) + l := by
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    exact hmono _ _ (by omega) (by have := Finset.mem_range.mp hi; omega)
  · have htel : ∀ h ≤ k,
        (∑ i ∈ Finset.range h, L (2 * i + 1)) + L 0 ≤
          (∑ i ∈ Finset.range h, L (2 * i)) + L (2 * h - 1) := by
      intro h
      induction h with
      | zero => simp
      | succ h ih =>
        intro hh
        have hi := ih (by omega)
        have hnext : L (2 * h - 1) ≤ L (2 * h) := hmono _ _ (by omega) (by omega)
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          show 2 * (h + 1) - 1 = 2 * h + 1 by omega]
        omega
    by_cases hk : k = 0
    · subst k
      simp
    · have ht := htel k le_rfl
      have hb := hbound (2 * k - 1) (by omega)
      omega
end E345Port
end
section
namespace E345Port
theorem dense_int_sumset_interval (A B : Finset ℤ) (L₁ L₂ : ℕ)
    (hA : A ⊆ Finset.Icc 0 (L₁ : ℤ)) (hB : B ⊆ Finset.Icc 0 (L₂ : ℤ))
    (hL₁ : (L₁ : ℤ) ≤ (A.card + B.card : ℕ) - 2)
    (hL₂ : (L₂ : ℤ) ≤ (A.card + B.card : ℕ) - 2)
    (g : ℤ) (hlo : (L₁ : ℤ) + L₂ - ((A.card + B.card : ℕ) - 2) ≤ g)
    (hhi : g ≤ (A.card + B.card : ℕ) - 2) :
    ∃ a ∈ A, ∃ b ∈ B, a + b = g := by
  classical
  let R := B.image (fun b => g - b)
  let U := Finset.Icc (min 0 (g - L₂)) (max (L₁ : ℤ) g)
  have hAU : A ⊆ U := by
    intro a ha
    have ha' := Finset.mem_Icc.mp (hA ha)
    apply Finset.mem_Icc.mpr
    omega
  have hRU : R ⊆ U := by
    intro r hr
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hr
    have hb' := Finset.mem_Icc.mp (hB hb)
    apply Finset.mem_Icc.mpr
    omega
  have hRcard : R.card = B.card := by
    change (B.image (fun b => g - b)).card = B.card
    apply Finset.card_image_of_injective
    intro a b hab
    change g - a = g - b at hab
    omega
  have hUcard : (U.card : ℤ) = max (L₁ : ℤ) g + 1 - min 0 (g - L₂) := by
    change ((Finset.Icc (min 0 (g - L₂)) (max (L₁ : ℤ) g)).card : ℤ) = _
    rw [Int.card_Icc]
    omega
  have hU : U.card < A.card + R.card := by
    rw [hRcard]
    have h : (U.card : ℤ) < (A.card + B.card : ℕ) := by omega
    exact_mod_cast h
  obtain ⟨a, ha⟩ := Finset.inter_nonempty_of_card_lt_card_add_card hAU hRU hU
  obtain ⟨haA, haR⟩ := Finset.mem_inter.mp ha
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp haR
  exact ⟨a, haA, b, hb, by omega⟩
theorem dense_nat_sumset_interval (A B : Finset ℕ) (L₁ L₂ : ℕ)
    (hA : A ⊆ Finset.Icc 0 L₁) (hB : B ⊆ Finset.Icc 0 L₂)
    (hL₁ : L₁ + 2 ≤ A.card + B.card) (hL₂ : L₂ + 2 ≤ A.card + B.card)
    (g : ℕ) (hlo : L₁ + L₂ ≤ g + (A.card + B.card - 2))
    (hhi : g ≤ A.card + B.card - 2) :
    ∃ a ∈ A, ∃ b ∈ B, a + b = g := by
  classical
  let A' := A.image (fun a : ℕ => (a : ℤ))
  let B' := B.image (fun b : ℕ => (b : ℤ))
  have hcast : Function.Injective (fun n : ℕ => (n : ℤ)) := by
    intro m n hmn
    change (m : ℤ) = (n : ℤ) at hmn
    exact Int.ofNat.inj hmn
  have hAi : A'.card = A.card := Finset.card_image_of_injective _ hcast
  have hBi : B'.card = B.card := Finset.card_image_of_injective _ hcast
  have hAs : A' ⊆ Finset.Icc 0 (L₁ : ℤ) := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
    have hn' := Finset.mem_Icc.mp (hA hn)
    exact Finset.mem_Icc.mpr ⟨by positivity, by exact_mod_cast hn'.2⟩
  have hBs : B' ⊆ Finset.Icc 0 (L₂ : ℤ) := by
    intro b hb
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hb
    have hn' := Finset.mem_Icc.mp (hB hn)
    exact Finset.mem_Icc.mpr ⟨by positivity, by exact_mod_cast hn'.2⟩
  have h₁ : (L₁ : ℤ) ≤ (A'.card + B'.card : ℕ) - 2 := by
    rw [hAi, hBi]
    omega
  have h₂ : (L₂ : ℤ) ≤ (A'.card + B'.card : ℕ) - 2 := by
    rw [hAi, hBi]
    omega
  have hg₁ : (L₁ : ℤ) + L₂ - ((A'.card + B'.card : ℕ) - 2) ≤ g := by
    rw [hAi, hBi]
    omega
  have hg₂ : (g : ℤ) ≤ (A'.card + B'.card : ℕ) - 2 := by
    rw [hAi, hBi]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := dense_int_sumset_interval A' B' L₁ L₂ hAs hBs h₁ h₂ g hg₁ hg₂
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
  exact ⟨u, hu, v, hv, by exact_mod_cast hab⟩
end E345Port
end
section
namespace E345Port
open scoped Classical Pointwise
theorem interval_of_dense_balanced_sumsets (A B : Finset ℕ) (l m : ℕ)
    (hdA : natSetSpan A + m + 2 ≤ 2 * A.card)
    (hdB : natSetSpan B + m + 2 ≤ 2 * B.card)
    (hbalance : natSetSpan A ≤ natSetSpan B ∧ natSetSpan B ≤ natSetSpan A + l)
    (hl : l ≤ 2 * m) :
    ∃ a L : ℕ, 2 * m ≤ L ∧ ∀ g ∈ Finset.Icc a (a + L), g ∈ A + B := by
  let s := natSetSpan A + natSetSpan B
  let c := A.card + B.card - 2
  have hcardA := card_le_natSetSpan_add_one A
  have hcardB := card_le_natSetSpan_add_one B
  have hc : c ≤ s := by dsimp only [c, s]; omega
  have hd : s + 2 * m ≤ 2 * c := by dsimp only [c, s]; omega
  have hA : natSetSpan A + 2 ≤ A.card + B.card := by dsimp only [s, c] at *; omega
  have hB : natSetSpan B + 2 ≤ A.card + B.card := by dsimp only [s, c] at *; omega
  refine ⟨s - c, 2 * c - s, ?_, ?_⟩
  · omega
  · intro g hg
    have hgg := Finset.mem_Icc.mp hg
    obtain ⟨a, ha, b, hb, hab⟩ := dense_nat_sumset_interval A B (natSetSpan A) (natSetSpan B)
      (natSetSpan_upper A) (natSetSpan_upper B) hA hB g
      (by change s ≤ g + c; omega) (by change g ≤ c; omega)
    exact Finset.mem_add.mpr ⟨a, ha, b, hb, hab⟩
end E345Port
end
section
namespace E345Port
open scoped Classical Pointwise
theorem sorted_128_sumset_interval (A : ℕ → Finset ℕ) (n l : ℕ) (hn : 2 ≤ n)
    (hcard : ∀ i < 128, n ≤ (A i).card)
    (hzero : ∀ i < 128, 0 ∈ A i)
    (hprimitive : ∀ i < 128, ∀ d a : ℕ, (∀ v ∈ A i, v % d = a % d) → d = 1)
    (hmono : ∀ i j, i ≤ j → j < 128 → natSetSpan (A i) ≤ natSetSpan (A j))
    (hupper : ∀ i < 128, natSetSpan (A i) ≤ l)
    (hl : l ≤ 33 * (n - 2) + 1) :
    ∃ a L : ℕ, 128 * (n - 1) ≤ L ∧
      ∀ g ∈ Finset.Icc a (a + L), g ∈ ∑ i ∈ Finset.range 128, A i := by
  let E := fun i => A (2 * i)
  let O := fun i => A (2 * i + 1)
  let S₀ := ∑ i ∈ Finset.range 64, E i
  let S₁ := ∑ i ∈ Finset.range 64, O i
  have he : natSetSpan S₀ + 64 * (n - 1) + 2 ≤ 2 * S₀.card := by
    apply sorted_prefix_density E 32 n hn
    · intro i hi
      exact hcard _ (by omega)
    · intro i hi
      exact hzero _ (by omega)
    · intro i hi
      exact hprimitive _ (by omega)
    · intro i j hij hj
      exact hmono _ _ (by omega) (by omega)
    · intro i hi
      exact (hupper _ (by omega)).trans hl
  have ho : natSetSpan S₁ + 64 * (n - 1) + 2 ≤ 2 * S₁.card := by
    apply sorted_prefix_density O 32 n hn
    · intro i hi
      exact hcard _ (by omega)
    · intro i hi
      exact hzero _ (by omega)
    · intro i hi
      exact hprimitive _ (by omega)
    · intro i j hij hj
      exact hmono _ _ (by omega) (by omega)
    · intro i hi
      exact (hupper _ (by omega)).trans hl
  have hbalance : natSetSpan S₀ ≤ natSetSpan S₁ ∧ natSetSpan S₁ ≤ natSetSpan S₀ + l := by
    have hnE : ∀ i ∈ Finset.range 64, (E i).Nonempty :=
      fun i hi => ⟨0, hzero _ (by have := Finset.mem_range.mp hi; omega)⟩
    have hnO : ∀ i ∈ Finset.range 64, (O i).Nonempty :=
      fun i hi => ⟨0, hzero _ (by have := Finset.mem_range.mp hi; omega)⟩
    rw [indexed_sumset_span (Finset.range 64) E hnE, indexed_sumset_span (Finset.range 64) O hnO]
    exact alternating_span_balance (fun i => natSetSpan (A i)) 64 l hmono hupper
  have hl' : l ≤ 2 * (64 * (n - 1)) := by omega
  obtain ⟨a, L, hL, hI⟩ := interval_of_dense_balanced_sumsets S₀ S₁ l (64 * (n - 1)) he ho hbalance hl'
  refine ⟨a, L, by omega, ?_⟩
  intro g hg
  rw [show 128 = 2 * 64 by norm_num, sum_range_even_odd]
  exact hI g hg
end E345Port
end
section
namespace E345Port
open scoped Classical Pointwise
theorem interval_for_128_sets (A : Fin 128 → Finset ℕ) (n l : ℕ) (hn : 2 ≤ n)
    (hcard : ∀ i, n ≤ (A i).card) (hzero : ∀ i, 0 ∈ A i)
    (hprimitive : ∀ i, ∀ d a : ℕ, (∀ v ∈ A i, v % d = a % d) → d = 1)
    (hbound : ∀ i, A i ⊆ Finset.Icc 0 l) (hl : l ≤ 33 * (n - 2) + 1) :
    ∃ a L : ℕ, 128 * (n - 1) ≤ L ∧
      ∀ g ∈ Finset.Icc a (a + L), g ∈ ∑ i, A i := by
  classical
  let f := fun i : Fin 128 => natSetSpan (A i)
  let σ := Tuple.sort f
  let D := fun i : ℕ => A (σ (Fin.ofNat 128 i))
  have hsort : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have hmono : ∀ i j, i ≤ j → j < 128 → natSetSpan (D i) ≤ natSetSpan (D j) := by
    intro i j hij hj
    have hi : i < 128 := by omega
    apply hsort
    change i % 128 ≤ j % 128
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
    exact hij
  have hupper : ∀ i < 128, natSetSpan (D i) ≤ l := by
    intro i _
    exact natSetSpan_le_of_bound (hbound _)
  obtain ⟨a, L, hL, hI⟩ := sorted_128_sumset_interval D n l hn
    (fun i _ => hcard _) (fun i _ => hzero _) (fun i _ => hprimitive _)
    hmono hupper hl
  have hsum : (∑ i ∈ Finset.range 128, D i) = ∑ i, A i := by
    calc
      _ = ∑ i : Fin 128, D i.val := (Fin.sum_univ_eq_sum_range D 128).symm
      _ = ∑ i : Fin 128, A (σ i) := by simp only [D, Fin.ofNat_val_eq_self]
      _ = _ := Equiv.sum_comp σ A
  refine ⟨a, L, hL, ?_⟩
  intro g hg
  rw [← hsum]
  exact hI g hg
end E345Port
end
section
namespace E345Port
theorem lev_interval_covers_next_power (N k s : ℕ) (hk : 0 < k)
    (hN : 128 ≤ N) (hkN : 2 * k ≤ N) (hs : 4 ≤ s) :
    (N + 1) ^ k ≤ 128 * (s * N ^ k / 16 - 1) := by
  have hp : N ≤ N ^ k := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (show 1 ≤ N by omega) (show 1 ≤ k by omega))
  have hpower : 128 ≤ N ^ k := hN.trans hp
  have hmul : 4 * N ^ k ≤ s * N ^ k := Nat.mul_le_mul_right (N ^ k) hs
  have hmod := Nat.mod_lt (s * N ^ k) (show 0 < 16 by omega)
  have heq := Nat.mod_add_div (s * N ^ k) 16
  have hlarge : 2 * N ^ k ≤ 128 * (s * N ^ k / 16 - 1) := by omega
  exact (next_power_le_twice (by omega) hkN).trans hlarge
end E345Port
end
section
namespace E345Port
theorem sharp_interval_ratio (m : ℕ) (hm : 1536 ≤ m) :
    3 ≤ m / 16 ∧ 2 * m ≤ 33 * (m / 16 - 2) + 1 := by
  have hq : 96 ≤ m / 16 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hmod := Nat.mod_lt m (show 0 < 16 by omega)
  have heq := Nat.mod_add_div m 16
  omega
end E345Port
end
section
namespace E345Port
open scoped Classical Pointwise
theorem good_degrees_represented_interval
    (hinput : ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
      AntitoneOn w (Set.Iio J) ∧ weightMass J w = J ∧
      (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J,
        (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
      a ≤ (2 : ℝ) ^ 32 * (1 + Real.log (J : ℝ)) ^ 5)
    (hcb : CenterBound) :
    ∃ K : ℕ, ∀ Y : ℕ, K ≤ Y → ∃ k a L : ℕ,
      Y ≤ k ∧ k ≤ 2 * Y ∧ 20 ≤ k ∧ 2 * k ≤ fourierN k + 1 ∧
      representedInterval k (fourierN k) a L ∧
      (fourierN k + 1) ^ k ≤ L ∧ a ≤ 256 * (fourierN k) ^ (k + 1) := by
  classical
  obtain ⟨K, hK⟩ := good_degrees_gcd_one_groups hinput hcb
  refine ⟨K, ?_⟩
  intro Y hY
  obtain ⟨k, hkY, hk2Y, hk20, hlarge, J, hsub, hdisj, hcard, hspan, hprogression⟩ := hK Y hY
  let N := fourierN k
  let s := reserveGroupSize N k
  let m := s * N ^ k
  let A := fun j : Fin 128 => finitePowerSums (J j) k
  have hN : 40960 ≤ N := by dsimp only [N]; omega
  have hs : 4 ≤ s := by
    change 4 ≤ N / (512 * k)
    apply (Nat.le_div_iff_mul_le (show 0 < 512 * k by omega)).mpr
    dsimp only [N]
    omega
  have hp : N ≤ N ^ k := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (show 1 ≤ N by omega) (show 1 ≤ k by omega))
  have hm : 1536 ≤ m := by
    have hh := Nat.mul_le_mul_right (N ^ k) (show 1 ≤ s by omega)
    dsimp only [m]
    omega
  obtain ⟨hn, hratio⟩ := sharp_interval_ratio m hm
  have hbound : ∀ j, A j ⊆ Finset.Icc 0 (2 * m) := by
    intro j
    apply finitePowerSums_subset_interval
    have hb : ((∑ b ∈ J j, b ^ k : ℕ) : ℝ) < ((2 * m : ℕ) : ℝ) := by
      simpa only [m, s, N, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum,
        Nat.cast_pow, mul_assoc] using hspan j
    exact_mod_cast hb.le
  have hcardA : ∀ j, m / 16 ≤ (A j).card := by
    intro j
    have hb : (m : ℝ) / 16 ≤ (A j).card := by
      simpa only [A, m, s, N, Nat.cast_mul, Nat.cast_pow] using hcard j
    have hfloor : ((m / 16 : ℕ) : ℝ) ≤ (m : ℝ) / 16 := Nat.cast_div_le
    exact_mod_cast hfloor.trans hb
  obtain ⟨a, L, hL, hI⟩ := interval_for_128_sets A (m / 16) (2 * m) (by omega)
    hcardA (fun j => zero_mem_finitePowerSums (J j) k) hprogression hbound hratio
  have hrep : representedInterval k N a L := by
    intro g hga hgL
    have hg := hI g (Finset.mem_Icc.mpr ⟨hga, hgL⟩)
    obtain ⟨f, hf, hsum⟩ := (mem_indexed_sumset Finset.univ A g).mp hg
    rw [← hsum]
    exact representedUpTo_of_group_sums J k N hsub hdisj f (fun j => hf j (Finset.mem_univ _))
  have hnext : (N + 1) ^ k ≤ L :=
    (lev_interval_covers_next_power N k s (by omega) (by omega)
      (by dsimp only [N]; omega) hs).trans hL
  have haS := hI a (by simp)
  have haBound := (Finset.mem_Icc.mp
    (indexed_sumset_bound Finset.univ A (fun _ => 2 * m) (fun j _ => hbound j) haS)).2
  have ha : a ≤ 256 * N ^ (k + 1) := by
    have ha' : a ≤ 128 * (2 * m) := by simpa using haBound
    have hsN : s ≤ N := Nat.div_le_self N (512 * k)
    calc
      a ≤ 128 * (2 * m) := ha'
      _ = 256 * (s * N ^ k) := by dsimp only [m]; ring
      _ ≤ 256 * (N * N ^ k) := Nat.mul_le_mul_left 256 (Nat.mul_le_mul_right (N ^ k) hsN)
      _ = 256 * N ^ (k + 1) := by rw [pow_succ]; ring
  exact ⟨k, a, L, hkY, hk2Y, hk20, by dsimp only [N] at *; omega, hrep, hnext, ha⟩
end E345Port
end
section
namespace E345Port
theorem log_threshold_envelope_le (k : ℕ) (hk : 0 < k) :
    Real.log ((256 * (fourierN k) ^ (k + 1) : ℕ) : ℝ) ≤
      512 * (k : ℝ) * logScale k ^ 8 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hA : 1 ≤ logScale k ^ 8 := one_le_pow₀ (logScale_ge_one k hk)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hA0 : 0 ≤ logScale k ^ 8 := by positivity
  have hN : (0 : ℝ) < fourierN k := by exact_mod_cast fourierN_pos k
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hlog := log_fourierN_le k
  have hterm := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity)
  have h256 : Real.log (256 : ℝ) ≤ 255 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 256)
    norm_num at h ⊢
    exact h
  have ha := mul_le_mul_of_nonneg_left hA hk0
  have hb := mul_le_mul_of_nonneg_right hk1 hA0
  push_cast at hterm ⊢
  nlinarith
end E345Port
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
section
namespace E345Glue
open Filter
theorem finite (hinput : ∀ J : ℕ, 0<J → ∃ (w : ℕ → ℕ) (a : ℝ),
       AntitoneOn w (Set.Iio J) ∧ (∑ i ∈ Finset.range J, w i) = J ∧
       (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J, (w i : ℝ)*Real.cos (((i+1:ℕ):ℝ)*θ)) ∧
       a ≤ (2:ℝ)^32*(1+Real.log (J:ℝ))^5)
    (hcb : E345Port.CenterBound) :
    ∀ᶠ Y : ℕ in atTop, ∃ k N a L : ℕ,
    Y≤k ∧ k≤2*Y ∧ 0<k ∧ 2*k≤N+1 ∧ (N+1)^k≤L ∧
    Real.log (max 1 (a:ℝ)) ≤ 512*(k:ℝ)*(1+Real.log (2*(k:ℝ)))^8 ∧
    ∀ t≤L, ∃ S : Finset ℕ, (∀ i∈S, 0 < i ∧ i ≤ N) ∧ ∑ i∈S,i^k=a+t := by
  obtain ⟨K, hK⟩ := E345Port.good_degrees_represented_interval hinput hcb
  filter_upwards [eventually_ge_atTop K] with Y hY
  obtain ⟨k, a, L, hYk, hk2, h20, hN, rep, hL, ha⟩ := hK Y hY
  refine ⟨k, E345Port.fourierN k, a, L, hYk, hk2, by omega, hN, hL, ?_, ?_⟩
  · have env := E345Port.log_threshold_envelope_le k (by omega)
    have hscale : E345Port.logScale k = 1 + Real.log (2*(k:ℝ)) := by
      simp [E345Port.logScale]
    rw [hscale] at env
    refine le_trans ?_ env
    have hpos : (0:ℝ) < max 1 (a:ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    apply Real.log_le_log hpos
    have hNpos := E345Port.fourierN_pos k
    have hone : 1 ≤ 256 * (E345Port.fourierN k) ^ (k + 1) :=
      le_trans (by norm_num) (Nat.mul_le_mul_left 256 (Nat.one_le_pow _ _ hNpos))
    apply max_le
    · exact_mod_cast hone
    · exact_mod_cast ha
  · intro t ht
    obtain ⟨S, hS, hs⟩ := rep (a+t) (by omega) (by omega)
    exact ⟨S, hS, hs⟩
end E345Glue
end
open Filter Erdos345Envelope in
theorem OMA.solution : OMA.R_Erdos345_erdos_345_R1_H2_R1_H2_R1.H2 :=
  fun hinput hcb => E345Glue.finite hinput hcb
