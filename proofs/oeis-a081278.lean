import OMAStatements.S_oeis_a081278

namespace A081278Moments

def moment (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k * 2 ^ k * f k

lemma mass (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k * 2 ^ k = 3 ^ n := by
  simpa [mul_comm] using (add_pow (2 : ℕ) 1 n).symm

lemma addConst (n : ℕ) (f : ℕ → ℕ) (c : ℕ) :
    moment n (fun k => f k + c) = moment n f + 3 ^ n * c := by
  simp only [moment, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mass]

lemma lower (n : ℕ) (f : ℕ → ℕ) :
    moment (n + 1) (fun k => k * f k) =
      2 * (n + 1) * moment n (fun k => f (k + 1)) := by
  unfold moment
  rw [Finset.sum_range_succ' _ (n + 1), Finset.mul_sum]
  simp only [zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    _ = ((n + 1).choose (k + 1) * (k + 1)) * (2 ^ k * 2 * f (k + 1)) := by ring
    _ = _ := by rw [← Nat.add_one_mul_choose_eq]; ring

lemma clearDenominator (n : ℕ) :
    4 * OMA.S_oeis_a081278.a n = moment n (fun k => k * (k + 5)) + 4 * 3 ^ n := by
  calc
    _ = moment n (fun k => k * (k + 5) + 4) := by
      unfold OMA.S_oeis_a081278.a moment
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h : 4 ∣ 2 ^ k * (k + 1) * (k + 4) := by
        match k with
        | 0 | 1 => decide
        | k + 2 => exact ⟨2 ^ k * (k + 2 + 1) * (k + 2 + 4), by ring⟩
      calc
        _ = n.choose k * (2 ^ k * (k + 1) * (k + 4) / 4 * 4) := by ring
        _ = _ := by rw [Nat.div_mul_cancel h]; ring
    _ = _ := by rw [addConst]; ring

end A081278Moments

open A081278Moments in
theorem OMA.solution : type_of% @OMA.S_oeis_a081278.main := by
  intro n
  match n with
  | 0 | 1 => decide
  | n + 2 =>
    have first : moment (n + 1) (fun k => k) = 2 * (n + 1) * 3 ^ n := by
      simpa only [moment, mul_one, mass] using lower n (fun _ => 1)
    have h := clearDenominator (n + 2)
    rw [lower (n + 1) (fun k => k + 5), addConst (n + 1) (fun k => k) 6, first] at h
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 by decide)
    calc
      _ = 9 * (4 * OMA.S_oeis_a081278.a (n + 2)) := by ring
      _ = _ := by rw [h]; ring
