import OMAStatements.S_oeis_a092687

namespace CascadenceGrowth

open Finset Filter
open scoped Topology

private def weight (n k : ℕ) : ℕ := (n-k).choose k * 2^(n-2*k)

private theorem weight_zero {n k : ℕ} (h : n < 2*k) : weight n k = 0 := by
  simp [weight, Nat.choose_eq_zero_of_lt (show n-k < k by omega)]

private theorem weight_step (n k : ℕ) :
    weight (n+2) (k+1) = 2 * weight (n+1) (k+1) + weight n k := by
  rcases lt_trichotomy n (2*k) with h | rfl | h
  · simp [weight_zero h, weight_zero (show n+1 < 2*(k+1) by omega),
      weight_zero (show n+2 < 2*(k+1) by omega)]
  · simp [weight,
      show 2*k+2-(k+1)=k+1 by omega, show 2*k+2-2*(k+1)=0 by omega,
      show 2*k-k=k by omega]
  · unfold weight
    rw [show n+2-(k+1)=n-k+1 by omega, show n+1-(k+1)=n-k by omega,
      Nat.choose_succ_succ', show n+2-2*(k+1)=n-2*k by omega,
      show n-2*k=(n+1-2*(k+1))+1 by omega, pow_succ]
    ring

/-- Apply the OEIS recurrence's weights to the geometric sequence with ratio three. -/
private noncomputable def transform (n : ℕ) : ℝ :=
  ∑ k ∈ range (n/2+1), (weight n k : ℝ)*3^k

private theorem transform_range (n m : ℕ) (hm : n/2+1 ≤ m) :
    transform n = ∑ k ∈ range m, (weight n k : ℝ)*3^k := by
  apply sum_subset (range_mono hm)
  intro k _ hk
  simp [weight_zero (show n < 2*k by simp at hk; omega)]

private theorem transform_step (n : ℕ) :
    transform (n+2) = 2*transform (n+1) + 3*transform n := by
  rw [transform_range (n+2) (n+3) (by omega), transform_range (n+1) (n+3) (by omega),
    transform_range n (n+2) (by omega), sum_range_succ' (n := n+2), sum_range_succ' (n := n+2)]
  simp only [show ∀ i, weight i 0 = 2^i by simp [weight], Nat.cast_pow, Nat.cast_ofNat,
    pow_zero, mul_one, weight_step, Nat.cast_add, Nat.cast_mul, add_mul, sum_add_distrib,
    pow_succ, mul_add, Finset.mul_sum]
  simp only [mul_assoc, mul_comm]
  ring_nf

private theorem transform_bounds (n : ℕ) :
    (2/3 : ℝ)*3^n ≤ transform n ∧ transform n ≤ 3^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [transform, weight]
  | one => norm_num [transform, weight]
  | more n hn hn' =>
    rw [transform_step]
    simp only [pow_succ] at hn' ⊢
    exact ⟨by linarith [hn.1, hn'.1], by linarith [hn.2, hn'.2]⟩

private theorem bounds (a : ℕ → ℕ) (hzero : a 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n → a n = ∑ k ∈ range (n/2+1), weight n k * a k) (n : ℕ) :
    (3:ℝ)^n/((n:ℝ)+1) ≤ (a n : ℝ) ∧ (a n : ℝ) ≤ 3^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · norm_num [hzero]
    · norm_num [hrec 1 (by decide), weight, hzero]
    · have hrec' : (a (n+2) : ℝ) = ∑ k ∈ range ((n+2)/2+1), (weight (n+2) k : ℝ) * a k := by
        exact_mod_cast hrec (n+2) (by omega)
      have hk_le {k} (hk : k ∈ range ((n+2)/2+1)) : 2*k ≤ n+2 := by
        have := mem_range.mp hk
        omega
      constructor
      -- Every term in the sum uses an index at most half of the current index.
      · have hsum : transform (n+2) ≤ (((n:ℝ)+3)*(2/3)) * a (n+2) := by
          rw [transform, hrec', mul_sum]
          apply sum_le_sum
          intro k hk
          have hkn := hk_le hk
          have hkR : 2*(k:ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast hkn
          have hden : (k:ℝ)+1 ≤ ((n:ℝ)+3)*(2/3) := by
            linarith [Nat.cast_nonneg (α := ℝ) n]
          have h := (div_le_iff₀ (by positivity)).1 (ih k (by omega)).1
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left
            (h.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hden (Nat.cast_nonneg (a k))))
            (Nat.cast_nonneg _)
        apply (div_le_iff₀ (by positivity)).2
        push_cast
        linarith only [(transform_bounds (n+2)).1.trans hsum]
      · rw [hrec']
        refine (sum_le_sum (fun k hk => ?_)).trans (transform_bounds (n+2)).2
        have := hk_le hk
        exact mul_le_mul_of_nonneg_left (ih k (by omega)).2 (Nat.cast_nonneg _)

end CascadenceGrowth

open scoped Topology in
open CascadenceGrowth Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a092687.main := by
  intro a hzero hrec
  have hb := bounds a hzero hrec
  have hp (n : ℕ) (hn : 0 < n) : ((3:ℝ)^n)^((1:ℝ)/n) = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [show (n:ℝ)*(1/n) = 1 by field_simp, Real.rpow_one]
  have htop : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun n : ℕ => ((n:ℝ)+1)^((1:ℝ)/n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_div_mul_add (1:ℝ) 1 (-1) (by norm_num)).comp htop
  have hl : Tendsto (fun n : ℕ => 3/(((n:ℝ)+1)^((1:ℝ)/n))) atTop (𝓝 3) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (3:ℝ))).div hden one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [← hp n hn, ← Real.div_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (hb n).1 (by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [← hp n hn]
    exact Real.rpow_le_rpow (by positivity) (hb n).2 (by positivity)
