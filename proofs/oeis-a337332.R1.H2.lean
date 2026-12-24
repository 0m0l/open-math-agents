import OMAReductions.R_oeis_a337332_R1

/-!
The key bound is |a(n)| ≤ 32^n. It makes the tail harmless by a one-step
induction from n = 9. We use finite averages over roots of unity to extract
binomial coefficients. The crucial cancellation happens on the inner circle,
whose radius is chosen after the two outer variables are fixed.
-/

namespace SunPos

open Finset OMA.S_oeis_a337332
open scoped ComplexConjugate

noncomputable section

private def ζ (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

private lemma prim {N : ℕ} (hN : 0 < N) : IsPrimitiveRoot (ζ N) N :=
  Complex.isPrimitiveRoot_exp N hN.ne'

private def avg (N : ℕ) (f : ℂ → ℂ) : ℂ :=
  (∑ j ∈ range N, f (ζ N ^ j)) / N

private lemma avg_sum (N m : ℕ) (f : ℕ → ℂ → ℂ) :
    avg N (fun z => ∑ i ∈ range m, f i z) = ∑ i ∈ range m, avg N (f i) := by
  unfold avg
  rw [sum_comm, sum_div]

private lemma avg_mul (N : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    avg N (fun z => c * f z) = c * avg N f := by
  unfold avg
  rw [← mul_sum, mul_div_assoc]

private lemma avg_norm {N : ℕ} (hN : 0 < N) {f : ℂ → ℂ} {C : ℝ}
    (hf : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ C) : ‖avg N f‖ ≤ C := by
  have hζ := (prim hN).norm'_eq_one hN.ne'
  rw [avg, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ j ∈ range N, ‖f (ζ N ^ j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range N, C := sum_le_sum fun j _ => hf _ (by rw [norm_pow, hζ, one_pow])
    _ = C * N := by simp [mul_comm]

private lemma avg_pow_div {N i k : ℕ} (hi : i < N) (hk : k < N) {r : ℂ} (hr : r ≠ 0) :
    avg N (fun z => (r * z) ^ i / (r * z) ^ k) = if i = k then 1 else 0 := by
  have hN : 0 < N := by omega
  have hζ := prim hN
  have hz := hζ.ne_zero hN.ne'
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold avg
  by_cases h : i = k
  · subst i
    simp [div_self, hr, hz, hn]
  rw [if_neg h]
  have hne : ζ N ^ i / ζ N ^ k ≠ 1 :=
    fun e => h (hζ.pow_inj hi hk ((div_eq_one_iff_eq (pow_ne_zero _ hz)).mp e))
  have hzero : (∑ j ∈ range N, (ζ N ^ i / ζ N ^ k) ^ j) = 0 := by
    rw [geom_sum_eq hne, div_pow, ← pow_mul, ← pow_mul, mul_comm i, mul_comm k,
      pow_mul, pow_mul, hζ.pow_eq_one, one_pow, one_pow, div_one, sub_self, zero_div]
  have hdiv (j : ℕ) : (r * ζ N ^ j) ^ i / (r * ζ N ^ j) ^ k =
      (r ^ i / r ^ k) * (ζ N ^ i / ζ N ^ k) ^ j := by
    rw [mul_pow, mul_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm j i, mul_comm j k,
      pow_mul, pow_mul, div_mul_div_comm]
  simp_rw [hdiv]
  rw [← mul_sum, hzero, mul_zero, zero_div]

/-- The average extracts a binomial coefficient at any positive radius. -/
private lemma avg_binom {N m k : ℕ} (hm : m < N) (hk : k ≤ m) {r : ℂ} (hr : r ≠ 0) :
    avg N (fun z => (1 + r * z) ^ m / (r * z) ^ k) = (m.choose k : ℂ) := by
  have expand (z : ℂ) : (1 + r * z) ^ m / (r * z) ^ k =
      ∑ i ∈ range (m + 1), (m.choose i : ℂ) * ((r * z) ^ i / (r * z) ^ k) := by
    rw [add_comm, add_pow, sum_div]
    refine sum_congr rfl (fun i _ => ?_)
    rw [one_pow, mul_one, mul_comm, mul_div_assoc]
  simp_rw [expand]
  rw [avg_sum N (m + 1) (fun i z => (m.choose i : ℂ) * ((r * z) ^ i / (r * z) ^ k))]
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · rw [avg_mul, avg_pow_div (by omega : k < N) (by omega : k < N) hr, if_pos rfl, mul_one]
  · intro i hi hi'
    have hiN : i < N := by have := mem_range.mp hi; omega
    rw [avg_mul, avg_pow_div hiN (by omega : k < N) hr, if_neg hi', mul_zero]

private lemma unit_conj {z : ℂ} (hz : ‖z‖ = 1) : conj z = z⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

/-- The inner Laurent polynomial. -/
private def L (s u t : ℂ) : ℂ := -u * (1 + t) ^ 2 / t + s * (1 + t)

private def P (n : ℕ) (s u : ℂ) : ℂ :=
  ∑ k ∈ range (n+1), ((n.choose k : ℂ) * ((n+k).choose k : ℂ)) * (-u) ^ k * s ^ (n-k)

private lemma P_eq_avg {N n : ℕ} (hN : 2*n < N) (s u : ℂ) {r : ℂ} (hr : r ≠ 0) :
    P n s u = avg N (fun z => L s u (r * z) ^ n) := by
  have expand (z : ℂ) : L s u (r * z) ^ n =
      ∑ k ∈ range (n+1), ((n.choose k : ℂ) * (-u) ^ k * s ^ (n-k)) *
        ((1 + r * z) ^ (n+k) / (r * z) ^ k) := by
    rw [L, add_pow]
    refine sum_congr rfl (fun k hk => ?_)
    have hkn := mem_range.mp hk
    rw [div_pow, mul_pow, mul_pow s (1 + r*z) (n-k), ← pow_mul,
      show n+k = 2*k + (n-k) by omega, pow_add]
    ring
  simp_rw [expand]
  rw [avg_sum N (n+1) (fun k z =>
    ((n.choose k : ℂ) * (-u) ^ k * s ^ (n-k)) * ((1 + r * z) ^ (n+k) / (r * z) ^ k))]
  unfold P
  refine sum_congr rfl (fun k hk => ?_)
  have hkn := mem_range.mp hk
  rw [avg_mul, avg_binom (by omega : n+k < N) (by omega : k ≤ n+k) hr]
  ring

private lemma P_zero (n : ℕ) (s : ℂ) : P n s 0 = s ^ n := by
  unfold P
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp
  · intro k _ hk
    simp [zero_pow hk]

private lemma L_small {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hu4 : u ≤ 4)
    (h : s ≤ 2 * u) {z : ℂ} (hz : ‖z‖ = 1) : ‖L s u z‖ ≤ 32 := by
  have hz' : ‖1 + z‖ ≤ 2 := by
    simpa [hz, one_add_one_eq_two] using norm_add_le (1 : ℂ) z
  calc
    _ ≤ ‖-(u : ℂ) * (1 + z) ^ 2 / z‖ + ‖(s : ℂ) * (1 + z)‖ := norm_add_le _ _
    _ = u * ‖1 + z‖ ^ 2 + s * ‖1 + z‖ := by
      rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg hu, norm_pow, hz, div_one]
    _ ≤ u * 2 ^ 2 + s * 2 := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz' _) hu)
      (mul_le_mul_of_nonneg_left hz' hs)
    _ ≤ 32 := by linarith

/-- Choosing r² = u/(s-u) makes the last two terms negatives of
each other's conjugates on the unit circle. -/
private lemma L_circle {s u r : ℝ} (hr : 0 < r) (h : (s-u) * r^2 = u)
    {z : ℂ} (hz : ‖z‖ = 1) :
    L s u (r * z) = ((s-2*u : ℝ) : ℂ) + (((s-u)*r : ℝ) : ℂ) * (z - conj z) := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h' : ((s : ℂ) - u) * r^2 = u := by exact_mod_cast h
  rw [unit_conj hz, L]
  push_cast
  field_simp
  linear_combination h'

private lemma L_large {s u r : ℝ} (hs : 0 ≤ s) (hs32 : s ≤ 32)
    (hr : 0 < r) (h : (s-u) * r^2 = u) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖L s u (r * z)‖ ≤ 32 := by
  rw [L_circle hr h hz]
  apply le_trans _ hs32
  refine (sq_le_sq₀ (norm_nonneg _) hs).mp ?_
  have hi : z.im ^ 2 ≤ 1 := by
    have := Complex.abs_im_le_norm z
    rw [hz, abs_le] at this
    nlinarith [this.1, this.2]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, zero_mul, sub_self, mul_zero, add_zero, zero_add]
  calc
    _ = (s-2*u)^2 + 4 * ((s-u)*r)^2 * z.im^2 := by ring
    _ ≤ (s-2*u)^2 + 4 * ((s-u)*r)^2 * 1 := by gcongr
    _ = s^2 := by linear_combination 4 * (s-u) * h

private lemma P_bound (n : ℕ) {s u : ℝ} (hs : 0 ≤ s) (hs32 : s ≤ 32)
    (hu : 0 ≤ u) (hu4 : u ≤ 4) : ‖P n s u‖ ≤ 32 ^ n := by
  rcases hu.eq_or_lt with h | hu'
  · subst u
    rw [Complex.ofReal_zero, P_zero, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
    exact pow_le_pow_left₀ hs hs32 _
  by_cases h : s ≤ 2 * u
  · rw [P_eq_avg (Nat.lt_succ_self (2*n)) s u (one_ne_zero)]
    refine avg_norm (by omega) (fun z hz => ?_)
    rw [one_mul, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L_small hs hu hu4 h hz) n
  have hsu : 0 < s-u := by linarith
  let r := Real.sqrt (u/(s-u))
  have hr : 0 < r := by unfold r; positivity
  have he : (s-u) * r^2 = u := by
    rw [show r^2 = u/(s-u) from Real.sq_sqrt (by positivity)]
    field_simp
  rw [P_eq_avg (Nat.lt_succ_self (2*n)) s u (show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne')]
  refine avg_norm (by omega) (fun z hz => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (L_large hs hs32 hr he hz) n

private def X (z : ℂ) : ℂ := (1+z)^2 / z

private lemma X_real {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 4 ∧ X z = (x : ℂ) := by
  have hr := Complex.abs_re_le_norm z
  rw [hz, abs_le] at hr
  refine ⟨2 + 2 * z.re, by linarith [hr.1], by linarith [hr.2], ?_⟩
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  rw [X, Complex.ofReal_add, ← Complex.add_conj, unit_conj hz]
  push_cast
  field_simp
  ring

private lemma central {N k : ℕ} (hk : 2*k < N) :
    avg N (fun z => X z ^ k) = ((2*k).choose k : ℂ) := by
  have h := avg_binom hk (by omega : k ≤ 2*k) (one_ne_zero)
  simpa only [X, div_pow, ← pow_mul, one_mul] using h

private lemma avg₂_sum (N m : ℕ) (f : ℕ → ℂ → ℂ → ℂ) :
    avg N (fun w => avg N (fun v => ∑ i ∈ range m, f i w v)) =
      ∑ i ∈ range m, avg N (fun w => avg N (fun v => f i w v)) := by
  have h (w : ℂ) := avg_sum N m (fun i v => f i w v)
  simp_rw [h]
  exact avg_sum N m (fun i w => avg N (fun v => f i w v))

private lemma avg₂_term {N n k : ℕ} (hN : 2*n < N) (hk : k ≤ n) :
    avg N (fun w => avg N (fun v =>
      ((n.choose k : ℂ) * ((n+k).choose k : ℂ)) * (-X v) ^ k * (8 * X w) ^ (n-k))) =
      (-1 : ℂ) ^ n * (((n.choose k : ℂ) * ((n+k).choose k : ℂ) *
        ((2*k).choose k : ℂ) * ((2*n - 2*k).choose (n-k) : ℂ)) * (-8) ^ (n-k)) := by
  let C := (n.choose k : ℂ) * ((n+k).choose k : ℂ)
  have e (w : ℂ) :
      avg N (fun v => C * (-X v) ^ k * (8 * X w) ^ (n-k)) =
      (C * (-1 : ℂ) ^ k * 8 ^ (n-k) * ((2*k).choose k : ℂ)) * X w ^ (n-k) := by
    have expn (v : ℂ) : C * (-X v) ^ k * (8 * X w) ^ (n-k) =
        (C * (-1 : ℂ) ^ k * 8 ^ (n-k) * X w ^ (n-k)) * X v ^ k := by
      rw [show -X v = (-1 : ℂ) * X v by ring, mul_pow, mul_pow]
      ring
    simp_rw [expn]
    rw [avg_mul, central (by omega : 2*k < N)]
    ring
  change avg N (fun w => avg N (fun v => C * (-X v) ^ k * (8 * X w) ^ (n-k))) =
    (-1 : ℂ) ^ n * (C * ((2*k).choose k : ℂ) * ((2*n - 2*k).choose (n-k) : ℂ) * (-8) ^ (n-k))
  simp_rw [e]
  rw [avg_mul, central (by omega : 2*(n-k) < N), Nat.mul_sub_left_distrib]
  have hsign : (-1 : ℂ) ^ n * (-8) ^ (n-k) = (-1 : ℂ) ^ k * 8 ^ (n-k) := by
    calc
      _ = ((-1 : ℂ) ^ k * (-1) ^ (n-k)) * (-8) ^ (n-k) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
      _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num
  rw [← mul_assoc, mul_comm ((-1 : ℂ)^n), mul_assoc _ ((-1 : ℂ)^n), hsign]
  ring

private lemma avg₂_eq {N n : ℕ} (hN : 2*n < N) :
    avg N (fun w => avg N (fun v => P n (8 * X w) (X v))) = (-1 : ℂ) ^ n * (a n : ℂ) := by
  unfold P a
  rw [avg₂_sum N (n+1) (fun k w v =>
    ((n.choose k : ℂ) * ((n+k).choose k : ℂ)) * (-X v) ^ k * (8 * X w) ^ (n-k))]
  push_cast
  rw [mul_sum]
  exact sum_congr rfl fun k hk => avg₂_term hN (Nat.le_of_lt_succ (mem_range.mp hk))

private lemma bound (n : ℕ) : |a n| ≤ (32 : ℤ)^n := by
  have H : ‖(-1 : ℂ) ^ n * (a n : ℂ)‖ ≤ (32 : ℝ)^n := by
    rw [← avg₂_eq (Nat.lt_succ_self (2*n))]
    refine avg_norm (by omega) (fun w hw => avg_norm (by omega) (fun v hv => ?_))
    obtain ⟨u, hu, hu4, eu⟩ := X_real hv
    obtain ⟨t, ht, ht4, et⟩ := X_real hw
    rw [eu, et, show 8 * (t : ℂ) = ((8 * t : ℝ) : ℂ) by push_cast; rfl]
    exact P_bound n (by positivity) (by linarith) hu hu4
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_intCast] at H
  exact_mod_cast H

private def S (n : ℕ) : ℤ :=
  ∑ k ∈ range n, (-1 : ℤ) ^ k * (4*k+1) * 48 ^ (n-1-k) * a k

private lemma S_succ (n : ℕ) :
    S (n+1) = 48 * S n + (-1 : ℤ) ^ n * (4*n+1) * a n := by
  unfold S
  rw [sum_range_succ, mul_sum]
  congr 1
  · refine sum_congr rfl (fun k hk => ?_)
    have := mem_range.mp hk
    rw [show n+1-1-k = (n-1-k)+1 by omega, pow_succ]
    ring
  · simp

private lemma base : (4 * (9 : ℤ) + 9) * 32^9 ≤ 16 * S 9 := by
  decide +kernel

/-- The extra 9 exactly absorbs the linear term of the geometric tail. -/
private lemma inductive_bound (n : ℕ) (hn : 9 ≤ n) :
    (4 * (n : ℤ) + 9) * 32^n ≤ 16 * S n := by
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ n _ ih =>
    have lower : -(32 : ℤ)^n ≤ (-1 : ℤ)^n * a n := by
      have h : |(-1 : ℤ)^n * a n| ≤ (32 : ℤ)^n := by simpa using bound n
      exact (abs_le.mp h).1
    rw [S_succ, pow_succ]
    push_cast
    linear_combination 48 * ih + (16 * (4 * (n : ℤ) + 1)) * lower

private lemma small : ∀ n : Fin 9, 0 < n.val → 0 < S n.val := by
  decide +kernel

end
end SunPos

open SunPos in
theorem OMA.solution : OMA.R_oeis_a337332_R1.H2 := by
  intro n hn
  change 0 < S n
  rcases lt_or_ge n 9 with h | h
  · exact small ⟨n,h⟩ hn
  · have := inductive_bound n h
    have pos : 0 < (4 * (n : ℤ) + 9) * 32^n := by positivity
    omega
