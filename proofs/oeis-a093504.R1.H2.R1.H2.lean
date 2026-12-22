import OMAReductions.R_oeis_a093504_R1_H2_R1

-- Step oeis-a093504.R1.H2.R1.H2
-- Credit: @DTitovAI
open OMA.S_oeis_a093504

-- There are no primes between the threshold b k + (k + 1) and
-- the next term, with the threshold included and the next term excluded.
private lemma index_bound (k : ℕ) : Nat.count Nat.Prime (b k) ≤ k ^ 2 := by
  induction k with
  | zero =>
    rw [b]
    decide
  | succ k ih =>
    have gap : Nat.count Nat.Prime (b (k + 1)) ≤
        Nat.count Nat.Prime (b k + (k + 1)) := by
      by_contra! h
      obtain ⟨p, ⟨h₁, h₂⟩, hp⟩ := Nat.exists_of_count_lt_count h
      apply (not_le_of_gt h₂)
      rw [b]
      exact Nat.sInf_le ⟨hp, h₁⟩
    refine gap.trans ?_
    rw [Nat.count_add]
    have ht := Nat.count_le (p := fun i => Nat.Prime (b k + i)) (n := k + 1)
    nlinarith

private lemma one_le_b (k : ℕ) : 1 ≤ b k := by
  cases k with
  | zero =>
    rw [b]
    decide
  | succ k =>
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (b k + (k + 1))
    have h : {q : ℕ | q.Prime ∧ b k + (k + 1) ≤ q}.Nonempty := ⟨p, hprime, hp⟩
    rw [b]
    exact le_trans (by omega : 1 ≤ b k + (k + 1)) (Nat.sInf_mem h).2

-- Use the tangent bound on log at 16, applied to the square root.
private lemma cubic_log (x : ℝ) (hx : 500 ≤ x) :
    Real.log (x ^ 3) ≤ Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hs20 : 20 ≤ Real.sqrt x := by
    nlinarith [Real.sq_sqrt hx0.le]
  have ht := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x / (2 ^ 4) by positivity)
  rw [Real.log_div hs.ne' (by norm_num), Real.log_sqrt hx0.le, Real.log_pow] at ht
  rw [Real.log_pow]
  norm_num at ht ⊢
  linarith [Real.log_two_lt_d9]

-- The two inequalities for Chebyshev's psi function imply that the
-- interval up to k^3 already contains more than k^2 primes.
private lemma many_primes (k : ℕ) (hk : 500 < k) :
    k ^ 2 < Nat.primeCounting (k ^ 3) := by
  by_contra! h
  have hc := (Chebyshev.psi_ge (k ^ 3)).trans
    (Chebyshev.psi_le_primeCounting_mul_log (k ^ 3))
  push_cast at hc
  have hπ : (Nat.primeCounting (k ^ 3) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast h
  have hk' : (500 : ℝ) ≤ k := by exact_mod_cast hk.le
  have hk0 : (0 : ℝ) < k := by linarith
  have he : 2 * (k : ℝ) ≤ (k : ℝ) ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : (2 : ℝ) ≤ (k : ℝ)^2) hk0.le]
  have hlo : 1 ≤ (k : ℝ) ^ 3 := by linarith
  have hlog : Real.log ((k : ℝ) ^ 3 + 1) ≤ Real.log 2 + Real.log ((k : ℝ) ^ 3) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have h₁ := mul_le_mul_of_nonneg_right hπ (Real.log_nonneg hlo)
  have h₂ : Real.sqrt (k : ℝ) ≤ (k : ℝ) / 4 := by
    nlinarith [Real.sq_sqrt hk0.le, Real.sqrt_nonneg (k : ℝ)]
  have h₃ := mul_le_mul_of_nonneg_left ((cubic_log k hk').trans h₂)
    (show (0 : ℝ) ≤ (k : ℝ) ^ 2 + 1 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) (sub_nonneg.mpr hlo)
  linarith

private lemma cubic_bound (k : ℕ) (hk : 500 < k) : b k ≤ k ^ 3 := by
  by_contra! h
  have hπ : Nat.primeCounting (k ^ 3) ≤ Nat.count Nat.Prime (b k) :=
    Nat.count_monotone Nat.Prime (Nat.succ_le_of_lt h)
  exact (not_le_of_gt (many_primes k hk)) (hπ.trans (index_bound k))

theorem OMA.solution : OMA.R_oeis_a093504_R1_H2_R1.H2 := by
  intro k hk
  have h1 : (1 : ℝ) ≤ b k := by exact_mod_cast one_le_b k
  have h2 : (b k : ℝ) ≤ (k : ℝ) ^ 3 := by exact_mod_cast cubic_bound k hk
  have hl := (Real.log_le_log (by linarith : (0 : ℝ) < b k) h2).trans
    (cubic_log k (by exact_mod_cast hk.le))
  exact (pow_le_pow_left₀ (Real.log_nonneg h1) hl 2).trans_eq
    (Real.sq_sqrt (Nat.cast_nonneg k))
