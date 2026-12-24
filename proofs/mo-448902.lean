import OMAStatements.S_mo_448902
/- References:
joaopa, Power of analytic function is still analytic in Krasner sense, 2023, https://mathoverflow.net/questions/448902
-/

namespace KrasnerPower

lemma power_bound {K : Type*} [NormedField K] (M : ℝ) (hM : 0 ≤ M) (n : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ a b : K, ‖a‖ ≤ M → ‖b‖ ≤ M →
      ‖a ^ n - b ^ n‖ ≤ L * ‖a - b‖ := by
  induction n with
  | zero => exact ⟨1, zero_lt_one, by simp⟩
  | succ n ih =>
    obtain ⟨L, hL, h⟩ := ih
    refine ⟨L * M + M ^ n + 1, by positivity, ?_⟩
    intro a b ha hb
    calc
      ‖a ^ (n+1) - b ^ (n+1)‖ =
          ‖(a ^ n - b ^ n) * a + b ^ n * (a - b)‖ := by congr 1; ring
      _ ≤ ‖(a ^ n - b ^ n) * a‖ + ‖b ^ n * (a - b)‖ := norm_add_le _ _
      _ ≤ (L * ‖a - b‖) * M + M ^ n * ‖a - b‖ := by
        simp only [norm_mul, norm_pow]
        exact add_le_add (mul_le_mul (h a b ha hb) ha (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb _) (norm_nonneg _))
      _ ≤ (L * M + M ^ n + 1) * ‖a - b‖ := by nlinarith [norm_nonneg (a - b)]

end KrasnerPower

theorem OMA.solution : type_of% @OMA.S_mo_448902.main := by
  intro K _ _ D f n _ hf ε hε
  obtain ⟨p₀, q₀, _, ⟨C, hC⟩, h₀⟩ := hf 1 zero_lt_one
  let M := |C| + 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨L, hL, hpow⟩ := KrasnerPower.power_bound (K := K) M hM n
  obtain ⟨p, q, hq, ⟨B, hB⟩, happrox⟩ :=
    hf (min 1 (ε / L)) (lt_min zero_lt_one (div_pos hε hL))
  refine ⟨p ^ n, q ^ n, ?_, ?_, ?_⟩
  · intro x hx
    simpa only [Polynomial.eval_pow] using pow_ne_zero n (hq x hx)
  · refine ⟨B ^ n, ?_⟩
    intro x hx
    simp only [Polynomial.eval_pow, ← div_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB x hx) _
  · intro x hx
    let r := p.eval x / q.eval x
    let s := p₀.eval x / q₀.eval x
    have hs : ‖s‖ ≤ C := hC x hx
    have hes : ‖f x - s‖ < 1 := h₀ x hx
    have hf' : ‖f x‖ ≤ |C| + 1 := by
      linarith [norm_le_norm_sub_add (f x) s, le_abs_self C]
    have he : ‖f x - r‖ < min 1 (ε / L) := happrox x hx
    have hr : ‖r‖ ≤ M := by
      dsimp only [M]
      linarith [norm_le_norm_sub_add r (f x), norm_sub_rev r (f x), he.trans_le (min_le_left _ _)]
    have herr := (lt_div_iff₀ hL).mp (he.trans_le (min_le_right _ _))
    simp only [Polynomial.eval_pow, ← div_pow]
    exact (hpow (f x) r (by dsimp only [M]; linarith) hr).trans_lt (by rwa [mul_comm])
