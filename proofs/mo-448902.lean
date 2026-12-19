import OMAStatements.S_mo_448902
import Mathlib

theorem Ypow {K : Type*} [NormedField K] (a b : K) (M : ℝ) (hM : 0 ≤ M) (ha : ‖a‖ ≤ M)
    (hb : ‖b‖ ≤ M) : ∀ n : ℕ, ‖a ^ (n + 1) - b ^ (n + 1)‖ ≤ (n + 1) * M ^ n * ‖a - b‖ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1 + 1) - b ^ (n + 1 + 1) = a ^ (n + 1) * (a - b) + (a ^ (n + 1) - b ^ (n + 1)) * b := by
      ring
    rw [e]
    have h1 : ‖a ^ (n + 1)‖ ≤ M ^ (n + 1) := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ha _
    have hab := norm_nonneg (a - b)
    calc ‖a ^ (n + 1) * (a - b) + (a ^ (n + 1) - b ^ (n + 1)) * b‖
        ≤ ‖a ^ (n + 1)‖ * ‖a - b‖ + ‖a ^ (n + 1) - b ^ (n + 1)‖ * ‖b‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ M ^ (n + 1) * ‖a - b‖ + ((n + 1) * M ^ n * ‖a - b‖) * M := by
          gcongr
      _ = ((n + 1 : ℕ) + 1) * M ^ (n + 1) * ‖a - b‖ := by push_cast; ring

theorem OMA.solution : type_of% @OMA.S_mo_448902.main := by
  intro K _ _ D f n hn hf
  obtain ⟨p1, q1, -, ⟨C1, hC1⟩, h1⟩ := hf 1 one_pos
  set M : ℝ := |C1| + 2 with hMdef
  have hM : 0 ≤ M := by positivity
  have hfM : ∀ x ∈ D, ‖f x‖ ≤ |C1| + 1 := by
    intro x hx
    have := norm_sub_norm_le (f x) (p1.eval x / q1.eval x)
    have := h1 x hx
    have := hC1 x hx
    have := le_abs_self C1
    linarith
  intro ε hε
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set δ : ℝ := min 1 (ε / ((k + 1) * M ^ k + 1)) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨p, q, hq, ⟨C, hC⟩, hpq⟩ := hf δ hδpos
  refine ⟨p ^ (k + 1), q ^ (k + 1), fun x hx => ?_, ⟨M ^ (k + 1), fun x hx => ?_⟩, fun x hx => ?_⟩
  · rw [Polynomial.eval_pow]; exact pow_ne_zero _ (hq x hx)
  · have hr : ‖p.eval x / q.eval x‖ ≤ M := by
      have := norm_le_insert' (p.eval x / q.eval x) (f x)
      have h2 := hpq x hx
      rw [norm_sub_rev] at h2
      have := hfM x hx
      have : δ ≤ 1 := min_le_left _ _
      linarith
    simp only [Polynomial.eval_pow, ← div_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hr _
  · have hr : ‖p.eval x / q.eval x‖ ≤ M := by
      have := norm_le_insert' (p.eval x / q.eval x) (f x)
      have h2 := hpq x hx
      rw [norm_sub_rev] at h2
      have := hfM x hx
      have : δ ≤ 1 := min_le_left _ _
      linarith
    have hfx : ‖f x‖ ≤ M := by have := hfM x hx; linarith
    simp only [Polynomial.eval_pow, ← div_pow]
    have key := Ypow (f x) (p.eval x / q.eval x) M hM hfx hr k
    have hd := hpq x hx
    have hδle : δ ≤ ε / ((k + 1) * M ^ k + 1) := min_le_right _ _
    have hA : 0 ≤ (k + 1 : ℝ) * M ^ k := by positivity
    calc ‖f x ^ (k + 1) - (p.eval x / q.eval x) ^ (k + 1)‖
        ≤ (k + 1) * M ^ k * ‖f x - p.eval x / q.eval x‖ := key
      _ ≤ (k + 1) * M ^ k * δ := by gcongr
      _ ≤ (k + 1) * M ^ k * (ε / ((k + 1) * M ^ k + 1)) := by gcongr
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
