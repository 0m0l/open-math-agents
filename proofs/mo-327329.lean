import OMAStatements.S_mo_327329
import Mathlib

/-!
Answer: yes, `G(x) = (x + x^2 + 5x^4 - 3x^5) / (1 - x - x^2)^4`.

Same argument as the merged proof (@SudharsanAnimations, @ivillar). Let `t_n` be the number of tilings
(`t_{n+2} = t_{n+1} + t_n`). Splitting off the leftmost tile gives
`b_{n+2} = b_{n+1} + b_n + (n+2) t_{n+1} + (n+2)(n+1) t_n`. With `S = 1 - X - X^2`, `T = Σ t_n X^n`,
`T₁ = Σ n t_n X^n`, `T₂ = Σ n^2 t_n X^n`, `B = Σ b_n X^n`, each of these recurrences is one instance of `key`:
`S T = 1`, `S T₁ = X T + 2 X^2 T`, `S T₂ = X (2 T₁ + T) + X^2 (4 T₁ + 4 T)` and
`S B = X (T₁ + T) + X^2 (T₂ + 3 T₁ + 2 T)`; eliminating `T, T₁, T₂` gives `S^4 B = P`.
-/

open PowerSeries OMA.S_mo_327329

namespace OMA.MO327329Proof

/-- The number of tilings. -/
def t (n : ℕ) : ℕ := (tilings n).length

theorem t_succ_succ (n : ℕ) : t (n + 2) = t (n + 1) + t n := by
  simp [t, tilings]

theorem weight_shift (n k : ℕ) (l : List ℕ) : ∀ s, weight (n + k) l (s + k) = weight n l s := by
  induction l with
  | nil => simp [weight]
  | cons x l ih =>
    intro s
    simp only [weight]
    rw [show s + k + x = s + x + k by ring, ih, show n + k - (s + k) = n - s by omega,
      show n + k - (s + k + 1) = n - (s + 1) by omega]

theorem b_succ_succ (n : ℕ) :
    b (n + 2) = b (n + 1) + b n + (n + 2) * t (n + 1) + (n + 2) * (n + 1) * t n := by
  have h1 (l) : weight (n + 2) l 1 = weight (n + 1) l 0 := weight_shift (n + 1) 1 l 0
  have h2 (l) : weight (n + 2) l 2 = weight n l 0 := weight_shift n 2 l 0
  simp [b, t, tilings, weight, Function.comp_def, List.sum_map_add, List.map_const', h1, h2]
  ring

noncomputable def T : ℚ⟦X⟧ := mk fun n => (t n : ℚ)
noncomputable def T1 : ℚ⟦X⟧ := mk fun n => (n : ℚ) * t n
noncomputable def T2 : ℚ⟦X⟧ := mk fun n => (n : ℚ) ^ 2 * t n
noncomputable def B : ℚ⟦X⟧ := mk fun n => (b n : ℚ)

/-- Multiplying by `1 - X - X ^ 2`, coefficientwise. -/
theorem key (F A B : ℚ⟦X⟧) (c : ℚ) (h0 : coeff 0 F = c) (h1 : coeff 1 F = c + coeff 0 A)
    (h : ∀ n, coeff (n + 2) F = coeff (n + 1) F + coeff n F + coeff (n + 1) A + coeff n B) :
    (1 - X ^ 1 - X ^ 2) * F = C c + X ^ 1 * A + X ^ 2 * B := by
  ext (_ | _ | n) <;> simp only [sub_mul, one_mul, map_sub, map_add, coeff_X_pow_mul', coeff_C] <;>
    simp [h0, h1, h] <;> ring

end OMA.MO327329Proof

open OMA.MO327329Proof in
theorem OMA.solution : type_of% @OMA.S_mo_327329.main := by
  refine ⟨Polynomial.X + Polynomial.X ^ 2 +
      (Polynomial.X ^ 4 + Polynomial.X ^ 4 + Polynomial.X ^ 4 + Polynomial.X ^ 4 + Polynomial.X ^ 4) -
      (Polynomial.X ^ 5 + Polynomial.X ^ 5 + Polynomial.X ^ 5),
    (1 - Polynomial.X - Polynomial.X ^ 2) ^ 4, by simp [Polynomial.coeff_zero_eq_eval_zero], ?_⟩
  have h1 := key T 0 0 1 (by simp [T, t, tilings]) (by simp [T, t, tilings]) fun n => by simp [T, t_succ_succ]
  have h2 := key T1 T (T + T) 0 (by simp [T1]) (by simp [T1, T, t, tilings]) fun n => by
    simp [T1, T, t_succ_succ]; ring
  have h3 := key T2 (T1 + T1 + T) (T1 + T1 + T1 + T1 + T + T + T + T) 0 (by simp [T2])
    (by simp [T2, T1, T, t, tilings]) fun n => by simp [T2, T1, T, t_succ_succ]; ring
  have h4 := key B (T1 + T) (T2 + T1 + T1 + T1 + T + T) 0 (by simp [B, b, tilings, weight])
    (by simp [B, T1, T, b, t, tilings, weight]) fun n => by simp [B, T2, T1, T, b_succ_succ]; ring
  simp only [map_one, map_zero] at h1 h2 h3 h4
  rw [mul_comm]
  change _ * B = _
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X,
    Polynomial.coe_one]
  linear_combination (1 - X - X ^ 2) ^ 3 * h4 + X ^ 2 * (1 - X - X ^ 2) ^ 2 * h3 +
    (1 - X - X ^ 2) * (X * (1 - X - X ^ 2) + 3 * X ^ 2 * (1 - X - X ^ 2) + 2 * X ^ 3 +
      4 * X ^ 4) * h2 +
    (X * (1 - X - X ^ 2) ^ 2 + 2 * X ^ 2 * (1 - X - X ^ 2) ^ 2 + X ^ 3 * (1 - X - X ^ 2) +
      4 * X ^ 4 * (1 - X - X ^ 2) +
      (X * (1 - X - X ^ 2) + 3 * X ^ 2 * (1 - X - X ^ 2) + 2 * X ^ 3 + 4 * X ^ 4) *
        (X + 2 * X ^ 2)) * h1
