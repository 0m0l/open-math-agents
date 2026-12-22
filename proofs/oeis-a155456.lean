import OMAStatements.S_oeis_a155456

/-! Shorter proof of A155456, based on the factorial series in the original
proof by ivillar (PR 48967). Shift the series index so F 0 = 1, and
compare adjacent tails directly. This avoids products of tails. -/

open PowerSeries OMA.S_oeis_a155456

namespace Gladkovskii

-- The coefficient of X^n in F k is (-1)^n (k)_n (k+1)_n / n!,
-- with rising factorials. Removing the first factors gives the definition.
def f : ℕ → ℕ → ℚ
  | 0, _ => 1
  | n + 1, k => -(k : ℚ) * (k + 1) / (n + 1) * f n (k + 1)

-- Removing the last factors instead keeps k fixed.
lemma row (n k : ℕ) :
    f (n + 1) k = -((k : ℚ) + n) * (k + n + 1) / (n + 1) * f n k := by
  induction n generalizing k with
  | zero => simp [f]
  | succ n ih =>
    rw [f, ih (k + 1), f]
    push_cast
    field_simp
    ring

noncomputable def F (k : ℕ) : ℚ⟦X⟧ := mk (fun n => f n k)
noncomputable def b (k : ℕ) : ℚ⟦X⟧ := 1 + C (2 * ((k : ℚ) + 1)) * X
noncomputable def u (k : ℕ) : ℚ⟦X⟧ := C (((k : ℚ) + 1) * (k + 2)) * X ^ 2

lemma tails (k : ℕ) : F k = b k * F (k + 1) - u k * F (k + 2) := by
  unfold b u
  rw [add_mul, one_mul, mul_assoc, mul_assoc, ← pow_one (X : ℚ⟦X⟧)]
  simp only [← pow_mul, one_mul]
  ext n
  simp only [F, map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_mk]
  rcases n with _ | _ | n
  · simp [f]
  · simp [f]
    ring
  · rw [if_pos (by omega), if_pos (by omega),
        show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 + 1 - 2 = n by omega,
        f, row (n + 1) (k + 1), f]
    push_cast
    field_simp
    ring

lemma first (n : ℕ) : f n 1 = (-1) ^ n * ((n + 1).factorial : ℚ) := by
  induction n with
  | zero => norm_num [f]
  | succ n ih =>
    rw [row, ih, pow_succ, Nat.factorial_succ (n + 1)]
    push_cast
    field_simp
    ring

lemma generating : mk a = X ^ 2 * F 1 - 1 - X := by
  ext n
  rcases n with _ | _ | n
  · norm_num [a, c, logOnePlus, coeff_X_pow_mul']
  · norm_num [a, c, logOnePlus, coeff_X_pow_mul', coeff_one, coeff_X]
  · simp only [coeff_mk, map_sub, coeff_X_pow_mul', coeff_one, coeff_X, F]
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega),
        show n + 1 + 1 - 2 = n by omega, first]
    simp only [a, c, logOnePlus, coeff_mk, Nat.succ_ne_zero, ↓reduceIte,
      Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring

end Gladkovskii

open Gladkovskii in
theorem OMA.solution : type_of% @OMA.S_oeis_a155456.main := by
  intro T W Z hW hZ hT
  have hw (k : ℕ) : W k * T (k + 1) = b k * b (k + 1) := by
    rw [hW, b, b, show ((k + 1 : ℕ) : ℚ) + 1 = (k : ℚ) + 2 by push_cast; ring]
  change ∀ k, Z k * (u k - W k) = u k at hZ
  -- The defect at k is a multiple of X² times the defect at k+1,
  -- up to the unit b (k+1). Thus every coefficient of the defect vanishes.
  let D k := T k * F k - b k * F (k + 1)
  have step (k : ℕ) : b (k + 1) * D k = u k * T k * D (k + 1) := by
    simp only [D]
    rw [tails k, hT k, show k + 1 + 1 = k + 2 by rfl]
    linear_combination F (k + 1) * (T (k + 1) * hZ k + Z k * hw k)
  have vanish (n k : ℕ) : X ^ n ∣ D k := by
    induction n generalizing k with
    | zero => simp
    | succ n ih =>
      have hb : IsUnit (b (k + 1)) := isUnit_iff_constantCoeff.mpr (by simp [b])
      rw [← hb.dvd_mul_left, step, pow_succ']
      apply mul_dvd_mul _ (ih (k + 1))
      unfold u
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self X (by decide)) _) _
  have hz : D 0 = 0 := by
    ext n
    simpa using (X_pow_dvd_iff.mp (vanish (n + 1) 0)) n (by omega)
  have h0 : F 0 = 1 := by
    ext n
    cases n <;> simp [F, f, coeff_one]
  simp only [D, h0, mul_one, b, Nat.cast_zero, zero_add, map_ofNat, sub_eq_zero] at hz
  rw [hz, generating]
  ring
