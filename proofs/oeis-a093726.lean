import OMAStatements.S_oeis_a093726

-- Problem: A093726: Given the infinite continued fraction (1+i)+1/((1+i)+1/((1+i)+...)), where i is the square root of (-1), this is the numerator of the imaginary part of the convergents.
-- Upstream: formal-conjectures statements/oeis-a093726.lean:0 (declaration OMA.S_oeis_a093726.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: let U(0) = 0, U(1) = 1, U(n+2) = (1+i)U(n+1) + U(n) (P. Bala's Lucas sequence in
-- A138573), U(n) = X(n) + Y(n) i. Then c(n) = U(n+1)/U(n) by induction, so
-- Im c(n) = (Y(n+1)X(n) - X(n+1)Y(n))/(X(n)^2 + Y(n)^2). Both quadratic forms satisfy the
-- recurrence t^4 = 2t^3 + 2t^2 + 2t - 1 (a polynomial identity in X(n), Y(n), X(n+1), Y(n+1)),
-- and comparing four initial values gives X(n)^2 + Y(n)^2 = A138573(n) and
-- Y(n+1)X(n) - X(n+1)Y(n) = A317974(n+1). A138573 is nondecreasing with A138573(1) = 1, so
-- U(n) is nonzero for n >= 1.

namespace R10A093726

open OMA.S_oeis_a093726

/-- (X n, Y n), the real and imaginary parts of U n. -/
def P : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | (n + 2) => ((P (n + 1)).1 - (P (n + 1)).2 + (P n).1, (P (n + 1)).1 + (P (n + 1)).2 + (P n).2)

def X (n : ℕ) : ℤ := (P n).1

def Y (n : ℕ) : ℤ := (P n).2

theorem X_rec (n : ℕ) : X (n + 2) = X (n + 1) - Y (n + 1) + X n := rfl

theorem Y_rec (n : ℕ) : Y (n + 2) = X (n + 1) + Y (n + 1) + Y n := rfl

theorem hN : ∀ n, A138573 n = X n * X n + Y n * Y n
  | 0 | 1 | 2 | 3 => by decide
  | n + 4 => by
    rw [A138573, hN n, hN (n + 1), hN (n + 2), hN (n + 3)]
    simp only [X_rec, Y_rec]
    ring

theorem hK : ∀ n, A317974 (n + 1) = Y (n + 1) * X n - X (n + 1) * Y n
  | 0 | 1 | 2 | 3 => by decide
  | n + 4 => by
    rw [A317974, hK n, hK (n + 1), hK (n + 2), hK (n + 3)]
    simp only [X_rec, Y_rec]
    ring

theorem mono (n : ℕ) : 0 ≤ A138573 n ∧ A138573 n ≤ A138573 (n + 1) ∧
    A138573 (n + 1) ≤ A138573 (n + 2) ∧ A138573 (n + 2) ≤ A138573 (n + 3) ∧
    1 ≤ A138573 (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := ih
    have r : A138573 (n + 4) = 2 * A138573 (n + 3) + 2 * A138573 (n + 2)
        + 2 * A138573 (n + 1) - A138573 n := rfl
    show 0 ≤ A138573 (n + 1) ∧ A138573 (n + 1) ≤ A138573 (n + 2) ∧
      A138573 (n + 2) ≤ A138573 (n + 3) ∧ A138573 (n + 3) ≤ A138573 (n + 4) ∧
      1 ≤ A138573 (n + 2)
    refine ⟨by linarith, h2, h3, by linarith, by linarith⟩

noncomputable def U (n : ℕ) : ℂ := X n + Y n * Complex.I

theorem U_rec (n : ℕ) : U (n + 2) = (1 + Complex.I) * U (n + 1) + U n := by
  simp only [U, X_rec, Y_rec]
  push_cast
  linear_combination (-(Y (n + 1) : ℂ)) * Complex.I_sq

theorem U_ne (n : ℕ) : U (n + 1) ≠ 0 := by
  intro h
  simp [U, Complex.ext_iff] at h
  have := (mono n).2.2.2.2
  simp [hN, h] at this

theorem conv_eq : ∀ m, conv (m + 1) = U (m + 2) / U (m + 1)
  | 0 => by simp [conv, U, X, Y, P]
  | m + 1 => by
    rw [conv, conv_eq m, one_div_div, U_rec (m + 1), eq_div_iff (U_ne (m + 1))]
    linear_combination div_mul_cancel₀ (U (m + 1)) (U_ne (m + 1))

theorem conv_im (m : ℕ) :
    (conv (m + 1)).im = (A317974 (m + 2) : ℝ) / (A138573 (m + 1) : ℝ) := by
  rw [conv_eq, Complex.div_im, Complex.normSq_apply, hK, hN]
  simp [U]
  ring

end R10A093726

open OMA.S_oeis_a093726 in
theorem OMA.solution : type_of% @OMA.S_oeis_a093726.main := by
  intro n hn _x y d hd h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← R10A093726.conv_im, h]
  simp
