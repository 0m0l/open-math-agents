import OMAReductions.R_mse_5049175_R1

-- Step mse-5049175.R1.H1: hypothesis H1 of reduction mse-5049175.R1

-- Original proof in #27995. Previous shortening in Left to Solve receipt 39407.
-- Perplexity Fable 5.2 High shortened the existing argument.
-- Independently checked for submission by Codex GPT-6.3 Astra.

/-! Roots of the Faulhaber polynomials at `0` and `-1` for positive indices, and at `-1/2`
for positive even indices. For odd indices at least three, the first two roots have
multiplicity at least two. Compare these factors with `f 1`, `f 2` and `f 3`. -/

namespace OMA.FaulhaberDvdH1

open Polynomial OMA.S_mse_5049175

lemma e0 {n : ℕ} (hn : 1 ≤ n) : (f n).eval 0 = 0 := by
  simp [f, bernoulli_eq_bernoulli'_of_ne_one (show n + 1 ≠ 1 by omega)]

lemma e1 (n : ℕ) : (f n).eval (-1) = 0 := by simp [f]

lemma eh {n : ℕ} (hn : 2 ≤ n) (he : Even n) : (f n).eval (-(1 / 2)) = 0 := by
  have h := Polynomial.bernoulli_eval_one_sub (n + 1) (1 / 2)
  rw [he.add_one.neg_one_pow, show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num] at h
  unfold f
  rw [eval_smul, eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_C,
    show (-(1 / 2) : ℚ) + 1 = 1 / 2 by norm_num,
    show (Polynomial.bernoulli (n + 1)).eval (1 / 2 : ℚ) = 0 by linarith,
    Polynomial.bernoulli_eval_zero, bernoulli_eq_zero_of_odd he.add_one (by omega), sub_zero,
    smul_zero]

lemma d (n : ℕ) (a : ℚ) :
    (derivative (f n)).eval a = (Polynomial.bernoulli n).eval (a + 1) := by
  simp [f, derivative_comp, Polynomial.derivative_bernoulli_add_one, mul_comp]
  field_simp

lemma sq {p : ℚ[X]} {a : ℚ} (h0 : p.eval a = 0) (h1 : (derivative p).eval a = 0) :
    (X - C a) ^ 2 ∣ p := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 (show IsRoot p a from h0)
  obtain ⟨r, rfl⟩ := dvd_iff_isRoot.2 (show IsRoot q a by simpa using h1)
  exact ⟨r, by ring⟩

lemma cop {a b : ℚ} (h : a ≠ b) : IsCoprime (X - C a : ℚ[X]) (X - C b) :=
  isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 h).isUnit

lemma b3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)

lemma f1 : f 1 = C (1 / 2 : ℚ) * ((X - C 0) * (X - C (-1))) := by
  apply Polynomial.funext
  intro r
  simp [f, Polynomial.bernoulli, Finset.sum_range_succ, Nat.choose]
  ring

lemma f2 : f 2 = C (1 / 3 : ℚ) * ((X - C 0) * (X - C (-1)) * (X - C (-(1 / 2)))) := by
  apply Polynomial.funext
  intro r
  simp [f, Polynomial.bernoulli, Finset.sum_range_succ, Nat.choose, b3]
  ring

lemma f3 : f 3 = C (1 / 4 : ℚ) * ((X - C 0) ^ 2 * (X - C (-1)) ^ 2) := by
  apply Polynomial.funext
  intro r
  simp [f, Polynomial.bernoulli, Finset.sum_range_succ, Nat.choose, b3,
    bernoulli_eq_bernoulli'_of_ne_one (show 4 ≠ 1 by norm_num)]
  ring

lemma u {c : ℚ} (hc : c ≠ 0) {P Q : ℚ[X]} (h : P ∣ Q) : C c * P ∣ Q :=
  (isUnit_C.2 hc.isUnit).mul_left_dvd.2 h

end OMA.FaulhaberDvdH1

open Polynomial OMA.FaulhaberDvdH1 in
theorem OMA.solution : OMA.R_mse_5049175_R1.H1 := by
  refine ⟨fun n hn => ?_, fun n hn he => ?_, fun n hn ho => ?_⟩
  · rw [f1]
    exact u (by norm_num) (IsCoprime.mul_dvd (cop (by norm_num))
      (dvd_iff_isRoot.2 (e0 hn)) (dvd_iff_isRoot.2 (e1 n)))
  · rw [f2]
    exact u (by norm_num) (IsCoprime.mul_dvd
      (IsCoprime.mul_left (cop (by norm_num)) (cop (by norm_num)))
      (IsCoprime.mul_dvd (cop (by norm_num))
        (dvd_iff_isRoot.2 (e0 (by omega))) (dvd_iff_isRoot.2 (e1 n)))
      (dvd_iff_isRoot.2 (eh hn he)))
  · rw [f3]
    exact u (by norm_num) (IsCoprime.mul_dvd (cop (by norm_num)).pow
      (sq (e0 (by omega)) (by simp [d, bernoulli'_eq_zero_of_odd ho (by omega)]))
      (sq (e1 n) (by simp [d, bernoulli_eq_zero_of_odd ho (by omega)])))
