import OMAReductions.R_mse_5049175_R1_H2_R1_H2_R2_H2_R1

-- Credit: @chaselario

-- Original proof in #344622.
-- Perplexity Fable 5.2 High shortened the existing argument.
-- Independently checked for submission by Codex GPT-6.3 Astra.

/-! For indices above three, use the roots `0`, `-1`, `-1/2` for even indices and
the squared factors at `0` and `-1` for odd indices.
Distinct linear factors are coprime, so the product divides. -/

namespace OMA.FaulhaberClassicalRoots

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

end OMA.FaulhaberClassicalRoots

open Polynomial OMA.S_mse_5049175 OMA.FaulhaberClassicalRoots in
theorem OMA.solution : OMA.R_mse_5049175_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro n hn
  split_ifs with ho
  · have ho' : Odd n := Nat.odd_iff.2 ho
    simpa [mul_pow] using IsCoprime.mul_dvd (cop (a := 0) (b := -1) (by norm_num)).pow
      (sq (e0 (by omega)) (by simp [d, bernoulli'_eq_zero_of_odd ho' (by omega)]))
      (sq (e1 n) (by simp [d, bernoulli_eq_zero_of_odd ho' (by omega)]))
  · simpa using IsCoprime.mul_dvd
      (IsCoprime.mul_left (cop (a := 0) (b := -(1 / 2)) (by norm_num))
        (cop (a := -1) (by norm_num)))
      (IsCoprime.mul_dvd (cop (by norm_num))
        (dvd_iff_isRoot.2 (e0 (by omega))) (dvd_iff_isRoot.2 (e1 n)))
      (dvd_iff_isRoot.2 (eh (by omega) (Nat.even_iff.2 (by omega))))
