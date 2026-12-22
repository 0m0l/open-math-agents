import OMAStatements.S_mo_124851

namespace OMA.P_mo_124851

open Filter

private def squareSeq : ℕ → ℝ
  | 0 => 2
  | n + 1 => squareSeq n ^ 2

private lemma squareSeq_lower (n : ℕ) : (n : ℝ) + 2 ≤ squareSeq n := by
  induction n with
  | zero => norm_num [squareSeq]
  | succ n ih =>
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have ha : 2 ≤ squareSeq n := by linarith
      have hs : 0 ≤ (squareSeq n - 2) * squareSeq n :=
        mul_nonneg (sub_nonneg.mpr ha) (by linarith)
      rw [squareSeq, Nat.cast_succ]
      nlinarith

private lemma not_summable_squareSeq {x : ℝ} (hx : 0 < x) :
    ¬ Summable (fun n : ℕ => squareSeq n * x ^ n) := by
  intro h
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
  let b : ℕ → ℝ := fun n => squareSeq n * x ^ n
  have b_pos (n : ℕ) : 0 < b n := by
    have ha := squareSeq_lower n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    exact mul_pos (by linarith) (pow_pos hx _)
  have b_step (n : ℕ) (hn : N ≤ n) : b n ≤ b (n + 1) := by
    have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
    have ha := squareSeq_lower n
    have hratio : 1 ≤ squareSeq n * x :=
      (div_le_iff₀ hx).mp (by linarith)
    change squareSeq n * x ^ n ≤ squareSeq (n + 1) * x ^ (n + 1)
    rw [squareSeq, pow_succ]
    calc
      squareSeq n * x ^ n = b n * 1 := by simp [b]
      _ ≤ b n * (squareSeq n * x) :=
        mul_le_mul_of_nonneg_left hratio (b_pos n).le
      _ = squareSeq n ^ 2 * (x ^ n * x) := by dsimp [b]; ring
  have b_lower (m : ℕ) (hm : N ≤ m) : b N ≤ b m := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans (b_step n hn)
  have hzero : Tendsto b atTop (nhds 0) := h.tendsto_atTop_zero
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hzero.eventually_lt_const (b_pos N))
  let m := max N M
  exact (not_lt_of_ge (b_lower m (le_max_left N M))) (hM m (le_max_right N M))

end OMA.P_mo_124851

open OMA.P_mo_124851 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124851.main) := by
  intro h
  have hpoly (n : ℕ) :
      squareSeq (n + 1) = (Polynomial.X ^ 2 : Polynomial ℝ).eval (squareSeq n) := by
    rw [squareSeq, Polynomial.eval_pow, Polynomial.eval_X]
  obtain ⟨r, f, k, F, hr, hsol⟩ := h (Polynomial.X ^ 2) squareSeq hpoly
  have hx : 0 < r / 2 := by linarith
  have hball : |r / 2| < r := by rw [abs_of_pos hx]; linarith
  exact not_summable_squareSeq hx ((hsol (r / 2) hball).1.summable)
