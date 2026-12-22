import OMAStatements.S_oeis_a286178
import Mathlib

/-!
Disproof at `n = 8`, `p = 31`. The partial sums have the closed form
`∑ k < N, C(2k, k) / 4 ^ k = 2 N C(2N, N) / 4 ^ N`, so `a 8` is a closed rational expression
that the kernel evaluates directly; its denominator is not divisible by 31.
-/

open OMA.S_oeis_a286178 Finset

namespace A286178

theorem S (N : ℕ) : ∑ k ∈ range N, ((Nat.choose (2 * k) k : ℚ) / 4 ^ k) =
    2 * N * N.centralBinom / 4 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : ((N + 1 : ℕ) : ℚ) * (N + 1).centralBinom = 2 * (2 * N + 1) * N.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ N
    rw [sum_range_succ, ih, ← Nat.centralBinom_eq_two_mul_choose, pow_succ]
    field_simp
    linear_combination (-2 : ℚ) * h

def cb (N : ℕ) : ℕ := (2 * N).factorial / (N.factorial * N.factorial)

theorem cb_eq (N : ℕ) : N.centralBinom = cb N := by
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial (by omega), cb,
    two_mul, Nat.add_sub_cancel]

def m (n : ℕ) : ℚ := 2 * (n ^ 2 : ℕ) * (cb (n ^ 2) : ℕ) / 4 ^ n ^ 2 / n

theorem key : a 8 = (∑ i ∈ Icc 1 8,
    (((m i).num * (m (i + 1)).den : ℚ) / ((m (i + 1)).num * (m i).den))).den := by
  simp only [a, A285388, A285389, S, cb_eq, m]

theorem no : ¬ 31 ∣ (∑ i ∈ Icc 1 8,
    (((m i).num * (m (i + 1)).den : ℚ) / ((m (i + 1)).num * (m i).den))).den := by
  decide +kernel

end A286178

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a286178.main) := fun h =>
  A286178.no (A286178.key ▸ h 8 (by norm_num) 31 (by norm_num) (by norm_num) (by norm_num))
