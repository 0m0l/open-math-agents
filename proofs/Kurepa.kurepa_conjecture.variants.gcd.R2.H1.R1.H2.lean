import OMAReductions.R_Kurepa_kurepa_conjecture_variants_gcd_R2_H1_R1

-- Step Kurepa.kurepa_conjecture.variants.gcd.R2.H1.R1.H2
-- Credit: @shingokmg
-- Method: a strict accumulator computing (n!, !n) together, proved equal to the definitions,
-- and one kernel evaluation of the gcd with GMP-backed arithmetic.

namespace OMA.P_Kurepa_gcd_R2_H1_R1_H2

open Kurepa

def G : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, f, s => (f, s)
  | k + 1, i, f, s => bif (f + s) == 0 then (0, 0) else G k (i + 1) ((i + 1) * f) (s + f)

lemma G_eq : ∀ k i : ℕ, G k i i.factorial (left_factorial i) =
    ((i + k).factorial, left_factorial (i + k)) := by
  intro k
  induction k with
  | zero => intro i; simp [G]
  | succ k ih =>
    intro i
    have hpos : (i.factorial + left_factorial i == 0) = false := by
      have := Nat.factorial_pos i
      simp only [beq_eq_false_iff_ne]; omega
    rw [G, hpos, cond_false, ← Nat.factorial_succ]
    have hs : left_factorial i + i.factorial = left_factorial (i + 1) := by
      unfold left_factorial; rw [Finset.sum_range_succ]
    rw [hs, ih (i + 1), show i + 1 + k = i + (k + 1) by omega]

lemma comp : (G 65536 0 1 0).2.gcd (G 65536 0 1 0).1 = 2 := by decide +kernel

end OMA.P_Kurepa_gcd_R2_H1_R1_H2

open OMA.P_Kurepa_gcd_R2_H1_R1_H2 in
theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2_H1_R1.H2 := by
  unfold OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2_H1_R1.H2
  have h := G_eq 65536 0
  have h0 : Kurepa.left_factorial 0 = 0 := by simp [Kurepa.left_factorial]
  rw [Nat.factorial_zero, h0, Nat.zero_add] at h
  have e : (2 : ℕ) ^ 16 = 65536 := by norm_num
  rw [e, ← show (G 65536 0 1 0).2 = Kurepa.left_factorial 65536 by rw [h],
    ← show (G 65536 0 1 0).1 = Nat.factorial 65536 by rw [h]]
  exact comp
