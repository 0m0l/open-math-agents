import OMAReductions.R_oeis_a261306_R1

namespace A261306Step
open OMA.S_oeis_a261306

def step (n x : ℕ) : ℕ := Int.natAbs ((x : ℤ) - (Nat.gcd x (6 * n + 5) : ℤ))

theorem a_succ {n : ℕ} (hn : 1 ≤ n) : a (n + 1) = step n (a n) := by
  rw [a, if_neg (by omega)]
  rfl

def good (n : ℕ) : Bool := n == 2 || n == 16 || n == 76 || n == 466

def run : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, x => (x != 0 || good n) && run k (n + 1) (step n x)

theorem run_sound : ∀ k n, 1 ≤ n → run k n (a n) = true →
    ∀ m, n ≤ m → m < n + k → a m = 0 → good m = true := by
  intro k
  induction k with
  | zero => intro n _ _ m h1 h2; omega
  | succ k ih =>
    intro n hn hr m h1 h2 h0
    simp only [run, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hr
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · rcases hr.1 with h | h
      · exact absurd h0 h
      · exact h
    · rw [← a_succ hn] at hr
      exact ih (n + 1) (by omega) hr.2 m (by omega) (by omega) h0

theorem run_ok : run 3000 1 1 = true := by decide +kernel

end A261306Step

open OMA.S_oeis_a261306 A261306Step in
theorem OMA.solution : OMA.R_oeis_a261306_R1.H1 := by
  intro n h1 h2 h0
  have hg := run_sound 3000 1 le_rfl (by rw [show a 1 = 1 from rfl]; exact run_ok) n h1 (by omega) h0
  simp only [good, Bool.or_eq_true, beq_iff_eq] at hg
  rcases hg with ((rfl | rfl) | rfl) | rfl <;> norm_num
