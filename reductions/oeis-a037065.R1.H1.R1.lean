import OMAReductions.R_oeis_a037065_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a037065.R1 at n = 5.
  For each n ≤ 5, we exhibit a prime q < 10^(n+2) with exactly n base-10 digits equal to 6.
  The leftover is every n > 5.
-/

namespace OMA.R_oeis_a037065_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, n ≤ 5 → ∃ q : ℕ, q.Prime ∧ (Nat.digits 10 q).count 6 = n ∧ q < 10 ^ (n + 2)

def H2 : Prop := ∀ n : ℕ, 5 < n → ∃ q : ℕ, q.Prime ∧ (Nat.digits 10 q).count 6 = n ∧ q < 10 ^ (n + 2)

theorem H1_holds : H1 := by
  intro n hn
  interval_cases n
  · exact ⟨2, by norm_num, by decide, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num⟩
  · exact ⟨661, by norm_num, by decide, by norm_num⟩
  · exact ⟨6661, by norm_num, by decide, by norm_num⟩
  · exact ⟨166667, by norm_num, by decide, by norm_num⟩
  · exact ⟨666667, by norm_num, by decide, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a037065_R1.H1 := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 5 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a037065_R1_H1_R1
