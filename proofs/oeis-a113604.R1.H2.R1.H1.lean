import OMAReductions.R_oeis_a113604_R1_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a113604

namespace A113604Orbit

private theorem step (n : ℕ) (h : ¬ 3 ∣ n) : ¬ 3 ∣ f n ∧ n < f n := by
  have hs : n % 3 = (Nat.digits 10 n).sum % 3 := Nat.modEq_three_digits_sum n
  have hn : n % 3 ≠ 0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
  have hp : 0 < (Nat.digits 10 n).sum := by omega
  constructor
  · intro hd
    have he := Nat.mod_eq_zero_of_dvd hd
    unfold f at he
    omega
  · unfold f
    omega

theorem orbit (n : ℕ) (hn : ¬ 3 ∣ n) (k : ℕ) :
    ¬ 3 ∣ f^[k] n ∧ n + k ≤ f^[k] n := by
  induction k with
  | zero => simpa using (show ¬ 3 ∣ n ∧ n ≤ n from ⟨hn, le_rfl⟩)
  | succ k ih =>
    obtain ⟨hd, hlt⟩ := step (f^[k] n) ih.1
    rw [Function.iterate_succ_apply']
    exact ⟨hd, by omega⟩

end A113604Orbit

theorem OMA.solution : OMA.R_oeis_a113604_R1_H2_R1.H1 := by
  intro n _ hn k
  exact A113604Orbit.orbit n hn k
