import OMAReductions.R_oeis_a196750_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex)

open OMA.S_oeis_a196750

theorem OMA.solution : OMA.R_oeis_a196750_R1.H2 := by
  intro k hk
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  have h (p : ℕ) (hp : p.Prime)
      (hz : ((Finset.Ico 1 (Nat.log p (3160 + 3160) + 1)).filter
        (fun j => p^j ≤ 3160 % p^j + 3160 % p^j)).card = 0) : ¬ p ∣ swing 6320 := by
    have he : swing 6320 = Nat.centralBinom 3160 := by
      rw [swing, pow_two, Nat.centralBinom_eq_two_mul_choose,
        Nat.choose_eq_factorial_div_factorial (by decide)]
    rw [he]
    intro hd
    have hpos := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero 3160) hd
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp
        (Nat.lt_succ_self (Nat.log p (3160 + 3160))), hz] at hpos
    exact lt_irrefl _ hpos
  exact ⟨h 3 (by decide) (by decide), h 5 (by decide) (by decide),
    h 7 (by decide) (by decide), h 11 (by decide) (by decide)⟩
