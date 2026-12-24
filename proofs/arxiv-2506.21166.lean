import OMAStatements.S_arxiv_2506_21166
import Mathlib

open ZMod

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_21166.main := by
  intro p hpf h5
  have hp := hpf.out
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have h2 : p % 2 = 1 := hp.eq_one_or_self_of_dvd 2 |> fun h => by
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | ho
    · exact absurd (h ⟨k, by omega⟩) (by omega)
    · exact Nat.odd_iff.1 ho
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hmod : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  refine ⟨hmod, ?_⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hm1 : legendreSym p (-1) = χ₄ p := legendreSym.at_neg_one hp2
  have hm3 : legendreSym p (-3) = χ₄ p * legendreSym p 3 := legendreSym.at_neg hp2 3
  have hqr : legendreSym p (3 : ℕ) = (-1) ^ (3 / 2 * (p / 2)) * legendreSym 3 p :=
    legendreSym.quadratic_reciprocity' (p := 3) (q := p) (by norm_num) hp2
  have hl3 : legendreSym 3 (p : ℤ) = legendreSym 3 ((p % 3 : ℕ) : ℤ) := by
    rw [legendreSym.mod 3 (p : ℤ)]; norm_cast
  have h31 : legendreSym 3 (1 : ℤ) = 1 := legendreSym.at_one 3
  have h32 : legendreSym 3 (2 : ℤ) = -1 := by
    rw [legendreSym.at_two (by norm_num)]; rfl
  have hχ : ∀ n : ℕ, n % 4 = 1 → (-1 : ℤ) ^ (n / 2) = 1 := fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    rw [show (4 * k + 1) / 2 = 2 * k by omega, pow_mul]; simp
  have hχ' : ∀ n : ℕ, n % 4 = 3 → (-1 : ℤ) ^ (n / 2) = -1 := fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    rw [show (4 * k + 3) / 2 = 2 * k + 1 by omega, pow_succ, pow_mul]; simp
  push_cast at hqr
  rw [hm1, hm3, hqr, hl3]
  simp only [one_mul]
  rcases hmod with h | h | h | h
  · rw [χ₄_nat_one_mod_four (by omega), hχ p (by omega), show p % 3 = 1 by omega]
    simp [h, h31]; ring
  · rw [χ₄_nat_one_mod_four (by omega), hχ p (by omega), show p % 3 = 2 by omega]
    simp [h, h32]; ring
  · rw [χ₄_nat_three_mod_four (by omega), hχ' p (by omega), show p % 3 = 1 by omega]
    simp [h, h31]; ring
  · rw [χ₄_nat_three_mod_four (by omega), hχ' p (by omega), show p % 3 = 2 by omega]
    simp [h, h32]
