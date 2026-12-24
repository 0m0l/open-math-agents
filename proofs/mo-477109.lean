import OMAStatements.S_mo_477109
import Mathlib

namespace OMA_H_S

theorem cg : ∀ a b : ℕ, a ≤ b →
      ∑ k ∈ Finset.range (a + 1), (b + a - 2 * k + 1) = (a + 1) * (b + 1) := by
  intro a b h
  have h2 := Finset.sum_range_reflect (fun k => b + a - 2 * k + 1) (a+1)
  have h3 : ∑ k ∈ Finset.range (a + 1), ((b + a - 2 * k + 1) + (b + a - 2 * (a + 1 - 1 - k) + 1))
      = ∑ k ∈ Finset.range (a + 1), (2 * (b+1)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    omega
  rw [Finset.sum_add_distrib, h2, Finset.sum_const, Finset.card_range, smul_eq_mul] at h3
  have : (a+1) * (2*(b+1)) = 2 * ((a+1)*(b+1)) := by ring
  omega

theorem pw : ∀ d : ℕ, 3 ≤ d → 2 * d < 2 ^ d := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_477109.main := by
  refine ⟨?_, OMA_H_S.cg, by norm_num, ?_⟩
  · intro n m hn hm
    have key : (n ≤ 3 ∧ m ≤ 3 ∧ n * m ≤ 6) ↔
        (n = 2 ∧ m = 2) ∨ (n = 2 ∧ m = 3) ∨ (n = 3 ∧ m = 2) := by
      constructor
      · rintro ⟨h1, h2, h3⟩
        interval_cases n <;> interval_cases m <;> omega
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
    refine ⟨key, ?_⟩
    rw [key]
    omega
  · intro d
    refine ⟨?_, OMA_H_S.pw d⟩
    rintro (rfl | rfl) <;> norm_num
