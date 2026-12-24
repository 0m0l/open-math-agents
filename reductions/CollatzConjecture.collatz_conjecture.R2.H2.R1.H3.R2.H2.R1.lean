import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Fin

open Function CollatzConjecture

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1

private theorem count_shift (n m : ℕ) (hodd : n % 2 = 1) :
    ((Finset.range (2 + m)).filter (fun i => collatzStep^[i] n % 2 = 0)).card =
      1 + ((Finset.range m).filter
        (fun i => collatzStep^[i] ((3 * n + 1) / 2) % 2 = 0)).card := by
  have hn : ¬ Even n := by rw [Nat.even_iff]; omega
  have hs : collatzStep n = 3 * n + 1 := if_neg hn
  have he : Even (3 * n + 1) := by rw [Nat.even_iff]; omega
  have htwo : collatzStep^[2] n = (3 * n + 1) / 2 := by
    rw [show 2 = 1 + 1 by decide, Function.iterate_add_apply]
    simp only [Function.iterate_one, hs]
    exact if_pos he
  simp only [Finset.card_filter]
  rw [Finset.sum_range_add]
  have hp : (∑ i ∈ Finset.range 2, if collatzStep^[i] n % 2 = 0 then 1 else 0) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [Function.iterate_zero_apply, Function.iterate_one, hs, hodd]
    have h : (3 * n + 1) % 2 = 0 := Nat.even_iff.mp he
    simp [h]
  rw [hp]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm, Function.iterate_add_apply, htwo]

private theorem odd_residue {xs : List ℕ} {r : ℕ} (hr : r ∈ xs)
    (h : xs.all (fun x => decide (x % 2 = 1)) = true) : r % 2 = 1 :=
  of_decide_eq_true (List.all_eq_true.mp h r hr)

def H1 : Prop :=
  ∀ n : ℕ, 10000 ≤ n → n < 32768 →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    n % 4096 ∉ ([231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823, 1855, 2031, 2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675, 3911, 4063] : List ℕ) →
    n % 3 ≠ 2 →
    27 * 240 ≤ 44 * ((Finset.range 240).filter (fun i => collatzStep^[i] n % 2 = 0)).card

def H2 : Prop :=
  ∀ n : ℕ, 32768 ≤ n →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    n % 4096 ∉ ([231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823, 1855, 2031, 2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675, 3911, 4063] : List ℕ) →
    n % 3 ≠ 2 →
    ∃ m : ℕ,
      27 * m + 10 ≤ 44 *
        ((Finset.range m).filter (fun i => collatzStep^[i] ((3 * n + 1) / 2) % 2 = 0)).card

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2.H2 := by
  intro finite tail n hn hr hx h3
  by_cases hsmall : n < 32768
  · exact ⟨240, by decide, finite n hn hsmall hr hx h3⟩
  · have hodd : n % 2 = 1 := by
      have h := odd_residue hr (by decide)
      omega
    obtain ⟨m, hm⟩ := tail n (by omega) hr hx h3
    refine ⟨2 + m, by omega, ?_⟩
    rw [count_shift n m hodd]
    omega

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1
