import OMAReductions.R_oeis_a228430_R1_H1_R1

/-!
The tables give the first summand for the quartic and cubic representations.
The second summand is determined by their sum. The unused cubic entry at 25
is a placeholder for an explicitly excluded input.
-/

private def quarticWitness (n : ℕ) : ℕ :=
  ([1, 7, 14, 1, 1, 3, 10, 2, 4, 4, 22, 2, 8, 4, 3, 10, 4, 3, 2, 1,
    5, 7, 2, 2, 1, 4, 2, 2, 1, 7, 2, 2, 4, 7, 7, 2, 4, 4, 2, 5,
    1, 3, 2, 17, 1, 8, 2, 1, 1, 8, 2, 14, 1, 4, 7, 1, 4, 4, 47, 2,
    1, 7, 2, 13, 4, 8, 26, 22, 1, 4, 2, 5, 4, 8, 2, 2, 4, 7, 7, 2,
    1, 4, 7, 1, 4, 4, 2, 38, 4, 3, 2, 1, 4, 4, 2, 2, 1, 4, 7, 2,
    8, 12, 74, 14, 4, 8, 7, 6, 29, 4, 6, 2, 17, 3, 7, 1, 4, 7, 7, 1,
    5, 7, 3, 26, 1, 3, 7, 2, 4, 8, 2, 22, 1, 4] : List ℕ)[n - 17]?.getD 0

private def cubicWitness (n : ℕ) : ℕ :=
  ([1, 7, 3, 2, 1, 7, 2, 1, 0, 4, 10, 2, 4, 7, 3, 5, 4, 3, 2, 1,
    5, 4, 19, 6, 1, 16, 6, 2, 1, 4, 7, 1, 8, 7, 10, 2, 4, 7, 2, 5,
    1, 4, 7, 37, 5, 8, 31, 1, 1, 4, 2, 5, 1, 16, 2, 1, 8, 4, 7, 1,
    5, 19, 6, 2, 4, 3, 2, 22, 1, 4, 7, 9, 4, 16, 3, 25, 13, 4, 7, 1,
    8, 16, 7, 1, 4, 7, 6, 2, 16, 15, 7, 1, 9, 52, 10, 5, 5, 7, 6, 2,
    40, 4, 2, 37, 5, 7, 7, 6, 16, 19, 7, 2, 28, 16, 7, 1, 8, 8, 7, 6,
    28, 4, 6, 17, 1, 12, 23, 37, 12, 8, 10, 6, 1, 7] : List ℕ)[n - 17]?.getD 0

set_option maxHeartbeats 8000000 in
private theorem quartic_exists (n : ℕ) (lo : 17 ≤ n) (hi : n ≤ 150) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime := by
  refine ⟨quarticWitness n, n - quarticWitness n, ?_⟩
  interval_cases n <;> norm_num [quarticWitness]

set_option maxHeartbeats 8000000 in
private theorem cubic_exists (n : ℕ) (lo : 17 ≤ n) (hi : n ≤ 150) (hne : n ≠ 25) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime := by
  refine ⟨cubicWitness n, n - cubicWitness n, ?_⟩
  interval_cases n <;> norm_num [cubicWitness] at *

theorem OMA.solution : OMA.R_oeis_a228430_R1_H1_R1.H1 := by
  constructor
  · intro n lo hi
    exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => quartic_exists n lo hi⟩
  · intro n lo hi hn
    apply cubic_exists n lo hi
    rintro rfl
    exact hn (by decide)
