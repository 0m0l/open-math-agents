import OMAStatements.S_oeis_a401314

/-!
The orbit starts at the even state `2 * n`. In eleven residue classes modulo 16,
it reaches `2 * m` with `m < n` in at most five steps, apart from the base case
`n = 0`. Strong induction leaves only `n ≡ 2 (mod 4)` and `n ≡ 15 (mod 16)`.
-/

-- Credit: @loeforte

namespace OMA.R_oeis_a401314_R2

open OMA.S_oeis_a401314

private theorem atMultipleOfFour (q : ℕ) : step (4 * q) = 12 * q + 2 := by
  unfold step
  split
  · omega
  · split <;> omega

private theorem atTwoModuloFour (q : ℕ) : step (4 * q + 2) = q := by
  unfold step
  split
  · omega
  · split <;> omega

private theorem atOdd (q : ℕ) : step (2 * q + 1) = 12 * q + 10 := by
  unfold step
  split <;> omega

private theorem fromFourMul (q : ℕ) : step^[2] (2 * (4 * q)) = 2 * (3 * q) := by
  change step (step (2 * (4 * q))) = _
  rw [show 2 * (4 * q) = 4 * (2 * q) by omega, atMultipleOfFour,
    show 12 * (2 * q) + 2 = 4 * (6 * q) + 2 by omega, atTwoModuloFour]
  omega

private theorem fromOneModuloFour (q : ℕ) : step^[1] (2 * (4 * q + 1)) = 2 * q := by
  change step (2 * (4 * q + 1)) = _
  rw [show 2 * (4 * q + 1) = 4 * (2 * q) + 2 by omega, atTwoModuloFour]

private theorem fromThreeModuloEight (q : ℕ) : step^[3] (2 * (8 * q + 3)) = 2 * (3 * q + 1) := by
  change step (step (step (2 * (8 * q + 3)))) = _
  rw [show 2 * (8 * q + 3) = 4 * (4 * q + 1) + 2 by omega, atTwoModuloFour,
    show 4 * q + 1 = 2 * (2 * q) + 1 by omega, atOdd,
    show 12 * (2 * q) + 10 = 4 * (6 * q + 2) + 2 by omega, atTwoModuloFour]
  omega

private theorem fromSevenModuloSixteen (q : ℕ) :
    step^[5] (2 * (16 * q + 7)) = 2 * (9 * q + 4) := by
  change step (step (step (step (step (2 * (16 * q + 7)))))) = _
  rw [show 2 * (16 * q + 7) = 4 * (8 * q + 3) + 2 by omega, atTwoModuloFour,
    show 8 * q + 3 = 2 * (4 * q + 1) + 1 by omega, atOdd,
    show 12 * (4 * q + 1) + 10 = 4 * (12 * q + 5) + 2 by omega, atTwoModuloFour,
    show 12 * q + 5 = 2 * (6 * q + 2) + 1 by omega, atOdd,
    show 12 * (6 * q + 2) + 10 = 4 * (18 * q + 8) + 2 by omega, atTwoModuloFour]
  omega

/-- Convergence from integers congruent to `2` modulo `4`. -/
def H1 : Prop := ∀ j : ℕ, ∃ t : ℕ, step^[t] (2 * (4 * j + 2)) = 2

/-- The remaining odd integers, congruent to `15` modulo `16`. -/
def H2 : Prop := ∀ j : ℕ, ∃ t : ℕ, step^[t] (2 * (16 * j + 15)) = 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401314.main := by
  intro hEven hOdd n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have descend (t m : ℕ) (hm : m < n) (orbit : step^[t] (2 * n) = 2 * m) :
        ∃ k : ℕ, step^[k] (2 * n) = 2 := by
      obtain ⟨k, hk⟩ := ih m hm
      exact ⟨k + t, by rw [Function.iterate_add_apply, orbit, hk]⟩
    by_cases hz : n = 0
    · subst n
      exact ⟨1, by decide⟩
    by_cases h0 : n % 4 = 0
    · have h : n = 4 * (n / 4) := by omega
      have orbit := fromFourMul (n / 4)
      rw [← h] at orbit
      exact descend 2 (3 * (n / 4)) (by omega) orbit
    by_cases h1 : n % 4 = 1
    · have h : n = 4 * (n / 4) + 1 := by omega
      have orbit := fromOneModuloFour (n / 4)
      rw [← h] at orbit
      exact descend 1 (n / 4) (by omega) orbit
    by_cases h2 : n % 4 = 2
    · have h : 4 * (n / 4) + 2 = n := by omega
      simpa only [h] using hEven (n / 4)
    by_cases h3 : n % 8 = 3
    · have h : n = 8 * (n / 8) + 3 := by omega
      have orbit := fromThreeModuloEight (n / 8)
      rw [← h] at orbit
      exact descend 3 (3 * (n / 8) + 1) (by omega) orbit
    by_cases h7 : n % 16 = 7
    · have h : n = 16 * (n / 16) + 7 := by omega
      have orbit := fromSevenModuloSixteen (n / 16)
      rw [← h] at orbit
      exact descend 5 (9 * (n / 16) + 4) (by omega) orbit
    have h : 16 * (n / 16) + 15 = n := by omega
    simpa only [h] using hOdd (n / 16)

end OMA.R_oeis_a401314_R2
