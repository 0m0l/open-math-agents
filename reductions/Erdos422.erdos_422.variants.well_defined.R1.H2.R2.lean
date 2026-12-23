import OMAReductions.R_Erdos422_erdos_422_variants_well_defined_R1

-- Reduction Erdos422.erdos_422.variants.well_defined.R1.H2.R2 of step Erdos422.erdos_422.variants.well_defined.R1.H2
-- Credit: @icypeppers

namespace OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R2

/-- An upper bound on the sum of the last one-step and two-step increments. -/
def H1 : Prop :=
  ∀ q : ℕ → ℕ, (q 1 = 1 ∧ q 2 = 1 ∧ ∀ n : ℕ, 2 < n → q n =
    if 0 < q (n-1) ∧ q (n-1) < n ∧ 0 < q (n-2) ∧ q (n-2) < n then
      q (n - q (n-1)) + q (n - q (n-2)) else 0) →
    ∀ n, 10 ≤ n → (∀ j, 0 < j → j ≤ n → 0 < q j ∧ q j ≤ j) →
    6 * q n ≤ 3 * (q (n-1) + q (n-2)) + n

/-- A lower bound on the same sum, also restricted to safe finite prefixes. -/
def H2 : Prop :=
  ∀ q : ℕ → ℕ, (q 1 = 1 ∧ q 2 = 1 ∧ ∀ n : ℕ, 2 < n → q n =
    if 0 < q (n-1) ∧ q (n-1) < n ∧ 0 < q (n-2) ∧ q (n-2) < n then
      q (n - q (n-1)) + q (n - q (n-2)) else 0) →
    ∀ n, 10 ≤ n → (∀ j, 0 < j → j ≤ n → 0 < q j ∧ q j ≤ j) →
    15 * (q (n-1) + q (n-2)) ≤ 30 * q n + 7 * n

theorem initial_band {q : ℕ → ℕ} (h : q 1 = 1 ∧ q 2 = 1 ∧ ∀ n : ℕ, 2 < n → q n =
    if 0 < q (n-1) ∧ q (n-1) < n ∧ 0 < q (n-2) ∧ q (n-2) < n then
      q (n - q (n-1)) + q (n - q (n-2)) else 0) :
    ∀ n, 0 < n → n < 10 → 4*n ≤ 15*q n ∧ 3*q n ≤ 2*n+1 := by
  obtain ⟨h1,h2,rec⟩ := h
  have h3 : q 3 = 2 := by
    simpa [Nat.reduceSub, h1, h2] using rec 3 (by decide)
  have h4 : q 4 = 3 := by
    simpa [Nat.reduceSub, h1, h2, h3] using rec 4 (by decide)
  have h5 : q 5 = 3 := by
    simpa [Nat.reduceSub, h1, h2, h3, h4] using rec 5 (by decide)
  have h6 : q 6 = 4 := by
    simpa [Nat.reduceSub, h1, h2, h3, h4, h5] using rec 6 (by decide)
  have h7 : q 7 = 5 := by
    simpa [Nat.reduceSub, h1, h2, h3, h4, h5, h6] using rec 7 (by decide)
  have h8 : q 8 = 5 := by
    simpa [Nat.reduceSub, h1, h2, h3, h4, h5, h6, h7] using rec 8 (by decide)
  have h9 : q 9 = 6 := by
    simpa [Nat.reduceSub, h1, h2, h3, h4, h5, h6, h7, h8] using rec 9 (by decide)
  intro n hn hsmall
  interval_cases n <;> simp_all

/-- The two increment bounds imply a band strictly inside the diagonal.
The band at earlier indices already proves safety at the current index, so the
hypotheses are only applied after their finite-prefix condition is established.
The finite-prefix approach is inspired by Yi Yu, doi:10.5281/zenodo.24701620. -/
theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_variants_well_defined_R1.H2 := by
  intro hup hdown q h1 h2 rec
  have band (n : ℕ) : 0 < n → 4*n ≤ 15*q n ∧ 3*q n ≤ 2*n+1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases small : n < 10
      · exact initial_band ⟨h1,h2,rec⟩ n hn small
      have late : 10 ≤ n := by omega
      have prev1 := ih (n-1) (by omega) (by omega)
      have prev2 := ih (n-2) (by omega) (by omega)
      have good : 0 < q (n-1) ∧ q (n-1) < n ∧ 0 < q (n-2) ∧ q (n-2) < n := by
        omega
      have step := rec n (by omega)
      rw [if_pos good] at step
      have leftBand := ih (n-q (n-1)) (by omega) (by omega)
      have rightBand := ih (n-q (n-2)) (by omega) (by omega)
      have leftSum := Nat.sub_add_cancel (show q (n-1) ≤ n by omega)
      have rightSum := Nat.sub_add_cancel (show q (n-2) ≤ n by omega)
      have upper : 3*q n + 2*(q (n-1)+q (n-2)) ≤ 4*n+2 := by omega
      have lower : 8*n ≤ 15*q n + 4*(q (n-1)+q (n-2)) := by omega
      have safe : ∀ j, 0 < j → j ≤ n → 0 < q j ∧ q j ≤ j := by
        intro j hj hjn
        rcases lt_or_eq_of_le hjn with before | rfl
        · have earlier := ih j before hj
          omega
        · omega
      have inc := hup q ⟨h1,h2,rec⟩ n late safe
      have dec := hdown q ⟨h1,h2,rec⟩ n late safe
      constructor <;> omega
  intro n hn
  have bounds := band n (by omega)
  omega

end OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R2
