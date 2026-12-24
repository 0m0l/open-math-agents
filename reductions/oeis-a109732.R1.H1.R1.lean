import OMAReductions.R_oeis_a109732_R1

/-!
Reduction of `oeis-a109732.R1.H1` (boundedness of all positive orbits of the
deterministic `3x - 1` Collatz map `f x = if Even x then x / 2 else 3 * x - 1`)
into three sub-hypotheses:
- `H1`: Eventual strict descent above any positive threshold `N ≥ 1` implies
  global orbit boundedness for all `n > 0`.
- `H2`: Unconditional strict descent for all `n ≥ 2` with `n % 4 ≠ 1`
  (even integers in 1 step; `n ≡ 3 (mod 4)` in 3 steps).
- `H3`: Open core — strict descent for all `n ≥ 18` with `n % 4 = 1`
  (threshold 18 clears the three known cycle minima `1`, `5`, and `17`).
-/

namespace OMA.R_oeis_a109732_R1_H1_R1

def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    (∀ n : ℕ, N ≤ n → ∃ k : ℕ, 0 < k ∧
      (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[k] n < n) →
    ∀ n : ℕ, 0 < n → ∃ B : ℕ, ∀ m : ℕ,
      (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[m] n ≤ B

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 4 ≠ 1 →
    ∃ k : ℕ, 0 < k ∧
      (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[k] n < n

def H3 : Prop :=
  ∀ n : ℕ, 18 ≤ n → n % 4 = 1 →
    ∃ k : ℕ, 0 < k ∧
      (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[k] n < n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a109732_R1.H1 := by
  intro h₁ h₂ h₃
  apply h₁ 18 (by decide)
  intro n hn
  by_cases hmod : n % 4 = 1
  · exact h₃ n hn hmod
  · exact h₂ n (by omega) hmod

end OMA.R_oeis_a109732_R1_H1_R1
