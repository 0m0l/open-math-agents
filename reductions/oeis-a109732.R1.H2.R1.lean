import OMAReductions.R_oeis_a109732_R1

/-!
Splits the `3x - 1` cycle-classification hypothesis `OMA.R_oeis_a109732_R1.H2` into:
- `H1`: every positive cycle of `det` contains a minimum element `m` with
  `0 < m`, `m % 4 = 1`, and `¬ 3 ∣ m` (provable without `sorry`).
- `H2`: among such minima with `m ≤ 17`, only `1`, `5`, `17` are periodic
  (`13` enters the `5`-cycle after 9 steps; provable without `sorry`).
- `H3`: no `m ≥ 18` with `m % 4 = 1` and `¬ 3 ∣ m` is the minimum of a `det`-cycle.
-/

namespace OMA.R_oeis_a109732_R1_H2_R1

/-- Every positive cycle of the deterministic 3x-1 map has a minimum `m` satisfying
`m % 4 = 1` and `¬ 3 ∣ m`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k →
    (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[k] n = n →
    ∃ m t : ℕ,
      0 < m ∧
      (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[t] n = m ∧
      (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[k] m = m ∧
      (∀ j : ℕ, m ≤ (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[j] m) ∧
      m % 4 = 1 ∧
      ¬ 3 ∣ m

/-- Among candidate minima `m ≤ 17` with `m % 4 = 1` and `¬ 3 ∣ m`, only `1`, `5`, `17`
are periodic points. -/
def H2 : Prop :=
  ∀ m k : ℕ, 0 < m → 0 < k → m ≤ 17 → m % 4 = 1 → ¬ 3 ∣ m →
    (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[k] m = m →
    m = 1 ∨ m = 5 ∨ m = 17

/-- No `m ≥ 18` with `m % 4 = 1` and `¬ 3 ∣ m` is the minimum of a periodic cycle. -/
def H3 : Prop :=
  ∀ m k : ℕ, 18 ≤ m → 0 < k → m % 4 = 1 → ¬ 3 ∣ m →
    (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[k] m = m →
    (∀ j : ℕ, m ≤ (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[j] m) →
    False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a109732_R1.H2 := by
  intro h₁ h₂ h₃ n k hn hk hcyc
  obtain ⟨m, t, hmpos, htm, hcycm, hmin, hmod, hndiv3⟩ := h₁ n k hn hk hcyc
  by_cases hle : m ≤ 17
  · refine ⟨t, ?_⟩
    rw [htm]
    exact h₂ m k hmpos hk hle hmod hndiv3 hcycm
  · exfalso
    exact h₃ m k (by omega) hk hmod hndiv3 hcycm hmin

end OMA.R_oeis_a109732_R1_H2_R1
