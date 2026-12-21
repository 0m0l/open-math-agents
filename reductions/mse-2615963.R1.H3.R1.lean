import OMAReductions.R_mse_2615963_R1
import Mathlib

/-!
# Reduction mse-2615963.R1.H3.R1: local obstruction split by residue mod 4

The step `H3` of `reductions/mse-2615963.R1.lean` is the reverse direction of the
Chebyshev power-sum congruence (MSE 2615963): for every odd squarefree composite `n`,
`∑_{k < n} T_{n-1}(k) ≢ -1 (mod n)`, where `T_m` is the Chebyshev polynomial of the
first kind. The forward direction (the congruence holds at every prime) is the merged
step `H1`.

Each hypothesis below is the step strengthened to a **local** obstruction and
restricted to one concrete residue class mod 4:

* `H1` is the case `n ≡ 3 (mod 4)`: for every odd squarefree composite
  `n ≡ 3 (mod 4)` there is a prime factor `q` of `n` with
  `∑_{k < n} T_{n-1}(k) ≢ -1 (mod q)`.
* `H2` is the case `n ≡ 1 (mod 4)`, the same statement.

The local form is strictly stronger than the step on each class: a congruence mod `n`
restricts to a congruence mod every divisor, so a single prime factor where the
congruence already fails refutes it globally (`main` performs exactly this descent,
which is the bridging work of the step). Neither hypothesis is equivalent to the
step: each covers only its residue class, and odd `n` split into the two classes
`1, 3 (mod 4)`, which `main` reassembles by `omega`.
-/

namespace OMA.R_mse_2615963_R1_H3_R1

open Finset Polynomial

private noncomputable def S (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (Chebyshev.C ℤ ((n : ℤ) - 1)).eval (k : ℤ)

/-- The case `n ≡ 3 (mod 4)`: the congruence `S(n) ≡ -1` already fails modulo some
prime factor of `n`. -/
def H1 : Prop := ∀ n : ℕ, Odd n → Squarefree n → ¬ n.Prime → n % 4 = 3 →
  ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ ¬ Int.ModEq (q : ℤ) (S n) (-1)

/-- The case `n ≡ 1 (mod 4)`: the congruence `S(n) ≡ -1` already fails modulo some
prime factor of `n`. -/
def H2 : Prop := ∀ n : ℕ, Odd n → Squarefree n → ¬ n.Prime → n % 4 = 1 →
  ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ ¬ Int.ModEq (q : ℤ) (S n) (-1)

private lemma modEq_of_dvd {q n : ℕ} (hq : q ∣ n)
    (h : Int.ModEq (n : ℤ) (S n) (-1)) : Int.ModEq (q : ℤ) (S n) (-1) := by
  rw [Int.modEq_iff_dvd] at h ⊢
  exact dvd_trans (by exact_mod_cast hq) h

theorem main : H1 → H2 → OMA.R_mse_2615963_R1.H3 := by
  intro h3 h1 n _hn ho hsq hnp hsum
  have h4 : n % 4 = 1 ∨ n % 4 = 3 := by
    rcases ho with ⟨t, ht⟩
    omega
  rcases h4 with h | h
  · obtain ⟨q, _, hqd, hnq⟩ := h1 n ho hsq hnp h
    exact hnq (modEq_of_dvd hqd hsum)
  · obtain ⟨q, _, hqd, hnq⟩ := h3 n ho hsq hnp h
    exact hnq (modEq_of_dvd hqd hsum)

end OMA.R_mse_2615963_R1_H3_R1