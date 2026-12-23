import OMAReductions.R_oeis_a093504_R1
import Mathlib

/-!
# Reduction of the step `oeis-a093504.R1.H2` to Cramér's conjecture plus growth control

The step `H2` asks that for every `k > 500` the terms `b k` and `b (k + 1)` of A093503 are
not successive primes. Since `b (k + 1)` is the least prime `≥ b k + (k + 1)`, they fail to
be successive exactly when a prime lies in `(b k, b k + k]`: a prime gap of at most `k` at
the point `x = b k ~ k²/2`, i.e. a gap of at most about `√(2x)` (stronger than Legendre's
conjecture; cf. OEIS note #117480).

Cramér's conjecture (Cramér 1936), constant-1 form, puts a prime in `(x, x + (log x)²]`
for every `x ≥ 2`. That fits the window `(b k, b k + k]` as soon as `(log (b k))² ≤ k`,
which is the second hypothesis: a growth control on A093503 itself (`b k ≤ exp √k`, true
because `b k ~ k²/2`), a statement about the sequence, not about prime gaps, hence not the
target unfolded. `main` instantiates Cramér at `x = b k`, uses the growth control to fit
the prime into the window, and contradicts succession.
-/

namespace OMA.R_oeis_a093504_R1_H2_R1

open OMA.S_oeis_a093504

/-- Cramér's conjecture (Cramér 1936), constant-1 form: for every real `x ≥ 2`
there is a prime `p` with `x < p ≤ x + (log x)²`. -/
def H1 : Prop :=
  ∀ x : ℝ, 2 ≤ x → ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + (Real.log x) ^ 2

/-- Growth control for A093503: for every index above 500 the squared natural
logarithm of the term is at most the index (`b k ≤ exp √k`). -/
def H2 : Prop :=
  ∀ k : ℕ, 500 < k → (Real.log (b k : ℝ)) ^ 2 ≤ (k : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a093504_R1.H2 := by
  intro hcram hgrowth k hk hs
  -- the step from `b n` to `b (n + 1)` adds at least `n + 1`
  have sle : ∀ n : ℕ, b n + (n + 1) ≤ b (n + 1) := by
    intro n
    have hne : ({p : ℕ | p.Prime ∧ b n + (n + 1) ≤ p} : Set ℕ).Nonempty := by
      obtain ⟨p, hle, hpp⟩ := Nat.exists_infinite_primes (b n + (n + 1))
      exact ⟨p, hpp, hle⟩
    have hmem := Nat.sInf_mem hne
    show b n + (n + 1) ≤ b (n + 1)
    rw [show b (n + 1) = sInf {p : ℕ | p.Prime ∧ b n + (n + 1) ≤ p} from rfl]
    exact hmem.2
  -- hence `b j ≥ j + 2` for every index
  have grow : ∀ j : ℕ, j + 2 ≤ b j := by
    intro j
    induction j with
    | zero =>
        show 0 + 2 ≤ b 0
        rw [show b 0 = 2 from rfl]
    | succ j ih =>
        show j + 1 + 2 ≤ b (j + 1)
        have hsle := sle j
        omega
  have hbk2 : 2 ≤ b k := Nat.le_trans (show 2 ≤ k + 2 by omega) (grow k)
  have hxr : (2 : ℝ) ≤ (b k : ℝ) := by exact_mod_cast hbk2
  obtain ⟨q, hqp, hqr, hqs⟩ := hcram (b k : ℝ) hxr
  have hq1 : b k < q := by exact_mod_cast hqr
  have hq2 : (q : ℝ) ≤ (b k : ℝ) + (k : ℝ) := by linarith [hgrowth k hk]
  have hq2' : q ≤ b k + k := by exact_mod_cast hq2
  have hsk := sle k
  have hqlt : q < b (k + 1) := by omega
  exact hs.2.2.2 q hq1 hqlt hqp

end OMA.R_oeis_a093504_R1_H2_R1