import OMAReductions.R_oeis_a182750_R1
import Mathlib

-- Reduction oeis-a182750.R1.H3.R1 of step oeis-a182750.R1.H3
-- Credit: @Gonhog-Creator

/-! H3 asks: every odd nonsquarefree n not divisible by 3 admits an n-digit
multiple of n with exactly n divisors. The sibling problem A182749 (the least
such multiple) contains the identical existence assertion, and its merged
machinery (OMA.R_oeis_a182749_R1.schoenfield_of_dusart) derives it for every
nonsquarefree n other than 4 from the explicit short-prime interval of
Dusart (2010), Proposition 6.8. This step therefore splits into the two real
pieces of difficulty:

* H1: the analytic input itself, a prime in (x, x (1 + 1/(25 (log x)^2))] for
  every x > 396738 — the same interval already gating A182749.
* H2: the combinatorial construction conditional on that interval — the
  content of the merged Schoenfield argument, provable by porting it here.

Since an odd n is never 4, the conditional existence over all nonsquarefree
n other than 4 covers the whole odd, 3-coprime family of H3. -/

namespace OMA.R_oeis_a182750_R1_H3_R1

/-- The explicit short-prime interval of Dusart (2010), Proposition 6.8: a prime
in (x, x (1 + 1/(25 (log x)^2))] for every x > 396738. This exact statement is
hypothesis H2 of OMA.R_oeis_a182749_R1 for the sibling problem A182749. -/
def H1 : Prop := ∀ x : ℝ, 396738 < x → ∃ q : ℕ, q.Prime ∧ x < q ∧
    (q : ℝ) ≤ x * (1 + 1 / (25 * (Real.log x) ^ 2))

/-- Schoenfield's candidate construction conditional on the prime interval:
every nonsquarefree n ≠ 4 admits an n-digit multiple of n having exactly n
divisors, written via the digit bounds 10^(n-1) ≤ m < 10^n. The merged
Schoenfield argument for A182749 supplies this conditional verbatim. -/
def H2 : Prop := (∀ x : ℝ, 396738 < x → ∃ q : ℕ, q.Prime ∧ x < q ∧
    (q : ℝ) ≤ x * (1 + 1 / (25 * (Real.log x) ^ 2))) →
  ∀ n : ℕ, 0 < n → ¬ Squarefree n → n ≠ 4 →
    ∃ m : ℕ, n ∣ m ∧ 10 ^ (n - 1) ≤ m ∧ m < 10 ^ n ∧ m.divisors.card = n

theorem main : H1 → H2 → OMA.R_oeis_a182750_R1.H3 := by
  intro h1 h2 n hn hodd hnsf _h3
  have hn4 : n ≠ 4 := by obtain ⟨k, rfl⟩ := hodd; omega
  obtain ⟨m, hdvd, hlo, hhi, hcard⟩ := h2 h1 n hn hnsf hn4
  exact ⟨m, hdvd, OMA.R_oeis_a182750_R1.len_digits hn hlo hhi, hcard⟩

end OMA.R_oeis_a182750_R1_H3_R1