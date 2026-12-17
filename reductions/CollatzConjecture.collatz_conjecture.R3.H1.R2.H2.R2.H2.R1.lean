import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2

-- Credit: @Oceanswave

/-!
# Dyadic-Shell Density-Zero Reduction for the Sub-Korec Collatz Barrier

`CollatzConjecture.collatz_conjecture.R3.H1.R2.H2.R2.H2` asks that for every `d > 0`, there
exist a Korec contraction exponent `p / q > log 3 / log 4` (`0 < q`, `3 ^ q < 4 ^ p`) and a
threshold `N` such that for all `X ≥ N`, at most `< X / d` integers `n < X` have a Collatz
iterate dropping below `n ^ (p / q)` yet never reaching `1`.

This reduction fixes the explicit Korec exponent `(p, q) = (4, 5)` (`3 ^ 5 = 243 < 256 = 4 ^ 4`)
and applies the classical **dyadic-shell density-zero criterion**, reducing global density zero
over `[0, X)` to density zero on individual dyadic intervals `[2 ^ k, 2 ^ (k + 1))`:
* `H1`: **Dyadic-Shell Density-Zero Criterion**: for any predicate `P : ℕ → Prop`, if every
  precision `1 / d` is eventually achieved on all dyadic shells `[2 ^ k, 2 ^ (k + 1))`
  (`d * S.card < 2 ^ k`), then `P` has natural density `0` on `[0, X)` (`d * S.card < X`).
* `H2`: **Dyadic-Shell Density Zero at Exponent `4 / 5`**: for every `d > 0`, eventually for
  all `k ≥ K`, every finite set `S ⊆ [2 ^ k, 2 ^ (k + 1))` of integers whose Collatz orbit
  drops below `n ^ (4 / 5)` yet fails to reach `1` satisfies `d * S.card < 2 ^ k`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2_H2_R1

/-- Dyadic-shell density-zero criterion: if a predicate `P : ℕ → Prop` has vanishing density
along all dyadic intervals `[2 ^ k, 2 ^ (k + 1))`, then it has natural density `0`. -/
def H1 : Prop :=
  ∀ P : ℕ → Prop,
    (∀ d : ℕ, 0 < d → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∀ S : Finset ℕ, (∀ n ∈ S, 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧ P n) → d * S.card < 2 ^ k) →
    ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ∀ S : Finset ℕ, (∀ n ∈ S, n < X ∧ P n) → d * S.card < X

/-- Dyadic-shell density zero at Korec exponent `4 / 5`: for every `d > 0`, eventually every
finite subset `S ⊆ [2 ^ k, 2 ^ (k + 1))` of non-terminating integers dropping below `n ^ (4 / 5)`
satisfies `d * S.card < 2 ^ k`. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ S : Finset ℕ,
      (∀ n ∈ S, 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧
        (∃ i : ℕ, (CollatzConjecture.collatzStep^[i] n) ^ 5 < n ^ 4) ∧
        ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1) →
      d * S.card < 2 ^ k

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2.H2 := by
  classical
  intro h1 h2 d hd
  obtain ⟨N, hN⟩ := h1
    (fun n => (∃ i : ℕ, (CollatzConjecture.collatzStep^[i] n) ^ 5 < n ^ 4) ∧
      ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1)
    h2 d hd
  refine ⟨4, 5, by decide, by decide, N, fun X hX => ?_⟩
  apply hN X hX
  intro n hn
  rw [Finset.mem_filter, Finset.mem_range] at hn
  exact hn

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2_H2_R1
