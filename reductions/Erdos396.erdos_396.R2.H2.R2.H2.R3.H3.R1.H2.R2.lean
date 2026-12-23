import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1

/-!
# Digit-carry reduction, quadratic automatic-carry window, and progression sieve bound for R3.H3.R1.H2

Credit: @tsik2011-dev

For `n(t) = M * (t + 1) - 1`, we prove directly inside this reduction:
1. `coprime_of_gt_smooth`: any prime `p > B` is coprime to the `B`-smooth modulus `M`.
2. `carry_of_quad_or_digit`: any prime `p` in the quadratic window `n < p ^ 2 ≤ 2 * n` automatically
   satisfies the carry inequality `p ^ 2 ≤ 2 * (n % p ^ 2)` at `j = 2`, while outside it a single
   large base-`p` digit `p ≤ 2 * ((n / p ^ (j - 1)) % p)` suffices via `H1`.

We decompose the step into three hypotheses:
- `H1`: Base-`p` digit-to-prefix carry sufficiency `p ≤ 2 * ((n / p ^ (j - 1)) % p) → p ^ j ≤ 2 * (n % p ^ j)`.
- `H2`: Progression divisibility bound: for `Nat.Coprime p M` and `i + 1 < M`, at most `T / p + 1`
  indices `t ∈ range T` satisfy `p ∣ M * (t + 1) - 1 - i`.
- `H3`: Exceptional-set construction equipped with `Nat.Coprime p M`, progression sieve count
  `≤ T / p + 1`, automatic quadratic carry, and single-digit carry sufficiency.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R2

open Finset

private lemma coprime_of_gt_smooth {p B M : ℕ} (hp : p.Prime) (hBp : B < p)
    (hsmooth : ∀ q : ℕ, q.Prime → q ∣ M → q ≤ B) : Nat.Coprime p M :=
  hp.coprime_iff_not_dvd.mpr fun hd => not_le_of_gt hBp (hsmooth p hp hd)

private lemma carry_of_quad_or_digit {n p : ℕ} (hp : 0 < p)
    (hdig_to_mod : ∀ m q j : ℕ, 0 < q → 1 ≤ j →
      q ≤ 2 * ((m / q ^ (j - 1)) % q) → q ^ j ≤ 2 * (m % q ^ j))
    (hor : (n < p ^ 2 ∧ p ^ 2 ≤ 2 * n) ∨
      ∃ j : ℕ, 1 ≤ j ∧ p ≤ 2 * ((n / p ^ (j - 1)) % p)) :
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j) := by
  rcases hor with ⟨hlt, hle⟩ | ⟨j, hj1, hdig⟩
  · refine ⟨2, by decide, ?_⟩
    rw [Nat.mod_eq_of_lt hlt]
    exact hle
  · exact ⟨j, hj1, hdig_to_mod n p j hp hj1 hdig⟩

/-- Base-`p` digit-to-prefix carry sufficiency. -/
def H1 : Prop :=
  ∀ n p j : ℕ, 0 < p → 1 ≤ j →
    p ≤ 2 * ((n / p ^ (j - 1)) % p) →
    p ^ j ≤ 2 * (n % p ^ j)

/-- Progression divisibility count bound for primes coprime to `M`. -/
def H2 : Prop :=
  ∀ p M T i : ℕ, p.Prime → Nat.Coprime p M → i + 1 < M →
    ((range T).filter (fun t => p ∣ M * (t + 1) - 1 - i)).card ≤ T / p + 1

/-- Exceptional-set bound equipped with `Nat.Coprime p M`, progression sieve bound `≤ T / p + 1`,
quadratic automatic-carry window, and single-digit carry sufficiency. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    (∀ p : ℕ, p.Prime → B < p → Nat.Coprime p M ∧
      ∀ T i : ℕ, i ≤ k → ((range T).filter (fun t => p ∣ M * (t + 1) - 1 - i)).card ≤ T / p + 1) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ((M * (t + 1) - 1 < p ^ 2 ∧ p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∨
          ∃ j : ℕ, 1 ≤ j ∧ p ≤ 2 * (((M * (t + 1) - 1) / p ^ (j - 1)) % p))

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1.H2 := by
  intro h1 h2 h3 k
  obtain ⟨B, hB2, hkB, hmain⟩ := h3 k
  refine ⟨B, hB2, hkB, fun M hM hsmooth => ?_⟩
  have hsieve : ∀ p : ℕ, p.Prime → B < p → Nat.Coprime p M ∧
      ∀ T i : ℕ, i ≤ k → ((range T).filter (fun t => p ∣ M * (t + 1) - 1 - i)).card ≤ T / p + 1 := by
    intro p hp hBp
    have hcop := coprime_of_gt_smooth hp hBp hsmooth
    exact ⟨hcop, fun T i hi => h2 p M T i hp hcop (by omega)⟩
  obtain ⟨T, E, hE, hcard, hcond⟩ := hmain M hM hsmooth hsieve
  refine ⟨T, E, hE, hcard, fun t ht htE p hp hBp i hi hdvd => ?_⟩
  exact carry_of_quad_or_digit hp.pos h1 (hcond t ht htE p hp hBp i hi hdvd)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R2
