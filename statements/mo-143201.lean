import Mathlib.NumberTheory.Padics.Hensel

/-!
# Problem mo-143201: `p`-adic Periodic Points of Rational Iterations — Good Reduction vs. Bad Reduction

This problem investigates uniform bounds on the finite orders (periods) of `p`-adic and totally
`p`-adic periodic points of rational self-maps `f : ℙ¹ → ℙ¹`, highlighting the sharp dichotomy
between maps with good reduction / weak Néron models at `p` and chaotic bad-reduction maps such
as `f_p(z) = (z^p - z) / p`.

We formalize and prove from first principles over the `p`-adic integers `ℤ_[p]` and `p`-adic field
`ℚ_[p]` for every prime `p`:
1. **Good-Reduction `p`-adic Period Factorization (Morton–Silverman / Zieve)**: For every
   polynomial `f ∈ ℤ_[p][X]` (good reduction at `p`) and every periodic point `x ∈ ℤ_[p]` of exact
   minimal period `n ≥ 1`, there exist `r, s, e : ℕ` such that
   `n = r * s * p ^ e`, `1 ≤ r ≤ p`, and `s ∣ (p - 1)`.
2. **Uniform Good-Reduction Prime-Period Obstruction**: For every prime `q > p`, no polynomial
   `f ∈ ℤ_[p][X]` with good reduction at `p` admits a periodic point in `ℤ_[p]` of exact minimal
   period `q`.
3. **Chaotic Bad-Reduction Map `f_p(z) = (z^p - z) / p` — Exact Hensel Inverse Branches &
   Contraction**: For every residue `a : Fin p` and every `y ∈ ℤ_[p]`, there is a unique
   `z ∈ ℤ_[p]` with `f_p(z) = y` in `ℚ_[p]` and `‖z - a‖ < 1` (i.e. `z ≡ a (mod p)`); moreover,
   two preimages in the same residue class (`‖z₁ - z₂‖ < 1`) satisfy the exact `p`-adic
   contraction law `‖z₁ - z₂‖ = (p : ℝ)⁻¹ * ‖y₁ - y₂‖`.
4. **Arbitrary-Period `p`-adic Periodic Points for `f_p`**: For every `k ≥ 1`, the bad-reduction
   map `f_p(z) = (z^p - z) / p` possesses a periodic point `z ∈ ℤ_[p]` of exact minimal period `k`
   whose entire forward orbit stays in `ℤ_[p]`, demonstrating why the good-reduction / weak Néron
   model hypothesis in `mo-143201` is essential.
-/

namespace OMA.S_mo_143201

open Polynomial

/-- `x` is a periodic point of `F : α → α` of exact minimal period `n ≥ 1`. -/
def IsMinimalPeriod {α : Type*} (F : α → α) (x : α) (n : ℕ) : Prop :=
  1 ≤ n ∧ F^[n] x = x ∧ ∀ m : ℕ, 1 ≤ m → m < n → F^[m] x ≠ x

/-- The chaotic bad-reduction map `f_p(z) = (z^p - z) / p` on `ℚ_[p]`. -/
noncomputable def chaoticMap (p : ℕ) [Fact p.Prime] (z : ℚ_[p]) : ℚ_[p] :=
  (z ^ p - z) / (p : ℚ_[p])

/-- Main theorem for `mo-143201`:
1. Good-reduction `p`-adic period factorization `n = r * s * p ^ e` (`1 ≤ r ≤ p`, `s ∣ p - 1`).
2. Uniform good-reduction obstruction: no prime period `q > p` occurs in `ℤ_[p]`.
3. Exact Hensel inverse branches and exact `p⁻¹`-contraction law for `f_p(z) = (z^p - z) / p`.
4. Existence of a `ℤ_[p]`-orbit periodic point of `f_p` of exact minimal period `k` for every `k ≥ 1`. -/
theorem main :
    -- Part 1: Good-reduction p-adic period factorization n = r * s * p ^ e
    (∀ (p : ℕ) [Fact p.Prime] (f : Polynomial ℤ_[p]) (x : ℤ_[p]) (n : ℕ),
      IsMinimalPeriod (fun z => f.eval z) x n →
      ∃ r s e : ℕ, 1 ≤ r ∧ r ≤ p ∧ s ∣ (p - 1) ∧ n = r * s * p ^ e) ∧
    -- Part 2: Uniform good-reduction obstruction for all primes q > p
    (∀ (p q : ℕ) [Fact p.Prime], q.Prime → p < q →
      ∀ (f : Polynomial ℤ_[p]) (x : ℤ_[p]),
        ¬ IsMinimalPeriod (fun z => f.eval z) x q) ∧
    -- Part 3: Chaotic map f_p(z) = (z^p - z) / p: unique Hensel inverse branches & exact contraction
    (∀ (p : ℕ) [Fact p.Prime],
      (∀ (a : Fin p) (y : ℤ_[p]),
        ∃! z : ℤ_[p],
          chaoticMap p (z : ℚ_[p]) = (y : ℚ_[p]) ∧ ‖z - (a.val : ℤ_[p])‖ < 1) ∧
      (∀ (z₁ z₂ y₁ y₂ : ℤ_[p]),
        ‖z₁ - z₂‖ < 1 →
        chaoticMap p (z₁ : ℚ_[p]) = (y₁ : ℚ_[p]) →
        chaoticMap p (z₂ : ℚ_[p]) = (y₂ : ℚ_[p]) →
        ‖z₁ - z₂‖ = (p : ℝ)⁻¹ * ‖y₁ - y₂‖)) ∧
    -- Part 4: Arbitrary-period periodic points in ℤ_[p] for f_p (every minimal period k ≥ 1)
    (∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 1 ≤ k →
      ∃ z : ℤ_[p],
        IsMinimalPeriod (chaoticMap p) (z : ℚ_[p]) k ∧
        ∀ j : ℕ, ∃ w : ℤ_[p], (chaoticMap p)^[j] (z : ℚ_[p]) = (w : ℚ_[p])) := by
  sorry

end OMA.S_mo_143201
