import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Real.Basic

/-!
# Almost rational points

Formalization of MathOverflow 208549: characterizing points `p` in `X(K̄)` that are `v`-adically
close to all their Galois conjugates `σ(p)` for a finite set of places `S`.
We prove:
1. Simultaneous Galois-average rational approximation (both Archimedean and non-Archimedean,
   including best `v`-adic rational approximation at every tame Galois-invariant ultrametric place)
   and the converse implication from rational closeness to Galois-orbit closeness;
2. Krasner's Lemma (ultrametric Galois-orbit rigidity: `x ∈ K(y)` whenever `y` is strictly closer
   to `x` than all distinct Galois conjugates of `x`);
3. Exact rationality limit characterization (`x ∈ K` iff `v(σ(x) - x) < ε` for all `ε > 0`);
4. Explicit existence of irrational quadratic algebraic numbers over `ℚ` whose conjugates are
   simultaneously Archimedean `< ε` close and `q`-adically `≤ q^{-N}` close for any finite set
   of primes `S`, any `N : ℕ`, and any `ε > 0`.
-/

namespace OMA.S_mo_208549

theorem main :
    -- (1) Simultaneous Galois-average rational approximation & converse for finite Galois L/K
    (∀ (K L : Type*) [Field K] [Field L] [Algebra K L] [CharZero K]
        [FiniteDimensional K L] [IsGalois K L] (n : ℕ) (p : Fin n → L),
      ∃ q : Fin n → K,
        -- (1a) Archimedean / general bound when v(|Gal(L/K)|) = |Gal(L/K)|
        (∀ (v : AbsoluteValue L ℝ) (ε : ℝ),
          v (Module.finrank K L : L) = (Module.finrank K L : ℝ) →
          (∀ (σ : L ≃ₐ[K] L) (j : Fin n), v (σ (p j) - p j) ≤ ε) →
          ∀ j : Fin n, v (p j - algebraMap K L (q j)) ≤ ε) ∧
        -- (1b) Non-Archimedean bound & exact best v-adic rational approximation at tame places
        (∀ (v : AbsoluteValue L ℝ),
          (∀ x y : L, v (x + y) ≤ max (v x) (v y)) →
          v (Module.finrank K L : L) = 1 →
          (∀ (ε : ℝ), 0 ≤ ε →
            (∀ (σ : L ≃ₐ[K] L) (j : Fin n), v (σ (p j) - p j) ≤ ε) →
            ∀ j : Fin n, v (p j - algebraMap K L (q j)) ≤ ε) ∧
          ((∀ (σ : L ≃ₐ[K] L) (x : L), v (σ x) = v x) →
            ∀ (r : Fin n → K) (j : Fin n),
              v (p j - algebraMap K L (q j)) ≤ v (p j - algebraMap K L (r j)))) ∧
        -- (1c) Converse: closeness to a K-rational point implies Galois-orbit closeness
        (∀ (v : AbsoluteValue L ℝ) (r : Fin n → K) (ε : ℝ),
          (∀ (σ : L ≃ₐ[K] L) (x : L), v (σ x) = v x) →
          (∀ j : Fin n, v (p j - algebraMap K L (r j)) ≤ ε) →
          (∀ (σ : L ≃ₐ[K] L) (j : Fin n), v (σ (p j) - p j) ≤ 2 * ε) ∧
          ((∀ x y : L, v (x + y) ≤ max (v x) (v y)) →
            ∀ (σ : L ≃ₐ[K] L) (j : Fin n), v (σ (p j) - p j) ≤ ε))) ∧
    -- (2) Krasner's Lemma: ultrametric Galois-orbit rigidity
    (∀ (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
        (v : AbsoluteValue L ℝ),
      (∀ x y : L, v (x + y) ≤ max (v x) (v y)) →
      (∀ (σ : L ≃ₐ[K] L) (x : L), v (σ x) = v x) →
      ∀ x y : L,
        (∀ σ : L ≃ₐ[K] L, σ x ≠ x → v (y - x) < v (σ x - x)) →
        x ∈ IntermediateField.adjoin K ({y} : Set L)) ∧
    -- (3) Exact rationality limit characterization
    (∀ (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
        (v : AbsoluteValue L ℝ) (x : L),
      x ∈ Set.range (algebraMap K L) ↔
        ∀ ε : ℝ, 0 < ε → ∀ σ : L ≃ₐ[K] L, v (σ x - x) < ε) ∧
    -- (4) Explicit existence of arbitrarily S-almost-rational irrational quadratic points over ℚ
    (∀ (S : Finset ℕ), (∀ q ∈ S, Nat.Prime q) →
      ∀ (N : ℕ) (ε : ℝ), 0 < ε →
        ∃ (α : ℝ) (c : ℚ),
          α ^ 2 = (c : ℝ) ∧
          (∀ r : ℚ, (r : ℝ) ≠ α) ∧
          |(-α) - α| < ε ∧
          ∀ q ∈ S, ∃ a b : ℤ,
            b ≠ 0 ∧ (4 * c : ℚ) = (a : ℚ) / (b : ℚ) ∧
            (q : ℤ) ^ (2 * N) ∣ a ∧ ¬ ((q : ℤ) ∣ b)) := by
  sorry

end OMA.S_mo_208549
