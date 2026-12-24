import Mathlib

/-!
# Herbrand Quotient `h(M) = 1` for Finite Cyclic-Group Modules (Class Field Theory)

Source: https://mathoverflow.net/questions/95225 (question body on the second
inequality `[C_K : N(C_L)] ≤ [L : K]` of global class field theory).

This statement formalizes four exact finite-cohomological pillars underlying
the Herbrand quotient theorem for a finite cyclic group `G = ⟨σ⟩` of order `n`
acting on a finite abelian group `M` (`D = σ - 1`, `N = ∑_{k<n} σ^k`):

1. **Exact complex property (`N ∘ D = 0` and `D ∘ N = 0`).**
2. **First isomorphism cardinality identities (`|ker D| * |im D| = |M|`, `|ker N| * |im N| = |M|`).**
3. **Herbrand quotient `h(M) = 1` (`|ker D| / |im N| = |ker N| / |im D|`).**
4. **Trivial-action specialization (`σ = id`: `D = 0`, `N x = n • x`).**

What is not formalized: idèle class groups, global class field theory's second
inequality, or Chevalley's ideal-theoretic proof.

Credit: @yhay81
-/

namespace OMA.S_mo_95225

/-- Difference operator `D(x) = σ(x) - x` as an `AddMonoid.End M`. -/
def diffOp {M : Type} [AddCommGroup M] (σ : AddMonoid.End M) : AddMonoid.End M :=
  σ - 1

/-- Norm operator `N(x) = ∑_{k < n} σ^k(x)` as an `AddMonoid.End M`. -/
def normOp {M : Type} [AddCommGroup M] (σ : AddMonoid.End M) (n : ℕ) : AddMonoid.End M :=
  ∑ k ∈ Finset.range n, σ ^ k

theorem main :
    (∀ (M : Type) [AddCommGroup M] (σ : AddMonoid.End M) (n : ℕ),
      σ ^ n = 1 →
      (∀ x : M, normOp σ n (diffOp σ x) = 0) ∧
      (∀ x : M, diffOp σ (normOp σ n x) = 0)) ∧
    (∀ (M : Type) [AddCommGroup M] [Finite M] (σ : AddMonoid.End M) (n : ℕ),
      let D := diffOp σ
      let N := normOp σ n
      Nat.card D.ker * Nat.card D.range = Nat.card M ∧
      Nat.card N.ker * Nat.card N.range = Nat.card M) ∧
    (∀ (M : Type) [AddCommGroup M] [Finite M] (σ : AddMonoid.End M) (n : ℕ),
      σ ^ n = 1 →
      let D := diffOp σ
      let N := normOp σ n
      Nat.card D.ker * Nat.card D.range = Nat.card N.ker * Nat.card N.range ∧
      Nat.card D.ker / Nat.card N.range = Nat.card N.ker / Nat.card D.range) ∧
    (∀ (M : Type) [AddCommGroup M] (n : ℕ) (x : M),
      diffOp (1 : AddMonoid.End M) x = 0 ∧ normOp (1 : AddMonoid.End M) n x = n • x) := by
  sorry

end OMA.S_mo_95225
