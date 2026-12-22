import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# The generalized real characters are truncated exponential homomorphisms

Source: https://mathoverflow.net/questions/181736, comment on the question by Neil Strickland:
"The first two conditions just mean that the map `ψ(u) = ∑_k φ_k(u) t^k/k!` gives a ring
homomorphism `ψ : ℝ[G] → A[t]`", with the asker's reply that this should be read in the quotient
algebra `A[t]/(t^{n+1})` (the indices only run over `k = 0, …, n`).

The question's first two conditions on maps `φ_k : G → A` (`k = 0, …, n`, `G` a group, `A` an
associative `ℝ`-algebra) are: `φ_k(1) = 1` for `k = 0` and `0` otherwise, and
`φ_k(ab) = ∑_{l ≤ k} (k choose l) φ_l(a) φ_{k−l}(b)`.

Conventions: `φ` is a function `ℕ → G → A` of which only `k ≤ n` matters; `psi n φ u` is the
polynomial `∑_{k ≤ n} (φ_k(u)/k!) t^k` in `A[t]` (`Polynomial A`); equality in
`A[t]/(t^{n+1})` is equality of the coefficients of degree `≤ n`. Since `G` spans `ℝ[G]`, `ψ`
extends to a ring homomorphism `ℝ[G] → A[t]/(t^{n+1})` exactly when `ψ(1) = 1` and
`ψ(ab) = ψ(a)ψ(b)` there.

Stated here: the two conditions hold if and only if `ψ(1) = 1` and `ψ(ab) = ψ(a)ψ(b)` for all
`a, b` in `A[t]/(t^{n+1})` (coefficientwise in degrees `≤ n`).

Credit: @yhay81

Not stated here: the third (commutation) condition, the continuity and other supplementary
conditions of the question, and its main ask about this notion.
-/

namespace OMA.S_mo_181736

open Polynomial

/-- `ψ(u) = ∑_{k ≤ n} (φ_k(u)/k!) t^k`. -/
noncomputable def psi {G A : Type*} [Ring A] [Algebra ℝ A] (n : ℕ) (φ : ℕ → G → A) (u : G) :
    A[X] :=
  ∑ k ∈ Finset.range (n + 1), C (((k.factorial : ℝ))⁻¹ • φ k u) * X ^ k

theorem main : ∀ (G A : Type) [Group G] [Ring A] [Algebra ℝ A] (n : ℕ) (φ : ℕ → G → A),
    ((∀ k ≤ n, φ k 1 = if k = 0 then 1 else 0) ∧
      (∀ k ≤ n, ∀ a b : G, φ k (a * b) =
        ∑ l ∈ Finset.range (k + 1), ((k.choose l : ℕ) : ℝ) • (φ l a * φ (k - l) b))) ↔
    ((∀ k ≤ n, (psi n φ 1).coeff k = (1 : A[X]).coeff k) ∧
      (∀ k ≤ n, ∀ a b : G, (psi n φ (a * b)).coeff k = (psi n φ a * psi n φ b).coeff k)) := by
  sorry

end OMA.S_mo_181736
