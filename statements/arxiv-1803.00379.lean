import Mathlib

/-!
# A Leibniz-type formula for [L, A^α] with iterated commutators

Source: https://arxiv.org/abs/1803.00379, Lemma lem.L,AB (Marcel Braukhoff, "Global analytic
solutions of the Semiconductor Boltzmann-Dirac-Benney equation with relaxation time
approximation"), in the abstract setting with hypotheses (H1)-(H3).

There A = (A_1, ..., A_n) are operators with [A_i, A_j] = 0, L is another operator, and (H2b)
defines L_0 = L and L_{α + e_i} = [L_α, A_i] for multi-indices α ∈ ℕ_0^n, with
[X, Y] = XY - YX. The lemma: for every α ∈ ℕ_0^n,
  [L, A^α] = Σ_{0 ≠ γ ≤ α} binom(α, γ) (-1)^{|γ| - 1} L_γ A^{α - γ},
where A^α = A_1^{α_1} ⋯ A_n^{α_n}, binom(α, γ) = Π_i binom(α_i, γ_i), |γ| = Σ_i γ_i, and γ ≤ α
componentwise.

Conventions: the identity is purely algebraic, so it is stated for elements L, A_1, ..., A_n of an
arbitrary (not necessarily commutative) ring R with A_i A_j = A_j A_i (operators on a space form
such a ring; the paper's domain questions are not modelled). Indices are Fin n. A^α is the
ordered product A_0^{α_0} ⋯ A_{n-1}^{α_{n-1}}. L_γ is obtained from L by applying
ad_i : X ↦ X A_i - A_i X γ_i times for each i (these maps commute, so (H2b) defines L_γ
consistently and the order of application does not matter; here ad_0 is applied last). The sum
runs over the γ with γ_i ≤ α_i for all i, γ ≠ 0.

Credit: @yhay81

Not stated: the analytic hypotheses (H1)-(H3) and the paper's results on analytic solutions.
-/

namespace OMA.S_arxiv_1803_00379

variable {R : Type} [Ring R] {n : ℕ}

/-- A^α = A_0^{α_0} ⋯ A_{n-1}^{α_{n-1}}. -/
def Apow (A : Fin n → R) (α : Fin n → ℕ) : R := (List.ofFn fun i => A i ^ α i).prod

/-- ad_i X = [X, A_i] = X A_i - A_i X. -/
def ad (A : Fin n → R) (i : Fin n) (X : R) : R := X * A i - A i * X

/-- L_γ = ad_0^{γ_0} (ad_1^{γ_1} (⋯ (ad_{n-1}^{γ_{n-1}} L))). -/
def Lsub (A : Fin n → R) (L : R) (γ : Fin n → ℕ) : R :=
  (List.ofFn fun i => (ad A i)^[γ i]).foldr (fun f g => f ∘ g) id L

theorem main : ∀ (R : Type) [Ring R] (n : ℕ) (A : Fin n → R) (L : R),
    (∀ i j, A i * A j = A j * A i) → ∀ α : Fin n → ℕ,
      L * Apow A α - Apow A α * L =
        ∑ γ ∈ (Fintype.piFinset fun i => Finset.range (α i + 1)).filter (· ≠ 0),
          (((∏ i, (α i).choose (γ i) : ℕ) : ℤ) * (-1) ^ (∑ i, γ i - 1)) •
            (Lsub A L γ * Apow A (α - γ)) := by
  sorry

end OMA.S_arxiv_1803_00379
