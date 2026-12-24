import Mathlib

/-!
# Hilbert's fifteenth problem

Source: https://en.wikipedia.org/wiki/Hilbert's_fifteenth_problem
Credit: @jwiedeman

Wikipedia: the problem is to put Schubert's enumerative calculus on a rigorous foundation, i.e. to
establish rigorously "those geometrical numbers which Schubert especially has determined on the
basis of the so-called principle of special position, or conservation of number". The objects of
Schubert calculus are the Schubert cells, "locally closed sets in a Grassmannian defined by
incidence conditions relative to a flag"; computing products of Schubert classes in the Schubert
basis is Schubert's "characteristic problem". The page records that, according to van der Waerden
and Weil, the problem had been solved.

Hilbert's request is a programme, not a single proposition. As with
`wp-hilbert-s-sixteenth-problem`, `main` states its precise core in the setting the source
describes (Schubert conditions on a Grassmannian relative to flags): **the principle of
conservation of number for the Grassmannian**. For Schubert conditions `λ¹, …, λᵐ` on
`k`-dimensional subspaces of `ℂⁿ` whose codimensions add up to `dim Gr(k,n) = k(n-k)`, and flags
in general position, the number of `k`-planes satisfying all conditions is finite and equals the
number predicted by Schubert's calculus: the coefficient of the class of a point in the product of
the Schubert classes. (Mathematically this is Kleiman's transversality theorem together with the
presentation of `H^*(Gr(k,n))` by Schur polynomials; it is a known theorem, and this file only
states it.) Schubert's other enumerative problems (flag manifolds `G/P`, conics, …) are not
covered.

Conventions (Fulton, *Young Tableaux*, §9.4):
* A complete flag in `ℂⁿ` is given by an invertible matrix `g`; `flag g d` is the span of its
  first `d` columns.
* A Schubert condition is a partition `λ` with at most `k` parts, each `≤ n - k`, given as an
  antitone `λ : Fin k → ℕ`. With 0-indexed rows, `V` satisfies it relative to `flag g` iff
  `dim (V ⊓ flag g (n - k + (i + 1) - λ i)) ≥ i + 1` for every `i`; this has codimension `|λ|`.
* Schubert's number is computed in `Λₖ = ℤ[x₀,…,x_{k-1}]^{Sₖ}`: the Schubert class `σ_λ` is the
  Schur polynomial `s_λ = det (h_{λᵢ - i + j})` (Jacobi–Trudi, with `h` = `MvPolynomial.hsymm`),
  and the point class is `s` of the `k × (n-k)` rectangle. The coefficient of `s_μ` in a symmetric
  polynomial `f` is the coefficient of `x^{μ+δ}` in `a_δ · f`, where
  `a_δ = ∏_{i<j} (xᵢ - xⱼ)` and `δ = (k-1, …, 1, 0)`; for the rectangle, `x^{μ+δ} = ∏ xᵢ^{n-1-i}`.
* "General position": the tuples of flags for which the count fails lie in the zero locus of a
  nonzero polynomial in the matrix entries (a proper Zariski-closed set).
-/

namespace OMA.S_wp_hilbert_s_fifteenth_problem

open MvPolynomial

/-- The complete flag of an `n × n` matrix: `flag g d` is spanned by the first `d` columns. -/
def flag {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) (d : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ ((fun c : Fin n => fun r : Fin n => g r c) '' {c | (c : ℕ) < d})

/-- `λ : Fin k → ℕ` is a partition fitting in the `k × (n - k)` box. -/
def InBox (n k : ℕ) (lam : Fin k → ℕ) : Prop :=
  Antitone lam ∧ ∀ i, lam i ≤ n - k

/-- The Schubert condition `λ` relative to the flag of `g` (Fulton's convention). -/
def SchubertCond {n : ℕ} (k : ℕ) (lam : Fin k → ℕ) (g : Matrix (Fin n) (Fin n) ℂ)
    (V : Submodule ℂ (Fin n → ℂ)) : Prop :=
  ∀ i : Fin k, (i : ℕ) + 1 ≤ Module.finrank ℂ ↥(V ⊓ flag g (n - k + ((i : ℕ) + 1) - lam i))

/-- The Schur polynomial `s_λ` in `k` variables, by the Jacobi–Trudi formula
`s_λ = det (h_{λᵢ - i + j})`, with `h_r = 0` for `r < 0`. -/
noncomputable def schur (k : ℕ) (lam : Fin k → ℕ) : MvPolynomial (Fin k) ℤ :=
  Matrix.det (Matrix.of fun i j : Fin k =>
    if (i : ℕ) ≤ lam i + (j : ℕ) then hsymm (Fin k) ℤ (lam i + (j : ℕ) - (i : ℕ)) else 0)

/-- The Vandermonde product `a_δ = ∏_{i<j} (xᵢ - xⱼ)`. -/
noncomputable def vandermonde (k : ℕ) : MvPolynomial (Fin k) ℤ :=
  ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (X i - X j)

/-- Schubert's number: the coefficient of the point class `s_{(n-k)^k}` in `∏ⱼ s_{λʲ}`. -/
noncomputable def schubertNumber (n k m : ℕ) (lam : Fin m → Fin k → ℕ) : ℤ :=
  coeff (Finsupp.equivFunOnFinite.symm fun i : Fin k => n - 1 - (i : ℕ))
    (vandermonde k * ∏ j : Fin m, schur k (lam j))

/-- Hilbert's fifteenth problem, Grassmannian core (conservation of number): if the Schubert
conditions `λ¹, …, λᵐ` on `Gr(k, ℂⁿ)` have total codimension `k(n-k)`, then for flags in general
position the `k`-planes satisfying all of them are finitely many, and their number is Schubert's
number. -/
theorem main :
    ∀ (n k m : ℕ), k ≤ n → ∀ lam : Fin m → Fin k → ℕ, (∀ j, InBox n k (lam j)) →
      ∑ j, ∑ i, lam j i = k * (n - k) →
      ∃ P : MvPolynomial (Fin m × Fin n × Fin n) ℂ, P ≠ 0 ∧
        ∀ g : Fin m → Matrix (Fin n) (Fin n) ℂ, (∀ j, (g j).det ≠ 0) →
          eval (fun t : Fin m × Fin n × Fin n => g t.1 t.2.1 t.2.2) P ≠ 0 →
          let S := {V : Submodule ℂ (Fin n → ℂ) |
            Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam j) (g j) V}
          S.Finite ∧ (S.ncard : ℤ) = schubertNumber n k m lam := by
  sorry

end OMA.S_wp_hilbert_s_fifteenth_problem
