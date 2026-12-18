import Mathlib

/-!
# MO 212828: a Lieb-Robinson lower bound for Hamiltonians with non-local terms?

Source: https://mathoverflow.net/questions/212828
Credit: @mjkang-estrella

The question (part 1). For a quantum spin system with Hamiltonian `H = ∑_Z H_Z`, where `H_Z` acts on
the sites in `Z`, the Lieb-Robinson theorem gives an upper bound on `‖[A_X(t), B_Y]‖` when the terms
decay fast with the diameter of `Z`. Suppose instead that the Hamiltonian has non-local terms whose
norm decays slowly (at most like a power law) with the distance. Can one show that there exist local
operators `A_X`, `B_Y` with `[A_X, B_Y] = 0` and `dist(X, Y) > 0`, and constants `t₀ > 0`, `s > 0`,
such that `‖[A_X(t), B_Y]‖ ≥ s` for every `t > t₀`? Here `A(t) = e^{iHt} A e^{-iHt}`.
`main` states that the answer is yes. The question has a second, separate part (does the
Lieb-Robinson bound force locality of the Hamiltonian?); `main` covers only the first part.

Already answered on MathOverflow: yes. The answer by Norbert Schuch, which the asker marks in the
question as settling part 1, says no such lower bound holds in any finite system: there are times
`t` with `exp(iHt)` equal or close to the identity. His explicit example is the all-to-all Ising
Hamiltonian `∑ σ^z_i σ^z_j`, for which `exp(iHt)` is the identity at `t = 2πn`.

Translation choices.
* The system is `N` spin-1/2 sites `Fin N` on a line, with distance `|i - j|`. The Hilbert space is
  `ℂ^(Config N)` with `Config N = Fin N → Fin 2` the classical spin configurations; operators are
  complex matrices indexed by configurations.
* `SupportedOn X A` says that `A` is `a ⊗ 1` for a matrix `a` on the sites of `X`: the entry
  `A σ τ` vanishes unless `σ` and `τ` agree off `X`, and then it is `a (σ|X) (τ|X)`.
* The Hamiltonian is `∑_Z h Z` over all sets of sites `Z`, each `h Z` Hermitian and supported on
  `Z`. The non-locality hypothesis says that the two-site terms decay at most like a power law: for
  some `c > 0` and `α ≥ 0`, every pair `i < j` has `‖h {i, j}‖ ≥ c / (j - i)^α`.
* `‖·‖` is the operator norm on `ℓ²(Config N)`, through `Matrix.toEuclideanCLM`.
* `A(t)` is `exp(itH) A exp(-itH)` with the matrix exponential `NormedSpace.exp`.
* `dist(X, Y) > 0` for sets of sites means that `X` and `Y` are disjoint.
-/

namespace OMA.S_mo_212828

open Matrix

/-- Classical configurations of `N` spin-1/2 sites. -/
abbrev Config (N : ℕ) := Fin N → Fin 2

/-- Operators on the Hilbert space of `N` spin-1/2 sites. -/
abbrev Op (N : ℕ) := Matrix (Config N) (Config N) ℂ

/-- `A` acts only on the sites in `X`: it is `a ⊗ 1` for a matrix `a` on the spins of `X`. -/
def SupportedOn {N : ℕ} (X : Finset (Fin N)) (A : Op N) : Prop :=
  ∃ a : Matrix (X → Fin 2) (X → Fin 2) ℂ, ∀ σ τ : Config N,
    A σ τ = if (∀ i, i ∉ X → σ i = τ i) then a (fun i => σ i) (fun i => τ i) else 0

/-- The operator norm of a matrix acting on `ℓ²(Config N)`. -/
noncomputable def opNorm {N : ℕ} (M : Op N) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Config N) (𝕜 := ℂ) M‖

/-- Heisenberg time evolution `A(t) = exp(itH) A exp(-itH)`. -/
noncomputable def evolve {N : ℕ} (H : Op N) (t : ℝ) (A : Op N) : Op N :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * A * NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)

/-- For every finite spin chain whose Hamiltonian `∑_Z h Z` has two-site terms decaying at most like
a power law, there are commuting operators on disjoint sets of sites and constants `t₀ > 0`, `s > 0`
with `‖[A(t), B]‖ ≥ s` for all `t > t₀`. -/
theorem main : ∀ (N : ℕ) (h : Finset (Fin N) → Op N),
    (∀ Z, (h Z).IsHermitian ∧ SupportedOn Z (h Z)) →
    (∃ c : ℝ, 0 < c ∧ ∃ α : ℝ, 0 ≤ α ∧ ∀ i j : Fin N, i < j →
      c / (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ^ α ≤ opNorm (h {i, j})) →
    ∃ (X Y : Finset (Fin N)) (A B : Op N), Disjoint X Y ∧ SupportedOn X A ∧ SupportedOn Y B ∧
      A * B = B * A ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ s : ℝ, 0 < s ∧ ∀ t : ℝ, t₀ < t →
        s ≤ opNorm (evolve (∑ Z, h Z) t A * B - B * evolve (∑ Z, h Z) t A) := by
  sorry

end OMA.S_mo_212828
