import Mathlib

/-!
# First excited state of odd rings of half-integer spins

Source: https://arxiv.org/abs/cond-mat/0006317 (Schnack, 2000)
Problem page: https://lefttosolve.com/chemistry/p/heisenberg-odd-ring-first-excited-state
Credit: @nlhoahiep

Let `N ≥ 7` be odd, `s ∈ {1/2, 3/2, 5/2, …}`, and `H = 2 ∑_{i=1}^{N} S_i · S_{i+1}` (indices modulo `N`) on the
`N`-fold tensor power of `ℂ^(2s+1)`, with `S_i` the spin-`s` vector operator at site `i`. Let `T` be the cyclic shift of
the sites, with eigenvalues `exp(-2πik/N)`, `k ∈ ℤ/N`. Let `E₁` be the second smallest distinct eigenvalue of `H` and
`G₁` its eigenspace. Conjecture: `G₁` has dimension 8 and total spin 3/2, and `T` has on it the eigenvalues `k = 3m`
and `k = -3m` modulo `N`, `m = ⌊(N + 1)/4⌋`, each with multiplicity 4.

Formalisation: `d = 2s + 1` runs over the even numbers `≥ 2`; the basis is indexed by `Fin N → Fin d`. Total spin
3/2 means `(∑ S_i)² v = (15/4) v` on `G₁`. `T` is diagonalisable (`T^N = 1`), so its eigenvalues on the
`T`-invariant space `G₁` with their multiplicities are given by the dimensions of `G₁ ∩ ker (T - λ)`; two 4-dimensional
ones in the 8-dimensional `G₁` leave no room for other eigenvalues. The two eigenvalues differ, since `6m` is not a
multiple of the odd `N ≥ 7`.
-/

namespace OMA.S_heisenberg_odd_ring_first_excited_state

open Matrix

/-- The spin matrix `S^z` on `ℂ^d`, with `s = (d - 1) / 2`: the basis state `a` has `S^z = s - a`. -/
noncomputable def sz (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun a => ((d : ℂ) - 1) / 2 - (a.val : ℂ)

/-- The raising matrix `S^+`: it takes state `a + 1` to state `a`, with the usual coefficient. -/
noncomputable def sp (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b =>
    if b.val = a.val + 1 then ((Real.sqrt ((b.val : ℝ) * ((d : ℝ) - (b.val : ℝ))) : ℝ) : ℂ)
    else 0

/-- The lowering matrix `S^-`. -/
noncomputable def sm (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := (sp d)ᴴ

/-- A one-site matrix acting at site `i` and as the identity on the other sites. -/
noncomputable def atSite {N d : ℕ} (i : Fin N) (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  Matrix.of fun σ τ => if ∀ k, k ≠ i → σ k = τ k then M (σ i) (τ i) else 0

/-- `S_i · S_j = S^z_i S^z_j + (S^+_i S^-_j + S^-_i S^+_j) / 2`. -/
noncomputable def exchange {N : ℕ} (d : ℕ) (i j : Fin N) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  atSite i (sz d) * atSite j (sz d) +
    (2 : ℂ)⁻¹ • (atSite i (sp d) * atSite j (sm d) + atSite i (sm d) * atSite j (sp d))

/-- The square of the total spin, `(∑ i, S_i)²`. -/
noncomputable def totalSpinSq (N d : ℕ) : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  ∑ i : Fin N, ∑ j : Fin N, exchange d i j

/-- The cyclic shift `T (v₁ ⊗ v₂ ⊗ ⋯ ⊗ v_N) = v_N ⊗ v₁ ⊗ ⋯ ⊗ v_{N-1}`: it sends the basis state `σ` to the state
`i ↦ σ (i - 1)`. -/
noncomputable def shift (N d : ℕ) : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  Matrix.of fun τ σ => if τ = σ ∘ (finRotate N).symm then 1 else 0

/-- The ring Hamiltonian `2 ∑ i, S_i · S_{i+1}`. -/
noncomputable def hamiltonian (N d : ℕ) : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  (2 : ℂ) • ∑ i : Fin N, exchange d i (finRotate N i)

/-- The real eigenvalues of `H` (all of them, `H` being Hermitian). -/
def levels (N d : ℕ) : Set ℝ :=
  {E | Module.End.HasEigenvalue (Matrix.toLin' (hamiltonian N d)) (E : ℂ)}

/-- The eigenspace of `T` for `exp(-2πik/N)`. -/
noncomputable def momentumSpace (N d : ℕ) (k : ℤ) : Submodule ℂ ((Fin N → Fin d) → ℂ) :=
  Module.End.eigenspace (Matrix.toLin' (shift N d))
    (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))))

/-- For odd `N ≥ 7` and half-odd-integer spin, the first excited level is eightfold, of total spin 3/2, with momenta
`±3m`, `m = ⌊(N + 1)/4⌋`, four states each. -/
theorem main : ∀ N d : ℕ, 7 ≤ N → Odd N → 2 ≤ d → Even d →
    ∃ E₀ E₁ : ℝ, IsLeast (levels N d) E₀ ∧ IsLeast {E ∈ levels N d | E₀ < E} E₁ ∧
      Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ)) = 8 ∧
      (∀ v ∈ Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ),
        (totalSpinSq N d).mulVec v = ((15 / 4 : ℝ) : ℂ) • v) ∧
      Module.finrank ℂ (↥(Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ) ⊓
        momentumSpace N d (3 * ((N + 1) / 4 : ℕ)))) = 4 ∧
      Module.finrank ℂ (↥(Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ) ⊓
        momentumSpace N d (-(3 * ((N + 1) / 4 : ℕ))))) = 4 := by
  sorry

end OMA.S_heisenberg_odd_ring_first_excited_state
