import Mathlib

/-!
# The k-rule: which momentum do the lowest states of odd spin rings have?

Source: https://arxiv.org/abs/cond-mat/0303386 (Bärwinkel, Hage, Schmidt and Schnack, 2003)
Problem page: https://lefttosolve.com/chemistry/p/heisenberg-spin-rings-odd-k-rule
Credit: @nlhoahiep

On `(ℂ^(2s+1))^⊗N` let `H = ∑_{i=1}^{N} S_i · S_{i+1}` with `S_{N+1} = S_1`, and `T` the cyclic shift
`T (v₁ ⊗ v₂ ⊗ ⋯ ⊗ v_N) = v_N ⊗ v₁ ⊗ ⋯ ⊗ v_{N-1}`. For an integer `0 ≤ a ≤ Ns` let `𝓗_a` be the eigenspace of
`∑ S_i^z` for the eigenvalue `Ns - a`, `G_a ⊆ 𝓗_a` the eigenspace of the lowest eigenvalue of `H` restricted to `𝓗_a`,
and `ω = exp(2πi/N)`. Conjecture (k-rule, odd rings): for every odd `N ≥ 5`, every `s` and every `a`,
1. if `N ∣ a`, then `dim G_a = 1` and `T` is the identity on `G_a`;
2. otherwise `dim G_a = 2` and `T` has on `G_a` the eigenvalues `ω^q` and `ω^(-q)`, `q = a(N + 1)/2`.

Formalisation: `d = 2s + 1 ≥ 2`, so `s = (d - 1)/2` and `0 ≤ a ≤ Ns` reads `2a ≤ N(d - 1)`. The basis is indexed by
`Fin N → Fin d`. The lowest eigenvalue of `H` on `𝓗_a` is the least `E` with a nonzero `v ∈ 𝓗_a` and `H v = E v`
(`𝓗_a` is `H`-invariant). In case 2, `ω^q ≠ ω^(-q)` since `2q = a(N + 1) ≡ a` is not a multiple of `N`, and `T` is
diagonalisable, so two one-dimensional intersections of the two-dimensional `G_a` with eigenspaces of `T` say exactly
that `T` has these two eigenvalues on `G_a`.
-/

namespace OMA.S_heisenberg_spin_rings_odd_k_rule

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

/-- The ring Hamiltonian `∑ i, S_i · S_{i+1}`. -/
noncomputable def hamiltonian (N d : ℕ) : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  ∑ i : Fin N, exchange d i (finRotate N i)

/-- The total `S^z`. -/
noncomputable def totalSz (N d : ℕ) : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  ∑ i : Fin N, atSite i (sz d)

/-- `𝓗_a`, the eigenspace of `∑ S_i^z` for `Ns - a`. -/
noncomputable def sector (N d a : ℕ) : Submodule ℂ ((Fin N → Fin d) → ℂ) :=
  Module.End.eigenspace (Matrix.toLin' (totalSz N d)) (((N : ℂ) * ((d : ℂ) - 1)) / 2 - (a : ℂ))

/-- The eigenvalues of `H` restricted to `𝓗_a`. -/
def sectorLevels (N d a : ℕ) : Set ℝ :=
  {E | ∃ v ∈ sector N d a, v ≠ 0 ∧ (hamiltonian N d).mulVec v = (E : ℂ) • v}

/-- `G_a` for a given lowest eigenvalue `E` of `H` on `𝓗_a`. -/
noncomputable def lowestSpace (N d a : ℕ) (E : ℝ) : Submodule ℂ ((Fin N → Fin d) → ℂ) :=
  sector N d a ⊓ Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E : ℂ)

/-- The eigenspace of `T` for `ω^q`, `ω = exp(2πi/N)`. -/
noncomputable def shiftSpace (N d : ℕ) (q : ℤ) : Submodule ℂ ((Fin N → Fin d) → ℂ) :=
  Module.End.eigenspace (Matrix.toLin' (shift N d))
    (Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) / (N : ℂ)))

/-- The k-rule for odd rings. -/
theorem main : ∀ N d a : ℕ, 5 ≤ N → Odd N → 2 ≤ d → 2 * a ≤ N * (d - 1) →
    ∃ E : ℝ, IsLeast (sectorLevels N d a) E ∧
      (N ∣ a → Module.finrank ℂ (lowestSpace N d a E) = 1 ∧
        ∀ v ∈ lowestSpace N d a E, (shift N d).mulVec v = v) ∧
      (¬ N ∣ a → Module.finrank ℂ (lowestSpace N d a E) = 2 ∧
        Module.finrank ℂ (↥(lowestSpace N d a E ⊓ shiftSpace N d (a * (N + 1) / 2 : ℕ))) = 1 ∧
        Module.finrank ℂ (↥(lowestSpace N d a E ⊓ shiftSpace N d (-((a * (N + 1) / 2 : ℕ) : ℤ)))) = 1) := by
  sorry

end OMA.S_heisenberg_spin_rings_odd_k_rule
