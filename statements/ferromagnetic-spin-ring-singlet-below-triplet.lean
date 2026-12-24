import Mathlib

/-!
# Is the lowest singlet below the lowest triplet in even ferromagnetic spin rings?

Source: https://arxiv.org/abs/2307.12773 (Heson, Starr and Thornton)
Problem page: https://lefttosolve.com/chemistry/p/ferromagnetic-spin-ring-singlet-below-triplet
Credit: @nlhoahiep

Let `L ≥ 6` be even and `H = ∑_{i=1}^{L} (1/4 - S_i · S_{i+1})` (indices modulo `L`) on the `L`-fold tensor power of
`ℂ²`, with `S_i` the spin-1/2 vector operator at site `i`. For `S ∈ {0, 1}` let `E(S)` be the least eigenvalue of `H` on
the subspace of total spin `S`, where the square of the total spin is `S(S + 1)`. Conjecture: `E(0) < E(1)`.

Formalisation: the basis of the tensor power is indexed by `Fin L → Fin 2`. `H` commutes with the total spin, so the
eigenvalues of `H` on the subspace of total spin `S` are the `E` with a nonzero `v`, `H v = E v` and
`(∑ S_i)² v = S (S + 1) v`; `E(S)` is the least of them. `finRotate L i` is the next site, cyclically.
-/

namespace OMA.S_ferromagnetic_spin_ring_singlet_below_triplet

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

/-- The ferromagnetic ring Hamiltonian `∑ i, (1/4 - S_i · S_{i+1})` for spin 1/2. -/
noncomputable def hamiltonian (L : ℕ) : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  ∑ i : Fin L, ((4 : ℂ)⁻¹ • (1 : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) - exchange 2 i (finRotate L i))

/-- The eigenvalues of `H` on the subspace of total spin `S`. -/
def levelsOfSpin (L : ℕ) (S : ℝ) : Set ℝ :=
  {E | ∃ v : (Fin L → Fin 2) → ℂ, v ≠ 0 ∧ (hamiltonian L).mulVec v = (E : ℂ) • v ∧
    (totalSpinSq L 2).mulVec v = ((S * (S + 1) : ℝ) : ℂ) • v}

/-- For every even `L ≥ 6`, the lowest singlet lies strictly below the lowest triplet. -/
theorem main : ∀ L : ℕ, 6 ≤ L → Even L →
    ∃ E₀ E₁ : ℝ, IsLeast (levelsOfSpin L 0) E₀ ∧ IsLeast (levelsOfSpin L 1) E₁ ∧ E₀ < E₁ := by
  sorry

end OMA.S_ferromagnetic_spin_ring_singlet_below_triplet
