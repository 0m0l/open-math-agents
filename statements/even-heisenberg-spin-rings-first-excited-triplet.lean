import Mathlib

/-!
# The first excited state of even antiferromagnetic Heisenberg spin rings

Source: J. Schnack, Properties of the first excited state of non-bipartite Heisenberg spin rings,
Phys. Rev. B 62, 14855 (2000), Section II, https://arxiv.org/abs/cond-mat/0006317

The conjecture: for more than five sites, if the number of sites N is even then the first excited
state has total spin S = 1 and is threefold degenerate, for every single-site spin s.

Here d = 2s + 1 is the number of states per site, a basis state is a function `Fin N → Fin d`, and
the value `a` at a site means magnetic quantum number m = s - a. The Hamiltonian is the sum of
S_i · S_{i+1} around the ring; the positive factor 2|J| of equation (1) does not change the order
of the levels.
-/

namespace OMA.S_even_heisenberg_spin_rings_first_excited_triplet

open Matrix

variable {N d : ℕ}

/-- The spin matrix `S^z`, with `s = (d - 1) / 2`. -/
noncomputable def sz (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun a => ((d : ℂ) - 1) / 2 - (a.val : ℂ)

/-- The raising matrix `S^+`: it takes state `a + 1` to state `a`. -/
noncomputable def sp (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b =>
    if b.val = a.val + 1 then ((Real.sqrt ((b.val : ℝ) * ((d : ℝ) - (b.val : ℝ))) : ℝ) : ℂ)
    else 0

/-- The lowering matrix `S^-`. -/
noncomputable def sm (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := (sp d)ᴴ

/-- A one-site matrix acting at site `i` and as the identity elsewhere. -/
noncomputable def atSite (i : Fin N) (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  Matrix.of fun σ τ => if ∀ k, k ≠ i → σ k = τ k then M (σ i) (τ i) else 0

/-- `S_i · S_j = S^z_i S^z_j + (S^+_i S^-_j + S^-_i S^+_j) / 2`. -/
noncomputable def exchange (d : ℕ) (i j : Fin N) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  atSite i (sz d) * atSite j (sz d) +
    (2 : ℂ)⁻¹ • (atSite i (sp d) * atSite j (sm d) + atSite i (sm d) * atSite j (sp d))

/-- The ring Hamiltonian; `finRotate N i` is the next site, cyclically. -/
noncomputable def hamiltonian (N d : ℕ) : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  ∑ i : Fin N, exchange d i (finRotate N i)

/-- The square of the total spin, `(∑ i, S_i)²`. -/
noncomputable def totalSpinSq (N d : ℕ) : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  ∑ i : Fin N, ∑ j : Fin N, exchange d i j

/-- The real energy levels of the ring. -/
def levels (N d : ℕ) : Set ℝ :=
  {E | Module.End.HasEigenvalue (Matrix.toLin' (hamiltonian N d)) (E : ℂ)}

/-- For even `N ≥ 6` and every spin, the second lowest level is threefold degenerate and all of
its states have total spin one, `S (S + 1) = 2`. -/
theorem main :
    ∀ N d : ℕ, 6 ≤ N → Even N → 2 ≤ d →
      ∃ E₀ E₁ : ℝ, IsLeast (levels N d) E₀ ∧ IsLeast {E ∈ levels N d | E₀ < E} E₁ ∧
        Module.finrank ℂ
          (Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ)) = 3 ∧
        ∀ v ∈ Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ),
          (totalSpinSq N d).mulVec v = (2 : ℂ) • v := by
  sorry

end OMA.S_even_heisenberg_spin_rings_first_excited_triplet
