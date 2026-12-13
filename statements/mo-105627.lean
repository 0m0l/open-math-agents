import Mathlib

/-!
# The asker's peripheral-spectrum decomposition fails
Source: https://mathoverflow.net/questions/105627
The asker tries to prove: for a in a Banach algebra with peripheral spectrum
psp(a) = {l_1,...,l_k} (spectrum points of maximal modulus, spectral radius positive) and
p_i the Riesz (spectral) idempotent of a for the spectral set {l_i}, p = p_1 + ... + p_k,
one has a = a(1-p) + sum l_i p_i. They reduce this to a p_i = l_i p_i and get stuck.
The claim is false: in the Banach algebra of 2 x 2 complex matrices (a finite dimensional
algebra, hence Banach under any algebra norm) take the Jordan block a = [[1,1],[0,1]].
Its peripheral spectrum is {1}, and its Riesz idempotent for {1} is p = 1, yet
a(1-p) + 1 * p = 1 is not a.

The Riesz idempotent is characterised algebraically: p is an idempotent commuting with a such
that z lies in the set S exactly when (z - a) is not invertible on the p-corner, and z lies in
the rest of the spectrum exactly when (z - a) is not invertible on the (1-p)-corner.
-/

namespace OMA.S_mo_105627

/-- `p` is the Riesz idempotent of `a` for the spectral set `S`. -/
def IsRiesz {A : Type*} [Ring A] [Algebra ℂ A] (a p : A) (S : Set ℂ) : Prop :=
  p * p = p ∧ a * p = p * a ∧
    (∀ z : ℂ, z ∈ S ↔ ¬ IsUnit ((algebraMap ℂ A z - a) * p + (1 - p))) ∧
    (∀ z : ℂ, (z ∈ spectrum ℂ a ∧ z ∉ S) ↔ ¬ IsUnit ((algebraMap ℂ A z - a) * (1 - p) + p))

/-- The peripheral spectrum: spectrum points of modulus the spectral radius. -/
def psp {A : Type*} [Ring A] [Algebra ℂ A] (a : A) : Set ℂ :=
  {z | z ∈ spectrum ℂ a ∧ (‖z‖₊ : ENNReal) = spectralRadius ℂ a}

theorem main : ∃ (a p : Matrix (Fin 2) (Fin 2) ℂ) (l : ℂ),
    0 < spectralRadius ℂ a ∧ psp a = {l} ∧ IsRiesz a p {l} ∧
      a ≠ a * (1 - p) + l • p := by
  sorry

end OMA.S_mo_105627
