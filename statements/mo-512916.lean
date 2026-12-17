import Mathlib.Analysis.Matrix.PosDef

/-!
# Antidegradability of the composition of two PPT channels

Source: https://mathoverflow.net/questions/512916 (Mario).
Credit: @manolosake

We use the equivalent output symmetric-extension formulation given in the
question. For channels on complex n-by-n matrices the unnormalized Choi
matrix has entries C[(i,b),(j,c)] = Φ(|i⟩⟨j|)[b,c]. Thus positivity of C
is complete positivity, and its output partial trace is the input identity.
The extension is invariant under exchanging the two outputs. It may have
weight in either eigenspace of that exchange.
-/

namespace OMA.S_mo_512916

open scoped ComplexOrder

abbrev Choi (n : ℕ) := Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ

/-- Transpose on the output tensor factor in the standard basis. -/
def outputTranspose {n : ℕ} (C : Choi n) : Choi n :=
  fun u v => C (u.1, v.2) (v.1, u.2)

/-- An unnormalized Choi matrix of a trace-preserving PPT channel. -/
def IsPPTChannel {n : ℕ} (C : Choi n) : Prop :=
  C.PosSemidef ∧ (outputTranspose C).PosSemidef ∧
    ∀ i j : Fin n, (∑ b : Fin n, C (i, b) (j, b)) = if i = j then 1 else 0

/-- Choi matrix for applying the channel with Choi matrix P, then Q. -/
noncomputable def composeChoi {n : ℕ} (Q P : Choi n) : Choi n :=
  fun u v => ∑ k : Fin n, ∑ l : Fin n, P (u.1, k) (v.1, l) * Q (k, u.2) (l, v.2)

/-- A positive extension with exchange-invariant outputs and the specified marginal. -/
def OutputTwoExtendible {n : ℕ} (C : Choi n) : Prop :=
  ∃ E : Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) ℂ,
    E.PosSemidef ∧
    (∀ i b r j c s : Fin n, E (i, b, r) (j, c, s) = E (i, r, b) (j, s, c)) ∧
    ∀ i b j c : Fin n, (∑ r : Fin n, E (i, b, r) (j, c, r)) = C (i, b) (j, c)

/-- Is the composition of every pair of PPT channels antidegradable in every dimension? -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ P Q : Choi n,
    IsPPTChannel P → IsPPTChannel Q → OutputTwoExtendible (composeChoi Q P) := by
  sorry

end OMA.S_mo_512916
