import Mathlib

/-!
# The lines a_j X + b_j Y + Z of the curve in MathOverflow 212557 are in general position

Source: https://mathoverflow.net/questions/212557, the answer (score 2) that begins "Let me give it
a try from a different point of view". For the curve Π_j (a_j X + b_j Y + Z) = Z^n of the
question, in the asker's case of interest (stated in a comment on the question) n = (p-1)/2,
a_j = ζ^{2j} + ζ^{-2j} - 2 and b_j = ζ^j + ζ^{-j} - 2 with ζ = e^{2πi/p}, the answer states:
"The linear forms a_jX + b_jY + Z are linearly independent when taken by three", because after
column operations the 3 × 3 matrix is the Vandermonde matrix of the real parts of ζ^i, ζ^j, ζ^k.
That claim is stated here.

Conventions: ζ^t + ζ^{-t} = 2 cos(2πt/p) is real, so a_t = 2 cos(4πt/p) - 2 and
b_t = 2 cos(2πt/p) - 2 are real numbers; three linear forms are linearly independent iff the
3 × 3 matrix of their coefficients (a_t, b_t, 1) has nonzero determinant. The claim is stated
for every odd p ≥ 3 (the asker's p is an odd prime) and pairwise distinct i, j, k in
{1, ..., (p-1)/2}.

Credit: @yhay81

Not stated: the genus of the curve, the rest of the answer, and the question itself.
-/

namespace OMA.S_mo_212557

/-- a_t = ζ^{2t} + ζ^{-2t} - 2. -/
noncomputable def a (p t : ℕ) : ℝ := 2 * Real.cos (4 * Real.pi * t / p) - 2

/-- b_t = ζ^t + ζ^{-t} - 2. -/
noncomputable def b (p t : ℕ) : ℝ := 2 * Real.cos (2 * Real.pi * t / p) - 2

theorem main : ∀ p : ℕ, Odd p → 3 ≤ p → ∀ i j k : ℕ,
    i ∈ Finset.Icc 1 ((p - 1) / 2) → j ∈ Finset.Icc 1 ((p - 1) / 2) →
    k ∈ Finset.Icc 1 ((p - 1) / 2) → i ≠ j → j ≠ k → i ≠ k →
    (!![a p i, b p i, 1; a p j, b p j, 1; a p k, b p k, 1] : Matrix (Fin 3) (Fin 3) ℝ).det ≠ 0 := by
  sorry

end OMA.S_mo_212557
