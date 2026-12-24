import Mathlib

/-!
# Coordinate bounds for the Moore–Penrose solution of a scaled system

Source: https://mathoverflow.net/questions/510784
Credit: @willtucker42 using Codex

The question asks how far x = (BD)⁺b can be from y = D⁻¹ B⁺b, in Euclidean norm and
in individual coordinates, and whether a uniform bound on the entries of y also bounds x.
Here the uniform comparison is stated sharply: for each column count n, find the least
factor K for the entries of x that works for every system. We also give the exact squared
Euclidean length of the difference, a uniform bound for that length, and a uniform bound
for each coordinate error.

The real matrices G and H are the Moore–Penrose inverses of BD and B. The full-row-rank
condition is expressed by B H = I. In finite dimensions this is equivalent to the existence
of a positive lower bound on the eigenvalues of B Bᵀ. The entries of D⁻¹ Bᵀ have a finite
uniform bound since the diagonal of D is positive. M is any resulting uniform bound for y.

A comment on the source already identifies qualitative coordinate growth. The upper estimate
for x also follows from the projection inequality of S. S. Dragomir
(https://doi.org/10.1017/S0004972715001525). The least-factor assertion requires sharpness
within the scaled systems of the question, and the two error estimates use the positive scaling.
-/

namespace OMA.S_mo_510784

/-- The four Moore–Penrose equations over the reals. -/
def IsPenrose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  A * G * A = A ∧ G * A * G = G ∧
    (A * G).transpose = A * G ∧ (G * A).transpose = G * A

/-- Uniform coordinate amplification of the minimum-norm solution, together with
Euclidean and coordinate estimates for the difference from the comparison solution. -/
def Estimates (n : ℕ) (K : ℝ) : Prop :=
  ∀ (m : ℕ), 0 < m → m < n →
    ∀ (B : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ), (∀ j, 0 < d j) →
    ∀ (G H : Matrix (Fin n) (Fin m) ℝ),
      IsPenrose (B * Matrix.diagonal d) G → IsPenrose B H → B * H = 1 →
    ∀ (b : Fin m → ℝ) (M : ℝ), 0 ≤ M →
      let x := G.mulVec b
      let y := fun j => H.mulVec b j / d j
      (∀ j, |y j| ≤ M) →
      ((∑ j, (x j - y j) ^ 2) = (∑ j, (y j) ^ 2) - ∑ j, (x j) ^ 2) ∧
      (∑ j, (x j - y j) ^ 2) ≤ ((n - 1 : ℕ) : ℝ) * M ^ 2 ∧
      ∀ i, |x i| ≤ K * M ∧ |x i - y i| ≤ (1 + Real.sqrt ((n - 1 : ℕ) : ℝ)) / 2 * M

theorem main : ∀ n : ℕ, 2 ≤ n →
    IsLeast {K : ℝ | Estimates n K} ((1 + Real.sqrt (n : ℝ)) / 2) := by
  sorry

end OMA.S_mo_510784
