import Mathlib

/-!
# Non-Abelian Zeta Function, Fokker-Planck Equation and Projectively Flat Connection

Lin Weng, arXiv 1903.03604, Section 5.1 (Fokker-Planck Equations), the elementary
Lemma stated just before the averaged Fokker-Planck theorem (Lemma 6 in the shared
theorem counter), first identity.
https://arxiv.org/abs/1903.03604
Credit: @pankajarm

What is stated: for every n and every twice continuously differentiable real function
Phi of Y = (Y_1, ..., Y_n), at every point Y,
  sum over a, b of d/dY_a ( Y_a d/dY_b ( Y_b Phi ) )
    = n^2 Phi + (2n+1) sum_a Y_a dPhi/dY_a + sum_{a,b} Y_a Y_b d^2 Phi/dY_a dY_b.
The paper states this for its specific smooth function (the Fourier transform of the
averaged theta-type kernel); the identity is purely differential-calculus and holds for
any C^2 function, which is what is stated here.
Reading choices: the partial derivative d/dY_a g at Y is the Frechet derivative of g at
Y applied to the a-th standard basis vector (Pi.single a 1); the mixed second derivative
is d/dY_a applied to d/dY_b Phi. Indices run over Fin n.
Asks left out: the other identities of the same lemma (the second is the n-fold of a
one-variable product rule; the remaining ones involve the matrix h and are not stated).
How it is settled: proved by the product rule for Frechet derivatives, in the proof file.
-/

namespace OMA.S_arxiv_1903_03604

/-- Partial derivative in the direction of the a-th coordinate. -/
noncomputable def pd {n : ℕ} (a : Fin n) (g : (Fin n → ℝ) → ℝ) (Y : Fin n → ℝ) : ℝ :=
  fderiv ℝ g Y (Pi.single a 1)

theorem main : ∀ (n : ℕ) (Φ : (Fin n → ℝ) → ℝ), ContDiff ℝ 2 Φ → ∀ Y : Fin n → ℝ,
    (∑ a : Fin n, ∑ b : Fin n,
      pd a (fun y => y a * pd b (fun z => z b * Φ z) y) Y) =
    (n : ℝ) ^ 2 * Φ Y + (2 * n + 1) * ∑ a : Fin n, Y a * pd a Φ Y +
      ∑ a : Fin n, ∑ b : Fin n, Y a * Y b * pd a (pd b Φ) Y := by
  sorry

end OMA.S_arxiv_1903_03604
