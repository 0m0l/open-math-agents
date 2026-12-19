import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Doubt when calculating the S-transform of Hida differential operator

Source: https://mathoverflow.net/questions/371319

We use coordinates in the real orthonormal Hermite basis of \(L^2(\mathbb R)\),
whose eigenvalues for \(1+x^2-d^2/dx^2\) are \(2k+2\). Schwartz functions
have rapidly decreasing coefficients and tempered distributions have
polynomially bounded coefficients. Complex coefficients allow the complexified
spaces, including the real functions and directions in the question.
See He, Yang, Yao and Wang, §2, https://doi.org/10.1017/S0027763000005183.

A Hida test function is represented by its complete sequence of symmetric
Itô–Segal kernels. The squared Hida seminorm of order \(p\) weights the
squared modulus of each coefficient of \(f_n\) by \(n!\prod_j(2a_j+2)^{2p}\). This is the Hermite
coordinate form of the defining Fock norms, including the degree-zero kernel.
See Obata, Proposition 2.2, https://doi.org/10.1017/S0027763000004293.

The pairings are bilinear. On each positive degree, pairing first in the
direction of \(y\) and then with the remaining copies of \(\xi\) gives the
pairing with the ordinary tensor and with its permutation average. The
absolutely convergent series of these pairings, weighted by the original
chaos degree, give the requested S-transform identity. The degree is written
as \(n+1\), so \(n=0\) in the series denotes the contribution from \(f_1\).
-/

namespace OMA.S_mo_371319

abbrev MultiIndex (n : ℕ) := Fin n → ℕ

/-- The eigenvalue of the shifted harmonic oscillator at the \(k\)-th Hermite function. -/
def hermiteWeight (k : ℕ) : ℝ := 2 * ((k : ℝ) + 1)

/-- The weight on coefficients of the \(n\)-fold tensor power. -/
def tensorWeight (p : ℕ) {n : ℕ} (a : MultiIndex n) : ℝ :=
  ∏ j, hermiteWeight (a j) ^ p

/-- The Hermite coefficients of a Schwartz function. -/
def SchwartzCoefficients :=
  { ξ : ℕ → ℂ // ∀ p : ℕ, ∃ C : ℝ, ∀ k, ‖ξ k‖ * hermiteWeight k ^ p ≤ C }

/-- The Hermite coefficients of a tempered distribution. -/
def TemperedCoefficients :=
  { y : ℕ → ℂ // ∃ p : ℕ, ∃ C : ℝ, ∀ k, ‖y k‖ ≤ C * hermiteWeight k ^ p }

/-- Symmetric kernels with finite Fock norm at every order. -/
structure HidaTest where
  kernel : (n : ℕ) → MultiIndex n → ℂ
  symmetric : ∀ (n : ℕ) (a : MultiIndex n) (σ : Equiv.Perm (Fin n)),
    kernel n (a ∘ σ) = kernel n a
  squareSummable : ∀ p : ℕ, Summable (fun a : Sigma MultiIndex =>
    (a.1.factorial : ℝ) * (tensorWeight p a.2 * ‖kernel a.1 a.2‖) ^ 2)

/-- Apply the direction to the first variable of the kernel. -/
noncomputable def applyDirection (φ : HidaTest) (y : TemperedCoefficients)
    (n : ℕ) (a : MultiIndex n) : ℂ :=
  ∑' k : ℕ, y.val k * φ.kernel (n + 1) (Fin.cons k a)

/-- A coefficient of the ordinary tensor with the direction in its first slot. -/
def tensorCoefficient (y ξ : ℕ → ℂ) {n : ℕ} (a : MultiIndex (n + 1)) : ℂ :=
  y (a 0) * ∏ j : Fin n, ξ (a j.succ)

/-- A coefficient of the symmetric tensor, formed by averaging over all slots. -/
noncomputable def symmetricTensorCoefficient
    (y ξ : ℕ → ℂ) {n : ℕ} (a : MultiIndex (n + 1)) : ℂ :=
  (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℂ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin (n + 1)), tensorCoefficient y ξ (a ∘ σ)

/-- Pair the kernel after applying the direction with the tensor power of the argument. -/
noncomputable def iteratedPairing (φ : HidaTest) (y : TemperedCoefficients)
    (ξ : SchwartzCoefficients) (n : ℕ) : ℂ :=
  ∑' a : MultiIndex n, applyDirection φ y n a * ∏ j : Fin n, ξ.val (a j)

/-- Pair the kernel with the ordinary tensor. -/
noncomputable def tensorPairing (φ : HidaTest) (y : TemperedCoefficients)
    (ξ : SchwartzCoefficients) (n : ℕ) : ℂ :=
  ∑' a : MultiIndex (n + 1), tensorCoefficient y.val ξ.val a * φ.kernel (n + 1) a

/-- Pair the kernel with the symmetric tensor. -/
noncomputable def symmetricPairing (φ : HidaTest) (y : TemperedCoefficients)
    (ξ : SchwartzCoefficients) (n : ℕ) : ℂ :=
  ∑' a : MultiIndex (n + 1), symmetricTensorCoefficient y.val ξ.val a * φ.kernel (n + 1) a

theorem main : ∀ (φ : HidaTest) (y : TemperedCoefficients) (ξ : SchwartzCoefficients),
    (∀ n, iteratedPairing φ y ξ n = tensorPairing φ y ξ n ∧
      tensorPairing φ y ξ n = symmetricPairing φ y ξ n) ∧
    Summable (fun n : ℕ => ‖(↑(n + 1) : ℂ) * iteratedPairing φ y ξ n‖) ∧
    (∑' n : ℕ, (↑(n + 1) : ℂ) * iteratedPairing φ y ξ n) =
      ∑' n : ℕ, (↑(n + 1) : ℂ) * symmetricPairing φ y ξ n := by sorry

end OMA.S_mo_371319
