import Mathlib

/-!
# Affine Kac-Moody algebra from quantum group exchange algebra (the derivative in step 3)

Source: https://mathoverflow.net/questions/373579 (Mtheorist, 8 October 2020)
Credit: @sobrien032

The question asks: “Have I made a mistake, or is there an error in the paper?”
The specific assertion in step 3 is “$\frac{d}{dx}R(x-y)^{-1}=-2\textrm{ln}(q)P\delta(x-y)$”.

Scope: narrower than the question (kind 2). main states the exact distributional derivative asserted in step 3 at fixed nonzero complex q, for every invertible twist. The refutation shows that the displayed right-hand side is the first-order term in log(q) near q = 1. The point-split operator products and equation (45) are outside this scope.

`main` states the derivative identity as asserted, through its pairing with test functions.

* A finite basis indexed by `ι` gives the tensor-product basis indexed by `ι × ι`. The
  permutation matrix `swap` exchanges the two tensor factors of the same complex vector
  space. `F` is the unit representing `F₁₂` and `twist F = P F₁₂ P` is `F₂₁`.
* Use the principal complex logarithm. The eigenvalues of `P` on its symmetric and
  antisymmetric subspaces are respectively `1` and `-1`. Thus `q^P` acts there as
  `q` and `q⁻¹`, giving `((q + q⁻¹)/2) I + ((q - q⁻¹)/2) P`.
  In `inverseR` this power is evaluated at `q` for negative arguments and at `q⁻¹`
  for positive arguments. At zero the power is the identity, as prescribed by
  `sign(0) = 0`. The hypothesis `q ≠ 0` makes the inverse power and logarithm defined.
* Read the displayed equality as an ordinary distribution on the real spatial coordinate
  `x` with `y` fixed, and with no expansion in `log(q)` in the asserted identity.
  The calculation is local around the diagonal when using a spatial circle. An equality
  of these matrix-valued distributions is entrywise. Real `C^∞` compactly supported
  tests suffice by complex linearity. The derivative pairs by the negative Lebesgue
  integral against the derivative of the test, and the delta pairs by evaluation at `y`.
* This isolates one step of the asker's derivation from the operator-valued distribution
  products and the prescription for their coincident-point limit in the WZW model.
-/

namespace OMA.S_mo_373579

open MeasureTheory
open scoped ContDiff

abbrev TensorMatrix (ι : Type*) := Matrix (ι × ι) (ι × ι) ℂ

def swap (ι : Type*) [DecidableEq ι] : TensorMatrix ι :=
  Equiv.Perm.permMatrix ℂ (Equiv.prodComm ι ι)

noncomputable def twist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (TensorMatrix ι)ˣ) : TensorMatrix ι :=
  swap ι * (F : TensorMatrix ι) * swap ι

noncomputable def swapPower {ι : Type*} [DecidableEq ι]
    (q : ℂ) : TensorMatrix ι :=
  ((q + q⁻¹) / 2) • (1 : TensorMatrix ι) + ((q - q⁻¹) / 2) • swap ι

open Classical in
noncomputable def inverseR {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℂ) (F : (TensorMatrix ι)ˣ) (t : ℝ) : TensorMatrix ι :=
  twist F * (if t < 0 then swapPower q else if 0 < t then swapPower q⁻¹ else 1) *
    (↑(F⁻¹) : TensorMatrix ι)

noncomputable def derivativePairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℂ) (F : (TensorMatrix ι)ˣ) (y : ℝ) (i j : ι × ι) (φ : ℝ → ℝ) : ℂ :=
  -∫ x : ℝ, deriv φ x • inverseR q F (x - y) i j

theorem main :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ℂ), q ≠ 0 →
      ∀ (F : (TensorMatrix ι)ˣ) (y : ℝ) (i j : ι × ι) (φ : ℝ → ℝ),
        ContDiff ℝ ∞ φ → HasCompactSupport φ →
        derivativePairing q F y i j φ = φ y • ((-2 * Complex.log q) * swap ι i j) := by
  sorry

end OMA.S_mo_373579
