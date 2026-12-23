import Mathlib

/-!
# Discrete Fourier Transform for vector outer-product convolution

Source: https://mathoverflow.net/questions/338621

Given sequences of vectors `U, V : ZMod N → (Fin d → ℂ)`, their cyclic outer-product
(vector) convolution is the sequence of `d × d` matrices
`(U * V)(t)_{a, b} = ∑_{j ∈ ZMod N} U(j)_a * V(t - j)_b`.

The MathOverflow question asks whether there is a Fourier transform converting this vector
convolution into a pointwise product from which an inverse Fourier transform recovers the
convolution (and hence admits an FFT).

The answer is **yes**: applying the standard 1D Discrete Fourier Transform componentwise to `U`
and `V` gives `dftMat (vecConv U V) k = outerProd (dftVec U k) (dftVec V k)`, and entrywise
inverse DFT recovers `vecConv U V` exactly.
-/

namespace OMA.S_mo_338621

open scoped BigOperators

/-- Primitive `N`-th root of unity character `e^{2πi (j * k) / N}` on `ZMod N`. -/
noncomputable def fourierChar (N : ℕ) (j k : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (N : ℂ))

/-- Cyclic vector outer-product convolution `(U * V)(t)_{a, b} = ∑_j U(j)_a V(t - j)_b`. -/
def vecConv {N d : ℕ} [NeZero N]
    (U V : ZMod N → Fin d → ℂ) (t : ZMod N) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => ∑ j : ZMod N, U j a * V (t - j) b

/-- Componentwise DFT of a vector-valued sequence on `ZMod N`. -/
noncomputable def dftVec {N d : ℕ} [NeZero N]
    (U : ZMod N → Fin d → ℂ) (k : ZMod N) : Fin d → ℂ :=
  fun a => ∑ j : ZMod N, U j a * fourierChar N j (-k)

/-- Entrywise DFT of a matrix-valued sequence on `ZMod N`. -/
noncomputable def dftMat {N d : ℕ} [NeZero N]
    (M : ZMod N → Matrix (Fin d) (Fin d) ℂ) (k : ZMod N) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => ∑ t : ZMod N, M t a b * fourierChar N t (-k)

/-- Entrywise inverse DFT of a matrix-valued sequence on `ZMod N`. -/
noncomputable def idftMat {N d : ℕ} [NeZero N]
    (F : ZMod N → Matrix (Fin d) (Fin d) ℂ) (t : ZMod N) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => ((N : ℂ)⁻¹) * ∑ k : ZMod N, F k a b * fourierChar N t k

theorem main :
    ∀ (N d : ℕ) [NeZero N] (U V : ZMod N → Fin d → ℂ),
      (∀ k : ZMod N,
        dftMat (vecConv U V) k = Matrix.of (fun a b => dftVec U k a * dftVec V k b)) ∧
      (∀ t : ZMod N,
        idftMat (fun k => Matrix.of (fun a b => dftVec U k a * dftVec V k b)) t =
          vecConv U V t) := by
  sorry

end OMA.S_mo_338621
