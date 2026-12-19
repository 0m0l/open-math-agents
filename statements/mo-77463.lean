import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.Matrix.Basic

/-!
# Time-domain forms of the Kronecker and columnwise Kronecker products

Source: https://mathoverflow.net/questions/77463
Credit: @kent234535

Both displayed questions are treated. The input matrices have component rows and
frequency columns. The full Kronecker product has two separate frequency axes;
its diagonal is the columnwise Kronecker (Khatri–Rao) product. For equal-length
DFTs the convolution is circular. Zero padding gives the usual linear convention.
-/

namespace OMA.S_mo_77463

open scoped BigOperators

noncomputable def spectrum {n : ℕ} [NeZero n] {ι : Type*} (a : Matrix ι (ZMod n) ℂ) :
    Matrix ι (ZMod n) ℂ :=
  fun i => ZMod.dft (a i)

def timeOuter {n : ℕ} {ι κ : Type*} (a : Matrix ι (ZMod n) ℂ)
    (b : Matrix κ (ZMod n) ℂ) : Matrix (ι × κ) (ZMod n × ZMod n) ℂ :=
  fun ij st => a ij.1 st.1 * b ij.2 st.2

noncomputable def spectrum2 {n : ℕ} [NeZero n] {ι : Type*}
    (c : Matrix ι (ZMod n × ZMod n) ℂ) : Matrix ι (ZMod n × ZMod n) ℂ :=
  fun i uv => ZMod.dft (fun s => ZMod.dft (fun t => c i (s, t)) uv.2) uv.1

noncomputable def frequencyKronecker {n : ℕ} [NeZero n] {ι κ : Type*}
    (a : Matrix ι (ZMod n) ℂ) (b : Matrix κ (ZMod n) ℂ) :
    Matrix (ι × κ) (ZMod n × ZMod n) ℂ :=
  fun ij uv => spectrum a ij.1 uv.1 * spectrum b ij.2 uv.2

noncomputable def frequencyColumnwise {n : ℕ} [NeZero n] {ι κ : Type*}
    (a : Matrix ι (ZMod n) ℂ) (b : Matrix κ (ZMod n) ℂ) :
    Matrix (ι × κ) (ZMod n) ℂ :=
  fun ij u => spectrum a ij.1 u * spectrum b ij.2 u

noncomputable def timeConvolution {n : ℕ} [NeZero n] {ι κ : Type*}
    (a : Matrix ι (ZMod n) ℂ) (b : Matrix κ (ZMod n) ℂ) :
    Matrix (ι × κ) (ZMod n) ℂ :=
  fun ij t => ∑ s : ZMod n, a ij.1 s * b ij.2 (t - s)

theorem main : ∀ (n r s : ℕ) [NeZero n] (a : Matrix (Fin r) (ZMod n) ℂ)
    (b : Matrix (Fin s) (ZMod n) ℂ),
    spectrum2 (timeOuter a b) = frequencyKronecker a b ∧
    spectrum (timeConvolution a b) = frequencyColumnwise a b := by
  sorry

end OMA.S_mo_77463
