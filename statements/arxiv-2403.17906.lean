import Mathlib

/-!
# Normalizing the two-sheeted spectral curve

Anton Alekseev, Andrew Neitzke, Xiaomeng Xu, and Yan Zhou, *WKB asymptotics
of Stokes matrices, spectral curves and rhombus inequalities*, Lemma 3.10,
https://arxiv.org/abs/2403.17906.

In reciprocal coordinates w = 1/z the punctured spectral curve is the
determinantal zero locus with w nonzero. Translation of the spectral
coordinate followed by rescaling gives the affine isomorphism to (3.3.5)
for k = 2. The formulas apply to every complex two-by-two residue matrix.
-/

namespace OMA.S_arxiv_2403_17906

noncomputable def spectral (A : Matrix (Fin 2) (Fin 2) ℂ) (u v w μ : ℂ) : ℂ :=
  (Matrix.diagonal ![Complex.I * u, Complex.I * v] -
     (w / (2 * (Real.pi : ℂ) * Complex.I)) • A -
     μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det

def curve (A : Matrix (Fin 2) (Fin 2) ℂ) (u v : ℂ) : Set (ℂ × ℂ) :=
  {p | p.1 ≠ 0 ∧ spectral A u v p.1 p.2 = 0}

theorem main :
    ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (u v : ℂ), u ≠ v →
      ∃ φ : (ℂ × ℂ) ≃ᵃ[ℂ] (ℂ × ℂ),
        (∀ p, φ p = (p.1 / (v - u), (p.2 - Complex.I * u) / (v - u))) ∧
        Set.BijOn φ (curve A u v) (curve A 0 1) := by
  sorry

end OMA.S_arxiv_2403_17906
