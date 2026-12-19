import Mathlib

/-!
# The coefficientwise insertion-free limit

Yalong Cao and Yukinobu Toda, *Tautological stable pair invariants of Calabi-Yau
4-folds*, the final displayed limit in the proof of Corollary 3.12.
https://arxiv.org/abs/2009.03553

After substituting q = Q/m, the binomial expansion has powers Q^((k+1)d).
Its coefficients converge to those of exp(Q/λ₃) for k = 0 and to those
of the constant series one for k > 0. All other degrees vanish identically.
-/

namespace OMA.S_arxiv_2009_03553

open Filter Topology

theorem main : ∀ (k d : ℕ) (ell : ℂ), ell ≠ 0 →
    Tendsto (fun m : ℝ =>
      (-1 : ℂ) ^ d * Ring.choose (-((k + 1 : ℕ) : ℂ) * (m : ℂ) / ell) d /
        (m : ℂ) ^ ((k + 1) * d)) atTop
      (𝓝 (if k = 0 then (ell⁻¹) ^ d / (d.factorial : ℂ) else if d = 0 then 1 else 0)) := by
  sorry

end OMA.S_arxiv_2009_03553
