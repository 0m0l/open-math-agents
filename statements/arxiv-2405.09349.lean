import Mathlib

/-!
# The three-dimensional Dirac smoothing block

Makoto Ikoma and Soichiro Suzuki, *Optimal constants of smoothing estimates
for the 3D Dirac equation*, equations (4.113)–(4.120) in the proof of Theorem 4.4.
https://arxiv.org/abs/2405.09349

The sum of the two spectral-projection contributions to the smoothing block
reduces to a scalar matrix plus a linear combination of two Pauli products.
The two scalar entries of the original diagonal block are denoted by a and b.
-/

namespace OMA.S_arxiv_2405_09349

open scoped Kronecker

abbrev Block := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

def sigma1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def sigma3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def weights (a b : ℝ) : Block := !![(a : ℂ), 0; 0, (b : ℂ)] ⊗ₖ 1
def symbol (m r : ℝ) : Block :=
  (m : ℂ) • (sigma3 ⊗ₖ sigma3) + (r : ℂ) • (sigma1 ⊗ₖ 1)

noncomputable def energy (m r : ℝ) : ℂ := Real.sqrt (r ^ 2 + m ^ 2)

theorem main : ∀ (m r a b : ℝ) (hm : 0 ≤ m) (hr : 0 < r),
    let e := energy m r
    let A := e⁻¹ • symbol m r
    (1 / 2 : ℂ) • ((1 + A) * weights a b * (1 + A)) +
      (1 / 2 : ℂ) • ((1 - A) * weights a b * (1 - A)) =
    ((a : ℂ) + b) • (1 : Block) +
      ((m : ℂ) / e ^ 2 * ((a : ℂ) - b)) •
        ((m : ℂ) • (sigma3 ⊗ₖ 1) + (r : ℂ) • (sigma1 ⊗ₖ sigma3)) := by
  sorry

end OMA.S_arxiv_2405_09349
