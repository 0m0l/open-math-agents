import Mathlib

/-!
# Multiplication of Jacobi Fourier expansions by a series in q

Georg Oberdieck, *Holomorphic anomaly equations for the Hilbert scheme
of points of a K3 surface*, the coefficient-invariance assertion
in the proof of Lemma 2.13 following equation (13).
https://arxiv.org/abs/2202.03361

The coefficient relation (11) is preserved on multiplying by any
formal power series in q. The integer-indexed coefficient functions
vanish at negative q-degrees, so the defining convolution is finite
at every pair of exponents.
-/

namespace OMA.S_arxiv_2202_03361

def ellipticInvariant (m : ℕ) (c : ℤ → ℤ → ℂ) : Prop :=
  ∀ d k l : ℤ, c (d - l * k + (m : ℤ) * l ^ 2) (k - 2 * l * m) = c d k

noncomputable def mulQSeries (c : ℤ → ℤ → ℂ) (r : PowerSeries ℂ)
    (d k : ℤ) : ℂ :=
  ∑' j : ℕ, PowerSeries.coeff j r * c (d - j) k

theorem main :
  ∀ (m : ℕ) (c : ℤ → ℤ → ℂ) (r : PowerSeries ℂ)
    (hneg : ∀ d k, d < 0 → c d k = 0)
    (hinv : ellipticInvariant m c),
    ellipticInvariant m (mulQSeries c r) := by
  sorry

end OMA.S_arxiv_2202_03361
