import Mathlib

/-!
# Polylogarithm identities for the local standard flop

Alex Dänzer and Yannik Schuler, *Gromov–Witten theory of the local model
of the standard flop*, both identities in equation (3.13).
https://arxiv.org/abs/2611.01260

The Li₀ identity is expressed as an equality of rational expressions
on the domain of the displayed denominators, using equation (2.4).
The logarithmic derivative identity uses the formal power series
definition of the nonpositive-index polylogarithms.
-/

namespace OMA.S_arxiv_2611_01260

noncomputable def signedPolylog (n k : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun d => if d = 0 then 0 else (d : ℂ) ^ k * ((-1 : ℂ) ^ n) ^ d

theorem main :
  ∀ (n : ℕ) (hn : 0 < n),
    (∀ q ε δ L : ℂ,
      (1 + (-1) ^ (n - 1) * q) * L ^ n + (-1) ^ (n - 1) * (ε ^ n - q * δ ^ n) = 0 →
      1 - (-1) ^ n * q ≠ 0 → ε ^ n - (-1) ^ n * δ ^ n ≠ 0 →
      ((-1) ^ n * q) / (1 - (-1) ^ n * q) =
        ((-1) ^ n * L ^ n - ε ^ n) / (ε ^ n - (-1) ^ n * δ ^ n)) ∧
    (∀ k : ℕ, PowerSeries.X * PowerSeries.derivative ℂ (signedPolylog n k) =
      signedPolylog n (k + 1)) := by
  sorry

end OMA.S_arxiv_2611_01260
