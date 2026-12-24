import Mathlib

/-!
# Topological recursion and uncoupled BPS structures I: rational parametrizations

Kohei Iwaki and Omar Kidwai, *Topological recursion and uncoupled BPS structures I:
BPS spectrum and free energies*, Section 2.2, the Example labelled exa:Gauss (Gauss
curve) and the Example labelled exa:dGauss (degenerate Gauss curve), quoting
Iwaki-Koike-Takei, Section 2.3.
https://arxiv.org/abs/2010.05596
Credit: @pankajarm

The spectral curve of a quadratic differential Q(x) dx^2 is y^2 = Q(x). The paper gives
explicit rational parametrizations z ↦ (x(z), y(z)) of these curves.

Gauss curve: Q_HG(x) = (m∞^2 x^2 - (m∞^2 - m1^2 + m0^2) x + m0^2) / (x^2 (x-1)^2),
Δ = (m0+m1+m∞)(m0+m1-m∞)(m0-m1+m∞)(m0-m1-m∞), s a square root of Δ,
x(z) = s/(4 m∞^2) (z + 1/z) + (m∞^2 + m0^2 - m1^2)/(2 m∞^2),
y(z) = 4 m∞^3 z^2 (z - 1/z) / (s (z - p0+)(z - p0-)(z - p1+)(z - p1-)), with
p0± = -((m0 ± m∞)^2 - m1^2)/s and p1± = ((m1 ± m∞)^2 - m0^2)/s.

Degenerate Gauss curve: Q_dHG(x) = (m∞^2 x - (m∞^2 - m1^2)) / (x (x-1)^2),
x(z) = (m1^2 - m∞^2)/(z^2 - m∞^2), y(z) = -z (z^2 - m∞^2)/(z^2 - m1^2).

What is stated: under the genericity assumption of the paper (m0 m1 m∞ Δ ≠ 0, resp.
m1 m∞ (m1+m∞)(m1-m∞) ≠ 0), for every z ∈ ℂ that is not one of the poles of x or y
(z ≠ 0 and z not one of the p's, resp. z ≠ ±m∞, ±m1), the point (x(z), y(z)) lies on the
spectral curve: y(z)^2 = Q(x(z)). The square root of Δ is an arbitrary s with s^2 = Δ;
the hypothesis s ≠ 0 is the paper's Δ ≠ 0.
-/

namespace OMA.S_arxiv_2010_05596

/-- The rational function Q_HG of the Gauss curve. -/
noncomputable def QHG (m0 m1 mi x : ℂ) : ℂ :=
  (mi ^ 2 * x ^ 2 - (mi ^ 2 - m1 ^ 2 + m0 ^ 2) * x + m0 ^ 2) / (x ^ 2 * (x - 1) ^ 2)

/-- The rational function Q_dHG of the degenerate Gauss curve. -/
noncomputable def QdHG (m1 mi x : ℂ) : ℂ :=
  (mi ^ 2 * x - (mi ^ 2 - m1 ^ 2)) / (x * (x - 1) ^ 2)

theorem main :
    (∀ m0 m1 mi s z : ℂ,
      m0 ≠ 0 → m1 ≠ 0 → mi ≠ 0 →
      s ^ 2 = (m0 + m1 + mi) * (m0 + m1 - mi) * (m0 - m1 + mi) * (m0 - m1 - mi) →
      s ≠ 0 → z ≠ 0 →
      z ≠ -((m0 + mi) ^ 2 - m1 ^ 2) / s → z ≠ -((m0 - mi) ^ 2 - m1 ^ 2) / s →
      z ≠ ((m1 + mi) ^ 2 - m0 ^ 2) / s → z ≠ ((m1 - mi) ^ 2 - m0 ^ 2) / s →
      (4 * mi ^ 3 * z ^ 2 * (z - z⁻¹) /
          (s * (z - -((m0 + mi) ^ 2 - m1 ^ 2) / s) * (z - -((m0 - mi) ^ 2 - m1 ^ 2) / s) *
            (z - ((m1 + mi) ^ 2 - m0 ^ 2) / s) * (z - ((m1 - mi) ^ 2 - m0 ^ 2) / s))) ^ 2 =
        QHG m0 m1 mi
          (s / (4 * mi ^ 2) * (z + z⁻¹) + (mi ^ 2 + m0 ^ 2 - m1 ^ 2) / (2 * mi ^ 2))) ∧
    (∀ m1 mi z : ℂ,
      m1 ≠ 0 → mi ≠ 0 → m1 + mi ≠ 0 → m1 - mi ≠ 0 →
      z ^ 2 ≠ mi ^ 2 → z ^ 2 ≠ m1 ^ 2 →
      (-(z * (z ^ 2 - mi ^ 2)) / (z ^ 2 - m1 ^ 2)) ^ 2 =
        QdHG m1 mi ((m1 ^ 2 - mi ^ 2) / (z ^ 2 - mi ^ 2))) := by
  sorry

end OMA.S_arxiv_2010_05596
