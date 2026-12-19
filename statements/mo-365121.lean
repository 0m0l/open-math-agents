import Mathlib

/-!
# Products for the even and odd generalized Frobenius partition series

Original question: https://mathoverflow.net/questions/365121
Owner: RGerhardt-Pressmind.

Balázs, Fretwell and Jay, Theorem 1.1, DOI 10.1007/s40687-022-00342-2,
identify the two series S_even and S_odd with the even and odd parts of a
three-variable product divided respectively by two theta series. This is a
published characterization of the source objects, not a hypothesis of main.

Here those *denominating theta series* are represented by the classical Jacobi
triple product. The unsimplified numerator is the original plus/minus pair of
products F(t,z)+F(t,-z) or F(t,z)-F(t,-z). We use z=x, t=x+1/x.
Every complex t admits such a nonzero x. We exclude t=0 since its odd theta
multiplier vanishes, as it does in the question. This includes the published
parameter range t>=1; the Laurent polynomial identities also hold formally.

Sections retain all nonconstant factors through q-degree 2N. The degree-d
coefficient uses N=d, so every omitted factor is 1 modulo q^(d+1). The
finite-section normalization is valid because the denominators are units.
The right sides have no z dependence and give explicit products for both
normalizers at general t.
-/

namespace OMA.S_mo_365121
open Finset PowerSeries
abbrev PS := PowerSeries ℂ

noncomputable def factor (t a : PS) := 1 + t*a + a^2
noncomputable def oddPower (j : ℕ) : PS := X^(2*j+1)
noncomputable def evenPower (j : ℕ) : PS := X^(2*j+2)

/-- The three-variable product of the original question at z and 1/z,
including the constant-q factor from the inverse-z side. -/
noncomputable def raw (N : ℕ) (t z w : PS) :=
  factor t w * ∏ j ∈ range N,
    (factor t (z*oddPower j) * factor t (w*oddPower j)) *
    (factor t (z*evenPower j) * factor t (w*evenPower j))

/-- JTP for ∑_r q^(r(r+1)) z^(2r). -/
noncomputable def thetaEven (N : ℕ) (z w : PS) :=
  (1+w^2) * ∏ j ∈ range N,
    (1-evenPower j) * ((1+z^2*evenPower j)*(1+w^2*evenPower j))

/-- JTP for ∑_r q^((r+1)^2) z^(2r+1). -/
noncomputable def thetaOdd (N : ℕ) (z w : PS) :=
  w * ∏ j ∈ range N,
    (1-evenPower j) * ((1+z^2*oddPower j)*(1+w^2*oddPower j))

noncomputable def sourceEven (x : ℂ) : PS := PowerSeries.mk fun d =>
  let z : PS := C x
  let w : PS := C x⁻¹
  let t := z+w
  coeff d ((raw d t z w + raw d t (-z) (-w)) * (2*thetaEven d z w)⁻¹)

noncomputable def sourceOdd (x : ℂ) : PS := PowerSeries.mk fun d =>
  let z : PS := C x
  let w : PS := C x⁻¹
  let t := z+w
  coeff d ((raw d t z w - raw d t (-z) (-w)) * (2*t*thetaOdd d z w)⁻¹)

noncomputable def quadratic (t v : PS) : PS := 1+(t^2-2)*v+v^2

/-- The factor common to both products. Across all layers its product equals
∏_(n≥1) (1+q^n)/(1-q^n). -/
noncomputable def common (j : ℕ) : PS :=
  ((1+oddPower j)^2*(1+evenPower j)^2)*(1-evenPower j)⁻¹

noncomputable def answer (which : ℕ → PS) (t : ℂ) : PS := PowerSeries.mk fun d =>
  coeff d (∏ j ∈ range d, common j * quadratic (C t) (which j))

theorem main : ∀ x : ℂ, x ≠ 0 → x + x⁻¹ ≠ 0 →
    sourceEven x = answer oddPower (x+x⁻¹) ∧
    sourceOdd x = answer evenPower (x+x⁻¹) := by
  sorry

end OMA.S_mo_365121
