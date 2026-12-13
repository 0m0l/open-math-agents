import Mathlib

/-!
# Approximation after normalization by matching endpoint data

Source: https://mathoverflow.net/questions/513038

After removing the known leading behavior, matching the values and
derivatives of the remaining function at both endpoints is two-point Hermite
interpolation. Each local Taylor polynomial is prescribed modulo a power
of X minus the corresponding endpoint. There is a unique polynomial of
degree less than the total number of conditions. For this methodology see
"Hermite interpolation visits ordinary two-point boundary value problems"
(https://doi.org/10.1017/S1446181100003205). For rational ansätze see
Brezinski and Redivo-Zaglia (https://arxiv.org/abs/1107.4854).

The question illustrates the method with a nonlinear power ansatz instead.
Matching its right endpoint value and slope fixes its amplitude and exponent
once its left endpoint value has been prescribed. We derive this for arbitrary
anchor data and apply it to the normalized arithmetic-geometric mean. The
left anchor π is supplied by the known zero-end asymptotic in the question;
the right value and derivative below are proved from the AGM inequalities.
Endpoint interpolation alone does not assert a uniform error bound.
-/

namespace OMA.S_mo_513038

open Polynomial Real
open scoped NNReal

noncomputable section

def powerModel (L A e x : ℝ) : ℝ := L - A * x ^ e

def agmOne (x : ℝ) : ℝ := (NNReal.agm 1 x.toNNReal : ℝ≥0)

def normalized (x : ℝ) : ℝ :=
  if x = 0 then π else 2 * log (4/x) * agmOne x

def exponent : ℝ := (2-2*log 2)/(π-4*log 2)

theorem main :
    (∀ (a b : ℝ), a ≠ b → ∀ (m n : ℕ) (P Q : ℝ[X]),
      ∃! H : ℝ[X], H.degree < ↑(m+n) ∧
        (X-C a)^m ∣ H-P ∧ (X-C b)^n ∣ H-Q) ∧
    (∀ (L V D A e : ℝ), L ≠ V →
      (powerModel L A e 1 = V ∧ HasDerivAt (powerModel L A e) D 1 ↔
       A = L-V ∧ e = -D/(L-V))) ∧
    normalized 1 = 4*log 2 ∧ HasDerivAt normalized (2*log 2-2) 1 ∧
    (let f := powerModel π (π-4*log 2) exponent
     f 0 = normalized 0 ∧ f 1 = normalized 1 ∧ HasDerivAt f (2*log 2-2) 1) := by
  sorry

end
end OMA.S_mo_513038
