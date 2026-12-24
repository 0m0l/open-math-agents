import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Gaussian argmax moments under diagonal-plus-low-rank covariance

Source: Fabrice Pautot, https://mathoverflow.net/questions/306460 (20 July 2018).
Credit: @DanielSiwecki (AI-assisted).

The question seeks tractable special covariance structures for computing
moments of the index of a Gaussian maximum. Consider X_i = mu_i +
 sum_l B_il Z_l + s_i E_i, where all Z_l and E_i are independent
standard real Gaussian variables and s_i>0. The covariance is
 B B^T + diag(s_i^2), possibly dense. Conditional on the common
factors Z, the coordinates are independent with conditional means
m_i(Z). Conditional also on E_i=e, the chance that coordinate i
beats each j differs by its conditional normal CDF, so multiplying
these CDFs and integrating e and Z gives the exact winning probability.
Ties have probability zero because the idiosyncratic variances are
strictly positive. The first and second moments are the sums weighted
by the one-based indices and their squares; variance follows by
subtraction. The integral dimension is r+1 for r common factors,
not n-1, and the integrand uses a product of n-1 scalar CDFs. For
fixed low rank it offers low-dimensional quadrature even with dense
covariance; the formula still involves n terms and is not claimed
practical for the enormous product grids in the source comment.
This is a special-case exact identity, not a general approximation
for arbitrary covariance or a checked formal proof.
-/

namespace OMA.S_mo_306460

open MeasureTheory ProbabilityTheory

noncomputable def stdLaw (n : Nat) : Measure (Fin n -> Real) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

noncomputable def cdf (x : Real) : Real :=
  (gaussianReal 0 1 (Set.Iic x)).toReal

noncomputable def meanAt (n r : Nat) (mu : Fin n -> Real)
    (B : Fin n -> Fin r -> Real) (z : Fin r -> Real) (i : Fin n) : Real :=
  mu i + Finset.univ.sum (fun l : Fin r => B i l * z l)

noncomputable def coord (n r : Nat) (mu s : Fin n -> Real)
    (B : Fin n -> Fin r -> Real) (z : Fin r -> Real) (e : Fin n -> Real)
    (i : Fin n) : Real := meanAt n r mu B z i + s i * e i

noncomputable def win (n r : Nat) (mu s : Fin n -> Real)
    (B : Fin n -> Fin r -> Real) (i : Fin n) : Real :=
  ((stdLaw r).prod (stdLaw n) (fun x => forall j : Fin n, j ≠ i ->
    coord n r mu s B x.1 x.2 j < coord n r mu s B x.1 x.2 i)).toReal

noncomputable def reduced (n r : Nat) (mu s : Fin n -> Real)
    (B : Fin n -> Fin r -> Real) (i : Fin n) : Real :=
  integral (stdLaw r) (fun z => integral (gaussianReal 0 1) (fun e =>
    (Finset.univ.erase i).prod (fun j => cdf ((meanAt n r mu B z i + s i*e -
      meanAt n r mu B z j)/s j))))

theorem main : forall (n r : Nat) (mu s : Fin n -> Real)
    (B : Fin n -> Fin r -> Real), 0 < n -> (forall i, 0 < s i) ->
    (forall i, win n r mu s B i = reduced n r mu s B i) /\
    Finset.univ.sum (reduced n r mu s B) = 1 /\
    (forall k : Nat,
      Finset.univ.sum (fun i : Fin n => ((i.val+1 : Nat) : Real)^k * win n r mu s B i) =
      Finset.univ.sum (fun i : Fin n => ((i.val+1 : Nat) : Real)^k * reduced n r mu s B i)) := by
  sorry

end OMA.S_mo_306460