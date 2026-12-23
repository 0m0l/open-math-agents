import Mathlib

/-!
A convergent method for evaluating the spherical wave kernel away from
the wavefronts. Laplace's integral represents the Legendre polynomial;
its normalization and recurrence are included. Subtract successive
mode coefficients repeatedly before summing them. The real part of a
single smooth angular integral then gives the original heat limit.
The number of subtractions can be increased to any desired order.

Source: https://mathoverflow.net/questions/303128
Credit: @dzako.
-/

namespace OMA.S_mo_303128

open Filter MeasureTheory
open scoped Topology
noncomputable section

def point (θ u : ℝ) : ℂ := (Real.cos θ : ℂ)+Complex.I*(Real.sin θ*Real.cos u : ℝ)
def legendre (θ : ℝ) (n : ℕ) : ℝ := (∫ u in 0..Real.pi, ((point θ u)^n).re)/Real.pi
def freq (n : ℕ) : ℝ := Real.sqrt ((n:ℝ)*(n+1))
def heat (θ t h : ℝ) : ℝ := ∑' n : ℕ, (2*n+1 : ℝ)*legendre θ n*
  Real.cos (freq n*t)*Real.exp (-h*((n:ℝ)*(n+1)))

def phase (θ t u : ℝ) : ℂ := Complex.exp (t*Complex.I)*point θ u
def amplitude (t h : ℝ) (n : ℕ) : ℂ :=
  (2*n+1 : ℂ)*Complex.exp (((freq n-(n:ℝ))*t : ℝ)*Complex.I-(h*((n:ℝ)*(n+1)) : ℝ))

def diff (a : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, n => a n
  | k+1, 0 => diff a k 0
  | k+1, n+1 => diff a k (n+1)-diff a k n

def kernel (θ t : ℝ) (m : ℕ) : ℝ :=
  (∫ u in 0..Real.pi, ((∑' n, diff (amplitude t 0) m n*(phase θ t u)^n)/
    (1-phase θ t u)^m).re)/Real.pi

def cut (θ t : ℝ) (m N : ℕ) : ℝ :=
  (∫ u in 0..Real.pi, ((∑ n ∈ Finset.range (m+N),
    diff (amplitude t 0) m n*(phase θ t u)^n)/(1-phase θ t u)^m).re)/Real.pi

theorem main : (∀ θ : ℝ, legendre θ 0 = 1 ∧ legendre θ 1 = Real.cos θ ∧
    ∀ n : ℕ, (n+2:ℝ)*legendre θ (n+2) =
      (2*n+3:ℝ)*Real.cos θ*legendre θ (n+1)-(n+1:ℝ)*legendre θ n) ∧
    ∀ θ t : ℝ, 0 < θ → θ < Real.pi → Real.cos t ≠ Real.cos θ →
      ∀ k : ℕ, let m := k+3
      Tendsto (heat θ t) (𝓝[>] 0) (𝓝 (kernel θ t m)) ∧
      (∀ u : ℝ, Summable (fun n ↦ ‖diff (amplitude t 0) m n*(phase θ t u)^n‖)) ∧
      ∀ N : ℕ, 0 < N →
        |kernel θ t m-cut θ t m N| ≤
          2*(m.factorial:ℝ)*4^(m+1)*Real.exp |t| /
            (|Real.cos t-Real.cos θ|^m*(N:ℝ)^(k+1)) := by
  sorry

end

end OMA.S_mo_303128
