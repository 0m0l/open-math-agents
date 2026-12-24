import Mathlib

/-!
# Trigonometric and hyperbolic Ruijsenaars–Schneider equations over ℂ

Peter Koroteev's answer to https://mathoverflow.net/questions/301750/ explains
that the trigonometric and hyperbolic systems coincide after complexification.
For the n-body equations in Galajinsky, https://arxiv.org/abs/2403.09204,
equations (1)–(2), multiplication of every position and velocity by I carries
the trigonometric equations to the hyperbolic equations and back, on their
respective pole-free domains. This covers both listed pairs of interaction kernels.
-/

namespace OMA.S_mo_301750

open scoped BigOperators

noncomputable def acceleration {n : ℕ} (s c : ℂ → ℂ) (q v : Fin n → ℂ) (i : Fin n) : ℂ :=
  ∑ j ∈ Finset.univ.erase i, v i * v j * (2 * c (q i - q j) / s (q i - q j))

def solvesAt {n : ℕ} (s c : ℂ → ℂ) (q v : Fin n → ℂ → ℂ) (t : ℂ) : Prop :=
  (∀ i j, i ≠ j → s (q i t - q j t) ≠ 0) ∧
    ∀ i, HasDerivAt (q i) (v i t) t ∧
      HasDerivAt (v i) (acceleration s c (fun j => q j t) (fun j => v j t) i) t

theorem main : ∀ (n : ℕ) (q v : Fin n → ℂ → ℂ) (t : ℂ) (cotangent : Bool),
    solvesAt Complex.sin (if cotangent then Complex.cos else fun _ => 1) q v t ↔
    solvesAt Complex.sinh (if cotangent then Complex.cosh else fun _ => 1)
      (fun i z => q i z * Complex.I) (fun i z => v i z * Complex.I) t := by
  sorry

end OMA.S_mo_301750
