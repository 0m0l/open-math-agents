import Mathlib

namespace OMA.S_mo_450834

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Matrix Topology

/--
https://mathoverflow.net/questions/450834

For a column a of an iid standard circular complex Gaussian m by n matrix A,
determine the high-dimensional behavior of the quadratic form of the inverse of
I plus AA* divided by n. The form divided by n converges in mean absolute error
to (2+c-sqrt(c squared plus 4))/2 at positive aspect ratio c=m/n. The original
unscaled form thus diverges in probability. We also give a finite-size error bound.

We store real and imaginary parts as two real coordinates; raw entries are iid
real standard normals. Dividing each by sqrt(2n) gives the coordinates of a
complex column divided by sqrt(n). The map turnI is multiplication by i, so the
real matrix of the complex outer product of x with its conjugate transpose is
the sum of the real outer products of x and Jx. The real quadratic form is
therefore exactly the normalized complex statistic. The answer using the
rank-one inverse formula on MathOverflow sketches the real-entry case via the
limiting spectral distribution, without evaluating the limit.
Credit: @mjkang-estrella
-/
abbrev V (m : ℕ) := (Fin m × Bool) → ℝ
abbrev Mat (m : ℕ) := Matrix (Fin m × Bool) (Fin m × Bool) ℝ

def turnI {m : ℕ} (x : V m) : V m := fun p =>
  if p.2 then x (p.1,false) else -x (p.1,true)

def pair {m : ℕ} (x : V m) : Mat m := vecMulVec x x + vecMulVec (turnI x) (turnI x)

def regularized {m n : ℕ} (s : Finset (Fin n)) (x : Fin n → V m) : Mat m :=
  1 + ∑ j ∈ s, pair (x j)

noncomputable def scaledColumn {m n : ℕ} (g : Fin n → V m) (j : Fin n) : V m :=
  (Real.sqrt (2*n))⁻¹ • g j

noncomputable def law (m n : ℕ) : Measure (Fin n → V m) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1

noncomputable def lev {m n : ℕ} (g : Fin n → V m) (j : Fin n) :=
  scaledColumn g j ⬝ᵥ ((regularized Finset.univ (scaledColumn g))⁻¹ *ᵥ scaledColumn g j)

noncomputable def profile (c : ℝ) := (2+c-Real.sqrt (c^2+4))/2

theorem main : (∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ j : Fin n, (∫ g, |lev g j - profile ((m:ℝ)/n)| ∂law m n) ≤
      C*(Real.sqrt m+1)/n) ∧
    ∀ (m : ℕ → ℕ) (c : ℝ), 0 < c →
    Tendsto (fun k => (m k : ℝ)/(k+1)) atTop (𝓝 c) →
    ∀ j : (k : ℕ) → Fin (k+1),
    Tendsto (fun k => ∫ g, |lev g (j k)-profile c| ∂law (m k) (k+1)) atTop (𝓝 0) ∧
    ∀ B : ℝ, Tendsto (fun k => (law (m k) (k+1)).real
      {g | (k+1:ℝ)*lev g (j k) ≤ B}) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_450834

