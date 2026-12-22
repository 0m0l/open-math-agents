import Mathlib

/-!
https://mathoverflow.net/questions/114360 asks how regularity of a kernel
on the square controls the decay of its singular values. Regard a kernel
as the curve F sending x to the slice f(x,·) in the complex Hilbert space
of square-integrable functions of the second variable. The proof works in
any complex Hilbert space H. The integral in the definition below is the
squared output norm of the kernel operator applied to u. We use the
Courant–Fischer characterization of the (m+1)-st singular value: restrict
to unit vectors orthogonal to at most m directions and minimize the
resulting operator norm. Repeated and zero singular values are allowed. The final clause transfers
all three estimates to any supplied orthonormal singular system. Its
energy identity is the finite Parseval identity on singular vectors.

Uniform regularity in the first variable suffices. The derivatives are
taken within the closed interval, including at its endpoints. The bounds
are stated in blocks of indices: J pieces of degree k-1 use Jk directions.
The Lipschitz bound on the last derivative gains one more order. Analytic
slices as a Hilbert-valued curve give a finite number d of Taylor centers
and a geometric factor strictly below one for every d additional indices.
A MathOverflow comment suggests polynomial approximation and testing on
orthogonal complements. There is no posted answer.

Credit: @mjkang-estrella
-/
namespace OMA.S_mo_114360
open MeasureTheory Set
abbrev dom := Icc (-1 : ℝ) 1

noncomputable def singular {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (F : ℝ → H) (m : ℕ) := sInf {e : ℝ | 0≤e ∧ ∃ s : Finset H, s.card≤ m ∧
      ∀ u : H, ‖u‖≤1 → (∀ v ∈ s, inner ℂ u v = 0) →
        (∫ x in dom, ‖inner ℂ u (F x)‖^2) ≤ e^2}

theorem main : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : ℝ → H),
    (AnalyticOnNhd ℝ F dom → ∃ d : ℕ, 0<d ∧ ∃ C q : ℝ, 0<C ∧ 0<q ∧ q<1 ∧
      ∀ k m : ℕ, d*k≤ m → singular F m ≤ C*q^k) ∧
    (∀ k : ℕ, ContDiffOn ℝ k F dom → ∃ C : ℝ, 0≤C ∧ ∀ J m : ℕ, 0<J → J*k≤ m →
      singular F m ≤ C*(2/(J:ℝ))^k) ∧
    (∀ k : ℕ, ContDiffOn ℝ k F dom → ∀ L : NNReal,
      LipschitzOnWith L (iteratedDerivWithin k F dom) dom → ∀ J m : ℕ, 0<J → J*(k+1)≤ m →
      singular F m ≤ 2*(L:ℝ)*(2/(J:ℝ))^(k+1)) ∧
    (∀ (U : ℕ → H) (σ : ℕ → ℝ), ContinuousOn F dom → Orthonormal ℂ U →
      Antitone σ → (∀ j, 0 ≤ σ j) →
      (∀ (d : ℕ) (c : Fin d → ℂ),
        (∫ x in dom, ‖inner ℂ (∑ i, c i • U i.val) (F x)‖^2) =
          ∑ i, (σ i.val)^2 * ‖c i‖^2) → ∀ m, σ m ≤ singular F m) := by
  sorry
end OMA.S_mo_114360
