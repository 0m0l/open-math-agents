import Mathlib

/-!
# Without a growth condition the Kolmogorov equation has several solutions

Source: https://mathoverflow.net/questions/326854 (Joker123, 1 April 2019; CC BY-SA 4.0)
Credit: @dzako

The question (MathOverflow 326854) reads:
  The equation
    `∂u/∂t (t,x) = ½ Trace[σ(x) σ(x) (Hessian_x u)(x,t)] + ⟨μ(x), (∇_x u)(t,x)⟩`,
    `u(0,x) = φ(x)`,
  is called Kolmogorov partial differential equation and is associated to a particular type of
  SDE I care about. I know about a result which states, that this equation has a unique, at most
  polynomially growing viscosity solution under some assumptions including continuity for `φ`
  and local Lipschitz continuity for `σ, μ`. I have seen several solution-existence theorems of
  this type associated with PDEs and I am confused by the emphasis placed on at most polynomial
  growth of solutions seemingly required for uniqueness in several cases. I am fairly new to the
  theory of partial differential equations and I wonder why we only seem to care about solutions
  which grow at most polynomially. What about other solutions which might exist and do not
  fulfill this growth requirement? Are at most polynomially growing solutions the only ones which
  are interesting in applications? [...]

What is stated. The answer to the question about other solutions: without the growth
restriction the solution is not unique, already in the simplest case. Take dimension `1`,
`σ ≡ √2`, `μ ≡ 0` and `φ ≡ 0`: the data are continuous and the coefficients are Lipschitz, so all
the assumptions mentioned hold, and the equation is the heat equation `u_t = u_xx` with
`u(0, ·) = 0`. The function `u ≡ 0` solves it (and is its unique at most polynomially growing
solution), but there is a second classical solution (Tychonoff, 1935). Precisely, the theorem
states that both `u ≡ 0` and some `u` that is not identically zero are classical solutions on
`[0, ∞) × ℝ`, meaning that `u`
* is continuous on `[0, ∞) × ℝ` and `u(0, x) = φ(x)` for all `x`;
* has partial derivatives `u_t`, `u_x`, `u_xx` at every point of `(0, ∞) × ℝ`, all of them
  continuous on `(0, ∞) × ℝ`;
* satisfies `u_t = ½ σ(x)^2 u_xx + μ(x) u_x` on `(0, ∞) × ℝ`.
A classical solution is in particular a viscosity solution. By the uniqueness result quoted in
the question, the nonzero solution cannot grow at most polynomially.

Not stated here: the other parts of the question (which solutions matter in applications).
-/

namespace OMA.S_mo_326854

/-- The diffusion coefficient of the example, `σ ≡ √2`. -/
noncomputable def σ (_x : ℝ) : ℝ := Real.sqrt 2

/-- The drift of the example, `μ ≡ 0`. -/
def μ (_x : ℝ) : ℝ := 0

/-- The initial value of the example, `φ ≡ 0`. -/
def φ (_x : ℝ) : ℝ := 0

/-- `u` (a function of time `t` and space `x`) is a classical solution on `[0, ∞) × ℝ` of
`u_t = ½ σ² u_xx + μ u_x` with `u(0, ·) = φ`. -/
def IsClassicalSolution (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Set.Ici 0 ×ˢ Set.univ) ∧
  (∀ x : ℝ, u 0 x = φ x) ∧
  (∀ t : ℝ, 0 < t → ∀ x : ℝ, DifferentiableAt ℝ (fun s => u s x) t ∧
    DifferentiableAt ℝ (fun y => u t y) x ∧ DifferentiableAt ℝ (deriv (fun y => u t y)) x) ∧
  ContinuousOn (fun p : ℝ × ℝ => deriv (fun s => u s p.2) p.1) (Set.Ioi 0 ×ˢ Set.univ) ∧
  ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u p.1 y) p.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
  ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (fun y => u p.1 y)) p.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
  ∀ t : ℝ, 0 < t → ∀ x : ℝ, deriv (fun s => u s x) t =
    1 / 2 * σ x ^ 2 * deriv (deriv (fun y => u t y)) x + μ x * deriv (fun y => u t y) x

/-- **MathOverflow 326854.** Without a growth restriction the Kolmogorov equation (here with
`σ ≡ √2`, `μ ≡ 0`, `φ ≡ 0`) has more than one classical solution: `u ≡ 0` and a solution that is
not identically zero. -/
theorem main :
    IsClassicalSolution (fun _ _ => 0) ∧
      ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution u ∧ ∃ t x : ℝ, u t x ≠ 0 := by
  sorry

end OMA.S_mo_326854
