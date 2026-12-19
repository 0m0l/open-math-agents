import Mathlib

/-!
# The L^p maximal correlation is not monotone in p
Source: https://mathoverflow.net/questions/202933

The asker defines, for a pair of random variables `(X, Y)` and `p ≥ 1` with `1/p + 1/q = 1`,
`ρ_p(X;Y) = sup E[f(X) g(Y)] / (‖f‖_p ‖g‖_q)` over `f, g` with `E f(X) = E g(Y) = 0`, and asks about
the monotonicity of `p ↦ ρ_p(X;Y)`.

Here `(X, Y)` is a pair of random variables on a finite product space `X × Y` with joint
probability weights `P x y`, `‖f‖_p = (∑ x, pX x * |f x| ^ p) ^ (1/p)` is the norm in `L^p` of the
marginal, and `ρ_p` is the supremum above (over nonzero `f`, `g`).  The claim is that the answer
to the monotonicity question is NO: there is an explicit joint distribution on `{0,1} × {0,1}`
(with all four probabilities positive) such that `p ↦ ρ_p` is neither monotone nor antitone
on `(1, ∞)`.
-/

namespace OMA.S_mo_202933

/-- The `L^p` norm of `f` with respect to the weights `w`. -/
noncomputable def pnorm {X : Type} [Fintype X] (w : X → ℝ) (f : X → ℝ) (p : ℝ) : ℝ :=
  (∑ x, w x * |f x| ^ p) ^ (1 / p)

/-- The generalized maximal correlation `ρ_p(X;Y)` of a finite joint distribution `P`, with the
Hölder conjugate exponent `q = p / (p - 1)`. -/
noncomputable def rho {X Y : Type} [Fintype X] [Fintype Y] (P : X → Y → ℝ) (p : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (f : X → ℝ) (g : Y → ℝ),
    ∑ x, (∑ y, P x y) * f x = 0 ∧ ∑ y, (∑ x, P x y) * g y = 0 ∧
    pnorm (fun x => ∑ y, P x y) f p ≠ 0 ∧ pnorm (fun y => ∑ x, P x y) g (p / (p - 1)) ≠ 0 ∧
    r = (∑ x, ∑ y, P x y * f x * g y) /
      (pnorm (fun x => ∑ y, P x y) f p * pnorm (fun y => ∑ x, P x y) g (p / (p - 1)))}

theorem main : ∃ P : Fin 2 → Fin 2 → ℝ, (∀ x y, 0 ≤ P x y) ∧ ∑ x, ∑ y, P x y = 1 ∧
    ¬ MonotoneOn (rho P) (Set.Ioi 1) ∧ ¬ AntitoneOn (rho P) (Set.Ioi 1) := by
  sorry

end OMA.S_mo_202933
