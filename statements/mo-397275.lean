import Mathlib

namespace OMA.S_mo_397275

/-- The one-step discrete-time Feynman-Kac transfer matrix on a finite state space `α`
with transition kernel `P` and potential `V`: `(T_{P,V})_{x,y} = P_{x,y} * exp(-V(y))`. -/
noncomputable def transferMatrix {α : Type*} (P : Matrix α α ℝ) (V : α → ℝ) :
    Matrix α α ℝ :=
  Matrix.of fun x y => P x y * Real.exp (-V y)

/-- The transition weight of a `k`-step discrete path `γ : Fin (k + 1) → α`. -/
def pathWeight {α : Type*} {k : ℕ} (P : Matrix α α ℝ) (γ : Fin (k + 1) → α) : ℝ :=
  ∏ j : Fin k, P (γ j.castSucc) (γ j.succ)

/-- The discrete-time action `∑_{j=0}^{k-1} V(γ(j+1))` of a potential `V` along a `k`-step path `γ`. -/
def pathAction {α : Type*} {k : ℕ} (V : α → ℝ) (γ : Fin (k + 1) → α) : ℝ :=
  ∑ j : Fin k, V (γ j.succ)

/--
Discrete-time Feynman-Kac formula on a finite state space (Question 1 of MathOverflow 397275):
For any finite state space `α`, transition matrix `P : Matrix α α ℝ`, potential `V : α → ℝ`,
number of discrete time steps `k : ℕ`, and endpoints `x y : α`, the `(x, y)` entry of the
`k`-th power of the Feynman-Kac transfer matrix `T_{P,V}(x, y) = P(x, y) exp(-V(y))` equals
the sum over all `k`-step paths `γ` from `x` to `y` of the path transition weight times
`exp(- ∑_{j=0}^{k-1} V(γ(j+1)))`.
-/
theorem main :
    ∀ {α : Type*} [Fintype α] [DecidableEq α]
      (P : Matrix α α ℝ) (V : α → ℝ) (k : ℕ) (x y : α),
      ((transferMatrix P V) ^ k) x y =
        ∑ γ ∈ (Finset.univ : Finset (Fin (k + 1) → α)).filter
            (fun γ => γ 0 = x ∧ γ (Fin.last k) = y),
          pathWeight P γ * Real.exp (-pathAction V γ) := by
  sorry

end OMA.S_mo_397275
