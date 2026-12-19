import Mathlib

/-!
# mo-39098: The question about Kolmogorov tightness criterion

Source: https://mathoverflow.net/questions/39098
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Question (quoted from MathOverflow):

> We know about Kolmogorov Criterion for the tightness of a stochastic process $X_n(t)$
>
> 1. The sequence $(X_{n}(0))_{n\geq0}$ is tight.
>
> 2. There exist constants $\gamma\geq0$, $\alpha>1$, $K>0$ and an integer $n_0$ such that
> $$E(|X_{n}(t_{2})-X_{n}(t_{1})|^{\gamma})\leq K|t_{2}-t_{1}|^{\alpha}, \forall n \geq n_0$$
> for all $t_{1},t_{2}$.
>
> My first question: what should the $n_0$ depend? Could it depend on the $t_{1}$ and $t_{2}$?
>
> My second question: Is there any other criterion for tightness with the parameter
> $\alpha=1$ for the version of the moment condition?

## Model and reading choices

* Setting: processes with continuous paths on `[0,1]`, as suggested in the question comments
  (the space `C[0,1]`). A process is identified with its law, a probability measure on
  `C(I, ℝ)` (where `I = [0,1]`) for the Borel σ-algebra of the sup-norm topology, written
  explicitly as `borel C(I, ℝ)`. A sequence of processes is `mu : ℕ → Measure C(I, ℝ)`.
* Tightness of the sequence of processes is Mathlib's `IsTightMeasureSet` of the set of laws
  (for every `ε > 0` there is a compact `K ⊆ C(I, ℝ)` with `mu n Kᶜ ≤ ε` for all `n`).
* Condition 1: the laws of `X_n(0)` (push-forwards under evaluation at `0`) form a tight set.
* Condition 2: the moment `E |X_n(t₂) - X_n(t₁)|^γ` is a lower Lebesgue integral of the
  nonnegative quantity, so the bound cannot hold vacuously through non-integrability.
  As written by the asker, `γ ≥ 0`, `α > 1`, `K > 0`.
* First question, read as: does the criterion stay valid if `n₀` may depend on `(t₁, t₂)`?
  This is `QA`.
* Second question, read as: does the same criterion (with uniform `n₀`) stay valid with
  `α = 1`? This is `QB`. A negative answer to `QB` shows that the moment condition with
  `α = 1` alone does not give a tightness criterion; we do not formalize the open-ended
  search for other criteria.
* `main` asserts that at least one of the two hoped-for relaxations is valid. The genuine
  criterion (uniform `n₀`, `α > 1`) is a true theorem in this model (Billingsley,
  Convergence of Probability Measures, Thm. 12.3, plus tightness of finitely many laws on
  the Polish space `C(I, ℝ)`), so the model itself does not prejudge the relaxations.
-/

open MeasureTheory unitInterval

namespace OMA.S_mo_39098

/-- The moment bound `E |X_n(t₂) - X_n(t₁)|^γ ≤ K |t₂ - t₁|^α` for the `n`-th process,
with the expectation taken as a lower Lebesgue integral. -/
noncomputable def MomentBound (mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)))
    (gam alp K : ℝ) (n : ℕ) (t1 t2 : I) : Prop :=
  ∫⁻ f, ENNReal.ofReal (|f t2 - f t1| ^ gam) ∂(mu n) ≤
    ENNReal.ofReal (K * |(t2 : ℝ) - t1| ^ alp)

/-- Condition 1: the laws of the initial values `X_n(0)` form a tight family. -/
def TightAtZero (mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ))) : Prop :=
  letI : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  IsTightMeasureSet (Set.range fun n => (mu n).map (fun f : C(I, ℝ) => f 0))

/-- The sequence of processes is tight in `C(I, ℝ)`. -/
def Tight (mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ))) : Prop :=
  IsTightMeasureSet (Set.range mu)

/-- First question: the Kolmogorov criterion with `n₀` allowed to depend on `(t₁, t₂)`. -/
def QA : Prop :=
  ∀ mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)), (∀ n, IsProbabilityMeasure (mu n)) →
    ∀ gam alp K : ℝ, 0 ≤ gam → 1 < alp → 0 < K → TightAtZero mu →
      (∀ t1 t2 : I, ∃ n0 : ℕ, ∀ n ≥ n0, MomentBound mu gam alp K n t1 t2) → Tight mu

/-- Second question: the Kolmogorov criterion (uniform `n₀`) with `α = 1`. -/
def QB : Prop :=
  ∀ mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)), (∀ n, IsProbabilityMeasure (mu n)) →
    ∀ gam K : ℝ, 0 ≤ gam → 0 < K → TightAtZero mu →
      (∃ n0 : ℕ, ∀ n ≥ n0, ∀ t1 t2 : I, MomentBound mu gam 1 K n t1 t2) → Tight mu

/-- At least one of the two relaxations asked about is a valid tightness criterion. -/
theorem main : QA ∨ QB := by
  sorry

end OMA.S_mo_39098
