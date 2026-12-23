import Mathlib

/-!
Problem: mo-137002 — Asymptotic higher order derivative estimates for solutions of semi-linear parabolic PDEs
Source: https://mathoverflow.net/questions/137002
LeftToSolve: https://lefttosolve.com/p/mo-137002

Consider a semi-linear parabolic equation on a bounded domain `Ω ⊂ ℝᵐ`:
`∂f_t / ∂t = -Δ f_t + Q(f_t, df_t)`
with smooth initial data `f₀ : Ω → ℝⁿ`, where `-Δ = ∑ᵢ ∂² / ∂xᵢ²` denotes the
forward parabolic Laplacian (in the geometric convention where `Δ = d* d` is
nonnegative, as written in equation (1) of the source for the Eells–Sampson
harmonic map heat flow) and `Q(f_t, df_t)` is a polynomial nonlinearity in the
components of `f_t` and its first spatial partial derivatives `df_t`.

Question: Suppose there exists a smooth solution `f_t` on `Ω` for all times
`t ∈ [0, ∞)` with finite `W^{1,2}(Ω)` initial norm. Can one always find a
smaller interior domain `Ω' ⊂⊂ Ω` and an expression `B` depending only on
`‖f₀‖_{W^{1,2}(Ω)}` and the coefficients of `Q` (and the domains) such that for
every such global smooth solution `f_t` there exists a time `t₀ > 0` (allowed to
depend freely on `f`) with `‖f_{t₀}‖_{W^{2,2}(Ω')} ≤ B(‖f₀‖_{W^{1,2}(Ω)})`?
-/

namespace OMA.S_mo_137002

open scoped ContDiff

/-- Classical spatial partial derivative `∂u / ∂xᵢ` at `x ∈ ℝᵐ`. -/
noncomputable def partialDeriv {m : ℕ} (i : Fin m) (u : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : ℝ :=
  deriv (fun s : ℝ => u (Function.update x i s)) (x i)

/-- Forward parabolic Laplacian `∑ᵢ ∂²u / ∂xᵢ²` at `x ∈ ℝᵐ`
(written `-Δ` in the source's geometric sign convention). -/
noncomputable def laplacian {m : ℕ} (u : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, partialDeriv i (partialDeriv i u) x

/-- Evaluation of a polynomial nonlinearity `Q(g(x), dg(x))` at `x ∈ ℝᵐ`. -/
noncomputable def evalNonlinearity {m n : ℕ}
    (Q : Fin n → MvPolynomial (Fin n ⊕ (Fin n × Fin m)) ℝ)
    (g : (Fin m → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) (α : Fin n) : ℝ :=
  MvPolynomial.eval
    (Sum.elim (fun β => g x β) (fun p => partialDeriv p.2 (fun y => g y p.1) x))
    (Q α)

/-- `f : ℝ → ℝᵐ → ℝⁿ` is a global smooth solution on `[0, ∞) × Ω` of the
semi-linear parabolic system `∂f_t / ∂t = -Δ f_t + Q(f_t, df_t)`. -/
def IsGlobalSmoothSolution {m n : ℕ} (Ω : Set (Fin m → ℝ))
    (Q : Fin n → MvPolynomial (Fin n ⊕ (Fin n × Fin m)) ℝ)
    (f : ℝ → (Fin m → ℝ) → (Fin n → ℝ)) : Prop :=
  ContDiffOn ℝ ⊤ (Function.uncurry f) (Set.Ici (0 : ℝ) ×ˢ Ω) ∧
    ∀ t : ℝ, 0 < t → ∀ x ∈ Ω, ∀ α : Fin n,
      deriv (fun s : ℝ => f s x α) t =
        laplacian (fun y => f t y α) x + evalNonlinearity Q (f t) x α

/-- Pointwise squared `W^{1,2}` density `|g(x)|² + |dg(x)|²`. -/
noncomputable def w12Density {m n : ℕ} (g : (Fin m → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) : ℝ :=
  (∑ α : Fin n, (g x α) ^ 2) +
    ∑ α : Fin n, ∑ i : Fin m, (partialDeriv i (fun y => g y α) x) ^ 2

/-- Pointwise squared `W^{2,2}` density `|g(x)|² + |dg(x)|² + |d²g(x)|²`. -/
noncomputable def w22Density {m n : ℕ} (g : (Fin m → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) : ℝ :=
  w12Density g x +
    ∑ α : Fin n, ∑ i : Fin m, ∑ j : Fin m,
      (partialDeriv i (partialDeriv j (fun y => g y α)) x) ^ 2

/-- Classical `W^{1,2}(U)` norm of a smooth map `g : ℝᵐ → ℝⁿ`. -/
noncomputable def sobolevW12Norm {m n : ℕ} (U : Set (Fin m → ℝ))
    (g : (Fin m → ℝ) → (Fin n → ℝ)) : ℝ :=
  Real.sqrt (∫ x in U, w12Density g x)

/-- Classical `W^{2,2}(U)` norm of a smooth map `g : ℝᵐ → ℝⁿ`. -/
noncomputable def sobolevW22Norm {m n : ℕ} (U : Set (Fin m → ℝ))
    (g : (Fin m → ℝ) → (Fin n → ℝ)) : ℝ :=
  Real.sqrt (∫ x in U, w22Density g x)

theorem main :
    ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
    ∀ (Ω : Set (Fin m → ℝ)),
      IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    ∀ (Q : Fin n → MvPolynomial (Fin n ⊕ (Fin n × Fin m)) ℝ),
      ∃ (Ω' : Set (Fin m → ℝ)),
        IsOpen Ω' ∧ IsConnected Ω' ∧ closure Ω' ⊆ Ω ∧
        ∃ (B : ℝ → ℝ),
          ∀ (f : ℝ → (Fin m → ℝ) → (Fin n → ℝ)),
            IsGlobalSmoothSolution Ω Q f →
            MeasureTheory.IntegrableOn (w12Density (f 0)) Ω MeasureTheory.volume →
            ∃ t₀ : ℝ, 0 < t₀ ∧
              sobolevW22Norm Ω' (f t₀) ≤ B (sobolevW12Norm Ω (f 0)) := by
  sorry

end OMA.S_mo_137002
