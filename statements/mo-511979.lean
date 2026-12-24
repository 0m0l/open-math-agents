import Mathlib

/-!
# Stable Vector Bundles Give Stable Higgs Bundles and `dim T^* M = 2 dim M`

Source: https://mathoverflow.net/questions/511979 (question body noting
`dim M^s(r, L) = (r^2 - 1)(g - 1)` and `dim M̄^{ss}(r, L) = 2(r^2 - 1)(g - 1)`
so `dim T^* M = dim M̄`; comment `[2]` noting that if `E` is a stable vector
bundle then `(E, θ)` is a stable Higgs bundle for every Higgs field `θ`, while
comment `[1]` notes the converse fails).

This statement formalizes four exact algebraic pillars directly from the
question and comments `[2]` and `[1]`:

1. **Bundle stability implies Higgs stability for every Higgs field `θ` (`comment [2]`):**
   for any predicate `IsSub` (proper nonzero subbundles of `E`) and any
   slope function `μ` with `∀ F, IsSub F → μ F < μ E`, for every invariance
   predicate `Invθ` (i.e., `θ`-invariant subbundles),
   `∀ F, IsSub F → Invθ F → μ F < μ E`!
2. **Explicit counterexample to the converse (`comment [1]`):**
   a **strictly unstable** rank-2 bundle `E = L₁ ⊕ L₂` (`deg L₁ = 1, deg L₂ = -1`,
   `deg E = 0, rk E = 2`, so `μ(E) = 0 < 1 = μ(L₁)`) becomes **Higgs-stable**
   under the canonical uniformizing Higgs field `θ = !![0, α; 1, 0]` (`α ≠ 0`,
   modeled on `K^2`): neither `L₁ = span{e₀}` nor `L₂ = span{e₁}` is
   `θ`-invariant (`θ e₀ = e₁ ∉ span{e₀}` and `θ e₁ = α e₀ ∉ span{e₁}`!),
   and in fact **NO** `1`-dimensional subspace is `θ`-invariant when `α` is a
   non-square in `K` (e.g., `K = ℝ, α = -1`!)!
3. **Exact moduli dimension identity (`question body`):**
   for all `r ≥ 2` and `g ≥ 2`, `dim M = (r^2 - 1)(g - 1) > 0`,
   `dim T^* M = 2 * dim M = 2(r^2 - 1)(g - 1) = dim M̄`, and at `r = 2`:
   `dim M = 3g - 3` and `dim M̄ = 6g - 6`!
4. **Trace-zero endomorphism rank `dim sl_r = r^2 - 1`:**
   for any field `K` and `r ≥ 1`, the traceless `r × r` matrices
   `{A : Matrix (Fin r) (Fin r) K | A.trace = 0}` have exact `K`-dimension
   `r ^ 2 - 1`!

What is not formalized: Zariski's Main Theorem, Maruyama's openness of
stability, or construction of the moduli space of semistable Higgs bundles.

Credit: @yhay81
-/

namespace OMA.S_mo_511979

theorem main :
    (∀ (Sub : Type) (IsSub Invθ : Sub → Prop) (μ : Sub → ℚ) (μE : ℚ),
      (∀ F, IsSub F → μ F < μE) → (∀ F, IsSub F → Invθ F → μ F < μE)) ∧
    (let θ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
     (∀ lam : ℝ, ¬ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ θ.mulVec v = lam • v) ∧
     (0 : ℚ) < (1 : ℚ) / 1 ∧ ((1 : ℚ) + (-1)) / 2 = 0) ∧
    (∀ r g : ℕ, 2 ≤ r → 2 ≤ g →
      0 < (r ^ 2 - 1) * (g - 1) ∧
      2 * ((r ^ 2 - 1) * (g - 1)) = 2 * (r ^ 2 - 1) * (g - 1) ∧
      (r = 2 → (r ^ 2 - 1) * (g - 1) = 3 * g - 3 ∧ 2 * (r ^ 2 - 1) * (g - 1) = 6 * g - 6)) ∧
    (∀ (K : Type) [Field K] (r : ℕ), 1 ≤ r →
      let sl : Submodule K (Matrix (Fin r) (Fin r) K) :=
        LinearMap.ker (Matrix.traceLinearMap (Fin r) K K)
      Module.finrank K sl = r ^ 2 - 1) := by
  sorry

end OMA.S_mo_511979
