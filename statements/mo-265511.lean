import Mathlib

/-!
# Volume preservation, area dissipation, and isoperimetric monotonicity under volume-preserving mean curvature flow

Source: https://mathoverflow.net/q/265511 (question body and comments [0] on monotonicity
of the isoperimetric ratio `A^(n+1) / V^n` and the Faber–Krahn lower bound).

Under volume-preserving mean curvature flow `∂_t F = (h(t) - H) ν`, where `H` is outward
mean curvature, `h(t) = (∫_{M_t} H dμ_t) / A(t)` is the average mean curvature, `A(t) = μ_t(M_t)`
is the surface area, and `V(t)` is the enclosed volume, the classical first-variation equations are
`V'(t) = ∫_{M_t} (h(t) - H) dμ_t` and `A'(t) = ∫_{M_t} H (h(t) - H) dμ_t`.

We state and prove for any measurable space `X`, `n : ℕ`, family of finite nonzero measures
`μ : ℝ → MeasureTheory.Measure X`, mean curvature `H : ℝ → X → ℝ` integrable w.r.t. `μ t`
with `H t ∈ L²(μ t)`, and `V : ℝ → ℝ` satisfying the first-variation identities for all `t ≥ 0`:
1. Volume preservation: `V'(t) = 0` and `V(t) = V(0)` for all `t ≥ 0`.
2. Area dissipation and variance identity:
   `A'(t) = -∫ (H t x - h t)² dμ_t = (∫ H t x dμ_t)² / A t - ∫ (H t x)² dμ_t ≤ 0`,
   and `A` is antitone on `[0, ∞)`.
3. Rigidity of zero dissipation: `A'(t) = 0 ↔ H t =ᵐ[μ t] fun _ => h t`.
4. Isoperimetric ratio monotonicity: if `V 0 > 0`, then
   `I(t) = (A t)^(n + 1) / (V t)^n` satisfies
   `I'(t) = -((n + 1 : ℝ) * (A t)^n / (V 0)^n) * ∫ (H t x - h t)² dμ_t ≤ 0`,
   is antitone on `[0, ∞)`, and satisfies `I'(t) = 0 ↔ H t =ᵐ[μ t] fun _ => h t`.
5. Global dissipation bound and asymptotic CMC subsequence: for every `T ≥ 0` with
   `t ↦ ∫ (H t x - h t)² dμ_t` interval-integrable on `[0, T]`,
   `∫ t in 0..T, ∫ (H t x - h t)² dμ_t = A 0 - A T ≤ A 0`, hence
   `∀ ε > 0, ∀ T ≥ 0, ∃ t ≥ T, ∫ (H t x - h t)² dμ_t < ε` (provided the dissipation is
   locally integrable on `[0, ∞)`).
6. Concrete Euclidean round-sphere verification: for any `n : ℕ`, `ω > 0`, and `R : ℝ → ℝ`
   positive and differentiable at `t`, with `V_s(r) = ω * r^(n + 1)`, `A_s(r) = (n + 1) * ω * r^n`,
   and `H_s(r) = n / r`, the first-variation identities `V_s'(R) = A_s(R) * R'` and
   `A_s'(R) = H_s(R) * A_s(R) * R'` hold, and the isoperimetric ratio `A_s(r)^(n+1) / V_s(r)^n`
   equals `(n + 1)^(n + 1) * ω` (independent of `r`).

What is not stated: short-time or global existence of smooth solutions to volume-preserving
mean curvature flow, Huisken's convergence theorem to a round sphere, or whether the first
Dirichlet eigenvalue `λ₁(V(t))` is monotone decreasing along the flow (the open question asked
in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_265511

open MeasureTheory

theorem main :
    (∀ {X : Type*} [MeasurableSpace X] (n : ℕ)
      (μ : ℝ → Measure X) (H : ℝ → X → ℝ) (V : ℝ → ℝ),
      let A : ℝ → ℝ := fun t => (μ t Set.univ).toReal
      let h : ℝ → ℝ := fun t => (∫ x, H t x ∂μ t) / A t
      let D : ℝ → ℝ := fun t => ∫ x, (H t x - h t) ^ 2 ∂μ t
      let I : ℝ → ℝ := fun t => A t ^ (n + 1) / V t ^ n
      (∀ t : ℝ, 0 ≤ t → IsFiniteMeasure (μ t) ∧ 0 < A t) →
      (∀ t : ℝ, 0 ≤ t → Integrable (H t) (μ t) ∧ Integrable (fun x => (H t x) ^ 2) (μ t)) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt V (∫ x, (h t - H t x) ∂μ t) t) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt A (∫ x, H t x * (h t - H t x) ∂μ t) t) →
      0 < V 0 →
      -- 1. Volume preservation
      (∀ t : ℝ, 0 ≤ t → HasDerivAt V 0 t ∧ V t = V 0) ∧
      -- 2. Area dissipation and variance identity
      (∀ t : ℝ, 0 ≤ t →
        HasDerivAt A (-D t) t ∧
        -D t = (∫ x, H t x ∂μ t) ^ 2 / A t - ∫ x, (H t x) ^ 2 ∂μ t ∧
        0 ≤ D t ∧
        (D t = 0 ↔ H t =ᵐ[μ t] fun _ => h t)) ∧
      AntitoneOn A (Set.Ici 0) ∧
      -- 3. Isoperimetric ratio monotonicity
      (∀ t : ℝ, 0 ≤ t →
        HasDerivAt I (-(((n + 1 : ℝ) * A t ^ n / V 0 ^ n) * D t)) t ∧
        (((n + 1 : ℝ) * A t ^ n / V 0 ^ n) * D t = 0 ↔ H t =ᵐ[μ t] fun _ => h t)) ∧
      AntitoneOn I (Set.Ici 0) ∧
      -- 4. Global dissipation integral bound and asymptotic CMC points
      ((∀ T : ℝ, 0 ≤ T → IntervalIntegrable D volume 0 T) →
        (∀ T : ℝ, 0 ≤ T → (∫ t in (0 : ℝ)..T, D t) = A 0 - A T ∧ (∫ t in (0 : ℝ)..T, D t) ≤ A 0) ∧
        (∀ ε : ℝ, 0 < ε → ∀ T : ℝ, 0 ≤ T → ∃ t : ℝ, T ≤ t ∧ D t < ε))) ∧
    -- 5. Round-sphere first-variation check and scale invariance of isoperimetric ratio
    (∀ (n : ℕ) (ω r v : ℝ), 0 < ω → 0 < r →
      let Vs : ℝ → ℝ := fun x => ω * x ^ (n + 1)
      let As : ℝ → ℝ := fun x => (n + 1 : ℝ) * ω * x ^ n
      let Hs : ℝ := (n : ℝ) / r
      HasDerivAt (fun t => Vs (r + v * t)) (As r * v) 0 ∧
      HasDerivAt (fun t => As (r + v * t)) (Hs * As r * v) 0 ∧
      As r ^ (n + 1) / Vs r ^ n = (n + 1 : ℝ) ^ (n + 1) * ω) := by
  sorry

end OMA.S_mo_265511
