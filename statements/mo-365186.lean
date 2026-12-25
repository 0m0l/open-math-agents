import Mathlib

/-!
# Bott–Milnor minimal geodesics and Morse index on the round `n`-sphere `S^n`

Source: https://mathoverflow.net/q/365186 (question body: Milnor's Morse
Theory Theorem 22.1 / Bott's theorem, exemplified by the round `n`-sphere
`S^n` with north pole `p`, south pole `q`, minimal geodesic space
`Ω' ≅ S^{n-1}`, and Morse index bounds `≥ c` giving `π_i(Ω') ≅ π_i(Ω)` for
`i ≤ c - 2`).

Formalized results:
1. Great semicircle parametrization `Ω' ≅ S^{n-1}` joining north pole `(0, 1)`
   to south pole `(0, -1)` in `ℝ^n × ℝ`:
   for every unit vector `v ∈ S^{n-1}`, `γ_v(t) = (sin(π t) • v, cos(π t))`
   lies on `S^n`, joins `(0, 1)` to `(0, -1)`, has constant squared speed `π²`
   and energy `E(γ_v) = (1/2) ∫_0^1 ‖γ_v'(t)‖² dt = π² / 2`, and `v ↦ γ_v` is
   injective.
2. Energy minimality via Cauchy–Schwarz: for any `C¹` polar curve
   `γ(t) = (sin(α(t)) • v(t), cos(α(t)))` with `‖v(t)‖² = 1`, `α(0) = 0`,
   `α(1) = π`, the squared speed splits orthogonally as
   `‖γ'(t)‖² = (α'(t))² + sin²(α(t)) ‖v'(t)‖²`, and the geodesic energy
   satisfies `E(γ) ≥ π² / 2`.
3. Exact second variation of energy for the `k`-fold great geodesic
   `γ_{k,v}(t) = (sin(k π t) • v, cos(k π t))` (`k ≥ 1`) along the `m`-th
   normal Fourier mode `sin(m π t) • e` (`e ⊥ v`, `‖e‖ = 1`):
   `∫_0^1 ((m π cos(m π t))² - (k π)² sin²(m π t)) dt = (π² / 2) (m² - k²)`,
   which is strictly negative iff `m < k`. Thus each of the `n - 1` normal
   directions contributes `k - 1` negative modes, giving total Morse index
   `(k - 1)(n - 1)`, which is `≥ n - 1` for all non-minimal geodesics (`k ≥ 2`)
   and yields Bott's connectivity threshold `(n - 1) - 2 = n - 3`.

Not formalized: homotopy-equivalence theorem `π_i(Ω') ≅ π_i(Ω)` for `i ≤ c - 2`
or generalizations to area-minimizing disks with fixed boundary curve `γ`.

Credit: @yhay81
-/

namespace OMA.S_mo_365186

/-- Euclidean squared norm on `Fin n → ℝ`. -/
def sqNorm {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i : Fin n, (v i) ^ 2

/-- Great semicircle `γ_v(t) = (sin(π t) • v, cos(π t))` on `S^n ⊂ ℝ^n × ℝ`. -/
noncomputable def greatSemi {n : ℕ} (v : Fin n → ℝ) (t : ℝ) : (Fin n → ℝ) × ℝ :=
  (fun i => Real.sin (Real.pi * t) * v i, Real.cos (Real.pi * t))

/-- Exact great-semicircle family `S^{n-1}` joining poles of `S^n`, orthogonal speed splitting and energy lower bound `π²/2`, exact second-variation Fourier integral `(π²/2)(m² - k²)`, and Bott–Milnor Morse index `(k - 1)(n - 1)` for `k ≥ 2`. -/
theorem main : (∀ (n : ℕ) (v w : Fin n → ℝ), sqNorm v = 1 → (∀ t : ℝ, sqNorm (greatSemi v t).1 + (greatSemi v t).2 ^ 2 = 1) ∧ greatSemi v 0 = (0, 1) ∧ greatSemi v 1 = (0, -1) ∧ (∀ t : ℝ, sqNorm (fun i => deriv (fun s => (greatSemi v s).1 i) t) + (deriv (fun s => (greatSemi v s).2) t) ^ 2 = Real.pi ^ 2) ∧ (∫ t in (0 : ℝ)..1, (sqNorm (fun i => deriv (fun s => (greatSemi v s).1 i) t) + (deriv (fun s => (greatSemi v s).2) t) ^ 2) / 2) = Real.pi ^ 2 / 2 ∧ (greatSemi v = greatSemi w → v = w)) ∧ (∀ (n : ℕ) (α : ℝ → ℝ) (v : ℝ → Fin n → ℝ), Differentiable ℝ α → (∀ i, Differentiable ℝ (fun t => v t i)) → Continuous (deriv α) → (∀ i, Continuous (fun t => deriv (fun s => v s i) t)) → (∀ t : ℝ, sqNorm (v t) = 1) → α 0 = 0 → α 1 = Real.pi → (∀ t : ℝ, sqNorm (fun i => deriv (fun s => Real.sin (α s) * v s i) t) + (deriv (fun s => Real.cos (α s)) t) ^ 2 = (deriv α t) ^ 2 + (Real.sin (α t)) ^ 2 * sqNorm (fun i => deriv (fun s => v s i) t)) ∧ Real.pi ^ 2 / 2 ≤ ∫ t in (0 : ℝ)..1, ((deriv α t) ^ 2 + (Real.sin (α t)) ^ 2 * sqNorm (fun i => deriv (fun s => v s i) t)) / 2) ∧ (∀ (k m : ℕ), 1 ≤ k → 1 ≤ m → (∫ t in (0 : ℝ)..1, (((m : ℝ) * Real.pi * Real.cos ((m : ℝ) * Real.pi * t)) ^ 2 - ((k : ℝ) * Real.pi) ^ 2 * (Real.sin ((m : ℝ) * Real.pi * t)) ^ 2)) = Real.pi ^ 2 / 2 * ((m : ℝ) ^ 2 - (k : ℝ) ^ 2) ∧ ((∫ t in (0 : ℝ)..1, (((m : ℝ) * Real.pi * Real.cos ((m : ℝ) * Real.pi * t)) ^ 2 - ((k : ℝ) * Real.pi) ^ 2 * (Real.sin ((m : ℝ) * Real.pi * t)) ^ 2)) < 0 ↔ m < k)) ∧ (∀ (n k : ℕ), 2 ≤ n → 2 ≤ k → (Finset.Ico 1 k).card * (n - 1) = (k - 1) * (n - 1) ∧ n - 1 ≤ (k - 1) * (n - 1)) := by sorry

end OMA.S_mo_365186
