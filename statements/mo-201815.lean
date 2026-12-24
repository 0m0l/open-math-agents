import Mathlib

/-!
# Scaling invariance, uniform ball bounds, and singular radial solutions for -Δu = u^p / |x|²

Source: https://mathoverflow.net/q/201815 (rescaling hint from Davila–Peral Lemma 2.2 in the
question body for `-Δu = u^p / |x|²` in `Ω ⊂ ℝ^N` with `N ≥ 3`, `1 < p < (N + 2)/(N - 2)` and
`0 ∈ ∂Ω`, and conic polar-coordinate remark in the answer score 2).

The question considers positive solutions of the Hardy-type singular elliptic equation
`-Δu = u^p / |x|²` in `Ω ⊂ ℝ^N` (`N ≥ 3`, `1 < p < (N + 2)/(N - 2)`), recalling the Davila–Peral
rescaling `v(y) = u(x₀ + r y)` with `r = |x₀| / 2`, which satisfies
`-Δv(y) = (r² / |x₀ + r y|²) v(y)^p`.

Using the Euclidean squared norm `normSq x = ∑ i : Fin N, (x i)²` and coordinate Laplacian
`lap u x = ∑ i : Fin N, deriv (deriv (fun s => u (Function.update x i s))) (x i)`, we formalize
four exact results:
1. Local rescaling and sharp uniform weight bounds: for every `x₀ ≠ 0`, `r = √(normSq x₀) / 2`,
   and `C²` function `u : (Fin N → ℝ) → ℝ`, the rescaled function `v(y) = u(x₀ + r • y)` satisfies
   `-lap v y = (r² / normSq (x₀ + r • y)) * (v y)^p` whenever
   `-lap u (x₀ + r • y) = (u (x₀ + r • y))^p / normSq (x₀ + r • y)`.
   Moreover, for every `y ∈ ℝ^N` with `normSq y < 1`, the weight obeys the sharp universal bounds
   `1 / 9 < r² / normSq (x₀ + r • y) < 1` (equivalently `4 / 9 < |x₀|² / |x₀ + r y|² < 4`,
   independent of `x₀` and `N`).
2. Exact zero-weight scaling invariance of `-Δu = u^p / |x|²` vs Lane–Emden scaling: for every
   `r > 0` and `C²` function `u`, `w(y) = u(r • y)` preserves `-lap u = u^p / normSq` (and for
   nonnegative `C²` `u`, `w₁(y) = r^{2/(p-1)} u(r • y)` preserves `-lap u = u^p`).
3. Singular radial Hardy-operator solutions: for every `N ≥ 3` and `α : ℝ`, the radial power
   `U(x) = (√(normSq x))^(-α)` satisfies `-lap U x = α * (N - 2 - α) * U x / normSq x` for all
   `x ≠ 0`, with sharp Hardy coefficient bound `α * (N - 2 - α) ≤ (N - 2)² / 4` (attained iff
   `α = (N - 2) / 2`).
4. Singular radial Lane–Emden solution and exponent dichotomy: for `N ≥ 3` and
   `p > N / (N - 2)`, `α = 2 / (p - 1)` and `C = (α * (N - 2 - α))^(1/(p-1)) > 0` make
   `U(x) = C * (√(normSq x))^(-α)` solve `-lap U x = (U x)^p` on `ℝ^N \ {0}`; and for `p > 1`,
   `p < (N + 2) / (N - 2) ↔ N < 2α + 2` and `(N + 2) / (N - 2) < p ↔ 2α + 2 < N`.

What is not stated: the Gidas–Spruck a priori bound, weak `H¹₀(Ω)` existence theory, or the
full Kondratiev conic asymptotic expansion `u(x) ~ ∑ r^k u_k(θ)` from the answer.

Credit: @yhay81
-/

namespace OMA.S_mo_201815

theorem main :
    (∀ (N : ℕ),
      let normSq : (Fin N → ℝ) → ℝ := fun x => ∑ i, (x i) ^ 2;
      let lap : ((Fin N → ℝ) → ℝ) → (Fin N → ℝ) → ℝ :=
        fun u x => ∑ i, deriv (deriv (fun s => u (Function.update x i s))) (x i);
      -- 1. Davila–Peral rescaling PDE and sharp universal weight bounds 1/9 < r²/|x₀+ry|² < 1 on |y| < 1.
      (∀ (p : ℝ) (u : (Fin N → ℝ) → ℝ) (x₀ y : Fin N → ℝ),
        x₀ ≠ 0 →
        ContDiffAt ℝ (2 : ℕ) u (x₀ + (Real.sqrt (normSq x₀) / 2) • y) →
        let r : ℝ := Real.sqrt (normSq x₀) / 2;
        let v : (Fin N → ℝ) → ℝ := fun z => u (x₀ + r • z);
        -lap u (x₀ + r • y) = (u (x₀ + r • y)) ^ p / normSq (x₀ + r • y) →
        -lap v y = (r ^ 2 / normSq (x₀ + r • y)) * (v y) ^ p) ∧
      (∀ (x₀ y : Fin N → ℝ),
        x₀ ≠ 0 → normSq y < 1 →
        let r : ℝ := Real.sqrt (normSq x₀) / 2;
        (1 / 9 : ℝ) < r ^ 2 / normSq (x₀ + r • y) ∧
        r ^ 2 / normSq (x₀ + r • y) < 1) ∧
      -- 2. Scale invariance of -Δu = u^p / |x|² under u(ry), and of -Δu = u^p under r^{2/(p-1)} u(ry).
      (∀ (p r : ℝ) (u : (Fin N → ℝ) → ℝ) (y : Fin N → ℝ),
        0 < r →
        ContDiffAt ℝ (2 : ℕ) u (r • y) →
        let w : (Fin N → ℝ) → ℝ := fun z => u (r • z);
        -lap u (r • y) = (u (r • y)) ^ p / normSq (r • y) →
        -lap w y = (w y) ^ p / normSq y) ∧
      (∀ (p r : ℝ) (u : (Fin N → ℝ) → ℝ) (y : Fin N → ℝ),
        1 < p → 0 < r →
        0 ≤ u (r • y) →
        ContDiffAt ℝ (2 : ℕ) u (r • y) →
        let w : (Fin N → ℝ) → ℝ := fun z => r ^ (2 / (p - 1)) * u (r • z);
        -lap u (r • y) = (u (r • y)) ^ p →
        -lap w y = (w y) ^ p) ∧
      -- 3. Singular radial Hardy-operator solutions and sharp Hardy constant (N-2)²/4.
      (∀ (α : ℝ),
        3 ≤ N →
        (∀ x : Fin N → ℝ, x ≠ 0 →
          let U : (Fin N → ℝ) → ℝ := fun z => (Real.sqrt (normSq z)) ^ (-α);
          -lap U x = α * ((N : ℝ) - 2 - α) * U x / normSq x) ∧
        α * ((N : ℝ) - 2 - α) ≤ ((N : ℝ) - 2) ^ 2 / 4 ∧
        (α * ((N : ℝ) - 2 - α) = ((N : ℝ) - 2) ^ 2 / 4 ↔ α = ((N : ℝ) - 2) / 2)) ∧
      -- 4. Singular radial Lane–Emden solution U(x) = C |x|^{-α} and exponent dichotomy.
      (∀ (p : ℝ),
        3 ≤ N → (N : ℝ) / ((N : ℝ) - 2) < p →
        let α : ℝ := 2 / (p - 1);
        let C : ℝ := (α * ((N : ℝ) - 2 - α)) ^ (1 / (p - 1));
        let U : (Fin N → ℝ) → ℝ := fun x => C * (Real.sqrt (normSq x)) ^ (-α);
        0 < C ∧ ∀ x : Fin N → ℝ, x ≠ 0 →
          0 < U x ∧ -lap U x = (U x) ^ p) ∧
      (∀ (p : ℝ),
        3 ≤ N → 1 < p →
        let α : ℝ := 2 / (p - 1);
        (p < ((N : ℝ) + 2) / ((N : ℝ) - 2) ↔ (N : ℝ) < 2 * α + 2) ∧
        (((N : ℝ) + 2) / ((N : ℝ) - 2) < p ↔ 2 * α + 2 < (N : ℝ)))) := by
  sorry

end OMA.S_mo_201815
