import Mathlib

/-!
# Weierstrass's elliptic function-type zeta function

Source: https://mathoverflow.net/questions/164427
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.

The question: for `z ∈ ℂ ∖ (ℤ + τℤ)` and `Re s > 2` consider `∑_{m,n ∈ ℤ} 1 / (z + m + nτ) ^ s`.
Asked: Specifically, is there a meromorphic/analytic continuation to all s and what is analytic/branch-cut
structure in z?  (The request for a name and a reference is bibliographic and is not stated.)

The power is the principal branch `Complex.cpow` (argument in `(-π, π]`), and `τ` is any non-real
complex number (so that `ℤ + τℤ` is a lattice).  The theorem `main` states, for every such `τ`:
* (0) for `z ∉ ℤ + τℤ` and `Re s > 2` the double series converges absolutely;
* (1) continuation in `s`: for every `z ∉ ℤ + τℤ` the function `s ↦ ∑ 1/(z+m+nτ)^s` (`Re s > 2`) is
  the restriction of an entire function of `s` (so it continues analytically to all `s`, without
  poles);
* (2) analytic structure in `z` (for `Re s > 2`): at a point `z ∉ ℤ + τℤ` the function
  `z ↦ ∑ 1/(z+m+nτ)^s` is analytic iff `s` is an integer or `z` lies off the horizontal lines
  `Im z ∈ (Im τ) ℤ`;
* (3) branch-cut structure: on such a line, i.e. `Im (z₀ + nτ) = 0`, with `x = Re (z₀ + nτ)`, the
  function is continuous from above and its limit from below is its value plus the jump
  `2 i sin (π s) ∑_{j ≥ 0} 1 / (fract (-x) + j) ^ s`.
-/

namespace OMA.S_mo_164427

open Complex Filter Topology

/-- The period lattice `ℤ + τℤ`. -/
def lattice (τ : ℂ) : Set ℂ := {w | ∃ m n : ℤ, w = m + n * τ}

/-- The Weierstrass-type zeta function `∑_{m,n ∈ ℤ} 1 / (z + m + nτ) ^ s`, with the principal branch
of the power (`Complex.cpow`). -/
noncomputable def latticeZeta (τ z s : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, 1 / (z + p.1 + p.2 * τ) ^ s

theorem main : ∀ τ : ℂ, τ.im ≠ 0 →
    -- (0) absolute convergence of the defining series for `Re s > 2`
    (∀ z : ℂ, z ∉ lattice τ → ∀ s : ℂ, 2 < s.re →
      Summable (fun p : ℤ × ℤ => ‖1 / (z + p.1 + p.2 * τ) ^ s‖)) ∧
    -- (1) analytic continuation to all `s`: an entire function
    (∀ z : ℂ, z ∉ lattice τ → ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      ∀ s : ℂ, 2 < s.re → G s = latticeZeta τ z s) ∧
    -- (2) analytic structure in `z`
    (∀ s : ℂ, 2 < s.re → ∀ z : ℂ, z ∉ lattice τ →
      (AnalyticAt ℂ (fun w => latticeZeta τ w s) z ↔
        ((∃ k : ℤ, s = k) ∨ ∀ n : ℤ, z.im ≠ n * τ.im))) ∧
    -- (3) the jump across the branch cuts
    (∀ s : ℂ, 2 < s.re → ∀ z₀ : ℂ, z₀ ∉ lattice τ → ∀ n : ℤ, (z₀ + n * τ).im = 0 →
      Tendsto (fun w => latticeZeta τ w s) (𝓝[{w | z₀.im ≤ w.im}] z₀)
          (𝓝 (latticeZeta τ z₀ s)) ∧
        Tendsto (fun w => latticeZeta τ w s) (𝓝[{w | w.im < z₀.im}] z₀)
          (𝓝 (latticeZeta τ z₀ s + 2 * I * Complex.sin (Real.pi * s) *
            ∑' j : ℕ, 1 / (((Int.fract (-(z₀ + n * τ).re) : ℝ) : ℂ) + j) ^ s))) := by
  sorry

end OMA.S_mo_164427
