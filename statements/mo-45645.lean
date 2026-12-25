import Mathlib

/-!
# Convexity Bound for L(1) and Cauchy Derivative Bounds

Source: https://mathoverflow.net/questions/45645 (comment by Will Sawin sketching
Phragmen-Lindelof convexity on `1/2 <= Re s <= 3/2` giving `|L(1)| <= N^{1/4} * (log N)^k`
and Cauchy derivative estimates introducing a factor of `log N` per derivative).

This statement formalizes both exact complex-analytic inequalities:
1. **Phragmen-Lindelof convexity bound (Three-Lines Theorem):**
   for any `f : ℂ → ℂ` holomorphic on `1/2 < Re z < 3/2` and continuous on the
   closed strip with sub-double-exponential growth, if `‖f z‖ ≤ M_L` on `Re z = 1/2`
   and `‖f z‖ ≤ M_R` on `Re z = 3/2` (with `0 < M_L, 0 < M_R`), then for every `z`
   in the closed strip,
   `‖f z‖ ≤ M_L ^ ((3/2 - z.re)) * M_R ^ ((z.re - 1/2))`.
2. **Elliptic L(1) convexity specialization:**
   when `M_L = Real.sqrt N * (Real.log N)^k` and `M_R = (Real.log N)^k` (for `N > 1`),
   at `z = 1` we obtain `‖f 1‖ ≤ N ^ (1/4 : ℝ) * (Real.log N)^k`.
3. **Cauchy derivative bound at `s = 1`:**
   for any `f : ℂ → ℂ` holomorphic on `ball 1 R` and continuous on `closedBall 1 R`
   with `‖f z‖ ≤ B` on `sphere 1 R`, `‖iteratedDeriv m f 1‖ ≤ m! * B / R ^ m`.
   In particular, for `R = 1 / Real.log N` (with `N > 1`),
   `‖iteratedDeriv m f 1‖ ≤ m! * B * (Real.log N) ^ m`.

What is not formalized: modularity/analytic continuation of `L(E, s)` or Lang's
regulator conjecture.

Credit: @yhay81
-/

namespace OMA.S_mo_45645

theorem main : (∀ (f : ℂ → ℂ) (ML MR : ℝ), 0 < ML → 0 < MR → DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ)) → (∃ c < Real.pi, ∃ B : ℝ, Asymptotics.IsBigO (Filter.comap (fun z : ℂ ↦ |z.im|) Filter.atTop ⊓ Filter.principal (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ))) f (fun z ↦ Real.exp (B * Real.exp (c * |z.im|)))) → (∀ z : ℂ, z.re = 1 / 2 → ‖f z‖ ≤ ML) → (∀ z : ℂ, z.re = 3 / 2 → ‖f z‖ ≤ MR) → ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 3 / 2 → ‖f z‖ ≤ ML ^ (3 / 2 - z.re) * MR ^ (z.re - 1 / 2)) ∧ (∀ (f : ℂ → ℂ) (N : ℝ) (k : ℕ), 1 < N → DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ)) → (∃ c < Real.pi, ∃ B : ℝ, Asymptotics.IsBigO (Filter.comap (fun z : ℂ ↦ |z.im|) Filter.atTop ⊓ Filter.principal (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ))) f (fun z ↦ Real.exp (B * Real.exp (c * |z.im|)))) → (∀ z : ℂ, z.re = 1 / 2 → ‖f z‖ ≤ Real.sqrt N * Real.log N ^ k) → (∀ z : ℂ, z.re = 3 / 2 → ‖f z‖ ≤ Real.log N ^ k) → ‖f 1‖ ≤ N ^ (1 / 4 : ℝ) * Real.log N ^ k) ∧ (∀ (f : ℂ → ℂ) (N B : ℝ) (m : ℕ), 1 < N → DiffContOnCl ℂ f (Metric.ball 1 (1 / Real.log N)) → (∀ z ∈ Metric.sphere (1 : ℂ) (1 / Real.log N), ‖f z‖ ≤ B) → ‖iteratedDeriv m f 1‖ ≤ (m.factorial : ℝ) * B * Real.log N ^ m) := by sorry

end OMA.S_mo_45645
