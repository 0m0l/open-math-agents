import Mathlib

/-!
# Tate algebras of radius `r` over a non-archimedean field

Source: https://mathoverflow.net/q/198731 (question body and comment).

Let `K` be a field equipped with a non-archimedean (ultrametric) absolute value
`v : AbsoluteValue K ℝ` (meaning `v (a + b) ≤ max (v a) (v b)` for all `a b : K`), and let
`r : ℝ` satisfy `0 < r`. As recalled in the question body, the ring of analytic functions on the
closed non-archimedean disk of radius `r` over `K` is the Tate algebra
`T_r(K) = { ∑_{n ≥ 0} a_n X^n ∈ K⟦X⟧ | v(a_n) r^n → 0 as n → ∞ }`,
equipped with the Gauss norm `‖f‖_r = sup_n v(a_n) r^n`.

We state the fundamental properties of `T_r(K)` (including the trivial-valuation case explicitly
highlighted in the question's comment):
1. `T_r(K)` is a `K`-subalgebra of `PowerSeries K` containing `PowerSeries.X`.
2. For every `f ∈ T_r(K)`, the sequence `n ↦ v(coeff n f) * r^n` is bounded above and attains its
   supremum `‖f‖_r`; the Gauss norm is non-archimedean (`‖f + g‖_r ≤ max ‖f‖_r ‖g‖_r`), vanishes
   only at `0`, and is multiplicative (`‖f * g‖_r = ‖f‖_r * ‖g‖_r`, Gauss's lemma).
3. If `K` is complete for `v`, then `T_r(K)` is complete for the Gauss norm `‖·‖_r`.
4. If `v` is the trivial absolute value (`∀ a ≠ 0, v a = 1`), then `T_r(K) = K⟦X⟧` whenever
   `0 < r < 1`, while `T_r(K)` consists precisely of the polynomials `K[X]` whenever `1 ≤ r`.

We do not formalize the open question of defining relative non-archimedean disks and annuli over
general Huber (f-adic) rings or `Spa`.

Credit: @yhay81
-/

namespace OMA.S_mo_198731

universe u

theorem main : ∀ {K : Type u} [Field K] (v : AbsoluteValue K ℝ), (∀ a b : K, v (a + b) ≤ max (v a) (v b)) → ∀ {r : ℝ}, 0 < r → let inTate (f : PowerSeries K) : Prop := Filter.Tendsto (fun n : ℕ => v (PowerSeries.coeff n f) * r ^ n) Filter.atTop (nhds 0); let gaussNorm (f : PowerSeries K) : ℝ := ⨆ n : ℕ, v (PowerSeries.coeff n f) * r ^ n; inTate 0 ∧ inTate 1 ∧ (∀ c : K, inTate (PowerSeries.C c)) ∧ inTate PowerSeries.X ∧ (∀ f g : PowerSeries K, inTate f → inTate g → inTate (f + g) ∧ inTate (-f) ∧ inTate (f * g)) ∧ (∀ f : PowerSeries K, inTate f → BddAbove (Set.range fun n : ℕ => v (PowerSeries.coeff n f) * r ^ n) ∧ (∃ n : ℕ, gaussNorm f = v (PowerSeries.coeff n f) * r ^ n) ∧ 0 ≤ gaussNorm f ∧ (gaussNorm f = 0 ↔ f = 0)) ∧ (∀ f g : PowerSeries K, inTate f → inTate g → gaussNorm (f + g) ≤ max (gaussNorm f) (gaussNorm g) ∧ gaussNorm (f * g) = gaussNorm f * gaussNorm g) ∧ ((∀ a : ℕ → K, (∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ m ≥ N, v (a k - a m) < ε) → ∃ l : K, ∀ ε > 0, ∃ N, ∀ k ≥ N, v (a k - l) < ε) → ∀ f : ℕ → PowerSeries K, (∀ k, inTate (f k)) → (∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ m ≥ N, gaussNorm (f k - f m) < ε) → ∃ F : PowerSeries K, inTate F ∧ ∀ ε > 0, ∃ N, ∀ k ≥ N, gaussNorm (f k - F) < ε) ∧ ((∀ a : K, a ≠ 0 → v a = 1) → (r < 1 → ∀ f : PowerSeries K, inTate f) ∧ (1 ≤ r → ∀ f : PowerSeries K, inTate f ↔ ∃ p : Polynomial K, (p : PowerSeries K) = f)) := by sorry

end OMA.S_mo_198731
