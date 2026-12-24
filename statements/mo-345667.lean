import Mathlib

/-!
# Local toric cones, valuations on formal power series, and trivial-valuation tropical hypersurfaces

Source: https://mathoverflow.net/q/345667 (question body).

In the question body, the author considers the ring of formal Laurent/power series over a valued
field `K` and remarks that:
1. A necessary condition for a fan (collection of cones in `ℝ^m`) to define a local toric variety
   (so that the coordinate functions `x_1, ..., x_m` are regular, with no poles near `0`) is that
   its support lies in `(ℝ_{≥ 0})^m`.
2. Over a field `K` with the trivial valuation, the tropicalization of a hypersurface should be a
   fan (a union of closed cones invariant under positive scaling).

We formalize all three core algebraic-geometric facts for any `m : ℕ` and field `K`:
1. **Dual-cone characterization of local toric cones:** For any subset `σ ⊆ (Fin m → ℝ)`, letting
   `σ^∨ = { u : Fin m → ℝ | ∀ w ∈ σ, 0 ≤ ∑ i, u i * w i }` and letting
   `K[σ^∨ ∩ ℤ^m] ⊆ AddMonoidAlgebra K (Fin m → ℤ)` be the `K`-subalgebra spanned by monomials
   `single u 1` with `u ∈ σ^∨ ∩ ℤ^m`, we have
   `(∀ w ∈ σ, ∀ i, 0 ≤ w i) ↔ (∀ i, Pi.single i (1 : ℝ) ∈ σ^∨) ↔ (∀ i, AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : K) ∈ K[σ^∨ ∩ ℤ^m])`.
   In particular, for a family `F` of cones, `⋃ σ ∈ F, σ ⊆ (ℝ_{≥ 0})^m` iff every coordinate
   function `x_i` belongs to `K[σ^∨ ∩ ℤ^m]` for every `σ ∈ F`.
2. **Non-negative weight valuations on `MvPowerSeries (Fin m) K`:** For a weight `w : Fin m → ℝ`,
   every nonzero formal power series `f ∈ MvPowerSeries (Fin m) K` admits a `w`-minimal exponent
   `u ∈ f.support` with `0 ≤ ∑ i, (u i : ℝ) * w i` iff `∀ i, 0 ≤ w i` (and when `∀ i, 0 ≤ w i`,
   the resulting weight valuation `val_w` satisfies `val_w (f + g) ≥ min (val_w f) (val_w g)` and
   `val_w (f * g) = val_w f + val_w g` for nonzero `f, g`).
3. **Trivial-valuation tropical hypersurface as a finite union of closed convex cones:** For any
   nonzero Laurent polynomial `f ∈ AddMonoidAlgebra K (Fin m → ℤ)`, the corner locus
   `Trop(f) = { w : Fin m → ℝ | ∃ u₁ ∈ f.support, ∃ u₂ ∈ f.support, u₁ ≠ u₂ ∧ ⟨u₁, w⟩ = ⟨u₂, w⟩ ∧ ∀ u ∈ f.support, ⟨u₁, w⟩ ≤ ⟨u, w⟩ }`
   is closed, closed under scaling by `c > 0`, equals a finite union of closed convex cones, and is
   empty iff `f.support.card = 1`.

We do not formalize the open question asking for a general literature/theory of local toric
varieties over `K((x_1, ..., x_m))` or compactifications of subsets of `Spec K((x_1, ..., x_m))`.

Credit: @yhay81
-/

namespace OMA.S_mo_345667

universe u

theorem main : ∀ (m : ℕ) {K : Type u} [Field K], let dotR (u w : Fin m → ℝ) : ℝ := ∑ i : Fin m, u i * w i; let dotZ (u : Fin m → ℤ) (w : Fin m → ℝ) : ℝ := ∑ i : Fin m, (u i : ℝ) * w i; let dotN (u : Fin m →₀ ℕ) (w : Fin m → ℝ) : ℝ := ∑ i : Fin m, (u i : ℝ) * w i; let dualCone (σ : Set (Fin m → ℝ)) : Set (Fin m → ℝ) := {u | ∀ w ∈ σ, 0 ≤ dotR u w}; let toricAlg (σ : Set (Fin m → ℝ)) : Subalgebra K (AddMonoidAlgebra K (Fin m → ℤ)) := Algebra.adjoin K ((fun u : Fin m → ℤ => AddMonoidAlgebra.single u (1 : K)) '' {u | (fun i => (u i : ℝ)) ∈ dualCone σ}); let trop (f : AddMonoidAlgebra K (Fin m → ℤ)) : Set (Fin m → ℝ) := {w | ∃ u₁ ∈ f.coeff.support, ∃ u₂ ∈ f.coeff.support, u₁ ≠ u₂ ∧ dotZ u₁ w = dotZ u₂ w ∧ ∀ u ∈ f.coeff.support, dotZ u₁ w ≤ dotZ u w}; (∀ σ : Set (Fin m → ℝ), ((∀ w ∈ σ, ∀ i : Fin m, 0 ≤ w i) ↔ (∀ i : Fin m, Pi.single i (1 : ℝ) ∈ dualCone σ)) ∧ ((∀ i : Fin m, Pi.single i (1 : ℝ) ∈ dualCone σ) ↔ (∀ i : Fin m, AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : K) ∈ toricAlg σ))) ∧ (∀ w : Fin m → ℝ, (∀ i : Fin m, 0 ≤ w i) ↔ (∀ f : MvPowerSeries (Fin m) K, f ≠ 0 → ∃ u : Fin m →₀ ℕ, MvPowerSeries.coeff u f ≠ 0 ∧ 0 ≤ dotN u w ∧ ∀ u' : Fin m →₀ ℕ, MvPowerSeries.coeff u' f ≠ 0 → dotN u w ≤ dotN u' w)) ∧ (∀ w : Fin m → ℝ, (∀ i : Fin m, 0 ≤ w i) → ∀ f g : MvPowerSeries (Fin m) K, f ≠ 0 → g ≠ 0 → let val (h : MvPowerSeries (Fin m) K) : ℝ := ⨅ u : {u : Fin m →₀ ℕ // MvPowerSeries.coeff u h ≠ 0}, dotN u.1 w; val (f * g) = val f + val g ∧ (f + g ≠ 0 → min (val f) (val g) ≤ val (f + g))) ∧ (∀ f : AddMonoidAlgebra K (Fin m → ℤ), f ≠ 0 → IsClosed (trop f) ∧ (∀ c : ℝ, 0 < c → ∀ w ∈ trop f, c • w ∈ trop f) ∧ (∃ (s : Finset (Set (Fin m → ℝ))), (∀ C ∈ s, IsClosed C ∧ Convex ℝ C ∧ ∀ c : ℝ, 0 ≤ c → ∀ w ∈ C, c • w ∈ C) ∧ trop f = ⋃ C ∈ s, C) ∧ (trop f = ∅ ↔ f.coeff.support.card = 1)) := by sorry

end OMA.S_mo_345667
