import Mathlib

/-!
# Finitely connected orientable surface: the plane and the disk

Source: https://mathoverflow.net/questions/393650, comment on the question (score 4; the
answer refers to its author as Francesco), asking whether the claim holds in genus 0.
Credit: @yhay81

The question asks for a proof that a finitely connected complete orientable Riemannian surface
(a compact orientable surface minus `k ≥ 1` points) is conformal to a compact Riemann surface
with `k` disks deleted. The comment answers that this fails in genus `0`: the sphere minus a
point is conformal to `ℂ`, the sphere minus a disk is conformal to the open unit disk `D`, and
`ℂ` and `D` are `C^∞`-equivalent but not conformally equivalent, since every holomorphic map
`ℂ → D` is bounded, hence constant by Liouville's theorem. This file states the two facts of
the comment about `ℂ` and `D`:

* every complex-differentiable `f : ℂ → ℂ` with values in `D = Metric.ball 0 1` is constant
  (so no holomorphic map `ℂ → D` is injective, and `ℂ` and `D` are not biholomorphic);
* there are mutually inverse maps `h : ℂ → D` and `k : D → ℂ` that are `C^∞` as maps of the
  underlying real manifolds (`ContDiff ℝ (⊤ : ℕ∞)` on `ℂ`, `ContDiffOn ℝ (⊤ : ℕ∞)` on `D`).

Not stated here: Riemannian surfaces, completeness, finite connectivity, the identification of
the punctured sphere with `ℂ` and of the sphere minus a closed disk with `D`, and the answer's
reading of the claim (a disk of radius `0` is allowed).
-/

namespace OMA.S_mo_393650

/-- Every holomorphic map `ℂ → D` is constant, and `ℂ` and `D` are `C^∞`-diffeomorphic. -/
theorem main :
    (∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ z, f z ∈ Metric.ball (0 : ℂ) 1) →
        ∀ z w, f z = f w) ∧
      ∃ h k : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) h ∧ ContDiffOn ℝ (⊤ : ℕ∞) k (Metric.ball 0 1) ∧
        (∀ z, h z ∈ Metric.ball (0 : ℂ) 1) ∧ (∀ z, k (h z) = z) ∧
        ∀ w ∈ Metric.ball (0 : ℂ) 1, h (k w) = w := by
  sorry

end OMA.S_mo_393650
