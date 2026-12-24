import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

/-!
# Comparing intrinsic and chart Bessel norms on a compact manifold
Source: https://mathoverflow.net/questions/436281
See https://mathoverflow.net/a/436394 for Ammann–Ionescu–Nistor and
Taylor, and https://mathoverflow.net/a/436387 on chart domains.

Use 1 < p < ∞, arbitrary real order, and a finite smooth partition with
supports compactly inside the charts. E is the smooth global core with
its Lᵖ norm and F the Euclidean Schwartz core with its Lᵖ norm. Aᵢ
localizes and transports using the partition. Bᵢ transports back after
a second cutoff identically one on the first support. The reconstruction
identity follows from the partition. J and D are respectively the powers
of (I-Δ_g) and (I-Δ) with exponent s/2.

We give the argument in the filtered operator calculus on the two cores.
The analytic inputs are the order of the powers (Seeley's complex powers
on the compact side), addition of orders under composition, and the Lᵖ
theorem for order zero. The off-diagonal entries are chart transfers:
measure order after identifying coordinates, with smooth kernels away
from the chart diagonal. For these Euclidean ends use rapidly decreasing
off-diagonal tails, as supplied by the Bessel multipliers with cutoffs.
In particular the transfers alone have order zero. No boundedness of
either Sobolev comparison map is assumed.

Conjugating one exchange matrix per chart supplies both estimates with
the same operator norm. We sum these bounds and obtain one constant for
both directions on the smooth functions in the question.
-/

open Finset

namespace OMA.S_mo_436281

theorem main : ∀ {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [Fintype ι]
    (J : ℝ → E →ₗ[ℂ] E) (D : ℝ → F →ₗ[ℂ] F)
    (A : ι → E →ₗ[ℂ] F) (B : ι → F →ₗ[ℂ] E)
    (P : ℝ → (E × F) →ₗ[ℂ] E × F) (T : ι → (E × F) →ₗ[ℂ] E × F)
    (ord : ℝ → Set ((E × F) →ₗ[ℂ] E × F)),
    (∀ x, ∑ i, B i (A i x) = x) →
    (∀ s x, J (-s) (J s x) = x) → (∀ s y, D (-s) (D s y) = y) →
    (∀ s x y, P s (x, y) = (J s x, D s y)) →
    (∀ i x y, T i (x, y) = (B i y, A i x)) →
    (∀ s, P s ∈ ord s) → (∀ i, T i ∈ ord 0) →
    (∀ a b, ∀ U ∈ ord a, ∀ V ∈ ord b, U.comp V ∈ ord (a + b)) →
    (∀ U ∈ ord 0, Continuous U) →
    ∀ s, ∃ C : ℝ, 0 < C ∧ ∀ x,
      (∑ i, ‖D s (A i x)‖) ≤ C * ‖J s x‖ ∧
      ‖J s x‖ ≤ C * ∑ i, ‖D s (A i x)‖ := by
  sorry

end OMA.S_mo_436281
