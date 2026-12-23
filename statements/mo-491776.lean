import Mathlib

/-!
# How to apply Kolmogorov's continuity criterion to a Karhunen–Loève expansion
Source: https://mathoverflow.net/questions/491776

The final edit asks how continuity of the modification `G` gives a continuous representative
of the almost-sure spatial $L^2$ limit `F`. Almost surely the path of `G` itself represents `F`.
Our argument uses a jointly measurable version of `G`, Fubini, and uniqueness of limits in
measure. Hairer's comment describes the representative interpretation. Corollary 4.24 of
Hairer's *An Introduction to Stochastic PDEs* gives the Gaussian series context.
https://www.hairer.org/notes/SPDEs.pdf#page=26

The partial sums use the first `n` terms, indexed from zero. The measurable coefficients and
continuous summands include the Gaussian coefficients and Lipschitz summands in the post.
`hL2` is the almost-sure convergence in the first display of the edit, using spatial Lebesgue
measure. `hPoint` is its second display, with a potentially different probability-null set for
each fixed `x`. `hCont` is the almost-sure trajectory continuity stated in the same paragraph.
With these facts given, Gaussianity, the summability bounds and convergence in the outer
Bochner $L^2$ space are unnecessary for the identification. The conclusion gives a continuous
function agreeing with the whole path of `G` and mapping to the class `F` under `toLp`.
The earlier questions about establishing convergence and regularity are outside this claim.
-/

namespace OMA.S_mo_491776

open Filter MeasureTheory
open scoped Topology unitInterval

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (η : ℕ → Ω → ℝ) (hη : ∀ i, Measurable (η i))
    (f : ℕ → C(I, ℝ))
    (F : Ω → Lp ℝ 2 (volume : Measure I)) (G : Ω → I → ℝ)
    (hL2 : ∀ᵐ ω ∂P,
      Tendsto (fun n => ContinuousMap.toLp 2 (volume : Measure I) ℝ
        (∑ i ∈ Finset.range n, η i ω • f i)) atTop (𝓝 (F ω)))
    (hPoint : ∀ x : I, ∀ᵐ ω ∂P,
      Tendsto (fun n => ∑ i ∈ Finset.range n, η i ω * f i x) atTop (𝓝 (G ω x)))
    (hCont : ∀ᵐ ω ∂P, Continuous (G ω)),
    ∀ᵐ ω ∂P, ∃ g : C(I, ℝ),
      ContinuousMap.toLp 2 (volume : Measure I) ℝ g = F ω ∧
      ∀ x : I, g x = G ω x := by
  sorry

end OMA.S_mo_491776
