import Mathlib

/-!
# Critical points of a strictly subharmonic function

https://mathoverflow.net/questions/442724 asks whether a smooth function with positive
constant Laplacian and the given boundary data can have a critical value above its
minimum, and whether its critical set must be connected. A single planar example
gives a higher critical value and a disconnected critical set.

The complex plane carries its standard Euclidean metric. The compact domain is the
closure of its connected interior. On the open neighborhood `V` it is the sublevel
`u ≤ 1`, with frontier the regular level `u = 1`. The inverse function theorem
gives smooth half-space charts there, so the domain is a smooth compact manifold
with boundary. The ambient smooth function restricts to a smooth function on the
domain, with the Euclidean Laplacian in Mathlib and critical points given by the
vanishing Fréchet derivative.

RBega2's comment suggests the thin-neck geometry. The question page has no posted
answer. The construction uses an explicit quartic polynomial.
-/

namespace OMA.S_mo_442724

open Set
open scoped ContDiff

theorem main :
    ∃ (M V : Set ℂ) (u : ℂ → ℝ) (A : ℝ),
      IsCompact M ∧ IsConnected (interior M) ∧ closure (interior M) = M ∧
      IsOpen V ∧ M = V ∩ {z | u z ≤ 1} ∧
      frontier M = V ∩ {z | u z = 1} ∧
      (∀ z ∈ frontier M, fderiv ℝ u z ≠ 0) ∧
      ContDiff ℝ ∞ u ∧ 0 < A ∧
      (∀ z ∈ M, 0 < u z ∧ u z ≤ 1) ∧
      (∀ z ∈ M, Laplacian.laplacian u z = A) ∧
      (∃ p ∈ M, ∃ q ∈ M, fderiv ℝ u p = 0 ∧ fderiv ℝ u q = 0 ∧
        IsLeast (u '' M) (u p) ∧ u p < u q) ∧
      ¬ IsConnected {z ∈ M | fderiv ℝ u z = 0} := by
  sorry

end OMA.S_mo_442724
