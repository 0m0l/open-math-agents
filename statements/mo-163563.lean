import Mathlib

/-!
# Nonarchimedean Haar integration on a discrete group

Source: https://mathoverflow.net/questions/163563
Credit: @strickvl

A function on a discrete group vanishes at infinity if it tends to zero along
the cofinite filter. Counting integration on this space has singleton mass
one. The last equivalence asks when a nonzero invariant family of singleton
masses can itself vanish at infinity, as required by the proposed global
tightness condition. No topology on the underlying group is needed to express
its discrete test functions.
-/

namespace OMA.S_mo_163563

open Filter Topology

def Vanishes {G K : Type*} [Zero K] [TopologicalSpace K] (f : G → K) : Prop :=
  Tendsto f cofinite (𝓝 0)

noncomputable def counting {G K : Type*} [NormedField K] (f : G → K) : K :=
  ∑' x, f x

theorem main : ∀ (G K : Type*) [Group G] [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [DecidableEq G],
    (∀ f : G → K, Vanishes f → HasSum f (counting f)) ∧
    (∀ f h : G → K, Vanishes f → Vanishes h →
      counting (fun x => f x + h x) = counting f + counting h) ∧
    (∀ (a : K) (f : G → K), Vanishes f → counting (fun x => a * f x) = a * counting f) ∧
    (∀ (g : G) (f : G → K), Vanishes f → counting (fun x => f (g*x)) = counting f) ∧
    (∀ g : G, counting (fun x => if x = g then (1 : K) else 0) = 1) ∧
    (∀ (f : G → K) (r : ℝ), Vanishes f → (∀ x, ‖f x‖ ≤ r) → ‖counting f‖ ≤ r) ∧
    (Finite G ↔ ∃ w : G → K, Vanishes w ∧ (∃ x, w x ≠ 0) ∧ ∀ g x, w (g*x) = w x) := by
  sorry

end OMA.S_mo_163563
