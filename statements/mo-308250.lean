import Mathlib

/-!
# The reverse function of a line graph

Source: https://mathoverflow.net/questions/308250

The related question claims that every function f : X × X → Y, where each of
X and Y is one of the naturals, integers, rationals, or reals, has a reverse
function f*. Its value at (x,y) is the ordinate of the unique point where
the line through (f(x,y),0) and (x,y) crosses the y-axis.

All coordinates are embedded in the real plane. The line uses a real parameter
without bounds. Its defining points must be distinct, and the intercept is
real, even when the original function takes values in a smaller number system.
-/

namespace OMA.S_mo_308250

/-- The four number systems of the post, as subsets of the real line. -/
def NumberSystems : Set (Set ℝ) :=
  {Set.range (fun n : ℕ => (n : ℝ)), Set.range (fun n : ℤ => (n : ℝ)),
    Set.range (fun q : ℚ => (q : ℝ)), Set.univ}

/-- The line through the distinct points (a,0) and (x,y) contains (0,z). -/
def IsIntercept (x y a z : ℝ) : Prop :=
  (x, y) ≠ (a, 0) ∧ ∃ t : ℝ, a + t * (x - a) = 0 ∧ t * y = z

theorem main :
    ∀ (X Y : Set ℝ), X ∈ NumberSystems → Y ∈ NumberSystems →
      ∀ f : X → X → Y, ∃ reverse : X → X → ℝ,
        ∀ x y : X,
          IsIntercept x.val y.val (f x y).val (reverse x y) ∧
          ∀ z : ℝ, IsIntercept x.val y.val (f x y).val z → z = reverse x y := by
  sorry

end OMA.S_mo_308250
