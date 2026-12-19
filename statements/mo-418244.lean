import Mathlib

/-!
# A plane ray which limits onto itself

Source: https://mathoverflow.net/questions/418244
Asker: D.S. Lipham
Credit: @evnsnclr

The question asks whether every plane ray that limits onto itself is indecomposable.

* The opening sentence defines a ray as the image of a continuous injective map
  from the half-line. The domain is the subtype of nonnegative reals, including zero.
  The next sentence puts the ray in the real plane, represented by the product of
  two copies of the reals with the product topology. The ray is the range of the map.
* In the sentence defining self-limitation, each point of the range has its own
  sequence of parameters indexed by the natural numbers. The parameters tend
  to positive infinity in the order on the half-line, and their images tend to
  the given point in the plane.
* The sentence defining indecomposability requires a connected space that cannot
  be covered by two proper closed connected subsets. The space here is the
  range subtype, so closedness and connectedness use the topology of the ray.
  Properness means each subset differs from the whole ray.

The final paragraph offers nowhere density as an optional assumption. The
displayed question quantifies over every plane ray that limits onto itself.

Controls: for the straight ray t ↦ (t, 0), the sampled parameters 2, 10, and 100
stay at least distance 1 from the image points at 0, 1/2, and 1. On the sample
0, 1/2, 1, 3/2, 2, the two pieces defined by t ≤ 1 and 1 ≤ t cover the sample,
share the endpoint 1, and each omits a point from the other piece.
-/

namespace OMA.S_mo_418244

abbrev HalfLine := ↥(Set.Ici (0 : ℝ))

def LimitsOntoItself (f : HalfLine → ℝ × ℝ) : Prop :=
  ∀ x ∈ Set.range f, ∃ a : ℕ → HalfLine,
    Filter.Tendsto a Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun n => f (a n)) Filter.atTop (nhds x)

def Indecomposable (X : Type*) [TopologicalSpace X] : Prop :=
  ConnectedSpace X ∧
    ¬ ∃ A B : Set X,
      A ≠ Set.univ ∧ B ≠ Set.univ ∧
      IsClosed A ∧ IsClosed B ∧ IsConnected A ∧ IsConnected B ∧
      A ∪ B = Set.univ

theorem main :
    ∀ f : HalfLine → ℝ × ℝ, Continuous f → Function.Injective f →
      LimitsOntoItself f → Indecomposable ↥(Set.range f) := by
  sorry

end OMA.S_mo_418244
