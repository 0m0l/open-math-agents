import Mathlib

/-!
# Why small inverse images retract to the fiber (MathOverflow 392364)

Take a nonnegative semialgebraic function on the compact projective target
with zero set {y}, for example squared Euclidean distance after a semialgebraic
embedding. Its pullback by f has zero set exactly the fiber. Apply the standard
triangulation theorem for *real-valued semialgebraic functions* on compact
sets to that pullback. This gives barycentric coordinates and a nonnegative
piecewise linear function, with vertex values w. No triangulation of the map
f and no retraction are assumed.

Below K is the downward closed family of faces. For all sufficiently small
positive e we construct a continuous strong deformation retraction of the
open sublevel onto the zero set. This sublevel is precisely the inverse image
of the corresponding open neighborhood on the target, so restriction gives
isomorphisms on cohomology in every degree by homotopy invariance. One may
shrink e also on the target to contract the local smooth stratum at y.
-/

namespace OMA.S_mo_392364

variable {ι : Type} [Fintype ι]

def point (K : Set (Set ι)) (x : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ {i | 0 < x i} ∈ K

noncomputable def height (w x : ι → ℝ) : ℝ := ∑ i, w i * x i

def low (K : Set (Set ι)) (w : ι → ℝ) (e : ℝ) (x : ι → ℝ) : Prop :=
  point K x ∧ height w x < e

theorem main : ∀ (ι : Type) [Fintype ι] (K : Set (Set ι)) (w : ι → ℝ),
    (∀ s ∈ K, ∀ r ⊆ s, r ∈ K) → (∀ i, 0 ≤ w i) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ →
      ∃ H : ℝ × (ι → ℝ) → (ι → ℝ),
        ContinuousOn H {p | low K w e p.2} ∧
        (∀ x, low K w e x → H (0,x) = x ∧ height w (H (1,x)) = 0) ∧
        (∀ x, low K w e x → ∀ t ∈ Set.Icc (0 : ℝ) 1, low K w e (H (t,x))) ∧
        (∀ x, point K x → height w x = 0 → ∀ t : ℝ, H (t,x) = x) := by
  sorry

end OMA.S_mo_392364
