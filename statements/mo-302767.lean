import Mathlib

namespace OMA.S_mo_302767

open scoped ContDiff

abbrev E := EuclideanSpace ℝ (Fin 4)

-- Each oriented component is parametrized once per unit period in the unit 3-sphere.
def IsLink {m : ℕ} (L : Fin m → ℝ → E) : Prop :=
  (∀ i, ContDiff ℝ ∞ (L i)) ∧
  (∀ i t, ‖L i t‖ = 1 ∧ deriv (L i) t ≠ 0) ∧
  ∀ i j s t, L i s = L j t ↔ i = j ∧ ∃ k : ℤ, s - t = (k : ℝ)

-- The regular equation f = 0 coorients the surface, and g = 0 marks its boundary.
-- Such defining functions can be extended from a collar and tubular neighborhood
-- by making g positive outside the neighborhood. The closed subset of S³ is compact.
def surface (f g : E → ℝ) : Set E :=
  {x | ‖x‖ = 1 ∧ f x = 0 ∧ g x ≤ 0}

-- Positive frame in radial, surface normal, outward conormal, boundary tangent order.
def positiveBoundary (f g : E → ℝ) (x v : E) : Prop :=
  0 < Matrix.det (fun i j : Fin 4 => ![x, gradient f x, gradient g x, v] i j)

def Seifert {m : ℕ} (L : Fin m → ℝ → E) (f g : E → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
  (∀ x ∈ surface f g, LinearIndependent ℝ ![x, gradient f x]) ∧
  {x ∈ surface f g | g x = 0} = ⋃ i, Set.range (L i) ∧
  (∀ i t, positiveBoundary f g (L i t) (deriv (L i) t)) ∧
  (∀ x ∈ surface f g, ∃ i, L i 0 ∈ connectedComponentIn (surface f g) x)

-- The partition records which link components lie on the same connected surface.
def samePart {m : ℕ} (L : Fin m → ℝ → E) (f g : E → ℝ) (i j : Fin m) : Prop :=
  L j 0 ∈ connectedComponentIn (surface f g) (L i 0)

-- Does every link admit a Seifert surface whose partition refines every realizable one?
theorem main : ∀ (m : ℕ) (L : Fin m → ℝ → E), IsLink L →
    ∃ f g, Seifert L f g ∧
      ∀ p q, Seifert L p q → ∀ i j, samePart L f g i j → samePart L p q i j := by sorry

end OMA.S_mo_302767
