import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Maps.Basic
import Mathlib.Order.Filter.Finite

/-!
Question about holes on normalizing a small deformation of a reduced
curve singularity. Work with the transverse link on the fixed sphere.
The link projection f is closed (proper by compactness of the sphere).
Near each central link point, transverse smooth coordinates give arbitrarily
small open boxes whose nearby slices are nonempty connected arcs.
This is a point-local hypothesis only, not a trivialization of the link.
The sets W are disjoint open neighborhoods of its n central circles.
We prove the entire nearby link is covered by the same neighborhoods, each
containing exactly one connected component. Thus no new boundary circles
appear. Normalization leaves the smooth link unchanged.

Finally for c normalized pieces having total genus g the surface Euler
characteristic is 2c-2g-b with b boundary circles. Each piece meets the
boundary (no compact positive-dimensional curve inside a ball), so c ≤ b.
The n central discs have Euler characteristic n. We give every possibility
for a change by at most two. A drop by two joins two discs into an annulus
or gives a disc genus one; it cannot be a drop by one.
-/

namespace OMA.S_mo_72764
open Filter Topology
variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]

def slice (f : X → T) (W : Set X) (t : T) : Set X := W ∩ f ⁻¹' {t}

def LocalArcs (f : X → T) (o : T) : Prop :=
  ∀ x, f x = o → ∀ W : Set X, IsOpen W → x ∈ W →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ ∀ᶠ t in 𝓝 o, IsConnected (slice f U t)

def chi (c g b : ℕ) : ℤ := 2*(c : ℤ) - 2*(g : ℤ) - b

theorem main :
    ∀ {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
      (f : X → T) (o : T) (n : ℕ) (W : Fin n → Set X),
    Continuous f → IsClosedMap f → LocalArcs f o →
    (∀ i, IsOpen (W i)) → (∀ i j x, x ∈ W i → x ∈ W j → i = j) →
    (∀ x, f x = o → ∃ i, x ∈ W i) →
    (∀ i, IsConnected (slice f (W i) o)) →
    ∀ᶠ t in 𝓝 o,
      (∀ x, f x = t → ∃ i, x ∈ W i) ∧
      (∀ i, IsConnected (slice f (W i) t)) ∧
      (∀ i, ∀ x ∈ slice f (W i) t, connectedComponentIn (f ⁻¹' {t}) x = slice f (W i) t) ∧
      (∀ c g : ℕ, c ≤ n → (n : ℤ) - chi c g n ≤ 2 →
        (c = n ∧ g = 0 ∧ chi c g n = n) ∨
        (c + 1 = n ∧ g = 0 ∧ chi c g n = (n : ℤ) - 2) ∨
        (c = n ∧ g = 1 ∧ chi c g n = (n : ℤ) - 2)) := by
  sorry

end OMA.S_mo_72764
