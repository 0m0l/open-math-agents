import Mathlib

/-!
# Complements of unknotted tori (higher dimensions)

Source: https://mathoverflow.net/questions/210477
Credit: @bufoproover

The standard unknotted 2-torus gives the Heegaard splitting of S³ into two
solid tori. In S⁴ the standard unknotted 3-torus bounds D² × T², and the other
closed side is the Montesinos twin: a regular neighborhood of two 2-spheres
meeting transversely at two points with opposite intersection signs.

What is the higher-dimensional analogue of the Montesinos twin? Give an
explicit description, for example by a handle decomposition, of the topology
of both connected components of S^{n+1} minus an unknotted T^n.

Here T^n means a product of n circles, and the uniform statement uses n = k + 2
for k ≥ 0, including the two known cases. We use the source author's recursive
convention: embed the preceding torus in the equator and take the boundary of
a tubular neighborhood in the next sphere. The seed is the equatorial circle
in S². In the cubical sphere model, `wall j` has zero set T^{j+1}. The next
tube is the product of a collar in the equator and an interval in the last
coordinate, each of half-width 2^{−(j+1)}. Corners are allowed, since the
classification is up to homeomorphism. An unknotted image is any ambient
homeomorphic image of this representative.

The explicit models are for the open components, not their closures. One is
T^{n−1} times the open 2-disk. The other is formed from two copies of the
closed (n+1)-disk: delete the preceding T^{n−1} from each boundary and glue
the remaining boundary points by the identity, with the quotient topology.
-/

namespace OMA.S_mo_210477

open Set

abbrev Coordinates (m : ℕ) := Fin m → ℝ

abbrev CubeSphere (m : ℕ) := ↥(Metric.sphere (0 : Coordinates m) 1)

noncomputable def wall : (j : ℕ) → Coordinates (j + 3) → ℝ
  | 0, x => x (Fin.last 2)
  | j + 1, x =>
      max |wall j (Fin.init x)| |x (Fin.last (j + 3))| -
        (1 / 2 : ℝ) ^ (j + 1)

def standardTorus (j : ℕ) : Set (CubeSphere (j + 3)) :=
  {x | wall j x.val = 0}

abbrev CutDisk (k : ℕ) :=
  {x : Coordinates (k + 3) //
    x ∈ Metric.closedBall (0 : Coordinates (k + 3)) 1 ∧
      (‖x‖ = 1 → wall k x ≠ 0)}

def seamRel (k : ℕ) : (CutDisk k ⊕ CutDisk k) → (CutDisk k ⊕ CutDisk k) → Prop
  | Sum.inl x, Sum.inr y => x = y ∧ ‖x.val‖ = 1
  | _, _ => False

abbrev Exterior (k : ℕ) := Quot (seamRel k)

theorem main :
    ∀ (k : ℕ) (K : Set (CubeSphere (k + 4))),
      (∃ e : CubeSphere (k + 4) ≃ₜ CubeSphere (k + 4),
        e '' standardTorus (k + 1) = K) →
      ∃ x y : ↥(Kᶜ),
        let U := connectedComponent x
        let V := connectedComponent y
        Disjoint U V ∧ U ∪ V = Set.univ ∧
          Nonempty (↥U ≃ₜ ((Fin (k + 1) → Circle) × Complex.UnitDisc)) ∧
          Nonempty (↥V ≃ₜ Exterior k) := by
  sorry

end OMA.S_mo_210477
