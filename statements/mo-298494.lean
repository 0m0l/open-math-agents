import Mathlib

/-!
Source: https://mathoverflow.net/questions/298494

The question asks which theta functions (possibly with characteristics) on
`𝒜₂[2]` pull back along the Torelli map to the individual differences
`z_i - z_j` on the space `C₅` of five ordered, distinct complex points.

The Torelli map in the question has domain `C₅/G`, where `G` consists of
the affine maps `x ↦ a * x + b` with `a ≠ 0`. As inkspot observes in
the comments, any scalar-valued function pulled back along this map and
the orbit projection must be constant on affine orbits. The claim below
is that for each pair of distinct indices, no scalar-valued function on
the orbit space pulls back to that coordinate difference. This excludes
the requested theta-function pullback.
-/
namespace OMA.S_mo_298494

def Configuration := {z : Fin 5 → ℂ // Function.Injective z}

def AffineRelated (z w : Configuration) : Prop :=
  ∃ a b : ℂ, a ≠ 0 ∧ ∀ k, w.val k = a * z.val k + b

def AffineOrbits := Quot AffineRelated

def orbit (z : Configuration) : AffineOrbits := Quot.mk AffineRelated z

theorem main :
    ∀ i j : Fin 5, i ≠ j →
      ¬ ∃ f : AffineOrbits → ℂ, ∀ z : Configuration, f (orbit z) = z.val i - z.val j := by
  sorry

end OMA.S_mo_298494
