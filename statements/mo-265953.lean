import Mathlib

/-!
Source: https://mathoverflow.net/questions/265953

The question asks for new examples and criteria for a nonzero class with coefficients
in ℝ/ℤ on BQ to pull back to zero on BH along a quotient H → Q of connected
topological groups with finite kernel. It favors compact examples and degrees 2–5.

We give a family of compact examples in degree 2: the n-fold circle covering for
each n ≥ 2. We also give a sufficient criterion in degree 2 for connected abelian
covering groups: a nonzero character of the finite kernel yields such a class.

We use the locally continuous cocycle model with the discrete coefficient group ℝ/ℤ.
For compact Lie groups this computes ordinary classifying-space cohomology with
constant ℝ/ℤ coefficients (Wagemann–Wockel, arXiv:1110.3304, Corollary IV.8 and
Remark IV.16(1)). In this model a normalized cochain is locally continuous at the
identity tuple exactly when it vanishes on a neighborhood of that tuple. The
statement uses the cochain model directly.
-/

namespace OMA.S_mo_265953

open Filter
open scoped Topology

/-- The additive coefficient group ℝ/ℤ. Cochain regularity uses discrete coefficients. -/
abbrev Coeff := UnitAddCircle

def coboundary {G : Type} [AddGroup G] (b : G → Coeff) (x y : G) : Coeff :=
  b y - b (x + y) + b x

def IsCocycle {G : Type} [AddGroup G] [TopologicalSpace G] (c : G → G → Coeff) : Prop :=
  (∀ x, c 0 x = 0 ∧ c x 0 = 0) ∧
  (∀ᶠ xy : G × G in 𝓝 (0, 0), c xy.1 xy.2 = 0) ∧
  ∀ x y z, c y z - c (x + y) z + c x (y + z) - c x y = 0

def IsCoboundary {G : Type} [AddGroup G] [TopologicalSpace G] (c : G → G → Coeff) : Prop :=
  ∃ b : G → Coeff, (∀ᶠ x in 𝓝 0, b x = 0) ∧ ∀ x y, coboundary b x y = c x y

def HasVanishingInflation {H Q : Type} [AddGroup H] [AddGroup Q]
    [TopologicalSpace H] [TopologicalSpace Q] (p : H →+ Q) : Prop :=
  ∃ c : Q → Q → Coeff, IsCocycle c ∧ ¬ IsCoboundary c ∧
    IsCoboundary (fun x y => c (p x) (p y))

theorem main :
    (∀ {H Q : Type} [AddCommGroup H] [AddGroup Q] [TopologicalSpace H]
      [TopologicalSpace Q] [IsTopologicalAddGroup H] [IsTopologicalAddGroup Q]
      [ConnectedSpace H] [T2Space H] (p : H →+ Q) [Finite p.ker],
      Function.Surjective p → IsLocalHomeomorph p →
      (∃ χ : p.ker →+ Coeff, ∃ k, χ k ≠ 0) → HasVanishingInflation p) ∧
    (∀ n : ℕ, 2 ≤ n →
      let p := nsmulAddMonoidHom (α := UnitAddCircle) n
      Function.Surjective p ∧ IsCoveringMap p ∧ Finite p.ker ∧ HasVanishingInflation p) := by
  sorry

end OMA.S_mo_265953
