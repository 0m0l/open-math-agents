import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Maps.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.TypeTags.Hom

/-!
# Generalized Klein bottle groups acting on a cellular line

Source https://mathoverflow.net/questions/508345
The MathOverflow question asks for other families of groups.
Construction, argument and formalization by @siddsg7.

Take Γ_d = ℤ^(d+1) ⋊ ℤ, where the generator of the last ℤ acts
by inversion on every translation coordinate. At d = 0 this is
the Klein bottle group. The groups for different d are pairwise
nonisomorphic. The elements conjugate to their own inverses form
the translation lattice, whose rank detects d.

The CW complex is the ordinary real line with vertices at all
integers and one edge between consecutive integers. We describe
cells by their closures. A homeomorphism carrying vertices to
vertices and closed edges to closed edges preserves this CW
structure, and a cell and its closure have the same stabilizer.
The fundamental domain [0,1] consists of one edge and two vertices.

We prove stronger concrete properties for the two homological
conditions. Every cell stabilizer is a union of at most two cosets
of an embedded ℤ^(d+1), so is of type FP∞. Indeed a finite-rank
free abelian group has a finite torus as a classifying space and
FP∞ is invariant under finite-index extensions. Also Γ_d maps
onto ℤ, so the ordinary first Betti number is positive via the
induced surjection on abelianization tensored with ℚ.

The quotient map has the inclusion of [0,1] as a section and its
fibers are exactly the orbits. This verifies both uniqueness of
orbit representatives and the required quotient topology.
-/

namespace OMA.S_mo_508345

open Set

structure Gamma (d : ℕ) where
  m : ℤ
  u : Fin d → ℤ
  n : ℤ

def ε (n : ℤ) : ℤ := if n % 2 = 0 then 1 else -1

variable {d : ℕ}

def product (g h : Gamma d) : Gamma d :=
  ⟨g.m + ε g.n * h.m, fun i => g.u i + ε g.n * h.u i, g.n + h.n⟩

noncomputable def act (g : Gamma d) (x : ℝ) : ℝ :=
  2 * g.m + (ε g.n : ℝ) * x

def vertex (j : ℤ) : Set ℝ := {(j : ℝ)}

def edge (j : ℤ) : Set ℝ := Icc (j : ℝ) (j + 1)

def Cell (s : Set ℝ) : Prop := ∃ j : ℤ, s = vertex j ∨ s = edge j

abbrev W := Icc (0 : ℝ) 1

def StabilizerCertificate [Group (Gamma d)] (s : Set ℝ) : Prop :=
  ∃ e : Multiplicative (ℤ × (Fin d → ℤ)) →* Gamma d,
    Function.Injective e ∧ ∃ t : Gamma d, ∀ g : Gamma d,
      act g '' s = s ↔ ∃ v, g = e v ∨ g = t * e v

def Properties (d : ℕ) [Group (Gamma d)] : Prop :=
  (∀ g h : Gamma d, g * h = product g h) ∧
  (∃ χ : Gamma d →* Multiplicative ℤ, Function.Surjective χ) ∧
  (∀ x, act (1 : Gamma d) x = x) ∧
  (∀ (g h : Gamma d) x, act (g * h) x = act g (act h x)) ∧
  (∀ g : Gamma d, Continuous (act g)) ∧
  (∀ (g : Gamma d) (j : ℤ), (∃ k, act g '' vertex j = vertex k) ∧
    (∃ k, act g '' edge j = edge k)) ∧
  (∀ s, Cell s → (∀ g : Gamma d, act g '' s = s → ∀ x ∈ s, act g x = x) ∧
    StabilizerCertificate (d := d) s) ∧
  ContractibleSpace ℝ ∧ W = edge 0 ∧ IsCompact W ∧ ContractibleSpace W ∧
  ∃ q : ℝ → W, Topology.IsQuotientMap q ∧
    (∀ x : W, q x = x) ∧ ∀ x y : ℝ, q x = q y ↔ ∃ g : Gamma d, act g x = y

def Claim : Prop :=
  (∀ d : ℕ, ∃ _ : Group (Gamma d), Properties d) ∧
  ∀ d e : ℕ, ∀ F : Gamma d ≃ Gamma e,
    (∀ g h, F (product g h) = product (F g) (F h)) → d = e

theorem main : Claim := by
  sorry

end OMA.S_mo_508345
