import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact

/-!
# Compactness modulo the unipotent radical
Source: https://mathoverflow.net/questions/178734/symmetric-spaces-which-are-compact-modulo-the-unipotent-radical-are-compact
Credit: @Cameron-Lyons

Yes. We state the implication in linear coordinates, allowing any
normed field and even any Hausdorff space with the indicated finite
system of continuous coordinates. X is the space of rational points,
O the rational points of the open orbit, U the acting group of
rational points of the unipotent radical. We use the quotient topology
on O modulo the actual orbit relation. No properness or Hausdorff
assumption on this quotient is needed.

Here is the dictionary for the question. A symmetric G/H in
characteristic zero is affine by reductivity of H. Take an equivariant
embedding in a finite dimensional rational G-module, then the span
of X(F). The open orbit is dense on F-points by smoothness and the
local inverse function theorem. In particular every coordinate in
a basis of the span is nonzero somewhere on O.

Choose a cocharacter in the derived group defining B, and evaluate
at a uniformizer. This gives s preserving O. In a weight basis its
action is diagonal, say with entries a. Their product is one because
the determinant is a character, trivial on the derived group.
The action of U is linear in this basis, and conjugation by s to
positive powers tends to the identity on every element of U.
These are all the inputs used below. The same answer thus holds
for any smooth irreducible affine G-variety with dense open B-orbit.

See B. Conrad, Reductive group schemes, §4–5 (cocharacters), and
B. Poonen, Rational points on varieties, Remark 3.5.76 (density).
-/

namespace OMA.S_mo_178734

open Function Filter Set MulAction
open scoped Classical Topology BigOperators

noncomputable section

variable {K ι : Type*} [NormedField K]

/-- Powers of a diagonal map in the chosen basis. -/
def diag (a : ι → K) (n : ℕ) (v : ι → K) : ι → K := fun i => a i ^ n * v i

/-- Pointwise convergence of the conjugates Dⁿ L D⁻ⁿ to the identity. -/
def Contracted (a : ι → K) (L : (ι → K) →ₗ[K] (ι → K)) : Prop :=
  ∀ v, Tendsto (fun n : ℕ => diag a n (L (diag (fun i => (a i)⁻¹) n v)))
    atTop (𝓝 v)

def orbitSetoid (U : Type*) [Group U] {X : Type*} [MulAction U X]
    (O : Set X) : Setoid O :=
  Setoid.comap (fun x : O => x.val) (MulAction.orbitRel U X)

theorem main : ∀ {K ι : Type*} [NormedField K] [Fintype ι] {X U : Type*} [TopologicalSpace X] [T2Space X]
    [Group U] [MulAction U X]
    (O : Set X) (ho : Dense O) (s : X → X) (hs : MapsTo s O O)
    (f : X → ι → K) (hf : Continuous f) (sep : Injective f)
    (active : ∀ i, ∃ x ∈ O, f x i ≠ 0)
    (a : ι → K) (ha : ∀ i, a i ≠ 0) (vol : 1 ≤ ∏ i, ‖a i‖)
    (eigen : ∀ x i, f (s x) i = a i * f x i)
    (L : U → (ι → K) →ₗ[K] (ι → K))
    (equiv : ∀ u x, f (u • x) = L u (f x))
    (shrinks : ∀ u, Contracted a (L u))
    (compact : CompactSpace (Quotient (orbitSetoid U O))),
    CompactSpace X ∧ O = univ ∧ ∀ u : U, ∀ x : X, u • x = x := by
  sorry

end

end OMA.S_mo_178734
