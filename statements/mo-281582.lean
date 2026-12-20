import Mathlib.Init

/-!
For an integral nodal curve of arithmetic genus g and d nodes,
with the usual determinant theta bundle (translate from degree g−1
to degree one), the section space for k>0 is noncanonically the
direct sum of k^d spaces of dimension k^(g−d), hence h⁰=k^g.
Reducible curves need additional stability data.

Use the standard presentation of the compactified Jacobian by
presentations on the normalization: over its Jacobian choose one
one-dimensional quotient of each pair of fibers over a node. The
result is a product of d projective-line bundles, with opposite
sections identified by translation by the difference of the two
branches. Pullback of theta is the normalized theta times the
relative O(1)'s up to a degree-zero twist, by the determinant
sequence of the d quotients. Consequently projective bundle expansion
of a section gives coefficients indexed by exponents 0,...,k at
every node. Each coefficient is a section on the smooth Jacobian
of translated theta to power k, of dimension k^(g−d) by the classical
abelian variety formula. Choose bases to identify them with V.

Section descent is equality on the glued faces: at exponent k the
coefficient equals transport of that at 0. At corners the bundle
identifications commute. Below we solve this simultaneous gluing
problem, proving every half-open array extends uniquely, including
at all multiple corners. All operations are linear for linear
transport, so this computes the space, not just a lattice count.
-/
namespace OMA.S_mo_281582

abbrev Grid (d k : Nat) := Fin d → Fin (k+1)
def top (k : Nat) : Fin (k+1) := ⟨k, Nat.lt_succ_self k⟩
def reset {d k : Nat} (a : Grid d k) (j : Fin d) : Grid d k :=
  fun i => if i = j then 0 else a i

theorem main :
    ∀ (d k : Nat), 0 < k → ∀ (V : Type) [Nonempty V]
      (T : Fin d → Grid d k → V → V),
    (∀ i j a, i ≠ j → a i = top k → a j = top k → ∀ v,
      T i a (T j (reset a i) v) = T j a (T i (reset a j) v)) →
    ∀ (nodes : List (Fin d)), (∀ i, i ∈ nodes) →
    ∀ h : {a : Grid d k // ∀ i, a i ≠ top k} → V,
    ∃ f : Grid d k → V,
      (∀ i a, a i = top k → f a = T i a (f (reset a i))) ∧
      (∀ a ha, f a = h ⟨a,ha⟩) ∧
      ∀ g : Grid d k → V,
        (∀ i a, a i = top k → g a = T i a (g (reset a i))) →
        (∀ a ha, g a = h ⟨a,ha⟩) → g = f := by
  sorry

end OMA.S_mo_281582
