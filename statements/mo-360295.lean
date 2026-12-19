import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Conj

namespace OMA.S_mo_360295

/-!
# MO 360295. Ordinary cochain homotopy does not reflect space homotopy

We answer the first question, before the additional E∞ requirement.
Use cellular integer cochains. Take the domain to be a circle subdivided
into four consecutive oriented edges, and the target the one-vertex rose
with edges indexed by Bool. A cellular edge-path map sends every vertex
to the rose vertex and each edge to the reduced loop spelled by its word.
By the standard fundamental group calculation for graphs, the fundamental
group of this rose is the free group on its two edges. Thus the free
homotopy class of the map is the conjugacy class of the product of the
four words. A homotopy of loops would conjugate the products by the track
of the initial vertex.

In degree zero both pullbacks take an integer to a constant function.
The differential on the rose vanishes. A degree-one cochain on the rose
assigns an integer to each generator. Its value on an edge path is the
signed sum of its values along that word, i.e. the unique homomorphism
to additive integers extending this assignment. We use the very same
words for the pullback and the loop product. Neither complex has higher
terms, so an additive operator in degree one satisfying the coboundary
identity below is the entire cochain homotopy.
-/

abbrev EdgeMap := Fin 4 → FreeGroup Bool

def loop (f : EdgeMap) : FreeGroup Bool := f 0 * f 1 * f 2 * f 3

def pull₀ (_ : EdgeMap) (c : ℤ) : Fin 4 → ℤ := fun _ => c

def pull₁ (f : EdgeMap) (w : Bool → ℤ) (i : Fin 4) : ℤ :=
  Multiplicative.toAdd ((FreeGroup.lift (fun b => Multiplicative.ofAdd (w b))) (f i))

def delta (v : Fin 4 → ℤ) (i : Fin 4) : ℤ := v (i + 1) - v i

theorem main :
    ∃ (f g : EdgeMap) (h : (Bool → ℤ) →+ (Fin 4 → ℤ)),
      (∀ c, pull₀ f c - pull₀ g c = h 0) ∧
      (∀ w, pull₁ f w - pull₁ g w = delta (h w)) ∧
      ¬ IsConj (loop f) (loop g) := by
  sorry

end OMA.S_mo_360295
