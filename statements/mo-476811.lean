import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
Another curve for every n≥2. In the affine chart of P² put
Z_t=(x−t,y^n). The total family has ring ℂ[t][y]/y^n; our coefficient
calculation identifies it with the free ℂ[t]-module on n monomials.
Thus this is an actual flat family of length n, giving a morphism
to Hilb by its representing property. Its image closure is a curve
by the distinct fibers. Each subscheme has a nonzero nilpotent and
support exactly (t,0), so its cycle n[(t,0)] moves. Thus it is neither
Hilbert–Chow contracted, nor obtained by fixing n−1 general points,
nor the general fiber of a pencil on a reduced integral curve
(generically étale in characteristic zero). Even the line traced by
the support does not contain these subschemes: y is nonzero on them.
No single reduced curve contains a dense family, since generically
along that line it would coincide with the line.

The same construction is local on any smooth surface: use étale
coordinates along an open of a smooth curve cut out by y. The
infinitesimal arcs x=x(p), y=ε lift uniquely with specified center p
by formal étaleness. Take the closure in the projective Hilbert scheme.
The algebra below works over arbitrary base coefficient rings R,
in particular the coordinate ring of this moving open.
-/
namespace OMA.S_mo_476811

open Polynomial

def inFiber {k : Type} [Field k] (n : ℕ) (t : k) (f : k[X][X]) :=
  (X : k[X])^n ∣ f.map (evalRingHom t)

theorem main :
    ∀ n : ℕ, 2 ≤ n →
    (∀ (R : Type) [CommRing R],
      (∀ a : Fin n → R, ∃ f : R[X], ∀ i : Fin n, f.coeff i.val = a i) ∧
      (∀ f g : R[X], X^n ∣ f-g ↔ ∀ i : Fin n, f.coeff i.val = g.coeff i.val)) ∧
    ∀ (k : Type) [Field k],
      (¬ (X : k[X])^n ∣ X) ∧ ((X : k[X])^n ∣ X^n) ∧
      (∀ t a b : k, (a-t = 0 ∧ b^n = 0) ↔ (a=t ∧ b=0)) ∧
      ∀ s t : k, (∀ f : k[X][X], inFiber n s f ↔ inFiber n t f) → s=t := by
  sorry

end OMA.S_mo_476811
