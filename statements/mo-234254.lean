import Mathlib

/-!
# An obstruction to tracking a single path for an overdetermined system

Source: https://mathoverflow.net/questions/234254

The question asks whether tracking a single homotopy path can suffice when the
target solutions differ only by permutation. In a comment, the author chooses
the start system (G(x)=F(x)-F(a)), where (a) is a known start solution,
and uses (tF(x)+(1-t)G(x)=0). Another comment asks whether the intermediate
overdetermined systems can have no solutions.

For this homotopy, a counterexample already has the degree profile in the
question with (n=7) and (k=2): nine unknowns and respectively (1,7,21,35)
equations of degrees (1,2,3,4). The target has exactly two distinct solutions
related by exchanging the first two coordinates. In particular, both solutions
are isolated. For every start point with nonzero third coordinate, the start
fiber contains that point, but every intermediate fiber is empty. The
emptiness holds even for complex parameters other than the two endpoints.
-/

namespace OMA.S_mo_234254

abbrev Point := Fin 9 → ℂ

inductive Equation
  | linear
  | quadratic (i : Fin 7)
  | cubic (i : Fin 21)
  | quartic (i : Fin 35)

def degree : Equation → ℕ
  | .linear => 1
  | .quadratic _ => 2
  | .cubic _ => 3
  | .quartic _ => 4

abbrev System := Equation → MvPolynomial (Fin 9) ℂ

def zeros (F : System) : Set Point :=
  {x | ∀ e, MvPolynomial.eval x (F e) = 0}

/-- The equation after expanding the straight-line homotopy with start system
(G(x)=F(x)-F(a)). -/
def fiber (F : System) (a : Point) (t : ℂ) : Set Point :=
  {x | ∀ e, MvPolynomial.eval x (F e) = (1 - t) * MvPolynomial.eval a (F e)}

theorem main :
    ∃ (F : System) (p : Point),
      (∀ e, (F e).totalDegree = degree e) ∧
      p ≠ p ∘ Equiv.swap (0 : Fin 9) 1 ∧
      zeros F = {p, p ∘ Equiv.swap (0 : Fin 9) 1} ∧
      ∀ a : Point, a ∈ fiber F a 0 ∧
        (a 2 ≠ 0 → ∀ t : ℂ, t ≠ 0 → t ≠ 1 → fiber F a t = ∅) := by
  sorry

end OMA.S_mo_234254
