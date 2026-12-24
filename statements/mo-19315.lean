import Mathlib.Init
/-!
A degree 125 calculation for the local-system term of Leray. Take
a smooth proper family of genus two curves over a smooth complete
curve X over an algebraically closed field of characteristic ≠5.
In total degree two the middle E₂ term H¹(X,R¹f_*𝔽₅) survives
for dimension reasons. It is continuous crossed homomorphisms of
π₁(X) into V=𝔽₅⁴ modulo principal ones. Degree 125 is **not**
universal. Here is the computation when the monodromy image is the
Heisenberg subgroup below. Its action preserves the symplectic form
and evaluation on the first basis vector recovers all three parameters.
By the finite étale fibre functor the kernel therefore gives a connected
Galois cover Y/X of degree 5³. Its genus is 1+125(g(X)−1).

On π₁(Y) a crossed homomorphism is additive, hence factors through
the maximal elementary abelian 5 quotient K. Its dual is
H¹(Y,𝔽₅) = Jac(Y)[5] after choosing a fifth root of unity (Kummer).
Pass to the extension of D by K and choose a normalized set section.
In coordinates (x,g) the product has first coordinate
x+β(g)y+c(g,h) and second coordinate g h. The factor set c matters:
division by the cover degree is impossible. The calculation shows
that one needs exactly four Jacobian characters (the components
of F), and a table a on D solving the two displayed linear equations.
Changing a by g ↦ ρ(g)v−v gives precisely the coboundary ambiguity.
The deck action and factor set must be retained, not just the genus.
-/
namespace OMA.S_mo_19315
open Lean.Grind
abbrev D := Fin 5 × Fin 5 × Fin 5
abbrev V := Fin 5 × Fin 5 × Fin 5 × Fin 5
def unit : D := (0,0,0)
def mul (g h : D) : D :=
  (g.1+h.1,g.2.1+h.2.1,g.2.2+h.2.2+g.2.1*h.1-g.1*h.2.1)
def move (g : D) (v : V) : V :=
  (v.1,v.2.1+g.1*v.1,v.2.2.1+g.2.1*v.1,v.2.2.2+g.2.1*v.2.1-g.1*v.2.2.1+g.2.2*v.1)
def pair (v w : V) :=
  v.1*w.2.2.2-v.2.2.2*w.1+v.2.1*w.2.2.1-v.2.2.1*w.2.1

theorem main :
    (5^3 = (125:Nat)) ∧
    (∀ g h v w, move (mul g h) v = move g (move h v) ∧
      pair (move g v) (move g w) = pair v w ∧
      (move g (1,0,0,0)).2 = g) ∧
    (∀ {K M : Type} [IntModule K] [IntModule M]
      (β : D → K → K) (c : D → D → K) (ρ : D → M → M)
      (d : K → D → M),
      (∀ x, β unit x = x) → (∀ g, β g 0 = 0) →
      (∀ g, c unit g = 0) → (∀ g, c g unit = 0) →
      (∀ m, ρ unit m = m) → (∀ g x y, ρ g (x+y) = ρ g x + ρ g y) →
      ((∀ x g y h, d (x + β g y + c g h) (mul g h) = d x g + ρ g (d y h)) ↔
        ∃ (F : K → M) (a : D → M),
          (∀ x g, d x g = F x + a g) ∧
          (∀ x y, F (x+y) = F x + F y) ∧
          (∀ g x, F (β g x) = ρ g (F x)) ∧
          (∀ g h, F (c g h) + a (mul g h) = a g + ρ g (a h)))) := by
  sorry
end OMA.S_mo_19315
