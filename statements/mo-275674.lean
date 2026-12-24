import Mathlib.Init
/-!
The finiteness question as stated includes genus one. For each
n ≥ 2 use E_n = ℂ / (ℤ + niℤ), with origin the zero coset. We use
the analytic period description of elliptic curves and Appell–Humbert.
The Abel map identifies such a curve with its own Jacobian. Its NS
group consists of the integral alternating forms on its lattice
of type (1,1). On a complex line all alternating forms have that
type. Here we check invariance explicitly, clearing denominators:
multiplication by ni on the lattice acts by (x,y) ↦ (−n² y,x).
The coefficient of an arbitrary integral bilinear form on the
ordered basis is the quadruple a,b,c,d below.

A curve isomorphism can be translated to fix the origin and then lifts
to multiplication by a complex scalar. Its value on 1 must belong
to the target lattice, say a + mbi. The inverse similarly sends 1
to c + ndi. The second assertion shows such inverse multipliers
cannot carry one lattice onto another in this family.
-/
namespace OMA.S_mo_275674

def form (a b c d : Int) (x y u v : Int) :=
  a*x*u + b*x*v + c*y*u + d*y*v

def carries (n m a b : Int) : Prop :=
  ∀ x y : Int, ∃ u v : Int,
    a*x - m*b*n*y = u ∧ a*n*y + m*b*x = m*v

theorem main :
    (∀ a b c d : Int, (∀ x y, form a b c d x y x y = 0) ↔
      (∃ k : Int, (∀ x y u v, form a b c d x y u v = k*(x*v - y*u)) ∧
        (∀ n x y u v, form a b c d (-n*n*y) x (-n*n*v) u =
          n*n*form a b c d x y u v))) ∧
    (∀ n m a b c d : Int, 2 ≤ n → 2 ≤ m →
      carries n m a b → carries m n c d →
      a*c - m*b*n*d = 1 → a*n*d + m*b*c = 0 → n = m) := by
  sorry
end OMA.S_mo_275674
